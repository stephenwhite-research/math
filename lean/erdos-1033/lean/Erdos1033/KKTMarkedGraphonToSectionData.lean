import Erdos1033.ExtremalKKTMarkedMeasure
import Erdos1033.Leaf4MarkedDataToLPRows
import Erdos1033.Leaf4MarkedDataToBranchRows
import Erdos1033.Leaf4RemainingBranchRows

/-! Bridge from finite KKT-marked step graphons (`ExtremalKKTMarkedMeasure`) to the
Leaf 4 occupied-anchor section data and LP/branch row APIs (`Leaf4RawBillsAndSeams`,
`Leaf4MarkedDataToLPRows`, `Leaf4MarkedDataToBranchRows`, `Leaf4RemainingBranchRows`).

Four parts:
1. Unconditional extraction from `ExtremalKKT`: existence of an occupied tight anchor
   triple `(h, j, l)`, exact finite `Moment`/`TestIntegral` builders, exact `rowCost`
   ↔ paid-row identities, unconditional `PairCap`, exterior disjointness `W h i * W j i = 0`,
   `PairPrices`, and `PaidMarginal`.
2. Exact obstruction theorem and capped KKT refinement: all-pair `ExtremalKKT.Complementary`
   together with `Capped`, `Box`, and a strictly ordered occupied tight anchor triple
   forces `q = 1/2` (ruling out `1/2 < q` and, on loopless kernels, common anchor row cost).
   Introducing `AdmissibleComplementary` (exempting cap-blocked zero edges) preserves
   fractional-edge equality `p i + p j = 1`, `PairPrices`, bottom-star filling below `t`,
   and weak duality for capped variations (`NoCappedImprovingVariation`), while admitting
   strictly interior `1/2 < q < 1`, `m < t < D`, and equal anchor row costs.
3. Direct section constructors (`Leaf4MarkedStep`) cleanly separating unconditional KKT
   facts from explicit Leaf 4 role-strip hypotheses, wiring directly into `GraphRows`,
   `Marking`, `GraphonTests` (via `graphonTestsOfMoments`), `PaidMarginal`, `occupiedPayments`,
   `spokeBillsAt`, `ApproachingProbes`, `RawSection`, `MomentSection`, `MissSection`,
   `PairExcessTests`, `LeastTests`, and firing the imported LP and branch row theorems.
4. Three concrete exact rational non-vacuity witnesses verified by `decide +kernel`:
   (i) `ExtremalKKT.Rational.fourKernel` / `fourMarks` (Part 1 unconditionally),
   (ii) a 5-cell `{H, J, L, I, K}` capped KKT witness escaping the Part 2 obstruction, and
   (iii) `MarkedBranch.Example` lifted through `Leaf4MarkedStep` end-to-end. -/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.KKTToSection

open Lean.Grind
open Erdos1033.FiniteGraphToStarLaws
open Erdos1033.ExtremalKKT
open Erdos1033.Leaf4RawBills
open Erdos1033.MarkedToLP
open Erdos1033.MainStripBandAssembler
open Erdos1033.MarkedBranch
open Erdos1033.MarkedBranch.Remaining

/-! ## Part 1: Unconditional Extraction and Section Primitives from `ExtremalKKT` -/

section Unconditional

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

private theorem fsum_exists_pos {n : Nat} {f : Fin n → F} (h : 0 < fsum f) :
    ∃ i : Fin n, 0 < f i := by
  apply Classical.byContradiction
  intro no
  have le0 : ∀ i : Fin n, f i ≤ 0 := fun i => Std.not_lt.mp (fun hp => no ⟨i, hp⟩)
  have hle := fsum_mono (f := f) (g := fun _ => (0 : F)) le0
  rw [fsum_const, Semiring.mul_zero] at hle
  exact (Std.not_lt_of_ge hle) h

private theorem tripleIntegral_exists_pos {n : Nat} {mass : Triple n → F}
    (h : 0 < tripleIntegral mass (fun _ => 1)) :
    ∃ t : Triple n, 0 < mass t := by
  unfold tripleIntegral at h
  obtain ⟨i, hi⟩ := fsum_exists_pos h
  obtain ⟨j, hj⟩ := fsum_exists_pos hi
  obtain ⟨k, hk⟩ := fsum_exists_pos hj
  exact ⟨(i, j, k), by simpa only [Semiring.mul_one] using hk⟩

/-- Any nonnegative tight-supported marked measure with positive total mass contains
an occupied tight triple `(h, j, l)` with strictly positive weight. -/
theorem exists_occupied_tight_triple {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (w : List (F × Triple n))
    (supp : ∀ t, 0 ≤ weightAt w t ∧ (¬ Tight μ W β t → weightAt w t = 0))
    (hpos : 0 < totalMarkedMass w) :
    ∃ t : Triple n, 0 < weightAt w t ∧ Tight μ W β t ∧ Occupied W t := by
  have hsum : tripleIntegral (weightAt w) (fun _ => 1) = totalMarkedMass w :=
    table_test w (fun _ => 1)
  rw [← hsum] at hpos
  obtain ⟨t, ht⟩ := tripleIntegral_exists_pos hpos
  have htight : Tight μ W β t := by
    apply Classical.byContradiction
    intro hnt
    have hz := (supp t).2 hnt
    grind only
  exact ⟨t, ht, htight, htight.1⟩

/-- Unconditional anchor extraction directly from `ExtremalKKT.Calibrated`:
when total marked mass is positive, there exists an occupied tight anchor triple
`(h, j, l)` with strictly positive weight, positive edges, tight degree sum `β`,
and pairwise price sums `≤ 1`. -/
theorem calibrated_exists_occupied_anchor_pair {n : Nat} {μ : Fin n → F}
    {one : fsum μ = 1} {W : Kernel n F} {β : F} {w : List (F × Triple n)}
    (cal : Calibrated μ one W β w) (hpos : 0 < totalMarkedMass w) :
    ∃ h j l : Fin n,
      0 < weightAt w (h, j, l) ∧
      Tight μ W β (h, j, l) ∧
      (0 < W h j ∧ 0 < W j l ∧ 0 < W l h) ∧
      degree μ W h + degree μ W j + degree μ W l = β ∧
      (price μ w h + price μ w j ≤ 1 ∧
       price μ w j + price μ w l ≤ 1 ∧
       price μ w l + price μ w h ≤ 1) := by
  obtain ⟨⟨h, j, l⟩, hw, htight, hocc⟩ :=
    exists_occupied_tight_triple μ W β w cal.1 hpos
  have comp := cal.2.2.2.1
  exact ⟨h, j, l, hw, htight, hocc, htight.2,
    (comp h j).2 hocc.1, (comp j l).2 hocc.2.1, (comp l h).2 hocc.2.2⟩

/-- Exact algebraic bridge between `ExtremalKKT.rowCost` and the Leaf 4 paid-row
integral `mean μ (fun i => p i * W a i) = deg a - rowCost a`. -/
theorem paidRow_eq_deg_sub_rowCost {n : Nat} (μ : Fin n → F) (W : Kernel n F)
    (p : Fin n → F) (a : Fin n) :
    mean μ (fun i => p i * W a i) = degree μ W a - rowCost μ W p a := by
  have step : mean μ (fun i => p i * W a i) + rowCost μ W p a = degree μ W a := by
    unfold rowCost degree mean
    rw [← fsum_add]
    exact fsum_congr (fun i => by grind only)
  grind only

/-- Exact finite vertex `Moment` built directly from positive cell masses `μ : Fin n → F`. -/
def vertexMoment {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) : Moment (Fin n) F where
  val := mean μ
  add := fun f g => by
    unfold mean
    rw [← fsum_add]
    exact fsum_congr (fun i => by grind only)
  scale := fun c f => by
    unfold mean
    rw [← fsum_scale]
    exact fsum_congr (fun i => by grind only)
  mono := fun h =>
    fsum_mono (fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i)))

/-- Exact `TestIntegral` induced by `vertexMoment`. -/
def vertexTests {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) : TestIntegral (Fin n) F :=
  (vertexMoment μ hp).asTests

theorem vertexMoment_val {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (f : Fin n → F) :
    (vertexMoment μ hp).val f = mean μ f := rfl

theorem vertexMoment_mass {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) :
    (vertexMoment μ hp).mass = 1 := by
  change mean μ (fun _ => 1) = 1
  unfold mean
  rw [fsum_congr (g := μ) (fun i => by grind only), one]

theorem vertexTests_has_mean {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (f : Fin n → F) :
    (vertexTests μ hp).has f (mean μ f) := rfl

theorem vertexTests_measured {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i) (f : Fin n → F) :
    Measured (vertexTests μ hp) f := ⟨mean μ f, rfl⟩

/-- Any total finite `Moment.asTests` has trivial `NullComplement` on `fun _ => True`. -/
theorem moment_nullComplement_true {Y : Type} (τ : Moment Y F) :
    NullComplement τ.asTests (fun _ => True) := by
  intro f a h
  change τ.val (masked (fun _ => True) f) = a
  have eqf : masked (fun _ => True) f = f := funext (fun i => by simp [masked])
  rw [eqf]
  exact h

/-- Finite `Moment` built directly from any indexed nonnegative weight vector `mw : Fin k → F`. -/
def indexedMoment {k : Nat} (mw : Fin k → F) (hw : ∀ r, 0 ≤ mw r) : Moment (Fin k) F where
  val := mean mw
  add := fun f g => by
    unfold mean
    rw [← fsum_add]
    exact fsum_congr (fun i => by grind only)
  scale := fun c f => by
    unfold mean
    rw [← fsum_scale]
    exact fsum_congr (fun i => by grind only)
  mono := fun h =>
    fsum_mono (fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (hw i))

/-- Finite `Moment` built directly from a raw `ExtremalKKT` weighted triple list `w`. -/
def rawMarkMoment {n : Nat} (w : List (F × Triple n)) (hw : ∀ z ∈ w, 0 ≤ z.1) :
    Moment (Triple n) F where
  val := atoms w
  add := fun f g => by
    induction w with
    | nil =>
      change (0 : F) = 0 + 0
      grind only
    | cons z zs ih =>
      have hzs : ∀ u ∈ zs, 0 ≤ u.1 := fun u hu => hw u (by simp [hu])
      have step := ih hzs
      change z.1 * (f z.2 + g z.2) + atoms zs (fun t => f t + g t) =
        (z.1 * f z.2 + atoms zs f) + (z.1 * g z.2 + atoms zs g)
      rw [step]; grind only
  scale := fun c f => by
    induction w with
    | nil =>
      change (0 : F) = c * 0
      grind only
    | cons z zs ih =>
      have hzs : ∀ u ∈ zs, 0 ≤ u.1 := fun u hu => hw u (by simp [hu])
      have step := ih hzs
      change z.1 * (c * f z.2) + atoms zs (fun t => c * f t) = c * (z.1 * f z.2 + atoms zs f)
      rw [step]; grind only
  mono := fun h => by
    induction w with
    | nil => exact Std.le_refl _
    | cons z zs ih =>
      have hzs : ∀ u ∈ zs, 0 ≤ u.1 := fun u hu => hw u (by simp [hu])
      exact OrderedAdd.add_le_add
        (OrderedRing.mul_le_mul_of_nonneg_left (h z.2) (hw z (by simp)))
        (ih hzs)

theorem rawMarkMoment_mass {n : Nat} (w : List (F × Triple n)) (hw : ∀ z ∈ w, 0 ≤ z.1) :
    (rawMarkMoment w hw).mass = totalMarkedMass w := rfl

/-- Unconditional exterior disjointness for any occupied pair `(h, j)` in a capped
box kernel: every vertex `i` whose degree pushes `(h, j, i)` strictly above `β`
cannot be adjacent to both `h` and `j`, so `W h i * W j i = 0` and `W h i + W j i ≤ 1`. -/
theorem unconditional_exterior_disjoint {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (sym : Symmetric W) (box : Box W) (cap : Capped μ W β)
    {h j i : Fin n} (occ : 0 < W h j)
    (over : β < degree μ W h + degree μ W j + degree μ W i) :
    W h i * W j i = 0 ∧ W h i + W j i ≤ 1 := by
  have hbox := box h i
  have jbox := box j i
  by_cases hi : 0 < W h i
  · have hji : ¬ (0 < W j i) := by
      intro hj
      have htri : Occupied W (h, j, i) := ⟨occ, hj, by rw [sym i h]; exact hi⟩
      have hle := cap (h, j, i) htri
      dsimp [slots] at hle
      grind only
    have zj : W j i = 0 := by grind only
    rw [zj]; grind only
  · have zh : W h i = 0 := by grind only
    rw [zh]; grind only

/-- Unconditional `Leaf4RawBills.PairCap` for the top row `W h` of any vertex `h` of
degree `p.D` in a symmetric capped box kernel, with zero role assumptions needed. -/
theorem unconditional_pairCap {n : Nat} (μ : Fin n → F) (W : Kernel n F)
    (p : State F) (o : Observables (Fin n) F)
    (sym : Symmetric W) (box : Box W) (cap : Capped μ W p.β)
    {h : Fin n} (hdeg : o.deg = degree μ W) (htop : o.top = W h) (hd : degree μ W h = p.D)
    (a b : Fin n) (hab : 0 < W a b) :
    PairCap p o a b := by
  intro over
  rw [hdeg, ← hd] at over
  have h1 := box h a
  have h2 := box h b
  rw [htop]
  by_cases ha : 0 < W h a
  · have hnb : ¬ (0 < W h b) := by
      intro hb
      have hocc : Occupied W (h, a, b) := ⟨ha, hab, by rw [sym b h]; exact hb⟩
      have hle := cap (h, a, b) hocc
      dsimp [slots] at hle
      grind only
    have zb : W h b = 0 := by grind only
    rw [zb]; grind only
  · have za : W h a = 0 := by grind only
    rw [za]; grind only

/-- Unconditional `PaidMarginal` from `ExtremalKKT.marginal_test` whenever a finite
indexed mark table `(marks, mw)` represents the same slot marginal as `w`. -/
theorem unconditional_paidMarginal {n k : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (w : List (F × Triple n)) (o : Observables (Fin n) F)
    (hprice : o.price = price μ w)
    (marks : Fin k → Mark (Fin n)) (mw : Fin k → F) (hw : ∀ r, 0 ≤ mw r)
    (hrep : ∀ f : Fin n → F, atoms w (fun t => slots t f) = mean mw (fun r => (marks r).total f)) :
    PaidMarginal o marks (vertexTests μ hp) (indexedMoment mw hw).asTests := by
  intro f v hv
  change mean μ (fun i => o.price i * f i) = v at hv
  change mean mw (fun r => (marks r).total f) = v
  rw [← hrep f, ← marginal_test μ hp w f, ← hprice]
  exact hv

/-- Unconditional bottom-star filling from `ExtremalKKT.Complementary`. -/
theorem unconditional_bottom_star_filling {n : Nat} (W : Kernel n F) (p : Fin n → F)
    (box : Box W) (comp : Complementary W p) {l : Fin n} {q : F} (hpl : p l = q) (i : Fin n) :
    (p i < 1 - q → W l i = 1) ∧ (1 - q < p i → W l i = 0) := by
  have hb := box l i
  have hc := comp l i
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hne
    have := hc.1 (by grind only)
    grind only
  · intro hgt
    apply Classical.byContradiction
    intro hne
    have := hc.2 (by grind only)
    grind only

end Unconditional

/-! ## Part 2: Exact Obstruction Theorem and Capped KKT Refinement (`AdmissibleComplementary`) -/

section ObstructionAndCappedKKT

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- **Sharp Obstruction Theorem (Part 2a)**:
All-pair `ExtremalKKT.Complementary W p` (which allows increasing a cap-blocked zero edge
such as `(h, h)`) together with `Capped μ W β`, `Box W`, and an occupied tight anchor
triple `(h, j, l)` having strictly ordered degrees `m < t < D`, price ceiling `∀ i, p i ≤ q`,
`p l = q`, and `1/2 ≤ q` forces `q = 1/2` and `p h = 1/2` (so `T = 2*q - 1 = 0`, ruling out
every `1/2 < q` interior Leaf 4 state). -/
theorem all_pair_complementary_forces_half_price {n : Nat} (μ : Fin n → F)
    (W : Kernel n F) (p : Fin n → F) (β D t m q : F)
    (box : Box W) (cap : Capped μ W β) (comp : Complementary W p)
    {h j l : Fin n} (htight : Tight μ W β (h, j, l))
    (hdh : degree μ W h = D) (hdj : degree μ W j = t) (hdl : degree μ W l = m)
    (hmt : m < t) (htD : t < D)
    (hq : 1 / 2 ≤ q) (hpl : p l = q) (hpcap : ∀ i, p i ≤ q) :
    W h h = 0 ∧ q = 1 / 2 ∧ p h = 1 / 2 ∧ ∀ i, p i ≤ 1 / 2 := by
  have hsum : D + t + m = β := by
    have := htight.2
    dsimp [slots] at this
    rw [hdh, hdj, hdl] at this
    exact this
  have hhh : W h h = 0 := by
    have hb := (box h h).1
    by_cases hpos : 0 < W h h
    · exfalso
      have hle := cap (h, h, h) ⟨hpos, hpos, hpos⟩
      dsimp [slots] at hle
      rw [hdh] at hle
      grind only
    · grind only
  have hph_ge : 1 ≤ p h + p h := (comp h h).1 (by rw [hhh]; grind only)
  have hlh_le : p l + p h ≤ 1 := (comp l h).2 htight.1.2.2
  have h2 : (2 : F) ≠ 0 := by grind only
  have hhalf : (1 / 2 : F) + 1 / 2 = 1 := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul]
    have hmul : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel h2
    grind only
  have hq_le : q ≤ 1 / 2 := by
    have h1 : q + q ≤ 1 / 2 + 1 / 2 := by grind only
    apply Classical.byContradiction
    intro hnot
    have hlt : 1 / 2 < q := Std.not_le.mp hnot
    grind only
  have hq_eq : q = 1 / 2 := Std.le_antisymm hq_le hq
  have hph_ge_half : 1 / 2 ≤ p h := by
    apply Classical.byContradiction
    intro hnot
    have hlt : p h < 1 / 2 := Std.not_le.mp hnot
    grind only
  have hph_eq : p h = 1 / 2 := Std.le_antisymm (by grind only) hph_ge_half
  exact ⟨hhh, hq_eq, hph_eq, fun i => by have := hpcap i; grind only⟩

/-- **Sharp Obstruction Theorem (Part 2b)**:
Under the hypotheses of `all_pair_complementary_forces_half_price`, if additionally every
diagonal entry satisfies `W i i < 1` (in particular for any loopless kernel), then the
price vector is identically `1/2` and `rowCost` at `h` strictly exceeds `rowCost` at `l`
(`D / 2 ≠ m / 2`), making common anchor row cost `rowCost h = rowCost l` impossible. -/
theorem all_pair_complementary_rules_out_common_rowCost {n : Nat} (μ : Fin n → F)
    (W : Kernel n F) (p : Fin n → F) (β D t m q : F)
    (box : Box W) (cap : Capped μ W β) (comp : Complementary W p)
    {h j l : Fin n} (htight : Tight μ W β (h, j, l))
    (hdh : degree μ W h = D) (hdj : degree μ W j = t) (hdl : degree μ W l = m)
    (hmt : m < t) (htD : t < D)
    (hq : 1 / 2 ≤ q) (hpl : p l = q) (hpcap : ∀ i, p i ≤ q)
    (hdiag : ∀ i, W i i < 1) :
    (∀ i, p i = 1 / 2) ∧
    (∀ a, rowCost μ W p a = degree μ W a / 2) ∧
    rowCost μ W p h ≠ rowCost μ W p l := by
  have ⟨_, _, _, hle⟩ := all_pair_complementary_forces_half_price μ W p β D t m q
    box cap comp htight hdh hdj hdl hmt htD hq hpl hpcap
  have h2 : (2 : F) ≠ 0 := by grind only
  have hhalf : (1 / 2 : F) + 1 / 2 = 1 := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul]
    have hmul : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel h2
    grind only
  have hall : ∀ i, p i = 1 / 2 := by
    intro i
    have hge := (comp i i).1 (hdiag i)
    have hle_i := hle i
    have hge_half : 1 / 2 ≤ p i := by
      apply Classical.byContradiction
      intro hnot
      have hlt : p i < 1 / 2 := Std.not_le.mp hnot
      grind only
    exact Std.le_antisymm hle_i hge_half
  have hrc : ∀ a, rowCost μ W p a = degree μ W a / 2 := by
    intro a
    unfold rowCost degree mean
    rw [fsum_congr (g := fun i => (1 / 2 : F) * (μ i * W a i)) (fun i => by
      dsimp only; rw [hall i]; grind only), fsum_scale]
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    grind only
  refine ⟨hall, hrc, ?_⟩
  rw [hrc h, hrc l, hdh, hdl]
  intro heq
  have hmul := congrArg (fun x => x * 2) heq
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv] at hmul
  have hinv : (2 : F)⁻¹ * 2 = 1 := by
    rw [CommSemiring.mul_comm]; exact Field.mul_inv_cancel h2
  grind only

/-- A pair `(i, j)` is cap-blocked in `(μ, W, β)` when some common neighbor `k` would
immediately form a triangle `(i, j, k)` strictly violating the degree cap `β`. -/
def Blocked {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F) (i j : Fin n) : Prop :=
  ∃ k : Fin n, 0 < W i k ∧ 0 < W j k ∧ β < degree μ W i + degree μ W j + degree μ W k

/-- A pair `(i, j)` is unblocked when increasing `W i j` from `0` creates no over-cap triangle. -/
def Unblocked {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F) (i j : Fin n) : Prop :=
  ¬ Blocked μ W β i j

/-- Capped KKT complementarity: positive edges satisfy `p i + p j ≤ 1`, and *unblocked*
non-full edges satisfy `1 ≤ p i + p j`. Cap-blocked zero edges are rightly exempt because
raising them from `0` violates `Capped` for every `ε > 0`. -/
def AdmissibleComplementary {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (p : Fin n → F) : Prop :=
  ∀ i j, (W i j < 1 → Unblocked μ W β i j → 1 ≤ p i + p j) ∧ (0 < W i j → p i + p j ≤ 1)

/-- Capped first-order stationarity: no symmetric feasible direction `H` respecting box
constraints, tight triangle caps, and zero-freezing on cap-blocked zero edges increases density. -/
def NoCappedImprovingVariation {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F) : Prop :=
  ¬ ∃ H : Kernel n F, Symmetric H ∧
    (∀ i j, W i j = 0 → 0 ≤ H i j) ∧
    (∀ i j, W i j = 0 → Blocked μ W β i j → H i j = 0) ∧
    (∀ i j, W i j = 1 → H i j ≤ 0) ∧
    (∀ t, Tight μ W β t → slots t (degree μ H) ≤ 0) ∧
    0 < density μ H

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- All-pair `ExtremalKKT.Complementary` is strictly stronger than `AdmissibleComplementary`. -/
theorem complementary_implies_admissible {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (p : Fin n → F) (hc : Complementary W p) :
    AdmissibleComplementary μ W β p :=
  fun i j => ⟨fun hlt _ => (hc i j).1 hlt, (hc i j).2⟩

/-- Every positive edge in a symmetric capped kernel is automatically unblocked. -/
theorem positive_edge_unblocked {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (sym : Symmetric W) (cap : Capped μ W β) {i j : Fin n} (hpos : 0 < W i j) :
    Unblocked μ W β i j := by
  rintro ⟨k, hik, hjk, hover⟩
  have hocc : Occupied W (i, j, k) := ⟨hpos, hjk, by rw [sym k i]; exact hik⟩
  have hle := cap (i, j, k) hocc
  dsimp [slots] at hle
  grind only

/-- `AdmissibleComplementary` still forces `p i + p j = 1` on EVERY fractional edge
`0 < W i j < 1` of a symmetric capped kernel. -/
theorem admissible_fractional_eq_one {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (p : Fin n → F) (sym : Symmetric W) (cap : Capped μ W β)
    (hc : AdmissibleComplementary μ W β p) {i j : Fin n}
    (hlo : 0 < W i j) (hhi : W i j < 1) :
    p i + p j = 1 :=
  Std.le_antisymm ((hc i j).2 hlo) ((hc i j).1 hhi (positive_edge_unblocked μ W β sym cap hlo))

/-- `AdmissibleComplementary` yields `PairPrices` on every occupied triple. -/
theorem admissible_occupied_pair_prices {n : Nat} (μ : Fin n → F) (W : Kernel n F) (β : F)
    (p : Fin n → F) (hc : AdmissibleComplementary μ W β p) {i j l : Fin n}
    (hocc : Occupied W (i, j, l)) :
    p i + p j ≤ 1 ∧ p i + p l ≤ 1 ∧ p j + p l ≤ 1 :=
  ⟨(hc i j).2 hocc.1, by have := (hc l i).2 hocc.2.2; grind only, (hc j l).2 hocc.2.1⟩

/-- Every pair `(l, i)` with `deg l = m` and `deg i ≤ t` (where `∀ k, deg k ≤ D` and
`m + t + D = β`) is unconditionally unblocked, so `AdmissibleComplementary` implies
bottom-star filling on the entire strip `deg i ≤ t`. -/
theorem admissible_unblocked_below_t {n : Nat} (μ : Fin n → F) (W : Kernel n F)
    (β D t m : F) (hmax : ∀ k, degree μ W k ≤ D) (hsum : D + t + m = β)
    {l i : Fin n} (hdl : degree μ W l = m) (hdi : degree μ W i ≤ t) :
    Unblocked μ W β l i := by
  rintro ⟨k, _, _, hover⟩
  have hk := hmax k
  rw [hdl] at hover
  grind only

theorem admissible_bottom_star_filling_below_t {n : Nat} (μ : Fin n → F) (W : Kernel n F)
    (p : Fin n → F) (β D t m q : F)
    (box : Box W) (hc : AdmissibleComplementary μ W β p)
    (hmax : ∀ k, degree μ W k ≤ D) (hsum : D + t + m = β)
    {l i : Fin n} (hdl : degree μ W l = m) (hpl : p l = q) (hdi : degree μ W i ≤ t) :
    (p i < 1 - q → W l i = 1) ∧ (1 - q < p i → W l i = 0) := by
  have hb := box l i
  have hu := admissible_unblocked_below_t μ W β D t m hmax hsum hdl hdi
  have hli := hc l i
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hne
    have := hli.1 (by grind only) hu
    grind only
  · intro hgt
    apply Classical.byContradiction
    intro hne
    have := hli.2 (by grind only)
    grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem mean_swap_local {n : Nat} (μ : Fin n → F) (f : Fin n → Fin n → F) :
    mean μ (fun i => mean μ (f i)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (g := fun i => fsum fun j => μ i * (μ j * f i j))
    (fun i => (fsum_scale ..).symm), fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem pair_payment_local {n : Nat} (μ p : Fin n → F) (H : Kernel n F)
    (sym : Symmetric H) :
    mean μ (fun i => mean μ (fun j => (p i + p j) * H i j)) =
      2 * mean μ (fun i => p i * degree μ H i) := by
  have row i : mean μ (fun j => (p i + p j) * H i j) =
      p i * degree μ H i + mean μ (fun j => p j * H i j) := by
    unfold degree mean
    rw [← fsum_scale, ← fsum_add]
    exact fsum_congr (fun j => by grind only)
  rw [funext row]
  have add_m : mean μ (fun i => p i * degree μ H i + mean μ (fun j => p j * H i j)) =
      mean μ (fun i => p i * degree μ H i) + mean μ (fun i => mean μ (fun j => p j * H i j)) := by
    unfold mean; rw [← fsum_add]; exact fsum_congr (fun i => by grind only)
  rw [add_m, mean_swap_local μ (fun i j => p j * H i j)]
  have rev : (fun j => mean μ (fun i => p j * H i j)) = (fun j => p j * degree μ H j) := by
    funext j
    unfold degree mean
    rw [← fsum_scale]
    exact fsum_congr (fun i => by dsimp only; rw [sym i j]; grind only)
  rw [rev]; grind only

private theorem atoms_nonpos {I : Type} (w : List (F × I)) {f : I → F}
    (h : ∀ z ∈ w, 0 ≤ z.1 ∧ f z.2 ≤ 0) : atoms w f ≤ 0 := by
  induction w with
  | nil => exact Std.le_refl _
  | cons z zs ih =>
    have hz := h z (by simp)
    have h1 : z.1 * f z.2 ≤ 0 := by
      have := OrderedRing.mul_le_mul_of_nonneg_left hz.2 hz.1
      simpa only [Semiring.mul_zero] using this
    have h2 := ih (fun u hu => h u (by simp [hu]))
    change z.1 * f z.2 + atoms zs f ≤ 0
    grind only

/-- **Weak Duality for Capped Variations**: any nonnegative tight mark table `w` on a
symmetric capped box kernel whose prices satisfy `AdmissibleComplementary` certifies
`NoCappedImprovingVariation`. -/
theorem admissible_stationary_capped {n : Nat} (μ : Fin n → F) (hp : ∀ i, 0 < μ i)
    (W : Kernel n F) (symW : Symmetric W) (box : Box W) (β : F) (capW : Capped μ W β)
    (w : List (F × Triple n))
    (supp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2)
    (comp : AdmissibleComplementary μ W β (price μ w)) :
    NoCappedImprovingVariation μ W β := by
  rintro ⟨H, sym, lower, blk, upper, capH, posH⟩
  have edge i j : H i j ≤ (price μ w i + price μ w j) * H i j := by
    have bd := box i j
    by_cases hz : 0 < H i j
    · have nf : W i j < 1 := by
        have h := upper i j; grind only
      by_cases hb : Blocked μ W β i j
      · by_cases hw0 : W i j = 0
        · exfalso; have := blk i j hw0 hb; grind only
        · exfalso
          exact positive_edge_unblocked μ W β symW capW (by grind only) hb
      · have h := OrderedRing.mul_le_mul_of_nonneg_right ((comp i j).1 nf hb) (Std.le_of_lt hz)
        simpa only [Semiring.one_mul] using h
    · by_cases eqn : H i j = 0
      · rw [eqn, Semiring.mul_zero]; exact Std.le_refl _
      · have occ : 0 < W i j := by have h := lower i j; grind only
        have h := OrderedRing.mul_le_mul_of_nonneg_right ((comp i j).2 occ)
          (show 0 ≤ -H i j by grind only)
        grind only
  have mono_m : ∀ {f g : Fin n → F}, (∀ i, f i ≤ g i) → mean μ f ≤ mean μ g :=
    fun h => fsum_mono (fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i)))
  have le := mono_m (fun i => mono_m (edge i))
  change density μ H ≤ mean μ (fun i => mean μ (fun j => _)) at le
  rw [pair_payment_local μ (price μ w) H sym, marginal_test μ hp] at le
  have hle := atoms_nonpos w (f := fun t => slots t (degree μ H))
    (fun z hz => ⟨(supp z hz).1, capH z.2 (supp z hz).2⟩)
  grind only

end ObstructionAndCappedKKT

/-! ## Part 3: Direct Section Constructors from `Leaf4MarkedStep` to ALL Upstream Leaf 4 APIs -/

section Leaf4SectionBridge

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- A finite step KKT-marked graphon `(μ, W, β, w)` equipped with an occupied tight
anchor triple `(h, j, l)` and the explicit Leaf 4 role-strip classification `(marks, mw)`.

Unconditional KKT/graphon fields sit in the first block; explicit Leaf 4 strip-structure
hypotheses (`density = 1/2`, strict interior `1/2 ≤ q < 1` and `m < t < D`, equal anchor
`rowCost = c`, `highMiss`/`tieBridge`, bottom-star filling, and role support) sit
transparently in the second block so the exact scope boundary is machine-checked. -/
structure Leaf4MarkedStep (n k : Nat) (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] where
  -- Unconditional KKT-marked step graphon data
  μ : Fin n → F
  μ_pos : ∀ i, 0 < μ i
  μ_one : fsum μ = 1
  W : Kernel n F
  W_sym : Symmetric W
  W_box : Box W
  β : F
  W_cap : Capped μ W β
  w : List (F × Triple n)
  w_supp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2
  edge_price_le : ∀ i j, 0 < W i j → price μ w i + price μ w j ≤ 1
  h : Fin n
  j : Fin n
  l : Fin n
  anchor_tight : Tight μ W β (h, j, l)
  -- Explicit Leaf 4 interior & role-strip separation hypotheses
  density_half : density μ W = 1 / 2
  q : F
  q_half : 1 / 2 ≤ q
  q_lt_one : q < 1
  price_le_q : ∀ i, price μ w i ≤ q
  price_l : price μ w l = q
  deg_range : ∀ i, degree μ W l ≤ degree μ W i ∧ degree μ W i ≤ degree μ W h
  deg_order : degree μ W l < degree μ W j ∧ degree μ W j < degree μ W h
  anchor_cost :
    rowCost μ W (price μ w) h = 1 / 2 - β * totalMarkedMass w ∧
    rowCost μ W (price μ w) j = 1 / 2 - β * totalMarkedMass w ∧
    rowCost μ W (price μ w) l = 1 / 2 - β * totalMarkedMass w
  bridge : Fin n → Prop
  highMiss : ∀ i, degree μ W j < degree μ W i → W h i = 0
  tieBridge : ∀ i, degree μ W i = degree μ W j → 0 < W h i → bridge i
  bottom_filling : ∀ i,
    (price μ w i < 1 - q → W l i = 1) ∧ (1 - q < price μ w i → W l i = 0)
  marks : Fin k → Mark (Fin n)
  mw : Fin k → F
  mw_nonneg : ∀ r, 0 ≤ mw r
  marks_occ : ∀ r, Occupied W ((marks r).i, (marks r).j, (marks r).l)
  marks_tight : ∀ r, (marks r).total (degree μ W) = β
  marks_marginal : ∀ f : Fin n → F,
    atoms w (fun t => slots t f) = mean mw (fun r => (marks r).total f)
  marks_mass : fsum mw = totalMarkedMass w
  marks_support : ∀ r, match (marks r).kind with
    | .mixed => degree μ W (marks r).i = degree μ W h ∧
        bridge (marks r).j ∧ price μ w (marks r).l = q
    | .wing => degree μ W (marks r).j + degree μ W (marks r).l =
        degree μ W l + degree μ W j ∧
        degree μ W (marks r).l ≤ degree μ W (marks r).j ∧
        degree μ W (marks r).j ≤ degree μ W j
    | .center => degree μ W (marks r).i = degree μ W j ∧
        degree μ W (marks r).j + degree μ W (marks r).l =
        degree μ W l + degree μ W h ∧
        degree μ W (marks r).l ≤ degree μ W (marks r).j ∧
        degree μ W (marks r).j < degree μ W h
    | .ordinary => degree μ W (marks r).i < degree μ W h ∧
        degree μ W (marks r).j < degree μ W h ∧
        degree μ W (marks r).l < degree μ W h
    | .flat => (degree μ W j ≤ degree μ W (marks r).i ∧
        degree μ W j ≤ degree μ W (marks r).j ∧
        degree μ W j ≤ degree μ W (marks r).l) ∧
        ¬ bridge (marks r).i ∧ ¬ bridge (marks r).j ∧ ¬ bridge (marks r).l

namespace Leaf4MarkedStep

variable {n k : Nat} (S : Leaf4MarkedStep n k F)

/-- Exact Leaf 4 `State` derived from the KKT-marked step graphon and anchor `(h, j, l)`. -/
def state : State F where
  d := 3 / 2 - S.β
  s := totalMarkedMass S.w
  q := S.q
  g := degree S.μ S.W S.h + degree S.μ S.W S.j - 1
  x := degree S.μ S.W S.h - 1 / 2
  b := mean S.mw (fun r => (S.marks r).kind.b)
  w := mean S.mw (fun r => (S.marks r).kind.w)

/-- Exact Leaf 4 `Observables` constructed from `(W, degree, price)` and anchor `(h, l)`. -/
def observables : Observables (Fin n) F where
  deg := degree S.μ S.W
  price := price S.μ S.w
  top := S.W S.h
  bottom := S.W S.l
  bridge := S.bridge

def vMoment : Moment (Fin n) F := vertexMoment S.μ S.μ_pos
def mMoment : Moment (Fin k) F := indexedMoment S.mw S.mw_nonneg
def vTests : TestIntegral (Fin n) F := S.vMoment.asTests
def mTests : TestIntegral (Fin k) F := S.mMoment.asTests

def sample : Sample (Fin k) (Fin n) F where
  ν := S.mMoment
  mark := S.marks

noncomputable def paidReduced : F :=
  S.vMoment.val (fun i => S.observables.price i * (S.observables.v S.state i * S.observables.r S.state i))

noncomputable def lowVal : F := S.vMoment.val (lowDensity S.state S.observables)

theorem state_coords :
    S.state.β = S.β ∧
    S.state.D = degree S.μ S.W S.h ∧
    S.state.t = degree S.μ S.W S.j ∧
    S.state.m = degree S.μ S.W S.l ∧
    S.state.c = 1 / 2 - S.β * totalMarkedMass S.w ∧
    S.state.A = 1 - S.q := by
  have htight := S.anchor_tight.2
  dsimp [slots] at htight
  dsimp [state, State.β, State.D, State.t, State.m, State.c, State.A]
  grind only

theorem price_nonneg (i : Fin n) : 0 ≤ price S.μ S.w i :=
  price_nonnegative S.μ S.μ_pos S.w (fun z hz => (S.w_supp z hz).1) i

/-- Direct construction of `Leaf4RawBills.VertexLaws` from `Leaf4MarkedStep`. -/
theorem vertexLaws : VertexLaws S.state S.observables := by
  have ⟨_, hD, ht, hm, _, _⟩ := S.state_coords
  refine ⟨⟨S.q_half, S.q_lt_one, by rw [hm, ht]; exact S.deg_order.1,
      by rw [ht, hD]; exact S.deg_order.2⟩,
    fun i => by rw [hm, hD]; exact S.deg_range i,
    fun i => ⟨S.price_nonneg i, S.price_le_q i⟩,
    fun i => S.W_box S.h i,
    fun i => S.W_box S.l i,
    fun i hgt => S.highMiss i (by rw [← ht]; exact hgt),
    fun i heq hpos => S.tieBridge i (by rw [← ht]; exact heq) hpos⟩

/-- Direct construction of `Leaf4RawBills.MarkLaws` for every mark `r : Fin k`,
using `unconditional_pairCap` on the occupied mark edges. -/
theorem markLaws (r : Fin k) : MarkLaws S.state S.observables (S.marks r) := by
  have ⟨hβ, hD, ht, hm, _, _⟩ := S.state_coords
  have hocc := S.marks_occ r
  have hcap : Capped S.μ S.W S.state.β := by rw [hβ]; exact S.W_cap
  have capIJ := unconditional_pairCap S.μ S.W S.state S.observables S.W_sym S.W_box hcap
    rfl rfl hD.symm (S.marks r).i (S.marks r).j hocc.1
  have capJL := unconditional_pairCap S.μ S.W S.state S.observables S.W_sym S.W_box hcap
    rfl rfl hD.symm (S.marks r).j (S.marks r).l hocc.2.1
  have capIL := unconditional_pairCap S.μ S.W S.state S.observables S.W_sym S.W_box hcap
    rfl rfl hD.symm (S.marks r).i (S.marks r).l (by rw [S.W_sym]; exact hocc.2.2)
  refine ⟨by rw [hβ]; exact S.marks_tight r, ⟨capIJ, capIL, capJL⟩, ?_⟩
  have hs := S.marks_support r
  cases hk : (S.marks r).kind <;> simp only [hk] at hs ⊢
  · rw [hD]; exact hs
  · rw [hm, ht]; exact hs
  · rw [ht, hm, hD]; exact hs
  · rw [hD]; exact hs
  · rw [ht]; exact hs

/-- Direct construction of `Leaf4RawBills.GraphRows` from `Leaf4MarkedStep`,
using `ExtremalKKT.marginal_test`, `paidRow_eq_deg_sub_rowCost`, and `anchor_cost`. -/
theorem graphRows : GraphRows S.state S.observables S.vMoment := by
  have ⟨hβ, hD, ht, hm, hc, hA⟩ := S.state_coords
  have hpm : mean S.μ (price S.μ S.w) = 3 * totalMarkedMass S.w := by
    have h1 := marginal_test S.μ S.μ_pos S.w (fun _ => (1 : F))
    have h2 : mean S.μ (fun i => price S.μ S.w i * 1) = mean S.μ (price S.μ S.w) := by
      unfold mean; exact fsum_congr (fun i => by grind only)
    have h3 : atoms S.w (fun t => slots t (fun _ => (1 : F))) = 3 * totalMarkedMass S.w := by
      unfold totalMarkedMass
      have aux : ∀ l : List (F × Triple n),
          atoms l (fun t => slots t (fun _ => (1 : F))) = 3 * atoms l (fun _ => (1 : F)) := by
        intro l
        induction l with
        | nil => change (0 : F) = 3 * 0; grind only
        | cons z zs ih =>
          change z.1 * (1 + 1 + 1) + atoms zs (fun t => slots t (fun _ => (1 : F))) =
            3 * (z.1 * 1 + atoms zs (fun _ => (1 : F)))
          rw [ih]; grind only
      exact aux S.w
    rw [← h2, h1, h3]
  have hpd : mean S.μ (fun i => price S.μ S.w i * degree S.μ S.W i) = S.β * totalMarkedMass S.w := by
    have h1 := marginal_test S.μ S.μ_pos S.w (degree S.μ S.W)
    have h2 : atoms S.w (fun t => slots t (degree S.μ S.W)) = S.β * totalMarkedMass S.w := by
      unfold totalMarkedMass
      have aux : ∀ l : List (F × Triple n),
          (∀ z ∈ l, Tight S.μ S.W S.β z.2) →
          atoms l (fun t => slots t (degree S.μ S.W)) = S.β * atoms l (fun _ => (1 : F)) := by
        intro l hl
        induction l with
        | nil => change (0 : F) = S.β * 0; grind only
        | cons z zs ih =>
          have hzt := (hl z (by simp)).2
          have hzs := ih (fun u hu => hl u (by simp [hu]))
          change z.1 * slots z.2 (degree S.μ S.W) + atoms zs (fun t => slots t (degree S.μ S.W)) =
            S.β * (z.1 * 1 + atoms zs (fun _ => (1 : F)))
          rw [hzt, hzs]; grind only
      exact aux S.w (fun z hz => (S.w_supp z hz).2)
    rw [h1, h2]
  have htopPaid : mean S.μ (fun i => price S.μ S.w i * S.W S.h i) = S.state.D - S.state.c := by
    rw [paidRow_eq_deg_sub_rowCost, S.anchor_cost.1, hD, hc]
  have hbotPaid : mean S.μ (fun i => price S.μ S.w i * S.W S.l i) = S.state.m - S.state.c := by
    rw [paidRow_eq_deg_sub_rowCost, S.anchor_cost.2.2, hm, hc]
  refine ⟨S.vertexLaws, vertexMoment_mass S.μ S.μ_pos S.μ_one, S.density_half,
    hpm, by rw [hβ]; exact hpd, hD.symm, htopPaid, hm.symm, hbotPaid, ?_⟩
  intro i
  rw [hA]
  exact S.bottom_filling i

/-- Direct construction of `Leaf4RawBills.Marking` from `Leaf4MarkedStep`. -/
theorem marking : Marking S.state S.observables S.vMoment S.sample := by
  refine ⟨S.markLaws, ?_, ?_, rfl, rfl⟩
  · intro f
    change mean S.mw (fun r => (S.marks r).total f) = mean S.μ (fun i => price S.μ S.w i * f i)
    rw [← S.marks_marginal f, ← marginal_test S.μ S.μ_pos S.w f]
  · change mean S.mw (fun _ => 1) = totalMarkedMass S.w
    unfold mean
    rw [fsum_congr (g := S.mw) (fun r => by grind only), S.marks_mass]

/-- Direct construction of `Leaf4RawBills.GraphonTests` via `graphonTestsOfMoments`. -/
theorem graphonTests :
    GraphonTests S.state S.observables S.marks S.vTests S.mTests
      S.sample.n S.sample.φ (S.sample.PQ S.observables.deg) (S.sample.Pn S.observables.deg)
      S.paidReduced :=
  graphonTestsOfMoments S.graphRows S.marking

/-- Direct construction of `MarkedToLP.PaidMarginal` via `unconditional_paidMarginal`. -/
theorem paidMarginal : PaidMarginal S.observables S.marks S.vTests S.mTests :=
  unconditional_paidMarginal S.μ S.μ_pos S.w S.observables rfl S.marks S.mw S.mw_nonneg
    S.marks_marginal

/-- Direct construction of `MarkedToLP.PairPrices` from `edge_price_le` and `marks_occ`. -/
theorem pairPrices : PairPrices S.observables S.marks := by
  intro r
  have hocc := S.marks_occ r
  refine ⟨S.edge_price_le _ _ hocc.1, ?_, S.edge_price_le _ _ hocc.2.1⟩
  have hli := S.edge_price_le _ _ hocc.2.2
  change price S.μ S.w (S.marks r).i + price S.μ S.w (S.marks r).l ≤ 1
  grind only

/-- Direct construction of `MarkedToLP.occupiedPayments` (`2*d*s ≤ A*g` and `e ≤ b`),
with the exterior inequality `W h i + W j i ≤ 1` outside the bottom strip proved
unconditionally from `Capped` via `unconditional_exterior_disjoint` and the bottom
paid mass proved via `bottomPaidFromMarks`! -/
theorem occupiedPayments_from_step (L : Fin n → Bool)
    (L_is_m : ∀ i, L i = true ↔ degree S.μ S.W i = degree S.μ S.W S.l)
    (sat : ∀ i, L i = true → price S.μ S.w i = S.q)
    (broles : bottomRoles S.marks L) :
    2 * S.state.d * S.state.s ≤ S.state.A * S.state.g ∧ S.state.e ≤ S.state.b := by
  have ⟨hβ, hD, ht, hm, hc, _⟩ := S.state_coords
  have hbm : S.vTests.has (onBottom L S.observables.price) S.state.b :=
    bottomPaidFromMarks S.paidMarginal L broles S.graphonTests.mixed (vertexTests_measured S.μ S.μ_pos _)
  have hjd : S.vTests.has (S.W S.j) S.state.t := ht.symm
  have hjp : S.vTests.has (fun i => S.observables.price i * S.W S.j i) (S.state.t - S.state.c) := by
    change mean S.μ (fun i => price S.μ S.w i * S.W S.j i) = S.state.t - S.state.c
    rw [paidRow_eq_deg_sub_rowCost, S.anchor_cost.2.1, ht, hc]
  have hoff : ∀ i, True → L i = false → S.observables.top i + S.W S.j i ≤ 1 := by
    intro i _ hfalse
    have hne : degree S.μ S.W i ≠ degree S.μ S.W S.l := by
      intro heq
      have htr := (L_is_m i).mpr heq
      rw [htr] at hfalse
      exact Bool.noConfusion hfalse
    have hge := (S.deg_range i).1
    have hover : S.β < degree S.μ S.W S.h + degree S.μ S.W S.j + degree S.μ S.W i := by
      have hsum := S.anchor_tight.2
      dsimp [slots] at hsum
      grind only
    exact (unconditional_exterior_disjoint S.μ S.W S.β S.W_sym S.W_box S.W_cap
      S.anchor_tight.1.1 hover).2
  exact occupiedPayments S.graphonTests.one S.graphonTests.price (fun _ => True)
    (moment_nullComplement_true S.vMoment)
    (fun i _ => S.vertexLaws.price i) S.graphonTests.top S.graphonTests.paidTop
    (S.W S.j) hjd hjp L (fun i _ h => sat i h) hbm hoff
    (fun i _ => ⟨(S.W_box S.h i).2, (S.W_box S.j i).2⟩)

/-- Direct fire of all unconditional `Leaf4MarkedDataToLPRows` + `Leaf4MarkedDataToBranchRows`
core inequalities (`densityRows`, `gammaRows`, `lowRows`, `excessRow`, `topCount`,
`wingRows`, `wingDeficitRow`, `halfClipRows`, `fullClipRows`, `wingExcessRows`,
`inherited_branch_rows`) directly from `Leaf4MarkedStep`! -/
theorem coreLPRows :
    (0 ≤ S.state.N ∧ 0 ≤ S.state.Z ∧ 0 ≤ S.state.V ∧ 0 ≤ S.state.V₀) ∧
    (0 ≤ S.state.Γ ∧ S.state.Γ ≤ S.state.A * (1 - 3 * S.state.s / S.state.q) ∧
      0 ≤ S.state.M * S.state.Γ - S.state.A * (1 / 2 - S.state.m) +
        S.state.s * (S.state.β - 3 * S.state.m)) ∧
    (0 ≤ S.lowVal ∧ S.lowVal ≤ S.state.Γ ∧ S.lowVal ≤ 1 / 2) ∧
    (0 ≤ S.state.E) ∧
    (S.state.α ≤ S.state.a) ∧
    (0 ≤ S.state.Q ∧ 0 ≤ S.sample.PQ S.observables.deg ∧
      S.sample.PQ S.observables.deg ≤ S.state.F * S.state.Q) ∧
    (S.state.T * (S.state.F * S.state.Q - S.sample.PQ S.observables.deg) ≤ S.state.V) ∧
    (0 ≤ 2 * S.state.A * S.state.V + S.state.q * S.state.F * S.state.E -
      S.state.T * (S.state.F * (2 * S.state.Q + S.state.w + 2 * S.sample.φ) -
        S.sample.PQ S.observables.deg) ∧
     0 ≤ 2 * S.state.A * S.state.V + S.state.q * S.state.F * S.state.E -
      S.state.T * (S.state.F * (2 * S.state.Q + S.state.w) -
        S.sample.PQ S.observables.deg)) ∧
    (0 ≤ S.state.A * S.state.V + S.state.F * (S.state.q * S.state.Eall -
      S.state.T * (S.state.s + 2 * S.sample.φ)) ∧
     0 ≤ S.state.A * S.state.V + S.state.F * (S.state.q * S.state.Eall -
      S.state.T * S.state.s) ∧
     0 ≤ S.state.A * S.state.V + S.state.q * S.state.M * S.state.E -
      S.state.T * (S.state.F * S.state.Q + S.state.M * S.state.w)) ∧
    (0 ≤ 2 * S.state.A * S.state.V - 2 * S.state.T * S.state.F * S.state.Q +
      S.state.q * S.state.F * S.state.E + S.state.T * S.sample.PQ S.observables.deg ∧
     0 ≤ 2 * S.state.A * S.state.V - 2 * S.state.T * S.state.F * S.state.Q +
      S.state.q * S.state.F * (2 * S.state.T * S.state.Q) + S.state.T * S.sample.PQ S.observables.deg) :=
  ⟨densityRows S.graphonTests,
   gammaRows S.graphonTests,
   lowRows S.graphonTests (vertexTests_has_mean S.μ S.μ_pos (lowDensity S.state S.observables)),
   excessRow S.graphonTests,
   topCount S.graphonTests S.paidMarginal,
   wingRows S.graphonTests,
   wingDeficitRow S.graphonTests (fun r _ => (S.pairPrices r).2.2),
   halfClipRows S.graphonTests,
   fullClipRows S.graphonTests,
   wingExcessRows S.graphonTests S.pairPrices⟩

/-- Direct fire of `MarkedToLP.physicalRows` from `Leaf4MarkedStep` plus the TopScore
window `35/1000 ≤ d ≤ 394/10000` and bottom-strip indicator `L`. -/
theorem physicalRows_from_step (L : Fin n → Bool)
    (L_is_m : ∀ i, L i = true ↔ degree S.μ S.W i = degree S.μ S.W S.l)
    (sat : ∀ i, L i = true → price S.μ S.w i = S.q)
    (broles : bottomRoles S.marks L)
    (dlo : 35 / 1000 ≤ S.state.d) (dhi : S.state.d ≤ 394 / 10000) :
    S.state.w ≤ S.state.s / 2 ∧ (7 / 100) * S.state.s ≤ S.state.g ∧
    S.state.g ≤ (111 / 100) * S.state.s ∧ (35 / 1000) * S.state.s ≤ S.state.x ∧
    S.state.x ≤ (555 / 1000) * S.state.s ∧ (7 / 100) * S.state.s ≤ S.state.b ∧
    0 ≤ S.state.Q ∧ 0 ≤ S.state.A * S.state.g - 2 * S.state.d * S.state.s ∧
    0 ≤ S.state.e ∧ 0 ≤ S.state.k ∧ 0 ≤ S.state.F ∧ 0 ≤ S.state.M ∧
    S.state.α ≤ S.state.a ∧ S.state.e ≤ S.state.b := by
  obtain ⟨hK, he⟩ := S.occupiedPayments_from_step L L_is_m sat broles
  exact physicalRows S.graphonTests S.paidMarginal dlo dhi hK he

/-- Direct construction of constant `ApproachingProbes` (hence `spokeLimitRows` and
`spokeConsequences`) directly from `Leaf4MarkedStep` at anchor pair `(h, j)` whenever
the exact `η = 0` slot floor holds at `(h, j)`. -/
theorem constantApproachingProbes (L : Fin n → Bool) (ah aj : F)
    (L_is_m : ∀ i, L i = true ↔ degree S.μ S.W i = degree S.μ S.W S.l)
    (u_bounds : 0 ≤ ah ∧ ah ≤ 1) (v_bounds : 0 ≤ aj ∧ aj ≤ 1)
    (ph : S.vTests.has (onBottom L (fun i => S.observables.price i * S.W S.h i)) (S.state.b * ah))
    (pj : S.vTests.has (onBottom L (fun i => S.observables.price i * S.W S.j i)) (S.state.b * aj))
    (floor0 : ∀ r : Fin k,
      (ah + aj) * (S.marks r).kind.b + ah * (S.marks r).kind.Q +
        (if high S.state then aj else 0) * (S.marks r).kind.w ≤
      (S.marks r).total (fun i => S.observables.bottom i + offGap L (S.W S.h) (S.W S.j) i)) :
    ApproachingProbes S.state S.observables S.marks S.vTests S.mTests S.W L ah aj := by
  have ⟨_, hD, ht, _, hc, _⟩ := S.state_coords
  intro δ hδ
  refine ⟨S.h, S.j, ah, aj, S.paidReduced, S.sample.n, S.sample.φ,
    S.sample.PQ S.observables.deg, S.sample.Pn S.observables.deg,
    S.graphonTests, S.anchor_tight.1.1, hD.symm, ht.symm,
    ⟨u_bounds.1, u_bounds.2, v_bounds.1, v_bounds.2⟩,
    ⟨by grind only, by grind only, by grind only, by grind only⟩,
    ph, pj, ?_, (fun _ => True), moment_nullComplement_true S.vMoment, ?_, ?_⟩
  · change mean S.μ (fun i => price S.μ S.w i * S.W S.j i) = S.state.t - S.state.c
    rw [paidRow_eq_deg_sub_rowCost, S.anchor_cost.2.1, ht, hc]
  · intro i _ hfalse
    have hne : degree S.μ S.W i ≠ degree S.μ S.W S.l := by
      intro heq
      have htr := (L_is_m i).mpr heq
      rw [htr] at hfalse
      exact Bool.noConfusion hfalse
    have hge := (S.deg_range i).1
    have hover : S.β < degree S.μ S.W S.h + degree S.μ S.W S.j + degree S.μ S.W i := by
      have hsum := S.anchor_tight.2
      dsimp [slots] at hsum
      grind only
    exact (unconditional_exterior_disjoint S.μ S.W S.β S.W_sym S.W_box S.W_cap
      S.anchor_tight.1.1 hover).2
  · refine ⟨(fun _ => True), moment_nullComplement_true S.mMoment, fun r _ => ?_⟩
    have h0 := floor0 r
    grind only

/-- Direct fire of `spokeLimitRows` and `spokeConsequences` from `Leaf4MarkedStep`. -/
theorem spokeRows_from_step (L : Fin n → Bool) (ah aj : F)
    (L_is_m : ∀ i, L i = true ↔ degree S.μ S.W i = degree S.μ S.W S.l)
    (broles : bottomRoles S.marks L)
    (u_bounds : 0 ≤ ah ∧ ah ≤ 1) (v_bounds : 0 ≤ aj ∧ aj ≤ 1)
    (ph : S.vTests.has (onBottom L (fun i => S.observables.price i * S.W S.h i)) (S.state.b * ah))
    (pj : S.vTests.has (onBottom L (fun i => S.observables.price i * S.W S.j i)) (S.state.b * aj))
    (floor0 : ∀ r : Fin k,
      (ah + aj) * (S.marks r).kind.b + ah * (S.marks r).kind.Q +
        (if high S.state then aj else 0) * (S.marks r).kind.w ≤
      (S.marks r).total (fun i => S.observables.bottom i + offGap L (S.W S.h) (S.W S.j) i)) :
    ((0 ≤ ah ∧ ah ≤ 1 ∧ 0 ≤ aj ∧ aj ≤ 1) ∧
     S.state.e ≤ S.state.b * (ah + aj - 1) ∧
     S.state.α - S.state.Q ≤ S.state.b * ah ∧
     S.state.b + S.state.e + S.state.Q * ah + charged S.state * aj ≤ S.state.m - S.state.c) ∧
    (0 ≤ S.state.m - S.state.c - S.state.b - S.state.e ∧
     S.state.e * (if high S.state then S.state.s else S.state.a) ≤
       S.state.b * (S.state.m - S.state.c - S.state.b) ∧
     S.state.Q * S.state.e ≤ S.state.b * (S.state.m - S.state.c - S.state.b - S.state.e) ∧
     S.state.Q * (S.state.α - S.state.Q) ≤
       S.state.b * (S.state.m - S.state.c - S.state.b - S.state.e)) := by
  have hmixedL : ∀ r, (S.marks r).kind = .mixed → L (S.marks r).l = true :=
    fun r hr => (broles r).2.2.2 hr
  have hbp : S.vTests.has (onBottom L S.observables.price) S.state.b :=
    bottomPaidFromMarks S.paidMarginal L broles S.graphonTests.mixed (vertexTests_measured S.μ S.μ_pos _)
  have hlim := spokeLimitRows S.graphonTests S.paidMarginal S.W L hmixedL hbp
    (S.constantApproachingProbes L ah aj L_is_m u_bounds v_bounds ph pj floor0)
  exact ⟨hlim, spokeConsequences S.graphonTests hlim.1 hlim.2.1 hlim.2.2.1 hlim.2.2.2⟩

/-- Direct construction of `RawSection` from `Leaf4MarkedStep` plus bridge degree `deg = t`.
Note `o.price (mark r).j ≤ p.A` is proved automatically from `PairPrices` and `price l = q`! -/
theorem rawSection (hbridge : ∀ i, S.bridge i → degree S.μ S.W i = degree S.μ S.W S.j) :
    RawSection S.state S.observables S.marks S.vTests S.lowVal := by
  have ⟨_, _, ht, _, _, hA⟩ := S.state_coords
  refine ⟨rfl, vertexTests_measured S.μ S.μ_pos _, ?_⟩
  intro r hmix
  have hs := S.marks_support r
  rw [hmix] at hs
  have hpp := (S.pairPrices r).2.2
  refine ⟨by rw [ht]; exact hbridge _ hs.2.1, ?_⟩
  change price S.μ S.w (S.marks r).j ≤ S.state.A
  rw [hA]
  change price S.μ S.w (S.marks r).j + price S.μ S.w (S.marks r).l ≤ 1 at hpp
  rw [hs.2.2] at hpp
  grind only

/-- Direct construction of `MomentSection` from `Leaf4MarkedStep`. -/
theorem momentSection : MomentSection S.state S.observables S.vTests S.lowVal :=
  ⟨rfl, vertexTests_measured S.μ S.μ_pos _⟩

/-- Direct construction of `MissSection` from `Leaf4MarkedStep`. -/
theorem missSection : MissSection S.state S.observables S.vTests S.lowVal :=
  ⟨rfl, vertexTests_measured S.μ S.μ_pos _⟩

noncomputable def eqVal : F :=
  S.mMoment.val (fun r =>
    (S.marks r).kind.Q * (S.observables.G S.state (S.marks r).j + S.observables.G S.state (S.marks r).l))

noncomputable def ecVal : F :=
  S.mMoment.val (fun r =>
    (S.marks r).kind.n * (S.observables.G S.state (S.marks r).j + S.observables.G S.state (S.marks r).l))

noncomputable def xcVal : F :=
  S.mMoment.val (fun r => (S.marks r).kind.n * leastRate S.state S.observables (S.marks r))

noncomputable def xuVal : F :=
  S.mMoment.val (fun r =>
    ((S.marks r).kind.w - (S.marks r).kind.n - (S.marks r).kind.φ) *
      leastRate S.state S.observables (S.marks r))

/-- Direct construction of `PairExcessTests` from `Leaf4MarkedStep`. -/
theorem pairExcessTests :
    PairExcessTests S.state S.observables S.marks S.mTests S.eqVal S.ecVal :=
  ⟨rfl, rfl⟩

/-- Direct construction of `LeastTests` from `Leaf4MarkedStep`. -/
theorem leastTests :
    LeastTests S.state S.observables S.marks S.mTests S.xcVal S.xuVal :=
  ⟨rfl, rfl⟩

/-- Direct fire of all 8 unconditional `Leaf4MarkedDataToBranchRows` branch rows
(`r086`, `r087`, `r124`, `r129`, `r130`, `r131`, `r136`, `r137`) directly from
`Leaf4MarkedStep`! -/
theorem inheritedBranchRows_from_step :
    let p := S.state
    let pq := S.sample.PQ S.observables.deg
    let pn := S.sample.Pn S.observables.deg
    let twice :=
      2 * p.A * p.V + p.q * p.F * p.E -
        p.T * (2 * p.F * (p.Q + S.sample.n) - pq + p.F * (p.w - S.sample.n + 2 * S.sample.φ))
    0 ≤ Formula.r086 p.w S.sample.n ∧ 0 ≤ Formula.r087 (p.w - S.sample.n) S.sample.φ ∧
    0 ≤ Formula.r124 p.M S.sample.n pn ∧
    0 ≤ Formula.r129 p.A p.V p.q p.F p.E p.T p.Q p.w S.sample.φ pq ∧
    0 ≤ Formula.r130 p.A p.V p.F p.q p.Eall p.T p.s S.sample.φ ∧
    0 ≤ Formula.r131 p.A p.V p.q p.M p.E p.T p.F p.Q p.w p.k S.sample.φ ∧
    0 ≤ Formula.r136 twice p.T pn ∧ 0 ≤ Formula.r137 p.M twice p.T p.F pn :=
  inherited_branch_rows S.graphonTests

/-- Direct fire of the `Leaf4RemainingBranchRows` (`row055`, `row056`, `row134`, `row135`,
`row145`, `row171`, `row172`, `row173`) suite directly from `Leaf4MarkedStep`! -/
theorem remainingBranchRows
    (hbridge : ∀ i, S.bridge i → degree S.μ S.W i = degree S.μ S.W S.j) :
    (0 ≤ Formula.r055 S.state.A S.state.V₀ S.state.q S.state.M S.state.E S.state.k S.lowVal
        S.state.T S.state.b S.state.Q S.state.w) ∧
    (0 ≤ Formula.r056 S.state.A S.state.V₀ S.state.q S.state.M S.state.k S.state.E S.lowVal
        S.state.T S.state.b S.state.Q (S.sample.PQ S.observables.deg) S.state.w) ∧
    (0 ≤ Formula.r134 S.state.A S.state.V₀ S.state.q S.state.M S.state.k S.state.E S.lowVal
        S.state.T S.state.b S.state.Q (S.sample.PQ S.observables.deg) S.state.w
        S.state.F S.sample.φ) ∧
    (0 ≤ Formula.r135 S.state.M S.state.A S.state.V₀ S.state.q S.state.k S.state.E S.lowVal
        S.state.T S.state.b S.state.Q S.sample.n S.sample.φ (S.sample.PQ S.observables.deg)
        (S.state.w - S.sample.n - S.sample.φ) S.state.F (S.sample.Pn S.observables.deg)) ∧
    (0 ≤ Formula.r145 S.state.q (momentValue S.state) S.state.k S.lowVal S.state.F
        (S.eqVal + S.ecVal) S.ecVal S.state.T
        (S.sample.PQ S.observables.deg + S.sample.Pn S.observables.deg)) ∧
    (0 ≤ Formula.r171 S.state.A S.state.V S.state.q S.state.F S.state.E S.state.T S.state.Q
        S.state.w S.sample.φ (S.sample.PQ S.observables.deg) S.state.M S.xcVal S.xuVal) ∧
    (0 ≤ Formula.r172 S.state.A S.state.V S.state.F S.state.q S.state.Eall S.state.T S.state.s
        S.sample.φ S.state.k S.xcVal S.xuVal) ∧
    (0 ≤ Formula.r173 S.state.A S.state.V₀ S.state.q S.state.M S.state.k S.state.E S.lowVal
        S.state.T S.state.b S.state.Q (S.sample.PQ S.observables.deg) S.state.w S.state.F
        S.sample.φ S.xcVal S.xuVal) :=
  ⟨row055 S.graphonTests S.paidMarginal (S.rawSection hbridge),
   row056 S.graphonTests S.paidMarginal (S.rawSection hbridge),
   row134 S.graphonTests S.paidMarginal (S.rawSection hbridge),
   row135 S.graphonTests S.paidMarginal (S.rawSection hbridge),
   row145 S.graphonTests S.paidMarginal S.momentSection S.pairExcessTests,
   row171 S.graphonTests S.leastTests,
   row172 S.graphonTests S.leastTests,
   row173 S.graphonTests S.paidMarginal (S.rawSection hbridge) S.leastTests⟩

/-- Direct fire of the top-cheap branch rows (`row053`/`cheap_excess`, `row054`, `row132`)
when `TopCheap S.state S.observables S.marks true` holds. -/
theorem topCheapBranchRows (tops : TopCheap S.state S.observables S.marks true) :
    0 ≤ Formula.r053 S.state.T S.state.Q S.state.w S.state.E ∧
    0 ≤ Formula.r054 S.state.q (momentValue S.state) S.state.k S.lowVal S.state.F
      S.state.E S.state.T S.state.w (S.sample.PQ S.observables.deg) ∧
    0 ≤ Formula.r132 S.lowVal S.state.Γ S.state.A (H₀ S.state) S.state.T
      S.state.w S.sample.φ S.state.N S.state.Z S.state.q :=
  ⟨cheap_excess S.graphonTests S.pairPrices tops,
   row054 S.graphonTests S.paidMarginal S.momentSection S.pairPrices tops S.pairExcessTests,
   row132 S.graphonTests S.paidMarginal S.missSection S.pairPrices tops⟩

end Leaf4MarkedStep

end Leaf4SectionBridge

/-! ## Part 4: Three Concrete Exact Rational Non-Vacuity Witnesses -/

private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem fin5_all {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

/-! ### Witness 1: Unconditional Anchor Extraction on `ExtremalKKT.Rational.fourKernel` -/

namespace WitnessFour

/-- Exercises Part 1 unconditionally directly on `ExtremalKKT.Rational.four_control`. -/
theorem four_calibrated :
    Calibrated ExtremalKKT.Rational.μ4 (by decide +kernel) ExtremalKKT.Rational.fourKernel
      (3 / 2) ExtremalKKT.Rational.fourMarks := by
  have fc := ExtremalKKT.Rational.four_control
  have hsupp : ∀ z ∈ ExtremalKKT.Rational.fourMarks,
      0 ≤ z.1 ∧ Tight ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourKernel (3 / 2) z.2 :=
    fun z hz => ⟨Std.le_of_lt (fc.2.2.2.2.1 z hz).1, (fc.2.2.2.2.1 z hz).2⟩
  have htight : ∀ z ∈ ExtremalKKT.Rational.fourMarks,
      Tight ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourKernel (3 / 2) z.2 :=
    fun z hz => (hsupp z hz).2
  have hc := fc.2.2.2.2.2.2.2.1
  have hrow := average_row_cost ExtremalKKT.Rational.μ4 fc.1 ExtremalKKT.Rational.fourKernel
    fc.2.1 (3 / 2) ExtremalKKT.Rational.fourMarks htight
  exact ⟨table_support ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourKernel (3 / 2)
      ExtremalKKT.Rational.fourMarks hsupp,
    fun i => ⟨price_nonnegative ExtremalKKT.Rational.μ4 fc.1 ExtremalKKT.Rational.fourMarks
      (fun z h => (hsupp z h).1) i, price_as_table ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourMarks i⟩,
    (table_test ExtremalKKT.Rational.fourMarks (fun _ => 1)).symm, hc,
    fun i j lo hi => Std.le_antisymm ((hc i j).2 lo) ((hc i j).1 hi),
    mean_price ExtremalKKT.Rational.μ4 fc.1 ExtremalKKT.Rational.fourMarks,
    paid_degree ExtremalKKT.Rational.μ4 fc.1 ExtremalKKT.Rational.fourKernel (3 / 2)
      ExtremalKKT.Rational.fourMarks htight,
    complement_paid ExtremalKKT.Rational.μ4 fc.1 (by decide +kernel)
      ExtremalKKT.Rational.fourKernel (3 / 2) ExtremalKKT.Rational.fourMarks htight,
    hrow, fun h => by rw [hrow, h], fc.2.2.2.2.2.2.2.2.2⟩

theorem anchor_extraction_nonvacuous :
    ∃ h j l : Fin 4,
      0 < weightAt ExtremalKKT.Rational.fourMarks (h, j, l) ∧
      Tight ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourKernel (3 / 2) (h, j, l) ∧
      (0 < ExtremalKKT.Rational.fourKernel h j ∧
       0 < ExtremalKKT.Rational.fourKernel j l ∧
       0 < ExtremalKKT.Rational.fourKernel l h) ∧
      degree ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourKernel h +
        degree ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourKernel j +
        degree ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourKernel l = 3 / 2 ∧
      (price ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourMarks h +
        price ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourMarks j ≤ 1 ∧
       price ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourMarks j +
        price ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourMarks l ≤ 1 ∧
       price ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourMarks l +
        price ExtremalKKT.Rational.μ4 ExtremalKKT.Rational.fourMarks h ≤ 1) :=
  calibrated_exists_occupied_anchor_pair four_calibrated (by decide +kernel)

end WitnessFour

/-! ### Witness 2: 5-Cell Capped KKT Witness Escaping the Part 2 All-Pair Obstruction -/

namespace WitnessFiveCapped

/-- Cell weights `[8/23, 3/23, 2/23, 8/23, 2/23]` for `{H, J, L, I, K}`. -/
def μ5 : Fin 5 → Rat
  | ⟨0, _⟩ => 8 / 23
  | ⟨1, _⟩ => 3 / 23
  | ⟨2, _⟩ => 2 / 23
  | ⟨3, _⟩ => 8 / 23
  | ⟨4, _⟩ => 2 / 23

/-- Symmetric box kernel on `{H=0, J=1, L=2, I=3, K=4}` with `W(3,3) = 3/16`, `W(4,4) = 1/2`. -/
def W5 : Kernel 5 Rat
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨4, _⟩ | ⟨4, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 3 / 16
  | ⟨4, _⟩, ⟨4, _⟩ => 1 / 2
  | _, _ => 0

def β5 : Rat := 36 / 23
def q5 : Rat := 5 / 9

/-- Exact tight marked triple table `[(10/207, (H,J,L)), (2/23, (H,I,I)), (1/69, (K,K,K))]`. -/
def w5 : List (Rat × Triple 5) :=
  [(10 / 207, (0, 1, 2)), (2 / 23, (0, 3, 3)), (1 / 69, (4, 4, 4))]

def marks5 : Fin 3 → Mark (Fin 5)
  | ⟨0, _⟩ => ⟨.mixed, 0, 1, 2⟩
  | ⟨1, _⟩ => ⟨.wing, 0, 3, 3⟩
  | ⟨2, _⟩ => ⟨.flat, 4, 4, 4⟩

def mw5 : Fin 3 → Rat
  | ⟨0, _⟩ => 10 / 207
  | ⟨1, _⟩ => 2 / 23
  | ⟨2, _⟩ => 1 / 69

def state5 : State Rat where
  d := 3 / 2 - β5
  s := totalMarkedMass w5
  q := q5
  g := degree μ5 W5 0 + degree μ5 W5 1 - 1
  x := degree μ5 W5 0 - 1 / 2
  b := 10 / 207
  w := 1 / 69

def obs5 : Observables (Fin 5) Rat where
  deg := degree μ5 W5
  price := price μ5 w5
  top := W5 0
  bottom := W5 2
  bridge := fun i => i = 1

private theorem five_cap : Capped μ5 W5 β5 := by
  rintro ⟨a, b, c⟩
  revert a b c
  unfold Occupied
  decide +kernel

private theorem five_admissible_pair (i j : Fin 5) :
    (W5 i j < 1 → Unblocked μ5 W5 β5 i j → 1 ≤ price μ5 w5 i + price μ5 w5 j) ∧
    (0 < W5 i j → price μ5 w5 i + price μ5 w5 j ≤ 1) := by
  have blk (a b k : Fin 5)
      (h : 0 < W5 a k ∧ 0 < W5 b k ∧ β5 < degree μ5 W5 a + degree μ5 W5 b + degree μ5 W5 k) :
      ¬ Unblocked μ5 W5 β5 a b :=
    fun hu => hu ⟨k, h⟩
  constructor
  · intro hlt hunb
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (blk 0 0 1 (by decide +kernel) hunb)
    | ⟨0, _⟩, ⟨4, _⟩ => exact False.elim (blk 0 4 1 (by decide +kernel) hunb)
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (blk 1 1 0 (by decide +kernel) hunb)
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (blk 1 3 0 (by decide +kernel) hunb)
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (blk 3 1 0 (by decide +kernel) hunb)
    | ⟨4, _⟩, ⟨0, _⟩ => exact False.elim (blk 4 0 1 (by decide +kernel) hunb)
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 0 1 < 1) hlt)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 0 2 < 1) hlt)
    | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 0 3 < 1) hlt)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 1 0 < 1) hlt)
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 1 2 < 1) hlt)
    | ⟨1, _⟩, ⟨4, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 1 4 < 1) hlt)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 2 0 < 1) hlt)
    | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 2 1 < 1) hlt)
    | ⟨2, _⟩, ⟨2, _⟩ => exact (by decide +kernel : 1 ≤ price μ5 w5 2 + price μ5 w5 2)
    | ⟨2, _⟩, ⟨3, _⟩ => exact (by decide +kernel : 1 ≤ price μ5 w5 2 + price μ5 w5 3)
    | ⟨2, _⟩, ⟨4, _⟩ => exact (by decide +kernel : 1 ≤ price μ5 w5 2 + price μ5 w5 4)
    | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 3 0 < 1) hlt)
    | ⟨3, _⟩, ⟨2, _⟩ => exact (by decide +kernel : 1 ≤ price μ5 w5 3 + price μ5 w5 2)
    | ⟨3, _⟩, ⟨3, _⟩ => exact (by decide +kernel : 1 ≤ price μ5 w5 3 + price μ5 w5 3)
    | ⟨3, _⟩, ⟨4, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 3 4 < 1) hlt)
    | ⟨4, _⟩, ⟨1, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 4 1 < 1) hlt)
    | ⟨4, _⟩, ⟨2, _⟩ => exact (by decide +kernel : 1 ≤ price μ5 w5 4 + price μ5 w5 2)
    | ⟨4, _⟩, ⟨3, _⟩ => exact False.elim ((by decide +kernel : ¬ W5 4 3 < 1) hlt)
    | ⟨4, _⟩, ⟨4, _⟩ => exact (by decide +kernel : 1 ≤ price μ5 w5 4 + price μ5 w5 4)
  · revert i j
    exact fin5_all
      (fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem five_capped_kkt_verified :
    (∀ i, 0 < μ5 i) ∧
    fsum μ5 = 1 ∧
    Symmetric W5 ∧
    Box W5 ∧
    Capped μ5 W5 β5 ∧
    (∀ z ∈ w5, 0 ≤ z.1 ∧ Tight μ5 W5 β5 z.2) ∧
    AdmissibleComplementary μ5 W5 β5 (price μ5 w5) ∧
    NoCappedImprovingVariation μ5 W5 β5 ∧
    ¬ Complementary W5 (price μ5 w5) ∧
    state5.Interior ∧
    (rowCost μ5 W5 (price μ5 w5) 0 = 61 / 207 ∧
     rowCost μ5 W5 (price μ5 w5) 1 = 61 / 207 ∧
     rowCost μ5 W5 (price μ5 w5) 2 = 61 / 207) ∧
    density μ5 W5 = 278 / 529 ∧
    VertexLaws state5 obs5 ∧
    (∀ r : Fin 3, MarkLaws state5 obs5 (marks5 r)) ∧
    PairPrices obs5 marks5 ∧
    (∀ i : Fin 5, (price μ5 w5 i < 1 - q5 → W5 2 i = 1) ∧
      (1 - q5 < price μ5 w5 i → W5 2 i = 0)) := by
  have hpos : ∀ i : Fin 5, 0 < μ5 i :=
    fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hone : fsum μ5 = 1 := by decide +kernel
  have hsym : Symmetric W5 := by unfold Symmetric; decide +kernel
  have hbox : Box W5 := by unfold Box; decide +kernel
  have hcap : Capped μ5 W5 β5 := five_cap
  have hsupp : ∀ z ∈ w5, 0 ≤ z.1 ∧ Tight μ5 W5 β5 z.2 := by
    intro z hz
    simp only [w5, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> unfold Tight Occupied <;> decide +kernel
  have hadm : AdmissibleComplementary μ5 W5 β5 (price μ5 w5) := five_admissible_pair
  have hstat : NoCappedImprovingVariation μ5 W5 β5 :=
    admissible_stationary_capped μ5 hpos W5 hsym hbox β5 hcap w5 hsupp hadm
  have hnotcomp : ¬ Complementary W5 (price μ5 w5) := by
    intro hc
    have h00 := (hc 0 0).1 (by decide +kernel)
    exact (by decide +kernel : ¬ ((1 : Rat) ≤ price μ5 w5 0 + price μ5 w5 0)) h00
  have hinter : state5.Interior :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hrc : rowCost μ5 W5 (price μ5 w5) 0 = 61 / 207 ∧
      rowCost μ5 W5 (price μ5 w5) 1 = 61 / 207 ∧
      rowCost μ5 W5 (price μ5 w5) 2 = 61 / 207 := by decide +kernel
  have hdens : density μ5 W5 = 278 / 529 := by decide +kernel
  have hv : VertexLaws state5 obs5 := by
    refine ⟨hinter,
      fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      ?_⟩
    exact fin5_all
      (fun heq _ => False.elim ((by decide +kernel : ¬ obs5.deg 0 = state5.t) heq))
      (fun _ _ => rfl)
      (fun heq _ => False.elim ((by decide +kernel : ¬ obs5.deg 2 = state5.t) heq))
      (fun heq _ => False.elim ((by decide +kernel : ¬ obs5.deg 3 = state5.t) heq))
      (fun _ hpt => False.elim ((by decide +kernel : ¬ 0 < obs5.top 4) hpt))
  have hml : ∀ r : Fin 3, MarkLaws state5 obs5 (marks5 r) := by
    have hcap5 : Capped μ5 W5 state5.β := by
      have heq : state5.β = β5 := by decide +kernel
      rw [heq]; exact hcap
    exact fin3_all
      ⟨by decide +kernel,
        ⟨unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 0 1 (by decide +kernel),
         unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 0 2 (by decide +kernel),
         unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 1 2 (by decide +kernel)⟩,
        ⟨by decide +kernel, rfl, by decide +kernel⟩⟩
      ⟨by decide +kernel,
        ⟨unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 0 3 (by decide +kernel),
         unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 0 3 (by decide +kernel),
         unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 3 3 (by decide +kernel)⟩,
        by dsimp only [marks5, obs5]; decide +kernel⟩
      ⟨by decide +kernel,
        ⟨unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 4 4 (by decide +kernel),
         unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 4 4 (by decide +kernel),
         unconditional_pairCap μ5 W5 state5 obs5 hsym hbox hcap5 rfl rfl (by decide +kernel) 4 4 (by decide +kernel)⟩,
        ⟨by dsimp only [marks5, obs5]; decide +kernel,
         by dsimp only [marks5, obs5]; decide +kernel,
         by dsimp only [marks5, obs5]; decide +kernel,
         by dsimp only [marks5, obs5]; decide +kernel⟩⟩
  have hpp : PairPrices obs5 marks5 :=
    fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hfill : ∀ i : Fin 5, (price μ5 w5 i < 1 - q5 → W5 2 i = 1) ∧
      (1 - q5 < price μ5 w5 i → W5 2 i = 0) :=
    fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨hpos, hone, hsym, hbox, hcap, hsupp, hadm, hstat, hnotcomp, hinter, hrc, hdens,
    hv, hml, hpp, hfill⟩

end WitnessFiveCapped

/-! ### Witness 3: End-to-End `Leaf4MarkedStep` Lifting `MarkedBranch.Example` -/

namespace WitnessLeaf4Step

open Erdos1033.MarkedBranch.Example in
def toSite : Fin 5 → Site
  | ⟨0, _⟩ => Site.H
  | ⟨1, _⟩ => Site.J
  | ⟨2, _⟩ => Site.L
  | ⟨3, _⟩ => Site.I
  | ⟨4, _⟩ => Site.Z

def μ3 (i : Fin 5) : Rat := MarkedBranch.Example.weight (toSite i)
def W3 (i j : Fin 5) : Rat := MarkedBranch.Example.edge (toSite i) (toSite j)
def β3 : Rat := MarkedBranch.Example.profile.β

def w3 : List (Rat × Triple 5) :=
  [(MarkedBranch.Example.mixedMass, (0, 1, 2)),
   (MarkedBranch.Example.size - MarkedBranch.Example.mixedMass, (0, 3, 3))]

def marks3 : Fin 2 → Mark (Fin 5)
  | ⟨0, _⟩ => ⟨.mixed, 0, 1, 2⟩
  | ⟨1, _⟩ => ⟨.wing, 0, 3, 3⟩

def mw3 : Fin 2 → Rat
  | ⟨0, _⟩ => MarkedBranch.Example.mixedMass
  | ⟨1, _⟩ => MarkedBranch.Example.size - MarkedBranch.Example.mixedMass

private theorem mean3_eq (f : Fin 5 → Rat) :
    mean μ3 f = MarkedBranch.Example.avg (fun s =>
      match s with
      | .H => f 0 | .J => f 1 | .L => f 2 | .I => f 3 | .Z => f 4) := by
  change μ3 0 * f 0 + (μ3 1 * f 1 + (μ3 2 * f 2 + (μ3 3 * f 3 + (μ3 4 * f 4 + 0)))) =
    MarkedBranch.Example.weight .H * f 0 + MarkedBranch.Example.weight .J * f 1 +
      MarkedBranch.Example.weight .L * f 2 + MarkedBranch.Example.weight .I * f 3 +
      MarkedBranch.Example.weight .Z * f 4
  dsimp only [μ3, toSite]
  grind only

private theorem deg3_eq (i : Fin 5) :
    degree μ3 W3 i = MarkedBranch.Example.deg (toSite i) := by
  unfold degree MarkedBranch.Example.deg
  rw [mean3_eq]
  rfl

private theorem price3_eq : ∀ i : Fin 5,
    price μ3 w3 i = MarkedBranch.Example.price (toSite i) :=
  fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Concrete `Leaf4MarkedStep 5 2 Rat` constructed directly from `MarkedBranch.Example`
via the two-atom tight mark table `w3`. -/
def step3 : Leaf4MarkedStep 5 2 Rat where
  μ := μ3
  μ_pos := fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  μ_one := by decide +kernel
  W := W3
  W_sym := by unfold Symmetric; decide +kernel
  W_box := by unfold Box; decide +kernel
  β := β3
  W_cap := fun ⟨a, b, c⟩ => by
    have hcap := MarkedBranch.Example.positiveGraphon.2.2.2.2 (toSite a) (toSite b) (toSite c)
    intro hocc
    dsimp [slots]
    rw [deg3_eq, deg3_eq, deg3_eq]
    exact hcap hocc.1 hocc.2.1 hocc.2.2
  w := w3
  w_supp := by
    intro z hz
    simp only [w3, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> unfold Tight Occupied <;> decide +kernel
  edge_price_le := by decide +kernel
  h := 0
  j := 1
  l := 2
  anchor_tight := by unfold Tight Occupied; decide +kernel
  density_half := by decide +kernel
  q := MarkedBranch.Example.price .L
  q_half := by decide +kernel
  q_lt_one := by decide +kernel
  price_le_q := by decide +kernel
  price_l := by rw [price3_eq 2]; rfl
  deg_range := by decide +kernel
  deg_order := by decide +kernel
  anchor_cost := by decide +kernel
  bridge := fun i => i = 1
  highMiss := by decide +kernel
  tieBridge :=
    fin5_all
      (fun heq _ => False.elim ((by decide +kernel : ¬ degree μ3 W3 0 = degree μ3 W3 1) heq))
      (fun _ _ => rfl)
      (fun heq _ => False.elim ((by decide +kernel : ¬ degree μ3 W3 2 = degree μ3 W3 1) heq))
      (fun heq _ => False.elim ((by decide +kernel : ¬ degree μ3 W3 3 = degree μ3 W3 1) heq))
      (fun heq _ => False.elim ((by decide +kernel : ¬ degree μ3 W3 4 = degree μ3 W3 1) heq))
  bottom_filling := by decide +kernel
  marks := marks3
  mw := mw3
  mw_nonneg := by decide +kernel
  marks_occ := by intro r; unfold Occupied; revert r; decide +kernel
  marks_tight := by decide +kernel
  marks_marginal := fun f => by
    change MarkedBranch.Example.mixedMass * (f 0 + f 1 + f 2) +
      ((MarkedBranch.Example.size - MarkedBranch.Example.mixedMass) * (f 0 + f 3 + f 3) + 0) =
      mw3 0 * (f 0 + f 1 + f 2) + (mw3 1 * (f 0 + f 3 + f 3) + 0)
    rfl
  marks_mass := by decide +kernel
  marks_support :=
    fin2_all
      ⟨rfl, rfl, by dsimp only [marks3]; rw [price3_eq 2]; rfl⟩
      (by dsimp only [marks3]; decide +kernel)

def isBottom3 : Fin 5 → Bool
  | ⟨2, _⟩ => true
  | _ => false

/-- End-to-end verification: `step3` fires EVERY Part 3 constructor and upstream LP /
spoke / remaining-branch theorem (`occupiedPayments`, `coreLPRows`, `physicalRows`,
`spokeRows_from_step`, `inherited_branch_rows`, `remainingBranchRows`, `topCheapBranchRows`,
and `twelve_way_dispatch`) with zero extra assumptions! -/
theorem end_to_end_pipeline_verified :
    (2 * step3.state.d * step3.state.s ≤ step3.state.A * step3.state.g ∧
      step3.state.e ≤ step3.state.b) ∧
    (0 ≤ step3.state.N ∧ 0 ≤ step3.state.Z ∧ 0 ≤ step3.state.V ∧ 0 ≤ step3.state.V₀) ∧
    (0 ≤ step3.state.Γ ∧ step3.state.α ≤ step3.state.a ∧ 0 ≤ step3.state.E) ∧
    ((7 / 100) * step3.state.s ≤ step3.state.b) ∧
    (0 ≤ Formula.r086 step3.state.w step3.sample.n ∧
     0 ≤ Formula.r129 step3.state.A step3.state.V step3.state.q step3.state.F step3.state.E
       step3.state.T step3.state.Q step3.state.w step3.sample.φ
       (step3.sample.PQ step3.observables.deg)) ∧
    (step3.state.e ≤ step3.state.b * (W3 0 2 + 1 - 1) ∧
      step3.state.α - step3.state.Q ≤ step3.state.b * W3 0 2) ∧
    (0 ≤ Formula.r053 step3.state.T step3.state.Q step3.state.w step3.state.E ∧
     0 ≤ Formula.r054 step3.state.q (momentValue step3.state) step3.state.k step3.lowVal
        step3.state.F step3.state.E step3.state.T step3.state.w (step3.sample.PQ step3.observables.deg) ∧
     0 ≤ Formula.r055 step3.state.A step3.state.V₀ step3.state.q step3.state.M step3.state.E
        step3.state.k step3.lowVal step3.state.T step3.state.b step3.state.Q step3.state.w ∧
     0 ≤ Formula.r056 step3.state.A step3.state.V₀ step3.state.q step3.state.M step3.state.k
        step3.state.E step3.lowVal step3.state.T step3.state.b step3.state.Q
        (step3.sample.PQ step3.observables.deg) step3.state.w ∧
     0 ≤ Formula.r132 step3.lowVal step3.state.Γ step3.state.A (H₀ step3.state) step3.state.T
        step3.state.w step3.sample.φ step3.state.N step3.state.Z step3.state.q ∧
     0 ≤ Formula.r134 step3.state.A step3.state.V₀ step3.state.q step3.state.M step3.state.k
        step3.state.E step3.lowVal step3.state.T step3.state.b step3.state.Q
        (step3.sample.PQ step3.observables.deg) step3.state.w step3.state.F step3.sample.φ ∧
     0 ≤ Formula.r135 step3.state.M step3.state.A step3.state.V₀ step3.state.q step3.state.k
        step3.state.E step3.lowVal step3.state.T step3.state.b step3.state.Q step3.sample.n
        step3.sample.φ (step3.sample.PQ step3.observables.deg)
        (step3.state.w - step3.sample.n - step3.sample.φ) step3.state.F
        (step3.sample.Pn step3.observables.deg) ∧
     0 ≤ Formula.r145 step3.state.q (momentValue step3.state) step3.state.k step3.lowVal
        step3.state.F (step3.eqVal + step3.ecVal) step3.ecVal step3.state.T
        (step3.sample.PQ step3.observables.deg + step3.sample.Pn step3.observables.deg) ∧
     0 ≤ Formula.r171 step3.state.A step3.state.V step3.state.q step3.state.F step3.state.E
        step3.state.T step3.state.Q step3.state.w step3.sample.φ
        (step3.sample.PQ step3.observables.deg) step3.state.M step3.xcVal step3.xuVal ∧
     0 ≤ Formula.r172 step3.state.A step3.state.V step3.state.F step3.state.q step3.state.Eall
        step3.state.T step3.state.s step3.sample.φ step3.state.k step3.xcVal step3.xuVal ∧
     0 ≤ Formula.r173 step3.state.A step3.state.V₀ step3.state.q step3.state.M step3.state.k
        step3.state.E step3.lowVal step3.state.T step3.state.b step3.state.Q
        (step3.sample.PQ step3.observables.deg) step3.state.w step3.state.F step3.sample.φ
        step3.xcVal step3.xuVal) ∧
    (∃ (o : MiddleOrder) (r : MainRole),
      StrictOrder step3.state o ∧ StrictRole step3.state (0 : Rat) step3.sample.n r ∧
      ∀ o' r', StrictOrder step3.state o' →
        StrictRole step3.state (0 : Rat) step3.sample.n r' → o' = o ∧ r' = r) := by
  have hLis : ∀ i : Fin 5, isBottom3 i = true ↔ degree μ3 W3 i = degree μ3 W3 2 :=
    fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hsat : ∀ i : Fin 5, isBottom3 i = true → price μ3 w3 i = MarkedBranch.Example.price .L :=
    fin5_all (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hbroles : bottomRoles marks3 isBottom3 :=
    fin2_all (by decide +kernel) (by decide +kernel)
  have hbridge : ∀ i : Fin 5, step3.bridge i → degree μ3 W3 i = degree μ3 W3 1 := by
    intro i hi; subst hi; rfl
  have hocc := step3.occupiedPayments_from_step isBottom3 hLis hsat hbroles
  have hcore := step3.coreLPRows
  have hphys := step3.physicalRows_from_step isBottom3 hLis hsat hbroles
    (by decide +kernel) (by decide +kernel)
  have hinh := step3.inheritedBranchRows_from_step
  have hhi : high step3.state = true := by
    simp only [high, show step3.state.β < 3 * step3.state.t by decide +kernel, decide_true]
  have hspoke := step3.spokeRows_from_step isBottom3 (W3 0 2) 1 hLis hbroles
    (by decide +kernel) (by decide +kernel)
    (by change mean μ3 (onBottom isBottom3 (fun i => price μ3 w3 i * W3 0 i)) = _; decide +kernel)
    (by change mean μ3 (onBottom isBottom3 (fun i => price μ3 w3 i * W3 1 i)) = _; decide +kernel)
    (fin2_all
      (by
        simp only [hhi, ite_true, Mark.total, Leaf4MarkedStep.observables, offGap, isBottom3]
        decide +kernel)
      (by
        simp only [hhi, ite_true, Mark.total, Leaf4MarkedStep.observables, offGap, isBottom3]
        decide +kernel))
  have hrem := step3.remainingBranchRows hbridge
  have htops : TopCheap step3.state step3.observables marks3 true :=
    fin2_all (fun _ => by decide +kernel) (fun _ => by decide +kernel)
  have hcheap := step3.topCheapBranchRows htops
  have hdisp := twelve_way_dispatch step3.state (blind := (0 : Rat)) (n := step3.sample.n)
    (by decide +kernel) (by decide +kernel)
  exact ⟨hocc, hcore.1, ⟨hcore.2.1.1, hcore.2.2.2.2.1, hcore.2.2.2.1⟩, hphys.2.2.2.2.2.1,
    ⟨hinh.1, hinh.2.2.2.1⟩,
    ⟨hspoke.1.2.1, hspoke.1.2.2.1⟩,
    ⟨hcheap.1, hcheap.2.1, hrem.1, hrem.2.1, hcheap.2.2, hrem.2.2.1, hrem.2.2.2.1,
     hrem.2.2.2.2.1, hrem.2.2.2.2.2.1, hrem.2.2.2.2.2.2.1, hrem.2.2.2.2.2.2.2⟩,
    hdisp⟩

end WitnessLeaf4Step

/-! ## Axiom Audit for All 48 Public Theorems -/





end Erdos1033.KKTToSection
