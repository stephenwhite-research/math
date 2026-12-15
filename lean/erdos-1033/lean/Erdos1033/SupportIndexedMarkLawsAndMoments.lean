import Erdos1033.UnconditionalAdmissibleKKT
import Erdos1033.FiniteGraphToPositiveMassKKT

/-! # Support-Indexed Mark Laws, Marginals, Pair Prices, and Second Moments

This module derives support-indexed marked laws and the required second-moment
bounds directly from `UnconditionalAdmissibleKKT.FaceKKT`, without vacuous
all-pair `Calibrated` assumptions:

1. **Support-indexed `MarkLaws`, `PaidMarginal`, `PairPrices`, and `GraphonTests`:**
   Indexing `Leaf4RawBills.MarkLaws` over all `Triple n` fails at zero-weight
   non-tight triples such as `(l, l, l)` (whose degree sum `3m < β`). Restricting
   the index type to the finite positive-support subtype
   `PosSupp w := { t : Triple n // 0 < weightAt w t }` makes every indexed triple
   both occupied and tight (`slots t (degree μ W) = β`), discharges all three
   clauses of `Leaf4RawBills.MarkLaws` (`tight`, `cap`, `support`) via a canonical
   slot-permuting classifier `classifyMark`, gives exact `MarkedToLP.PaidMarginal`
   for every vertex test function `f : Fin n → Real1033`, gives `MarkedToLP.PairPrices`
   directly from `FaceKKT.signs.occupied`, and constructs `Leaf4RawBills.GraphonTests`
   directly from `FaceKKT` without all-pair complementarity.
2. **Unconditional second-moment inequality `E[p^2] ≤ (3/2) s`:**
   On every `t : PosSupp w`, the three occupied-edge upper signs
   `p_i + p_j ≤ 1`, `p_j + p_k ≤ 1`, `p_k + p_i ≤ 1` sum to `p_i + p_j + p_k ≤ 3/2`.
   Integrating over `PosSupp w` and applying `PaidMarginal` to `f := p` yields
   `mean μ (fun i => p i * p i) ≤ (3/2) * totalMarkedMass w` unconditionally for
   every `FaceKKT`, along with unconditional `totalMarkedMass w ≤ 1/6` and the
   variance bound `E[(p - 3s)^2] ≤ (3/2)s - 9s^2`.
3. **Unconditional exterior disjointness & non-vacuous controls:**
   Proves `unconditional_exterior_disjoint` directly from `Capped`, and verifies
   every theorem on `K_3` (`β = 2`), `FourCell` (`β = 3/2`), and a genuinely
   non-vacuous 4-cell strict-interior `β = 35/24 < 3/2` finite positive-mass
   `FaceKKT` witness that fails all-pair `Complementary` (`¬ Calibrated`) and
   fails `MarkLaws.tight` on `(2, 2, 2) : Triple 4` while satisfying every clause
   on `PosSupp w`. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.SupportIndexedMarkLawsAndMoments

open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT StepGraphonMaximizationToKKT
open UnconditionalAdmissibleKKT FiniteGraphToPositiveMassKKT
open Leaf4RawBills MarkedToLP

local notation "R" => Real1033

/-! ## Section 1. Finite Positive-Support Index Type `PosSupp w`, `Moment`, and `TestIntegral` -/

/-- The finite positive-support index type of a marked triple table `w`. -/
def PosSupp {n : Nat} (w : List (R × Triple n)) : Type :=
  { t : Triple n // 0 < weightAt w t }

/-- Explicit finite enumeration of all triples in `Fin n × Fin n × Fin n`. -/
def allTriples (n : Nat) : List (Triple n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).map fun k => (i, j, k)

private theorem mem_allTriples {n : Nat} (t : Triple n) : t ∈ allTriples n := by
  rcases t with ⟨i, j, k⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    exact hl.1 (hinj y x heq ▸ hy)

private theorem nodup_flatMap_disj {α β : Type} {f : α → List β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hl.2 (fun b hb => hf b (by simp [hb]))
      (fun b hb c hc hne => hdisj b (by simp [hb]) c (by simp [hc]) hne), ?_⟩
    intro x hxa y hxs heq
    subst heq
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hxs
    have hne : a ≠ b := fun h => hl.1 (h ▸ hb)
    exact hdisj a (by simp) b (by simp [hb]) hne x hxa hxb

private theorem nodup_allTriples (n : Nat) : (allTriples n).Nodup := by
  unfold allTriples
  apply nodup_flatMap_disj (List.nodup_finRange n)
  · intro i _
    apply nodup_flatMap_disj (List.nodup_finRange n)
    · intro j _
      exact nodup_map_inj (fun a b h => by injection h with _ h2; injection h2) (List.nodup_finRange n)
    · intro j₁ _ j₂ _ hne x h1 h2
      obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨k₂, _, heq⟩ := List.mem_map.mp h2
      injection heq with _ h2'
      injection h2' with hj _
      exact hne hj.symm
  · intro i₁ _ i₂ _ hne x h1 h2
    obtain ⟨j₁, _, h1'⟩ := List.mem_flatMap.mp h1
    obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp h1'
    obtain ⟨j₂, _, h2'⟩ := List.mem_flatMap.mp h2
    obtain ⟨k₂, _, heq⟩ := List.mem_map.mp h2'
    injection heq with hi _
    exact hne hi.symm

/-- Attach a predicate filter to an arbitrary list, preserving membership and `Nodup`. -/
private def filterAttach {α : Type} (P : α → Prop) : List α → List { x : α // P x }
  | [] => []
  | a :: l => if h : P a then ⟨a, h⟩ :: filterAttach P l else filterAttach P l

private theorem mem_filterAttach {α : Type} {P : α → Prop} {l : List α}
    (x : { a : α // P a }) : x ∈ filterAttach P l ↔ x.1 ∈ l := by
  induction l with
  | nil => simp [filterAttach]
  | cons a l ih =>
    unfold filterAttach
    by_cases h : P a
    · simp only [dite_eq_left h, List.mem_cons]
      constructor
      · rintro (rfl | hm)
        · exact .inl rfl
        · exact .inr (ih.mp hm)
      · rintro (heq | hm)
        · exact .inl (Subtype.ext heq)
        · exact .inr (ih.mpr hm)
    · simp only [dite_eq_right h, List.mem_cons]
      constructor
      · intro hm; exact .inr (ih.mp hm)
      · rintro (heq | hm)
        · exact (h (heq ▸ x.2)).elim
        · exact ih.mpr hm

private theorem nodup_filterAttach {α : Type} {P : α → Prop} {l : List α}
    (hl : l.Nodup) : (filterAttach P l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    unfold filterAttach
    by_cases h : P a
    · rw [dite_eq_left h, List.nodup_cons]
      exact ⟨fun hm => hl.1 ((mem_filterAttach ⟨a, h⟩).mp hm), ih hl.2⟩
    · rw [dite_eq_right h]
      exact ih hl.2

/-- Deduplicated complete enumeration of the finite positive-support type `PosSupp w`. -/
def posSuppList {n : Nat} (w : List (R × Triple n)) : List (PosSupp w) :=
  filterAttach (fun t => 0 < weightAt w t) (allTriples n)

theorem mem_posSuppList {n : Nat} (w : List (R × Triple n)) (t : PosSupp w) :
    t ∈ posSuppList w :=
  (mem_filterAttach t).mpr (mem_allTriples t.1)

theorem nodup_posSuppList {n : Nat} (w : List (R × Triple n)) :
    (posSuppList w).Nodup :=
  nodup_filterAttach (nodup_allTriples n)

theorem posSuppList_ne_nil_iff {n : Nat} (w : List (R × Triple n)) :
    posSuppList w ≠ [] ↔ Nonempty (PosSupp w) := by
  constructor
  · intro hne
    cases h : posSuppList w with
    | nil => exact (hne h).elim
    | cons x _ => exact ⟨x⟩
  · rintro ⟨x⟩ hnil
    have hm := mem_posSuppList w x
    rw [hnil] at hm
    exact List.not_mem_nil hm

/-- Exact positive-support integral on `PosSupp w`. -/
def posSuppIntegral {n : Nat} (w : List (R × Triple n)) (f : PosSupp w → R) : R :=
  tripleIntegral (weightAt w) (fun t => if h : 0 < weightAt w t then f ⟨t, h⟩ else 0)

private theorem foldr_add_sum_flatMap {α β : Type} (l : List α) (g : α → List β) (h : β → R) :
    (l.flatMap g).foldr (fun x acc => h x + acc) 0 =
      l.foldr (fun a acc => (g a).foldr (fun x s => h x + s) 0 + acc) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.foldr_append, List.foldr_cons, ih]
    generalize (as.foldr (fun a acc => (g a).foldr (fun x s => h x + s) 0 + acc) 0) = tail
    induction g a with
    | nil => change tail = 0 + tail; grind only
    | cons b bs ihb =>
      simp only [List.foldr_cons]
      rw [ihb]; grind only

private theorem foldr_map_sum {α β : Type} (l : List α) (g : α → β) (h : β → R) :
    (l.map g).foldr (fun x acc => h x + acc) 0 = l.foldr (fun a acc => h (g a) + acc) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.foldr_cons, ih]

private theorem foldr_nodup_eq_fsum {n : Nat} (l : List (Fin n)) (hl : l.Nodup) (g : Fin n → R) :
    l.foldr (fun i acc => g i + acc) 0 = fsum (fun j => if j ∈ l then g j else 0) := by
  induction l with
  | nil =>
    change 0 = fsum (fun _ => (0 : R))
    rw [fsum_const]; grind only
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2]
    have hsplit : (fun j : Fin n => if j ∈ a :: as then g j else 0) =
        fun j => (if a = j then g a else 0) + (if j ∈ as then g j else 0) := by
      funext j
      by_cases h1 : a = j
      · subst h1; simp only [List.mem_cons, true_or, ite_true, hl.1, ite_false]; grind only
      · have hne : j ≠ a := fun h => h1 h.symm
        simp only [List.mem_cons, hne, false_or, h1, ite_false]; grind only
    rw [hsplit, fsum_add, fsum_indicator]

private theorem fsum_eq_foldr {n : Nat} (g : Fin n → R) :
    fsum g = (List.finRange n).foldr (fun i acc => g i + acc) 0 := by
  rw [foldr_nodup_eq_fsum (List.finRange n) (List.nodup_finRange n) g]
  exact fsum_congr fun j => by simp only [List.mem_finRange, ite_true]

private theorem mean_const_eq {n : Nat} {μ : Fin n → R} (one : fsum μ = 1) (c : R) :
    mean μ (fun _ => c) = c := by
  unfold mean
  have h : (fun i => μ i * c) = fun i => c * μ i := funext fun _ => by grind only
  rw [h, fsum_scale, one]; grind only

private theorem tripleIntegral_eq_foldr_allTriples {n : Nat} (m f : Triple n → R) :
    tripleIntegral m f = (allTriples n).foldr (fun t acc => m t * f t + acc) 0 := by
  unfold tripleIntegral allTriples
  rw [fsum_eq_foldr, foldr_add_sum_flatMap]
  congr 1
  funext i acc
  congr 1
  rw [fsum_eq_foldr, foldr_add_sum_flatMap]
  congr 1
  funext j acc'
  congr 1
  rw [fsum_eq_foldr, foldr_map_sum]

private theorem foldr_filterAttach_sum {n : Nat} (w : List (R × Triple n))
    (f : PosSupp w → R) (l : List (Triple n)) :
    (filterAttach (fun t => 0 < weightAt w t) l).foldr (fun t acc => weightAt w t.1 * f t + acc) 0 =
      l.foldr (fun t acc => weightAt w t * (if h : 0 < weightAt w t then f ⟨t, h⟩ else 0) + acc) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    unfold filterAttach
    by_cases h : 0 < weightAt w a
    · rw [dite_eq_left h]
      change weightAt w a * f ⟨a, h⟩ +
          (filterAttach (fun t => 0 < weightAt w t) as).foldr
            (fun t acc => weightAt w t.1 * f t + acc) 0 =
        weightAt w a * (if h' : 0 < weightAt w a then f ⟨a, h'⟩ else 0) +
          as.foldr (fun t acc =>
            weightAt w t * (if h' : 0 < weightAt w t then f ⟨t, h'⟩ else 0) + acc) 0
      rw [dite_eq_left h, ih]
    · rw [dite_eq_right h, List.foldr_cons, dite_eq_right h, ih, Semiring.mul_zero]; grind only

/-- `posSuppIntegral` equals the exact finite sum over the deduplicated list `posSuppList w`. -/
theorem posSuppIntegral_eq_list_sum {n : Nat} (w : List (R × Triple n)) (f : PosSupp w → R) :
    posSuppIntegral w f =
      (posSuppList w).foldr (fun t acc => weightAt w t.1 * f t + acc) 0 := by
  unfold posSuppIntegral posSuppList
  rw [tripleIntegral_eq_foldr_allTriples, foldr_filterAttach_sum]

private theorem tripleIntegral_congr {n : Nat} {m f g : Triple n → R}
    (h : ∀ t, m t * f t = m t * g t) :
    tripleIntegral m f = tripleIntegral m g := by
  unfold tripleIntegral
  apply fsum_congr; intro i
  apply fsum_congr; intro j
  apply fsum_congr; intro k
  exact h (i, j, k)

private theorem tripleIntegral_add {n : Nat} (m f g : Triple n → R) :
    tripleIntegral m (fun t => f t + g t) = tripleIntegral m f + tripleIntegral m g := by
  unfold tripleIntegral
  simp only [← fsum_add]
  apply fsum_congr; intro i
  apply fsum_congr; intro j
  apply fsum_congr; intro k
  grind only

private theorem tripleIntegral_scale {n : Nat} (m : Triple n → R) (a : R) (f : Triple n → R) :
    tripleIntegral m (fun t => a * f t) = a * tripleIntegral m f := by
  unfold tripleIntegral
  simp only [← fsum_scale]
  apply fsum_congr; intro i
  apply fsum_congr; intro j
  apply fsum_congr; intro k
  grind only

private theorem tripleIntegral_const {n : Nat} (m : Triple n → R) (c : R) :
    tripleIntegral m (fun _ => c) = c * tripleIntegral m (fun _ => 1) := by
  have h : (fun _ : Triple n => c) = (fun _ => c * (1 : R)) := funext fun _ => by grind only
  rw [h, tripleIntegral_scale]

private theorem tripleIntegral_mono_pointwise {n : Nat} {m f g : Triple n → R}
    (h : ∀ t, m t * f t ≤ m t * g t) :
    tripleIntegral m f ≤ tripleIntegral m g := by
  unfold tripleIntegral
  exact fsum_mono fun i => fsum_mono fun j => fsum_mono fun k => h (i, j, k)

/-- On any nonnegative triple table, `posSuppIntegral` of a lifted function equals
both `tripleIntegral (weightAt w)` and `atoms w`. -/
theorem posSuppIntegral_lift {n : Nat} {w : List (R × Triple n)}
    (hnn : ∀ t, 0 ≤ weightAt w t) (g : Triple n → R) :
    posSuppIntegral w (fun t => g t.1) = tripleIntegral (weightAt w) g ∧
    posSuppIntegral w (fun t => g t.1) = atoms w g := by
  have h1 : posSuppIntegral w (fun t => g t.1) = tripleIntegral (weightAt w) g := by
    unfold posSuppIntegral
    apply tripleIntegral_congr
    intro t
    by_cases hp : 0 < weightAt w t
    · simp only [dite_eq_left hp]
    · have hz : weightAt w t = 0 := Std.le_antisymm (Std.not_lt.mp hp) (hnn t)
      simp only [hz, Semiring.zero_mul]
  exact ⟨h1, h1.trans (table_test w g)⟩

/-- `Leaf4RawBills.Moment` on the finite positive-support type `PosSupp w`.
Monotonicity holds unconditionally because every element of `PosSupp w` has
strictly positive weight. -/
def posSuppMoment {n : Nat} (w : List (R × Triple n)) : Moment (PosSupp w) R where
  val := posSuppIntegral w
  add f g := by
    unfold posSuppIntegral
    rw [← tripleIntegral_add]
    apply tripleIntegral_congr
    intro t
    by_cases h : 0 < weightAt w t
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]; grind only
  scale a f := by
    unfold posSuppIntegral
    rw [← tripleIntegral_scale]
    apply tripleIntegral_congr
    intro t
    by_cases h : 0 < weightAt w t
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]; grind only
  mono hfg := by
    unfold posSuppIntegral
    apply tripleIntegral_mono_pointwise
    intro t
    by_cases h : 0 < weightAt w t
    · simp only [dite_eq_left h]
      exact OrderedRing.mul_le_mul_of_nonneg_left (hfg ⟨t, h⟩) (Std.le_of_lt h)
    · simp only [dite_eq_right h]; exact Std.le_refl _

/-- Exact `Leaf4RawBills.TestIntegral` on `PosSupp w`. -/
def posSuppTestIntegral {n : Nat} (w : List (R × Triple n)) : TestIntegral (PosSupp w) R :=
  (posSuppMoment w).asTests

/-- `Leaf4RawBills.Moment` on the finite vertex space `Fin n` with positive weights `μ`. -/
def vertexMoment {n : Nat} (μ : Fin n → R) (hp : ∀ i, 0 < μ i) : Moment (Fin n) R where
  val := mean μ
  add f g := by
    unfold mean
    rw [← fsum_add]
    exact fsum_congr fun i => by grind only
  scale a f := by
    unfold mean
    rw [← fsum_scale]
    exact fsum_congr fun i => by grind only
  mono hfg :=
    fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (hfg i) (Std.le_of_lt (hp i))

/-- Exact `Leaf4RawBills.TestIntegral` on `Fin n`. -/
def vertexTestIntegral {n : Nat} (μ : Fin n → R) (hp : ∀ i, 0 < μ i) : TestIntegral (Fin n) R :=
  (vertexMoment μ hp).asTests

/-! ## Section 2. Unconditional Exterior Disjointness, Slot Permutations, and Canonical `classifyMark` -/

/-- Unconditional exterior disjointness directly from `Capped`: if `W` is
symmetric, box-valued, and capped at `β`, and `h, j` form an occupied edge
(`0 < W h j`), then every vertex `i` with `deg h + deg j + deg i > β` satisfies
`W h i * W j i = 0` and `W h i + W j i ≤ 1`. Zero complementarity or KKT
assumptions are needed. -/
theorem unconditional_exterior_disjoint {n : Nat} {μ : Fin n → R} {W : Kernel n R} {β : R}
    (sym : Symmetric W) (box : Box W) (cap : Capped μ W β)
    {h j i : Fin n} (hsum : β < degree μ W h + degree μ W j + degree μ W i)
    (hj : 0 < W h j) :
    W h i * W j i = 0 ∧ W h i + W j i ≤ 1 := by
  have hzero : W h i = 0 ∨ W j i = 0 := by
    by_cases hhi : 0 < W h i
    · by_cases hji : 0 < W j i
      · have hocc : Occupied W (h, j, i) := ⟨hj, hji, by rw [sym i h]; exact hhi⟩
        have hle := cap (h, j, i) hocc
        unfold slots at hle
        exact (Std.not_lt_of_ge hle hsum).elim
      · exact .inr (Std.le_antisymm (Std.not_lt.mp hji) (box j i).1)
    · exact .inl (Std.le_antisymm (Std.not_lt.mp hhi) (box h i).1)
  have hhi1 := (box h i).2
  have hji1 := (box j i).2
  rcases hzero with hz | hz
  · rw [hz]; exact ⟨by grind only, by grind only⟩
  · rw [hz]; exact ⟨by grind only, by grind only⟩

/-- Anchor off-bottom specialization of `unconditional_exterior_disjoint`: if
`deg h = D`, `deg j = t`, `D + t + m = β`, and `0 < W h j`, then every vertex
`i` with `m < deg i` satisfies `W h i * W j i = 0` and `W h i + W j i ≤ 1`. -/
theorem unconditional_off_bottom_disjoint {n : Nat} {μ : Fin n → R} {W : Kernel n R}
    {β D t m : R} (sym : Symmetric W) (box : Box W) (cap : Capped μ W β)
    (hβ : D + t + m = β) {h j i : Fin n}
    (hdh : degree μ W h = D) (hdj : degree μ W j = t) (hdi : m < degree μ W i)
    (hj : 0 < W h j) :
    W h i * W j i = 0 ∧ W h i + W j i ≤ 1 :=
  unconditional_exterior_disjoint sym box cap (by rw [hdh, hdj]; grind only) hj

/-- Unconditional `Leaf4RawBills.PairCap` on any occupied pair `(a, b)` relative
to a top anchor `h` of degree `p.D`. -/
theorem unconditional_pairCap {n : Nat} {μ : Fin n → R} {W : Kernel n R} {β : R}
    {p : State R} {o : Observables (Fin n) R} {h a b : Fin n}
    (sym : Symmetric W) (box : Box W) (cap : Capped μ W β)
    (hβ : p.β = β) (hdeg : o.deg = degree μ W) (htop : o.top = W h)
    (hdh : degree μ W h = p.D) (hab : 0 < W a b) :
    PairCap p o a b := by
  intro hlt
  rw [htop]
  have hsum : β < degree μ W a + degree μ W b + degree μ W h := by
    rw [← hβ, hdh]; rw [hdeg] at hlt; grind only
  have hd := (unconditional_exterior_disjoint sym box cap hsum hab).1
  rw [sym a h, sym b h] at hd
  exact hd

/-- `m` is a slot permutation of the triple `t`. -/
def IsSlotPerm {n : Nat} (t : Triple n) (m : Mark (Fin n)) : Prop :=
  (m.i = t.1 ∧ m.j = t.2.1 ∧ m.l = t.2.2) ∨
  (m.i = t.1 ∧ m.j = t.2.2 ∧ m.l = t.2.1) ∨
  (m.i = t.2.1 ∧ m.j = t.1 ∧ m.l = t.2.2) ∨
  (m.i = t.2.1 ∧ m.j = t.2.2 ∧ m.l = t.1) ∨
  (m.i = t.2.2 ∧ m.j = t.1 ∧ m.l = t.2.1) ∨
  (m.i = t.2.2 ∧ m.j = t.2.1 ∧ m.l = t.1)

theorem IsSlotPerm.total_eq {n : Nat} {t : Triple n} {m : Mark (Fin n)}
    (hp : IsSlotPerm t m) (f : Fin n → R) :
    m.total f = slots t f := by
  unfold Mark.total slots
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rw [h1, h2, h3] <;> grind only

theorem IsSlotPerm.occupied_edges {n : Nat} {W : Kernel n R} (sym : Symmetric W)
    {t : Triple n} {m : Mark (Fin n)} (hp : IsSlotPerm t m) (hocc : Occupied W t) :
    0 < W m.i m.j ∧ 0 < W m.i m.l ∧ 0 < W m.j m.l := by
  obtain ⟨h12, h23, h31⟩ := hocc
  have h21 : 0 < W t.2.1 t.1 := sym t.2.1 t.1 ▸ h12
  have h32 : 0 < W t.2.2 t.2.1 := sym t.2.2 t.2.1 ▸ h23
  have h13 : 0 < W t.1 t.2.2 := sym t.1 t.2.2 ▸ h31
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rw [h1, h2, h3]
  · exact ⟨h12, h13, h23⟩
  · exact ⟨h13, h12, h32⟩
  · exact ⟨h21, h23, h13⟩
  · exact ⟨h23, h21, h31⟩
  · exact ⟨h31, h32, h12⟩
  · exact ⟨h32, h31, h21⟩

/-- Sort three vertices into non-increasing order of `o.deg`. -/
def sortTripleDesc {n : Nat} (o : Observables (Fin n) R) (t : Triple n) : Triple n :=
  let (a, b, c) := t
  let (x1, y1) := if o.deg b ≤ o.deg a then (a, b) else (b, a)
  if o.deg c ≤ o.deg y1 then (x1, y1, c)
  else if o.deg c ≤ o.deg x1 then (x1, c, y1)
  else (c, x1, y1)

private theorem sortTripleDesc_spec {n : Nat} (o : Observables (Fin n) R) (t : Triple n) :
    let u := sortTripleDesc o t
    o.deg u.2.2 ≤ o.deg u.2.1 ∧ o.deg u.2.1 ≤ o.deg u.1 ∧
    IsSlotPerm t ⟨.ordinary, u.1, u.2.1, u.2.2⟩ := by
  rcases t with ⟨a, b, c⟩
  unfold sortTripleDesc
  dsimp only
  by_cases hab : o.deg b ≤ o.deg a
  · rw [ite_eq_left hab]; dsimp only
    by_cases hcb : o.deg c ≤ o.deg b
    · rw [ite_eq_left hcb]
      exact ⟨hcb, hab, .inl ⟨rfl, rfl, rfl⟩⟩
    · rw [ite_eq_right hcb]
      by_cases hca : o.deg c ≤ o.deg a
      · rw [ite_eq_left hca]
        exact ⟨by grind only, hca, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
      · rw [ite_eq_right hca]
        exact ⟨hab, by grind only, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))⟩
  · rw [ite_eq_right hab]; dsimp only
    by_cases hca : o.deg c ≤ o.deg a
    · rw [ite_eq_left hca]
      exact ⟨hca, by grind only, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
    · rw [ite_eq_right hca]
      by_cases hcb : o.deg c ≤ o.deg b
      · rw [ite_eq_left hcb]
        exact ⟨by grind only, hcb, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))⟩
      · rw [ite_eq_right hcb]
        exact ⟨by grind only, by grind only, .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))⟩

/-- Canonical slot-permuting classifier assigning every tight triple to a
`Leaf4RawBills.Mark` satisfying all of `MarkLaws` (`tight`, `cap`, `support`)
with zero extra classifier assumptions. -/
def classifyMark {n : Nat} (p : State R) (o : Observables (Fin n) R) (t : Triple n) :
    Mark (Fin n) :=
  let s := sortTripleDesc o t
  let u := s.1; let v := s.2.1; let w := s.2.2
  if o.deg u = p.D then
    if o.bridge v ∧ o.price w = p.q then ⟨.mixed, u, v, w⟩
    else if o.bridge w ∧ o.price v = p.q then ⟨.mixed, u, w, v⟩
    else ⟨.wing, u, v, w⟩
  else
    if p.t ≤ o.deg w ∧ ¬ o.bridge u ∧ ¬ o.bridge v ∧ ¬ o.bridge w then ⟨.flat, u, v, w⟩
    else if o.deg u = p.t then ⟨.center, u, v, w⟩
    else if o.deg v = p.t then ⟨.center, v, u, w⟩
    else if o.deg w = p.t then ⟨.center, w, u, v⟩
    else ⟨.ordinary, u, v, w⟩

private theorem isSlotPerm_of_perm_sorted {n : Nat} {t s : Triple n} {k : Kind}
    {x y z : Fin n}
    (hs : IsSlotPerm t ⟨.ordinary, s.1, s.2.1, s.2.2⟩)
    (hp : IsSlotPerm s ⟨k, x, y, z⟩) :
    IsSlotPerm t ⟨k, x, y, z⟩ := by
  dsimp [IsSlotPerm] at hs hp ⊢
  rcases hs with ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ |
    ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩ <;>
  rcases hp with ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩ |
    ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3⟩ <;>
  simp [hp1, hp2, hp3, hs1, hs2, hs3]

theorem classifyMark_isSlotPerm {n : Nat} (p : State R) (o : Observables (Fin n) R)
    (t : Triple n) :
    IsSlotPerm t (classifyMark p o t) := by
  have hs := (sortTripleDesc_spec o t).2.2
  unfold classifyMark
  dsimp only
  generalize sortTripleDesc o t = s at hs ⊢
  by_cases hD : o.deg s.1 = p.D
  · rw [ite_eq_left hD]
    by_cases hm1 : o.bridge s.2.1 ∧ o.price s.2.2 = p.q
    · rw [ite_eq_left hm1]
      exact isSlotPerm_of_perm_sorted hs (.inl ⟨rfl, rfl, rfl⟩)
    · rw [ite_eq_right hm1]
      by_cases hm2 : o.bridge s.2.2 ∧ o.price s.2.1 = p.q
      · rw [ite_eq_left hm2]
        exact isSlotPerm_of_perm_sorted hs (.inr (.inl ⟨rfl, rfl, rfl⟩))
      · rw [ite_eq_right hm2]
        exact isSlotPerm_of_perm_sorted hs (.inl ⟨rfl, rfl, rfl⟩)
  · rw [ite_eq_right hD]
    by_cases hf : p.t ≤ o.deg s.2.2 ∧ ¬ o.bridge s.1 ∧ ¬ o.bridge s.2.1 ∧ ¬ o.bridge s.2.2
    · rw [ite_eq_left hf]
      exact isSlotPerm_of_perm_sorted hs (.inl ⟨rfl, rfl, rfl⟩)
    · rw [ite_eq_right hf]
      by_cases hc1 : o.deg s.1 = p.t
      · rw [ite_eq_left hc1]
        exact isSlotPerm_of_perm_sorted hs (.inl ⟨rfl, rfl, rfl⟩)
      · rw [ite_eq_right hc1]
        by_cases hc2 : o.deg s.2.1 = p.t
        · rw [ite_eq_left hc2]
          exact isSlotPerm_of_perm_sorted hs (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
        · rw [ite_eq_right hc2]
          by_cases hc3 : o.deg s.2.2 = p.t
          · rw [ite_eq_left hc3]
            exact isSlotPerm_of_perm_sorted hs (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))
          · rw [ite_eq_right hc3]
            exact isSlotPerm_of_perm_sorted hs (.inl ⟨rfl, rfl, rfl⟩)

/-- Every occupied, tight triple automatically satisfies all three clauses of
`Leaf4RawBills.MarkLaws` under `classifyMark`, given only `VertexLaws` and
`Capped` (`Symmetric W`, `Box W`). -/
theorem classifyMark_markLaws {n : Nat} {μ : Fin n → R} {W : Kernel n R} {β : R}
    {p : State R} {o : Observables (Fin n) R} {h : Fin n}
    (sym : Symmetric W) (box : Box W) (cap : Capped μ W β)
    (hβ : p.β = β) (hdeg : o.deg = degree μ W) (htop : o.top = W h)
    (hdh : degree μ W h = p.D) (vl : VertexLaws p o)
    {t : Triple n} (ht : Tight μ W β t) :
    MarkLaws p o (classifyMark p o t) := by
  have hperm := classifyMark_isSlotPerm p o t
  have htot : (classifyMark p o t).total o.deg = p.β := by
    rw [hperm.total_eq, hdeg, ht.2, hβ]
  have hedges := hperm.occupied_edges sym ht.1
  have hcap : PairCap p o (classifyMark p o t).i (classifyMark p o t).j ∧
      PairCap p o (classifyMark p o t).i (classifyMark p o t).l ∧
      PairCap p o (classifyMark p o t).j (classifyMark p o t).l :=
    ⟨unconditional_pairCap sym box cap hβ hdeg htop hdh hedges.1,
     unconditional_pairCap sym box cap hβ hdeg htop hdh hedges.2.1,
     unconditional_pairCap sym box cap hβ hdeg htop hdh hedges.2.2⟩
  refine ⟨htot, hcap, ?_⟩
  have hspec := sortTripleDesc_spec o t
  unfold classifyMark
  dsimp only
  generalize sortTripleDesc o t = s at hspec ⊢
  have hord1 : o.deg s.2.2 ≤ o.deg s.2.1 := hspec.1
  have hord2 : o.deg s.2.1 ≤ o.deg s.1 := hspec.2.1
  have hsum_s : o.deg s.1 + o.deg s.2.1 + o.deg s.2.2 = p.β := by
    have := hspec.2.2.total_eq o.deg
    dsimp [Mark.total] at this
    rw [this, hdeg, ht.2, hβ]
  have hid : p.D + p.t + p.m = p.β := by
    dsimp [State.D, State.t, State.m, State.β]; grind only
  have hm_w : p.m ≤ o.deg s.2.2 := (vl.degree s.2.2).1
  have hD_u : o.deg s.1 ≤ p.D := (vl.degree s.1).2
  by_cases hD : o.deg s.1 = p.D
  · rw [ite_eq_left hD]
    by_cases hm1 : o.bridge s.2.1 ∧ o.price s.2.2 = p.q
    · rw [ite_eq_left hm1]
      exact ⟨hD, hm1.1, hm1.2⟩
    · rw [ite_eq_right hm1]
      by_cases hm2 : o.bridge s.2.2 ∧ o.price s.2.1 = p.q
      · rw [ite_eq_left hm2]
        exact ⟨hD, hm2.1, hm2.2⟩
      · rw [ite_eq_right hm2]
        exact ⟨by grind only, hord1, by grind only⟩
  · rw [ite_eq_right hD]
    have hlt_u : o.deg s.1 < p.D := by grind only
    by_cases hf : p.t ≤ o.deg s.2.2 ∧ ¬ o.bridge s.1 ∧ ¬ o.bridge s.2.1 ∧ ¬ o.bridge s.2.2
    · rw [ite_eq_left hf]
      exact ⟨⟨by grind only, by grind only, hf.1⟩, hf.2.1, hf.2.2.1, hf.2.2.2⟩
    · rw [ite_eq_right hf]
      by_cases hc1 : o.deg s.1 = p.t
      · rw [ite_eq_left hc1]
        exact ⟨hc1, by grind only, hord1, by grind only⟩
      · rw [ite_eq_right hc1]
        by_cases hc2 : o.deg s.2.1 = p.t
        · rw [ite_eq_left hc2]
          exact ⟨hc2, by grind only, by grind only, hlt_u⟩
        · rw [ite_eq_right hc2]
          by_cases hc3 : o.deg s.2.2 = p.t
          · rw [ite_eq_left hc3]
            exact ⟨hc3, by grind only, hord2, hlt_u⟩
          · rw [ite_eq_right hc3]
            exact ⟨hlt_u, by grind only, by grind only⟩

/-! ## Section 3. Closing `B3` Directly from ` FaceKKT` (Zero Vacuous `Calibrated`) -/

/-- Every element of `PosSupp w` for ANY ` FaceKKT` is both occupied and tight. -/
theorem posSupp_tight {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) (t : PosSupp w) :
    Tight μ W β t.1 := by
  apply Classical.byContradiction
  intro hnt
  have hz := (c.table t.1).2 hnt
  have hpos := t.2
  rw [hz] at hpos
  exact Std.lt_irrefl hpos

/-- Every positive-mass ` FaceKKT` has a nonempty positive-support type `PosSupp w`
and a nonempty deduplicated support list `posSuppList w`. -/
theorem posSupp_nonempty_of_mass_pos {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) (hm : 0 < totalMarkedMass w) :
    Nonempty (PosSupp w) ∧ posSuppList w ≠ [] := by
  have hne : Nonempty (PosSupp w) := by
    apply Classical.byContradiction
    intro hnone
    have hzero : ∀ t : Triple n, weightAt w t = 0 := fun t =>
      Std.le_antisymm (Std.not_lt.mp fun hp => hnone ⟨⟨t, hp⟩⟩) (c.table t).1
    have htot : totalMarkedMass w = 0 := by
      rw [c.total]
      unfold tripleIntegral
      have h0 : ∀ i j k : Fin n, weightAt w (i, j, k) * (1 : R) = 0 := fun i j k => by
        rw [hzero]; grind only
      simp only [h0, fsum_const]; grind only
    rw [htot] at hm
    exact Std.lt_irrefl hm
  exact ⟨hne, (posSuppList_ne_nil_iff w).mpr hne⟩

/-- Total mass of `posSuppIntegral w` equals `totalMarkedMass w`. -/
theorem posSuppIntegral_one {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) :
    posSuppIntegral w (fun _ => 1) = totalMarkedMass w := by
  have h := (posSuppIntegral_lift (fun t => (c.table t).1) (fun _ => 1)).1
  rw [c.total]
  exact h

/-- Support-indexed `MarkLaws.tight` holds pointwise on ALL of `PosSupp w` for ANY
slot-permuting mark map and ANY ` FaceKKT`. -/
theorem faceKKT_markLaws_tight {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w)
    {p : State R} {o : Observables (Fin n) R}
    (hβ : p.β = β) (hdeg : o.deg = degree μ W)
    (mark : PosSupp w → Mark (Fin n)) (hperm : ∀ t : PosSupp w, IsSlotPerm t.1 (mark t)) :
    ∀ t : PosSupp w, (mark t).total o.deg = p.β := by
  intro t
  rw [(hperm t).total_eq, hdeg, (posSupp_tight c t).2, hβ]

/-- Full `Leaf4RawBills.MarkLaws` (`tight`, `cap`, `support`) holds pointwise on
ALL of `PosSupp w` for ANY ` FaceKKT` using `classifyMark`, with ZERO
all-pair `Calibrated` assumption. -/
theorem faceKKT_classifyMark_markLaws {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (sym : Symmetric W) (box : Box W) (cap : Capped μ W β)
    (c : FaceKKT μ one W β A w)
    {p : State R} {o : Observables (Fin n) R} {h : Fin n}
    (hβ : p.β = β) (hdeg : o.deg = degree μ W) (htop : o.top = W h)
    (hdh : degree μ W h = p.D) (vl : VertexLaws p o) :
    ∀ t : PosSupp w, MarkLaws p o (classifyMark p o t.1) :=
  fun t => classifyMark_markLaws sym box cap hβ hdeg htop hdh vl (posSupp_tight c t)

/-- Exact paid-marginal identity on `PosSupp w` for ANY test function `f : Fin n → R`
and ANY slot-permuting mark map: `∑_{t ∈ PosSupp w} w(t) (f(m_t.i)+f(m_t.j)+f(m_t.l)) = ∑_i μ_i p_i f(i)`. -/
theorem faceKKT_paidMarginal_eq {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w)
    (mark : PosSupp w → Mark (Fin n)) (hperm : ∀ t : PosSupp w, IsSlotPerm t.1 (mark t))
    (f : Fin n → R) :
    posSuppIntegral w (fun t => (mark t).total f) = mean μ (fun i => price μ w i * f i) := by
  have hcongr : (fun t : PosSupp w => (mark t).total f) = (fun t : PosSupp w => slots t.1 f) :=
    funext fun t => (hperm t).total_eq f
  rw [hcongr, (posSuppIntegral_lift (fun t => (c.table t).1) (fun t => slots t f)).2]
  exact (marginal_test μ hp w f).symm

/-- Exact `MarkedToLP.PaidMarginal` on `vertexTestIntegral μ hp` and
`posSuppTestIntegral w` directly from ` FaceKKT`. -/
theorem faceKKT_paidMarginal {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w)
    {o : Observables (Fin n) R} (hpr : o.price = price μ w)
    (mark : PosSupp w → Mark (Fin n)) (hperm : ∀ t : PosSupp w, IsSlotPerm t.1 (mark t)) :
    PaidMarginal o mark (vertexTestIntegral μ hp) (posSuppTestIntegral w) := by
  intro f v hv
  change posSuppIntegral w (fun t => (mark t).total f) = v
  change mean μ (fun i => o.price i * f i) = v at hv
  rw [faceKKT_paidMarginal_eq hp c mark hperm f, ← hpr]
  exact hv

/-- Exact `MarkedToLP.PaidMarginal` against `MarkedToLP.starTests` for any
`MasterGlue.Profile` whose `star` is `anchorStar μ one W w a`. -/
theorem faceKKT_paidMarginal_anchorStar {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) {a : Fin n}
    {x : MasterGlue.Profile R} (hx : x.star = anchorStar μ one W w a)
    (posμ : PositiveMean x) (h : Typical x) (J : Typical x → Prop)
    (mark : PosSupp w → Mark (Typical x))
    (hperm : ∀ t : PosSupp w,
      IsSlotPerm t.1 ⟨(mark t).kind,
        cast (congrArg MasterGlue.Star.V hx) (mark t).i.val,
        cast (congrArg MasterGlue.Star.V hx) (mark t).j.val,
        cast (congrArg MasterGlue.Star.V hx) (mark t).l.val⟩) :
    PaidMarginal (observed x h J) mark (starTests x posμ) (posSuppTestIntegral w) := by
  cases x with
  | mk star βx Dx ux wx deg entry =>
    dsimp only at hx
    subst hx
    intro f v ⟨g, _, hgv, hgf⟩
    change posSuppIntegral w (fun t => (mark t).total f) = v
    have hmean : mean μ (fun i => price μ w i * f ⟨i, trivial⟩) = v := by
      rw [← hgv]
      change mean μ (fun i => price μ w i * f ⟨i, trivial⟩) = mean μ g
      unfold mean
      exact fsum_congr fun i => by rw [hgf ⟨i, trivial⟩]; rfl
    have heq := faceKKT_paidMarginal_eq hp c
      (fun t => ⟨(mark t).kind, (mark t).i.val, (mark t).j.val, (mark t).l.val⟩)
      hperm (fun i => f ⟨i, trivial⟩)
    rw [← hmean, ← heq]
    rfl

/-- Exact `MarkedToLP.PairPrices` on `PosSupp w` directly from ` FaceKKT.signs.occupied`,
with ZERO all-pair complementarity (`Calibrated` not used). -/
theorem faceKKT_pairPrices {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (sym : Symmetric W) (c : FaceKKT μ one W β A w)
    {o : Observables (Fin n) R} (hpr : o.price = price μ w)
    (mark : PosSupp w → Mark (Fin n)) (hperm : ∀ t : PosSupp w, IsSlotPerm t.1 (mark t)) :
    PairPrices o mark := by
  intro t
  have hedges := (hperm t).occupied_edges sym (posSupp_tight c t).1
  rw [hpr]
  exact ⟨c.signs.occupied _ _ hedges.1,
    c.signs.occupied _ _ hedges.2.1,
    c.signs.occupied _ _ hedges.2.2⟩

private theorem paid_row_from_rowCost {n : Nat} (μ : Fin n → R) (W : Kernel n R)
    (p : Fin n → R) (a : Fin n) :
    mean μ (fun i => p i * W a i) = degree μ W a - rowCost μ W p a := by
  have h : rowCost μ W p a + mean μ (fun i => p i * W a i) = degree μ W a := by
    unfold rowCost degree mean
    rw [← fsum_add]
    exact fsum_congr fun i => by grind only
  grind only

/-- Constructs the full `Leaf4RawBills.GraphonTests` package indexed by `PosSupp w`
directly from ` FaceKKT` (using only `FaceStarLaws.filling` and allowing cheap
spokes of the bottom anchor `l` — ZERO all-pair `Calibrated`!). -/
theorem faceKKT_to_graphonTests {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w)
    {p : State R} {o : Observables (Fin n) R} {h l : Fin n}
    (hβ : p.β = β) (hs : p.s = totalMarkedMass w)
    (hdeg : o.deg = degree μ W) (hpr : o.price = price μ w)
    (htop : o.top = W h) (hbot : o.bottom = W l)
    (hdH : degree μ W h = p.D) (hdL : degree μ W l = p.m) (hpL : price μ w l = p.q)
    (hdens : density μ W = 1 / 2)
    (hrcH : rowCost μ W (price μ w) h = p.c) (hrcL : rowCost μ W (price μ w) l = p.c)
    (vl : VertexLaws p o)
    (hcheapL : ∀ i, price μ w i < 1 - price μ w l → Allowed W A l i)
    (mark : PosSupp w → Mark (Fin n)) (hperm : ∀ t : PosSupp w, IsSlotPerm t.1 (mark t))
    (hmarks : ∀ t : PosSupp w, MarkLaws p o (mark t))
    (hb : posSuppIntegral w (fun t => (mark t).kind.b) = p.b)
    (hw : posSuppIntegral w (fun t => (mark t).kind.w) = p.w) :
    GraphonTests p o mark (vertexTestIntegral μ hp) (posSuppTestIntegral w)
      (posSuppIntegral w (fun t => (mark t).kind.n))
      (posSuppIntegral w (fun t => (mark t).kind.φ))
      (posSuppIntegral w (fun t => (mark t).kind.Q * (mark t).Δ o.deg))
      (posSuppIntegral w (fun t => (mark t).kind.n * (mark t).Δ o.deg))
      (mean μ (fun i => o.price i * (o.v p i * o.r p i))) := by
  have hmarg := faceKKT_paidMarginal hp c hpr mark hperm
  have hwing : posSuppIntegral w (fun t => (mark t).kind.Q) = p.Q := by
    have h1 : (fun t : PosSupp w => (mark t).kind.b + (mark t).kind.Q + (mark t).kind.w) =
        (fun _ => (1 : R)) := funext fun t => by
      cases (mark t).kind <;> dsimp [Kind.b, Kind.Q, Kind.w] <;> grind only
    have hsum := congrArg (posSuppMoment w).val h1
    rw [(posSuppMoment w).add, (posSuppMoment w).add] at hsum
    change posSuppIntegral w (fun t => (mark t).kind.b) +
        posSuppIntegral w (fun t => (mark t).kind.Q) +
        posSuppIntegral w (fun t => (mark t).kind.w) =
      posSuppIntegral w (fun _ => 1) at hsum
    rw [hb, hw, posSuppIntegral_one c, ← hs] at hsum
    dsimp [State.Q]; grind only
  have hzero : posSuppIntegral w (fun _ => 0) = 0 := by
    have h := (posSuppMoment w).constVal 0
    change posSuppIntegral w (fun _ => 0) = 0 * posSuppIntegral w (fun _ => 1) at h
    grind only
  refine ⟨vl, hmarks, mean_const_eq one 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, hmarg _ _ rfl, fun x hx => hmarg _ _ hx, hzero, hb, hwing, hw, rfl, rfl, rfl, rfl⟩
  · change mean μ o.price = 3 * p.s; rw [hpr, c.balance, hs]
  · change mean μ o.deg = 1 / 2; rw [hdeg]; exact hdens
  · change mean μ (fun i => o.price i * o.deg i) = p.β * p.s
    rw [hpr, hdeg, c.paid, hβ, hs]
  · change mean μ o.top = p.D; rw [htop]; exact hdH
  · change mean μ (fun i => o.price i * o.top i) = p.D - p.c
    rw [hpr, htop, paid_row_from_rowCost, hdH, hrcH]
  · change mean μ o.bottom = p.m; rw [hbot]; exact hdL
  · change mean μ (fun i => o.price i * o.bottom i) = p.m - p.c
    rw [hpr, hbot, paid_row_from_rowCost, hdL, hrcL]
  · intro i
    have hfill := (c.anchors l).2.filling i
    rw [hpr, hbot]
    have hA : p.A = 1 - price μ w l := by dsimp [State.A]; rw [hpL]
    rw [hA]
    exact ⟨fun hlt => hfill.1 (hcheapL i hlt) hlt, hfill.2⟩

/-- Specialized `faceKKT_to_graphonTests` using the canonical classifier `classifyMark`,
discharging `MarkLaws` automatically from `FaceKKT` + `Capped` + `VertexLaws`. -/
theorem faceKKT_classifyMark_to_graphonTests {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (sym : Symmetric W) (box : Box W) (cap : Capped μ W β)
    (c : FaceKKT μ one W β A w)
    {p : State R} {o : Observables (Fin n) R} {h l : Fin n}
    (hβ : p.β = β) (hs : p.s = totalMarkedMass w)
    (hdeg : o.deg = degree μ W) (hpr : o.price = price μ w)
    (htop : o.top = W h) (hbot : o.bottom = W l)
    (hdH : degree μ W h = p.D) (hdL : degree μ W l = p.m) (hpL : price μ w l = p.q)
    (hdens : density μ W = 1 / 2)
    (hrcH : rowCost μ W (price μ w) h = p.c) (hrcL : rowCost μ W (price μ w) l = p.c)
    (vl : VertexLaws p o)
    (hcheapL : ∀ i, price μ w i < 1 - price μ w l → Allowed W A l i)
    (hb : posSuppIntegral w (fun t => (classifyMark p o t.1).kind.b) = p.b)
    (hw : posSuppIntegral w (fun t => (classifyMark p o t.1).kind.w) = p.w) :
    GraphonTests p o (fun t => classifyMark p o t.1)
      (vertexTestIntegral μ hp) (posSuppTestIntegral w)
      (posSuppIntegral w (fun t => (classifyMark p o t.1).kind.n))
      (posSuppIntegral w (fun t => (classifyMark p o t.1).kind.φ))
      (posSuppIntegral w (fun t => (classifyMark p o t.1).kind.Q * (classifyMark p o t.1).Δ o.deg))
      (posSuppIntegral w (fun t => (classifyMark p o t.1).kind.n * (classifyMark p o t.1).Δ o.deg))
      (mean μ (fun i => o.price i * (o.v p i * o.r p i))) :=
  faceKKT_to_graphonTests hp c hβ hs hdeg hpr htop hbot hdH hdL hpL hdens hrcH hrcL vl
    hcheapL (fun t => classifyMark p o t.1) (fun t => classifyMark_isSlotPerm p o t.1)
    (faceKKT_classifyMark_markLaws sym box cap c hβ hdeg htop hdH vl) hb hw

/-! ## Section 4. Closing `M4`: Unconditional Second-Moment Inequality `E[p^2] ≤ (3/2) s` -/

/-- Abstract `M4` for ANY `TestIntegral` spaces (`μ`, `ν`) satisfying `PaidMarginal`
and `PairPrices`: `E[p^2] ≤ (3/2) s`. -/
theorem second_moment_le_of_pairPrices {X I : Type} {o : Observables X R}
    {mark : I → Mark X} {μ : TestIntegral X R} {ν : TestIntegral I R} {E2 s : R}
    (marg : PaidMarginal o mark μ ν) (pairs : PairPrices o mark)
    (hE2 : μ.has (fun i => o.price i * o.price i) E2)
    (hs : ν.has (fun _ => 1) s) :
    E2 ≤ (3 / 2 : R) * s := by
  have hL := marg o.price E2 hE2
  have hR : ν.has (fun _ => (3 / 2 : R)) ((3 / 2 : R) * s) := by
    simpa only [Semiring.mul_one] using ν.times (3 / 2 : R) hs
  exact ν.mono hL hR fun i => by
    obtain ⟨h1, h2, h3⟩ := pairs i
    dsimp [Mark.total]
    grind only

/-- Pointwise slot-price sum bound on `PosSupp w` directly from `FaceKKT.signs.occupied`
(zero symmetry or all-pair complementarity assumptions needed). -/
theorem faceKKT_posSupp_price_sum_le {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) (t : PosSupp w) :
    slots t.1 (price μ w) ≤ (3 / 2 : R) := by
  obtain ⟨h12, h23, h31⟩ := (posSupp_tight c t).1
  have e1 := c.signs.occupied _ _ h12
  have e2 := c.signs.occupied _ _ h23
  have e3 := c.signs.occupied _ _ h31
  unfold slots
  grind only

/-- Exact positive-support representation of the second moment `E[p^2]`. -/
theorem faceKKT_second_moment_eq_posSupp {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) :
    mean μ (fun i => price μ w i * price μ w i) =
      posSuppIntegral w (fun t => slots t.1 (price μ w)) :=
  (faceKKT_paidMarginal_eq hp c (fun t => ⟨.ordinary, t.1.1, t.1.2.1, t.1.2.2⟩)
    (fun _ => .inl ⟨rfl, rfl, rfl⟩) (price μ w)).symm

/-- **Unconditional `M4` (`E[p^2] ≤ (3/2) s`):** for EVERY `n`, EVERY positive-weight
`μ`, EVERY kernel `W`, EVERY cap `β`, EVERY mask `A`, and EVERY ` FaceKKT`,
`mean μ (fun i => p_i^2) ≤ (3/2) * totalMarkedMass w`. Zero extra hypotheses! -/
theorem faceKKT_second_moment_le {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) :
    mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2 : R) * totalMarkedMass w := by
  rw [faceKKT_second_moment_eq_posSupp hp c]
  have hmono := (posSuppMoment w).mono (faceKKT_posSupp_price_sum_le c)
  change posSuppIntegral w (fun t => slots t.1 (price μ w)) ≤
    posSuppIntegral w (fun _ => (3 / 2 : R)) at hmono
  have hconst := (posSuppMoment w).constVal (3 / 2 : R)
  change posSuppIntegral w (fun _ => (3 / 2 : R)) =
    (3 / 2 : R) * posSuppIntegral w (fun _ => 1) at hconst
  rw [hconst, posSuppIntegral_one c] at hmono
  exact hmono

/-- Unconditional variance bound directly from `M4`:
`E[(p - 3s)^2] ≤ (3/2) s - 9 s^2`. -/
theorem faceKKT_price_variance_le {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) :
    let s := totalMarkedMass w
    mean μ (fun i => (price μ w i - 3 * s) * (price μ w i - 3 * s)) ≤
      (3 / 2 : R) * s - 9 * (s * s) := by
  let s := totalMarkedMass w
  have hexpand : mean μ (fun i => (price μ w i - 3 * s) * (price μ w i - 3 * s)) =
      mean μ (fun i => price μ w i * price μ w i) - 9 * (s * s) := by
    have hpt : (fun i => (price μ w i - 3 * s) * (price μ w i - 3 * s)) =
        (fun i => (price μ w i * price μ w i + (-(6 * s)) * price μ w i) + 9 * (s * s)) :=
      funext fun i => by grind only
    rw [hpt]
    have h1 := (vertexMoment μ hp).add
      (fun i => price μ w i * price μ w i + (-(6 * s)) * price μ w i)
      (fun _ => 9 * (s * s))
    have h2 := (vertexMoment μ hp).add
      (fun i => price μ w i * price μ w i)
      (fun i => (-(6 * s)) * price μ w i)
    have h3 := (vertexMoment μ hp).scale (-(6 * s)) (price μ w)
    change mean μ _ = mean μ _ + mean μ (fun _ => 9 * (s * s)) at h1
    change mean μ _ = mean μ (fun i => price μ w i * price μ w i) +
      mean μ (fun i => (-(6 * s)) * price μ w i) at h2
    change mean μ (fun i => (-(6 * s)) * price μ w i) = (-(6 * s)) * mean μ (price μ w) at h3
    rw [h1, h2, h3, mean_const_eq one, c.balance]
    dsimp only [s]; grind only
  have hm4 := faceKKT_second_moment_le hp c
  dsimp only
  rw [hexpand]; dsimp only [s] at *; grind only

/-- Unconditional global mass upper bound `totalMarkedMass w ≤ 1/6` for EVERY ` FaceKKT`,
derived directly from `M4` and nonnegativity of variance `0 ≤ E[(p - 3s)^2]`. -/
theorem faceKKT_mass_le_one_sixth {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) :
    totalMarkedMass w ≤ 1 / 6 := by
  let s := totalMarkedMass w
  have hvar_nn : 0 ≤ mean μ (fun i => (price μ w i - 3 * s) * (price μ w i - 3 * s)) := by
    have h0 : mean μ (fun _ => (0 : R)) = 0 := mean_const_eq one 0
    rw [← h0]
    exact (vertexMoment μ hp).mono fun i => by
      by_cases h : 0 ≤ price μ w i - 3 * s
      · exact OrderedRing.mul_nonneg h h
      · have hn : 0 ≤ -(price μ w i - 3 * s) := by grind only
        have hsq := OrderedRing.mul_nonneg hn hn
        grind only
  have hvar_le := faceKKT_price_variance_le hp c
  have hquad : 9 * (s * s) ≤ (3 / 2 : R) * s := by dsimp only [s] at *; grind only
  by_cases hs : 0 < s
  · apply Std.not_lt.mp; intro hgt
    have hmul := OrderedRing.mul_lt_mul_of_pos_right
      (show (3 / 2 : R) < 9 * s by grind only) hs
    grind only
  · grind only

/-- End-to-end finite-graph corollary: connecting `FiniteGraphToPositiveMassKKT`
directly to nonempty `PosSupp w`, pointwise `PosSupp` tightness, exact
`PaidMarginal`, `PairPrices`, unconditional `M4` (`E[p^2] ≤ (3/2) s`), and
`0 < s ≤ 1/6`. -/
theorem finite_graph_positive_mass_kkt_support_and_moments {n : Nat} (hn : 0 < n) {β : R}
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    (he : 4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2)
    (cap : ∀ u v w, FiniteGraphToStepGraphon.Triangle G u v w →
      (FiniteGraphToStepGraphon.deg G u : R) +
        (FiniteGraphToStepGraphon.deg G v : R) +
        (FiniteGraphToStepGraphon.deg G w : R) ≤ β * (n : R)) :
    let μ := FiniteGraphToStepGraphon.uniform n
    let one := (FiniteGraphToStepGraphon.uniform_probability hn).2
    ∃ (β' : R) (W : Kernel n R) (w : List (R × Triple n)),
      β' = tightenedCap μ W ∧
      0 < β' ∧ β' ≤ β ∧
      FiniteStepExactAllNBridge.GlobalMaximizer n β' W ∧
      FaceKKT μ one W β' (AdmissibleZero μ W β') w ∧
      0 < totalMarkedMass w ∧ totalMarkedMass w ≤ 1 / 6 ∧
      Nonempty (PosSupp w) ∧ posSuppList w ≠ [] ∧
      posSuppIntegral w (fun _ => 1) = totalMarkedMass w ∧
      (∀ t : PosSupp w, Tight μ W β' t.1) ∧
      (∀ f : Fin n → R,
        posSuppIntegral w (fun t => slots t.1 f) = mean μ (fun i => price μ w i * f i)) ∧
      mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2 : R) * totalMarkedMass w := by
  let μ := FiniteGraphToStepGraphon.uniform n
  let one := (FiniteGraphToStepGraphon.uniform_probability hn).2
  let hp := FiniteStepExactAllNBridge.uniform_pos hn
  obtain ⟨β', W, w, _, hdef, hpos, hβ', hmax, _, _, _, _, c, hm, _, _, _, _, _, _, _, _, _⟩ :=
    finite_graph_to_maximal_admissible_positive_mass_kkt hn G he cap
  obtain ⟨hne, hlist⟩ := posSupp_nonempty_of_mass_pos c hm
  refine ⟨β', W, w, hdef, hpos, hβ', hmax, c, hm, faceKKT_mass_le_one_sixth hp c,
    hne, hlist, posSuppIntegral_one c, posSupp_tight c, ?_, faceKKT_second_moment_le hp c⟩
  intro f
  exact faceKKT_paidMarginal_eq hp c (fun t => ⟨.ordinary, t.1.1, t.1.2.1, t.1.2.2⟩)
    (fun _ => .inl ⟨rfl, rfl, rfl⟩) f

/-! ## Section 5. Non-Vacuous Controls (`K_3` at `β = 2`, `FourCell` at `β = 3/2`, and Strict-Interior `β = 35/24 < 3/2`) -/

/-! ### Control 1: `K_3` at `β = 2` (Sharp `M4` Equality `E[p^2] = 1/4 = (3/2) * (1/6)`) -/

theorem K3_support_and_moments_control :
    let G := FiniteGraphToStepGraphon.complete 3
    let μ := FiniteGraphToStepGraphon.uniform 3
    let hp := FiniteStepExactAllNBridge.uniform_pos (n := 3) (by decide)
    let W3 := FiniteGraphToStepGraphon.W G
    let w : List (R × Triple 3) := cyclic [((1 : R) / 6, (0, 1, 2))]
    let obs : Observables (Fin 3) R := ⟨degree μ W3, price μ w, W3 0, W3 0, fun _ => False⟩
    let mk : PosSupp w → Mark (Fin 3) := fun t => ⟨.ordinary, t.1.1, t.1.2.1, t.1.2.2⟩
    Nonempty (PosSupp w) ∧ posSuppList w ≠ [] ∧
    posSuppIntegral w (fun _ => 1) = 1 / 6 ∧
    (∀ t : PosSupp w, Tight μ W3 2 t.1) ∧
    PaidMarginal obs mk (vertexTestIntegral μ hp) (posSuppTestIntegral w) ∧
    PairPrices obs mk ∧
    mean μ (fun i => price μ w i * price μ w i) = 1 / 4 ∧
    mean μ (fun i => price μ w i * price μ w i) = (3 / 2 : R) * totalMarkedMass w ∧
    mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2 : R) * totalMarkedMass w := by
  let G := FiniteGraphToStepGraphon.complete 3
  let μ := FiniteGraphToStepGraphon.uniform 3
  let one := (FiniteGraphToStepGraphon.uniform_probability (n := 3) (by decide)).2
  let hp := FiniteStepExactAllNBridge.uniform_pos (n := 3) (by decide)
  let W3 := FiniteGraphToStepGraphon.W G
  let w : List (R × Triple 3) := cyclic [((1 : R) / 6, (0, 1, 2))]
  let obs : Observables (Fin 3) R := ⟨degree μ W3, price μ w, W3 0, W3 0, fun _ => False⟩
  let mk : PosSupp w → Mark (Fin 3) := fun t => ⟨.ordinary, t.1.1, t.1.2.1, t.1.2.2⟩
  have hk3 := K3_explicit_positive_mass_kkt
  have c : FaceKKT μ one W3 2 (AdmissibleZero μ W3 2) w := hk3.2.2.2.2.1
  have hmass : totalMarkedMass w = 1 / 6 := hk3.2.2.2.2.2.2.1
  have hmpos : 0 < totalMarkedMass w := hk3.2.2.2.2.2.2.2.1
  have hpr : ∀ i : Fin 3, price μ w i = 1 / 2 := hk3.2.2.2.2.2.2.2.2.1
  have hsym : Symmetric W3 := K3_global_maximizer.1.1.1
  obtain ⟨hne, hlist⟩ := posSupp_nonempty_of_mass_pos c hmpos
  have hE2 : mean μ (fun i => price μ w i * price μ w i) = 1 / 4 := by
    have hpt : (fun i : Fin 3 => price μ w i * price μ w i) = fun _ => (1 / 4 : R) :=
      funext fun i => by rw [hpr i]; grind only
    rw [hpt, mean_const_eq one]
  refine ⟨hne, hlist, (posSuppIntegral_one c).trans hmass, posSupp_tight c,
    faceKKT_paidMarginal hp c rfl mk (fun _ => .inl ⟨rfl, rfl, rfl⟩),
    faceKKT_pairPrices hsym c rfl mk (fun _ => .inl ⟨rfl, rfl, rfl⟩),
    hE2, by rw [hE2, hmass]; grind only, faceKKT_second_moment_le hp c⟩

/-! ### Control 2: `FourCell` at `β = 3/2` (Sharp `M4` Equality `E[p^2] = 1/4 = (3/2) * (1/6)`) -/

theorem FourCell_support_and_moments_control :
    let μ := FourCell.mass
    let hp := FourCell.probability.1
    let one := FourCell.probability.2
    let W := FourCell.kernel
    ∃ w : List (R × Triple 4),
      let obs : Observables (Fin 4) R := ⟨degree μ W, price μ w, W 0, W 0, fun _ => False⟩
      let mk : PosSupp w → Mark (Fin 4) := fun t => ⟨.ordinary, t.1.1, t.1.2.1, t.1.2.2⟩
      FaceKKT μ one W (3 / 2) (AdmissibleZero μ W (3 / 2)) w ∧
      Nonempty (PosSupp w) ∧ posSuppList w ≠ [] ∧
      posSuppIntegral w (fun _ => 1) = 1 / 6 ∧
      (∀ t : PosSupp w, Tight μ W (3 / 2) t.1) ∧
      PaidMarginal obs mk (vertexTestIntegral μ hp) (posSuppTestIntegral w) ∧
      PairPrices obs mk ∧
      mean μ (fun i => price μ w i * price μ w i) = 1 / 4 ∧
      mean μ (fun i => price μ w i * price μ w i) = (3 / 2 : R) * totalMarkedMass w ∧
      mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2 : R) * totalMarkedMass w := by
  let μ := FourCell.mass
  let hp := FourCell.probability.1
  let one := FourCell.probability.2
  let W := FourCell.kernel
  obtain ⟨hmax, _, w, c, hpr, hmass, _⟩ := FourControl.control
  have hmpos : 0 < totalMarkedMass w := by rw [hmass]; grind only
  obtain ⟨hne, hlist⟩ := posSupp_nonempty_of_mass_pos c hmpos
  have hE2 : mean μ (fun i => price μ w i * price μ w i) = 1 / 4 := by
    have hpt : (fun i : Fin 4 => price μ w i * price μ w i) = fun _ => (1 / 4 : R) :=
      funext fun i => by rw [hpr i]; grind only
    rw [hpt, mean_const_eq one]
  refine ⟨w, c, hne, hlist, (posSuppIntegral_one c).trans hmass, posSupp_tight c,
    faceKKT_paidMarginal hp c rfl _ (fun _ => .inl ⟨rfl, rfl, rfl⟩),
    faceKKT_pairPrices hmax.1.1 c rfl _ (fun _ => .inl ⟨rfl, rfl, rfl⟩),
    hE2, by rw [hE2, hmass]; grind only, faceKKT_second_moment_le hp c⟩

/-! ### Control 3: Strict-Interior `β = 35/24 < 3/2` Non-Calibrated Finite Positive-Mass `FaceKKT` Witness

4-cell graphon on `{0=H, 1=J, 2=L, 3=I}` with:
- `μ = (1/3, 1/3, 1/6, 1/6)`,
- `W(0,1)=1, W(0,2)=1/4, W(0,3)=1, W(1,2)=1, W(3,3)=3/4`, all other entries `0`,
- `β = 35/24 < 3/2` (and even `35/24 < 1463877/1000000`),
- Degrees: `d_0 = 13/24 = D`, `d_1 = 1/2 = t`, `d_2 = 5/12 = m`, `d_3 = 11/24`
  (strict interior order `m < d_3 < t < D`),
- Marked table `w = cyclic [(7/72, (0,1,2)), (1/24, (0,3,3))]`, total mass `s = 5/36 > 0`,
- Prices: `p_0 = 5/12`, `p_1 = 7/24`, `p_2 = 7/12 = q`, `p_3 = 1/2` (strict interior `1/2 < q < 1`),
- Genuine ` FaceKKT` on `AdmissibleZero μ W (35/24)`,
- Fails all-pair `Complementary` (`W 0 0 = 0` and `p_0 + p_0 = 5/6 < 1`, blocked by `k = 1`),
  hence `¬ Calibrated`,
- Fails `MarkLaws.tight` on `(2, 2, 2) : Triple 4` (`3 * 5/12 = 5/4 < 35/24`),
- Satisfies full `VertexLaws` AND full `MarkLaws` on ALL of `PosSupp w` via `classifyMark`,
  with exact `PaidMarginal`, `PairPrices`, strict `M4` (`319/1728 < 5/24`), and explicit
  `unconditional_exterior_disjoint` at `(h=0, j=1, i=3)`. -/

namespace StrictInteriorControl

def μ (i : Fin 4) : R :=
  match i.val with
  | 0 => 1 / 3
  | 1 => 1 / 3
  | _ => 1 / 6

def W (i j : Fin 4) : R :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 => 1
  | 0, 2 | 2, 0 => 1 / 4
  | 3, 3 => 3 / 4
  | _, _ => 0

def β : R := 35 / 24

def rawMarks : List (R × Triple 4) :=
  [(7 / 72, (0, 1, 2)), (1 / 24, (0, 3, 3))]

def w : List (R × Triple 4) := cyclic rawMarks

def state : State R :=
  ⟨1 / 24, 5 / 36, 7 / 12, 1 / 24, 1 / 24, 7 / 72, 0⟩

def obs : Observables (Fin 4) R :=
  ⟨degree μ W, price μ w, W 0, W 2, fun i => i = 1⟩

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · exact (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hk).elim

private theorem fin4_val :
    (0 : Fin 4).val = 0 ∧ (1 : Fin 4).val = 1 ∧ (2 : Fin 4).val = 2 ∧ (3 : Fin 4).val = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem μ_pos (i : Fin 4) : 0 < μ i := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp only [μ, fin4_val] <;> grind only

theorem μ_one : fsum μ = 1 := by
  rw [fsum_eq_foldr]
  change μ 0 + (μ 1 + (μ 2 + (μ 3 + 0))) = 1
  simp only [μ, fin4_val]; grind only

private theorem mean4 (f : Fin 4 → R) :
    mean μ f = (1 / 3 : R) * f 0 + (1 / 3 : R) * f 1 + (1 / 6 : R) * f 2 + (1 / 6 : R) * f 3 := by
  unfold mean
  rw [fsum_eq_foldr]
  change μ 0 * f 0 + (μ 1 * f 1 + (μ 2 * f 2 + (μ 3 * f 3 + 0))) = _
  simp only [μ, fin4_val]; grind only

theorem W_symm : Symmetric W := by
  intro i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

theorem W_box : Box W := by
  intro i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [W, fin4_val] <;> constructor <;> grind only

theorem deg_vals :
    degree μ W 0 = 13 / 24 ∧ degree μ W 1 = 1 / 2 ∧
    degree μ W 2 = 5 / 12 ∧ degree μ W 3 = 11 / 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold degree; rw [mean4]; simp only [W, fin4_val]; grind only)

private theorem deg_at (i : Fin 4) :
    degree μ W i = match i.val with
      | 0 => 13 / 24 | 1 => 1 / 2 | 2 => 5 / 12 | _ => 11 / 24 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact deg_vals.1
  · exact deg_vals.2.1
  · exact deg_vals.2.2.1
  · exact deg_vals.2.2.2

theorem W_capped : Capped μ W β := by
  rintro ⟨i, j, k⟩ ⟨hij, hjk, hki⟩
  unfold slots β
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [W, fin4_val] at hij hjk hki <;>
    first
      | exact (Std.lt_irrefl hij).elim
      | exact (Std.lt_irrefl hjk).elim
      | exact (Std.lt_irrefl hki).elim
      | (simp only [deg_at, fin4_val]; grind only)

private theorem tight_012 : Tight μ W β (0, 1, 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [W, fin4_val]; grind only
  · simp only [W, fin4_val]; grind only
  · simp only [W, fin4_val]; grind only
  · unfold slots β; simp only [deg_at, fin4_val]; grind only

private theorem tight_033 : Tight μ W β (0, 3, 3) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [W, fin4_val]; grind only
  · simp only [W, fin4_val]; grind only
  · simp only [W, fin4_val]; grind only
  · unfold slots β; simp only [deg_at, fin4_val]; grind only

private theorem rawMarks_support : ∀ z ∈ rawMarks, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
  intro z hz
  simp only [rawMarks, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact ⟨by grind only, tight_012⟩
  · exact ⟨by grind only, tight_033⟩

private theorem tight_rotate {t : Triple 4} (ht : Tight μ W β t) : Tight μ W β (rotate t) := by
  have h2 := ht.2
  unfold slots at h2
  exact ⟨⟨ht.1.2.1, ht.1.2.2, ht.1.1⟩, by unfold rotate slots; grind only⟩

private theorem cyclic_supp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
  have aux : ∀ l : List (R × Triple 4),
      (∀ z ∈ l, 0 ≤ z.1 ∧ Tight μ W β z.2) →
      ∀ z ∈ cyclic l, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
    intro l hl
    induction l with
    | nil => intro z hz; simp [cyclic] at hz
    | cons a as ih =>
      intro z hz
      have ha := hl a (by simp)
      have has : ∀ y ∈ as, 0 ≤ y.1 ∧ Tight μ W β y.2 := fun y hy => hl y (by simp [hy])
      simp only [cyclic, List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | hm
      · exact ⟨by grind only, ha.2⟩
      · exact ⟨by grind only, tight_rotate ha.2⟩
      · exact ⟨by grind only, tight_rotate (tight_rotate ha.2)⟩
      · exact ih has z hm
  exact aux rawMarks rawMarks_support

theorem price_vals :
    price μ w 0 = 5 / 12 ∧ price μ w 1 = 7 / 24 ∧
    price μ w 2 = 7 / 12 ∧ price μ w 3 = 1 / 2 := by
  have hEq : ∀ i, price μ w i = price μ rawMarks i := cyclic_price μ rawMarks
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := marginal_test μ μ_pos rawMarks (fun j : Fin 4 => match j.val with | 0 => (1 : R) | _ => 0)
    rw [mean4] at hm; simp only [rawMarks, atoms, slots, List.foldr, fin4_val] at hm
    rw [hEq 0]; dsimp only [rawMarks]; grind only
  · have hm := marginal_test μ μ_pos rawMarks (fun j : Fin 4 => match j.val with | 1 => (1 : R) | _ => 0)
    rw [mean4] at hm; simp only [rawMarks, atoms, slots, List.foldr, fin4_val] at hm
    rw [hEq 1]; dsimp only [rawMarks]; grind only
  · have hm := marginal_test μ μ_pos rawMarks (fun j : Fin 4 => match j.val with | 2 => (1 : R) | _ => 0)
    rw [mean4] at hm; simp only [rawMarks, atoms, slots, List.foldr, fin4_val] at hm
    rw [hEq 2]; dsimp only [rawMarks]; grind only
  · have hm := marginal_test μ μ_pos rawMarks (fun j : Fin 4 => match j.val with | 3 => (1 : R) | _ => 0)
    rw [mean4] at hm; simp only [rawMarks, atoms, slots, List.foldr, fin4_val] at hm
    rw [hEq 3]; dsimp only [rawMarks]; grind only

private theorem price_at (i : Fin 4) :
    price μ w i = match i.val with
      | 0 => 5 / 12 | 1 => 7 / 24 | 2 => 7 / 12 | _ => 1 / 2 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact price_vals.1
  · exact price_vals.2.1
  · exact price_vals.2.2.1
  · exact price_vals.2.2.2

theorem mass_val : totalMarkedMass w = 5 / 36 := by
  dsimp only [totalMarkedMass, w, rawMarks, cyclic, atoms, rotate, List.foldr]
  grind only

private theorem blocked_pair {i j k : Fin 4}
    (hik : 0 < W i k) (hjk : 0 < W j k) (hgt : β < slots (i, j, k) (degree μ W)) :
    ¬ AdmissibleZero μ W β i j := by
  intro hadm
  have hs := single_iff.mp (admissible_single W_symm hadm)
  have hlt := hs.2.1 k hik hjk
  exact Std.not_lt_of_ge (Std.le_of_lt hlt) hgt

theorem pairSigns_admissible : PairSigns W (AdmissibleZero μ W β) (price μ w) := by
  constructor
  · intro i j hpos
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [W, fin4_val] at hpos <;>
      first | exact (Std.lt_irrefl hpos).elim | (simp only [price_at, fin4_val]; grind only)
  · intro i j hall hlt
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl
    · -- (0, 0): W = 0, blocked via k = 1
      rcases hall with hpos | hadm
      · simp only [W, fin4_val] at hpos; exact (Std.lt_irrefl hpos).elim
      · exact (blocked_pair (k := 1) (by simp only [W, fin4_val]; grind only) (by simp only [W, fin4_val]; grind only)
          (by unfold slots β; simp only [deg_at, fin4_val]; grind only) hadm).elim
    · simp only [W, fin4_val] at hlt; exact (Std.lt_irrefl hlt).elim
    · simp only [price_at, fin4_val]; grind only
    · simp only [W, fin4_val] at hlt; exact (Std.lt_irrefl hlt).elim
    · simp only [W, fin4_val] at hlt; exact (Std.lt_irrefl hlt).elim
    · -- (1, 1): W = 0, blocked via k = 0
      rcases hall with hpos | hadm
      · simp only [W, fin4_val] at hpos; exact (Std.lt_irrefl hpos).elim
      · exact (blocked_pair (k := 0) (by simp only [W, fin4_val]; grind only) (by simp only [W, fin4_val]; grind only)
          (by unfold slots β; simp only [deg_at, fin4_val]; grind only) hadm).elim
    · simp only [W, fin4_val] at hlt; exact (Std.lt_irrefl hlt).elim
    · -- (1, 3): W = 0, blocked via k = 0
      rcases hall with hpos | hadm
      · simp only [W, fin4_val] at hpos; exact (Std.lt_irrefl hpos).elim
      · exact (blocked_pair (k := 0) (by simp only [W, fin4_val]; grind only) (by simp only [W, fin4_val]; grind only)
          (by unfold slots β; simp only [deg_at, fin4_val]; grind only) hadm).elim
    · simp only [price_at, fin4_val]; grind only
    · simp only [W, fin4_val] at hlt; exact (Std.lt_irrefl hlt).elim
    · simp only [price_at, fin4_val]; grind only
    · simp only [price_at, fin4_val]; grind only
    · simp only [W, fin4_val] at hlt; exact (Std.lt_irrefl hlt).elim
    · -- (3, 1): W = 0, blocked via k = 0
      rcases hall with hpos | hadm
      · simp only [W, fin4_val] at hpos; exact (Std.lt_irrefl hpos).elim
      · exact (blocked_pair (k := 0) (by simp only [W, fin4_val]; grind only) (by simp only [W, fin4_val]; grind only)
          (by unfold slots β; simp only [deg_at, fin4_val]; grind only) hadm).elim
    · simp only [price_at, fin4_val]; grind only
    · simp only [price_at, fin4_val]; grind only

/-- Genuine ` FaceKKT` on `AdmissibleZero μ W (35/24)`. -/
theorem faceKKT : FaceKKT μ μ_one W β (AdmissibleZero μ W β) w := by
  have htot := mean_price μ μ_pos w
  refine ⟨cyclic_supp, table_support μ W β w cyclic_supp, cyclic_weight rawMarks,
    fun i => ⟨price_nonnegative μ μ_pos w (fun z hz => (cyclic_supp z hz).1) i,
      cyclic_first_price μ rawMarks i⟩,
    pairSigns_admissible, (table_test w (fun _ => 1)).symm, htot,
    paid_degree μ μ_pos W β w (fun z hz => (cyclic_supp z hz).2), ?_⟩
  intro a
  have hinputs : FaceStarInputs μ μ_one W (AdmissibleZero μ W β) w a :=
    ⟨marginal_test μ μ_pos w, W_box a, pairSigns_admissible.occupied a,
      pairSigns_admissible.nonfull a, htot⟩
  exact ⟨hinputs, face_star_filling hinputs⟩

/-- Strictly escapes all-pair `Complementary` (`¬ Calibrated`): `W 0 0 = 0 < 1`
while `p 0 + p 0 = 5/6 < 1`. -/
theorem not_complementary : ¬ Complementary W (price μ w) := by
  intro hcomp
  have h1 := (hcomp 0 0).1 (by simp only [W, fin4_val]; grind only)
  rw [price_vals.1] at h1
  grind only

theorem state_coords :
    state.β = β ∧ state.D = 13 / 24 ∧ state.t = 1 / 2 ∧ state.m = 5 / 12 ∧
    state.q = 7 / 12 ∧ state.Q = 1 / 24 ∧ state.Interior ∧ β < 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    dsimp [state, β, State.β, State.D, State.t, State.m, State.Q] <;> grind only

theorem vertexLaws : VertexLaws state obs := by
  refine ⟨state_coords.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [obs, deg_at, fin4_val, state_coords.2.1, state_coords.2.2.2.1] <;>
      constructor <;> grind only
  · intro i
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [obs, price_at, fin4_val, state_coords.2.2.2.2.1] <;>
      constructor <;> grind only
  · intro i; exact W_box 0 i
  · intro i; exact W_box 2 i
  · intro i hgt
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rfl
    · simp only [obs, deg_at, fin4_val, state_coords.2.2.1] at hgt; grind only
    · simp only [obs, deg_at, fin4_val, state_coords.2.2.1] at hgt; grind only
    · simp only [obs, deg_at, fin4_val, state_coords.2.2.1] at hgt; grind only
  · intro i heq _
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp only [obs, deg_at, fin4_val, state_coords.2.2.1] at heq; grind only
    · rfl
    · simp only [obs, deg_at, fin4_val, state_coords.2.2.1] at heq; grind only
    · simp only [obs, deg_at, fin4_val, state_coords.2.2.1] at heq; grind only

/-- Full non-vacuous strict-interior `β < 3/2` verification:
- `β = 35/24 < 3/2` and `State.Interior` (`1/2 < q = 7/12 < 1`, `m < t < D`),
- Genuine ` FaceKKT` with `totalMarkedMass w = 5/36 > 0`, while `¬ Complementary` (`¬ Calibrated`),
- `PosSupp w` is nonempty (`posSuppList w ≠ []`),
- Full `MarkLaws` (`tight`, `cap`, `support`) holds on ALL of `PosSupp w` via `classifyMark`,
- Explicit `B3` contrast: `(2, 2, 2) : Triple 4` FAILS `MarkLaws.tight` (`3m = 5/4 < 35/24`),
- Exact `PaidMarginal` and `PairPrices` on `PosSupp w`,
- Strict `M4`: `E[p^2] = 319/1728 < 5/24 = (3/2) * (5/36)`,
- Explicit `unconditional_exterior_disjoint` at `(h=0, j=1, i=3)`. -/
theorem control :
    β < 3 / 2 ∧
    state.Interior ∧
    FaceKKT μ μ_one W β (AdmissibleZero μ W β) w ∧
    ¬ Complementary W (price μ w) ∧
    0 < totalMarkedMass w ∧
    Nonempty (PosSupp w) ∧ posSuppList w ≠ [] ∧
    posSuppIntegral w (fun _ => 1) = 5 / 36 ∧
    VertexLaws state obs ∧
    (∀ t : PosSupp w, MarkLaws state obs (classifyMark state obs t.1)) ∧
    ¬ MarkLaws state obs (classifyMark state obs (2, 2, 2)) ∧
    PaidMarginal obs (fun t : PosSupp w => classifyMark state obs t.1)
      (vertexTestIntegral μ μ_pos) (posSuppTestIntegral w) ∧
    PairPrices obs (fun t : PosSupp w => classifyMark state obs t.1) ∧
    mean μ (fun i => price μ w i * price μ w i) = 319 / 1728 ∧
    mean μ (fun i => price μ w i * price μ w i) < (3 / 2 : R) * totalMarkedMass w ∧
    mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2 : R) * totalMarkedMass w ∧
    (W 0 3 * W 1 3 = 0 ∧ W 0 3 + W 1 3 ≤ 1) := by
  have hmpos : 0 < totalMarkedMass w := by rw [mass_val]; grind only
  obtain ⟨hne, hlist⟩ := posSupp_nonempty_of_mass_pos faceKKT hmpos
  have hML : ∀ t : PosSupp w, MarkLaws state obs (classifyMark state obs t.1) :=
    faceKKT_classifyMark_markLaws W_symm W_box W_capped faceKKT
      state_coords.1 rfl rfl (by rw [deg_vals.1, state_coords.2.1]) vertexLaws
  have hB3fail : ¬ MarkLaws state obs (classifyMark state obs (2, 2, 2)) := by
    intro hbad
    have ht := hbad.tight
    rw [(classifyMark_isSlotPerm state obs (2, 2, 2)).total_eq] at ht
    dsimp [slots, obs] at ht
    rw [deg_vals.2.2.1, state_coords.1] at ht
    unfold β at ht
    grind only
  have hE2 : mean μ (fun i => price μ w i * price μ w i) = 319 / 1728 := by
    rw [mean4]; simp only [price_at, fin4_val]; grind only
  have hdisj : W 0 3 * W 1 3 = 0 ∧ W 0 3 + W 1 3 ≤ 1 :=
    unconditional_exterior_disjoint W_symm W_box W_capped
      (by simp only [deg_at, fin4_val]; unfold β; grind only) (by simp only [W, fin4_val]; grind only)
  refine ⟨state_coords.2.2.2.2.2.2.2, state_coords.2.2.2.2.2.2.1, faceKKT,
    not_complementary, hmpos, hne, hlist, (posSuppIntegral_one faceKKT).trans mass_val,
    vertexLaws, hML, hB3fail,
    faceKKT_paidMarginal μ_pos faceKKT rfl (fun t => classifyMark state obs t.1)
      (fun t => classifyMark_isSlotPerm state obs t.1),
    faceKKT_pairPrices W_symm faceKKT rfl (fun t => classifyMark state obs t.1)
      (fun t => classifyMark_isSlotPerm state obs t.1),
    hE2, by rw [hE2, mass_val]; grind only, faceKKT_second_moment_le μ_pos faceKKT, hdisj⟩

end StrictInteriorControl

/-! ## Section 6. Axiom Audit on Every Public Theorem -/

set_option pp.fullNames true
set_option format.width 240


end Erdos1033.SupportIndexedMarkLawsAndMoments
