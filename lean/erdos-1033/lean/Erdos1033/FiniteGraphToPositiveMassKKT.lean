import Erdos1033.FiniteGraphToStepGraphon
import Erdos1033.FiniteStepExactAllNBridge
import Erdos1033.StepGraphonMaximizationToKKT
import Erdos1033.UnconditionalAdmissibleKKT

/-! Unconditional all-`n` front-half master theorem for Erdős Problem 1033:
composes `FiniteGraphToStepGraphon`, `FiniteStepExactAllNBridge`,
`StepGraphonMaximizationToKKT`, and `UnconditionalAdmissibleKKT` via an exact
cap-tightening lemma to pass from any finite simple graph `G` with
`4 * e(G) > n^2` and triangle degree-sum cap `β * n` to a tightened cap
`β' ≤ β`, a global `n`-cell step-graphon maximizer `W*` with `ρ(W*) ≥ ρ(W_G) > 1/2`,
a tight occupied triangle at `β'`, and a strictly positive-mass jointly
admissible KKT marked measure (`totalMarkedMass w > 0`, `mean μ p = 3 * s > 0`,
`PairSigns`, and `FaceStarLaws` at every anchor). -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
open Lean.Grind Classical

namespace Erdos1033.FiniteGraphToPositiveMassKKT

open FiniteGraphToStarLaws ExtremalKKT StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT
open EndToEndBridgeV3 (realY0)

private abbrev R := Real1033

/-! ## Section 1. Exact Cap-Tightening Lemma -/

private def allPairs (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i, ·)

private def allTriples (n : Nat) : List (Triple n) :=
  (List.finRange n).flatMap fun i => (allPairs n).map (i, ·)

private theorem mem_allPairs {n : Nat} (p : Pair n) : p ∈ allPairs n :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private theorem mem_allTriples {n : Nat} (t : Triple n) : t ∈ allTriples n :=
  List.mem_flatMap.mpr ⟨t.1, List.mem_finRange _, List.mem_map.mpr ⟨t.2, mem_allPairs _, rfl⟩⟩

private def listMax {I : Type} (f : I → R) : List I → R
  | [] => 0
  | [x] => f x
  | x :: y :: xs =>
      let m := listMax f (y :: xs)
      if f x ≤ m then m else f x

private theorem listMax_ge {I : Type} (f : I → R) :
    ∀ {l : List I} {x : I}, x ∈ l → f x ≤ listMax f l
  | [], _, hx => by cases hx
  | [a], x, hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact Std.le_refl _
  | a :: b :: xs, x, hx => by
      simp only [listMax]
      rcases List.mem_cons.mp hx with rfl | htail
      · split
        · assumption
        · exact Std.le_refl _
      · have ih := listMax_ge f htail
        split
        · exact ih
        · rename_i hnot
          have hle : listMax f (b :: xs) ≤ f a :=
            (Std.le_total (a := f a) (b := listMax f (b :: xs))).elim (fun h => (hnot h).elim) id
          exact Std.le_trans ih hle

private theorem listMax_attained {I : Type} (f : I → R) :
    ∀ {l : List I}, l ≠ [] → ∃ x ∈ l, f x = listMax f l
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, by simp, rfl⟩
  | a :: b :: xs, _ => by
      obtain ⟨y, hy, heq⟩ := listMax_attained f (List.cons_ne_nil b xs)
      simp only [listMax]
      split
      · exact ⟨y, List.mem_cons_of_mem a hy, heq⟩
      · exact ⟨a, List.mem_cons_self, rfl⟩

/-- All ordered triples `(i, j, k)` that are occupied in `W`. -/
def occupiedTriples {n : Nat} (W : Kernel n R) : List (Triple n) :=
  (allTriples n).filter fun t => decide (Occupied W t)

/-- Exact maximum occupied triangle degree-sum `max { s_t(W) : Occupied W t }`. -/
def tightenedCap {n : Nat} (μ : Fin n → R) (W : Kernel n R) : R :=
  listMax (fun t => slots t (degree μ W)) (occupiedTriples W)

theorem mem_occupiedTriples {n : Nat} {W : Kernel n R} {t : Triple n} :
    t ∈ occupiedTriples W ↔ Occupied W t := by
  simp [occupiedTriples, mem_allTriples]

theorem occupiedTriples_ne_nil {n : Nat} {W : Kernel n R} (occ : ∃ t, Occupied W t) :
    occupiedTriples W ≠ [] := by
  obtain ⟨t, ht⟩ := occ
  intro hnil
  have hmem := mem_occupiedTriples.mpr ht
  rw [hnil] at hmem
  cases hmem

theorem capped_tightenedCap {n : Nat} (μ : Fin n → R) (W : Kernel n R) :
    Capped μ W (tightenedCap μ W) := by
  intro t ht
  exact listMax_ge (fun u => slots u (degree μ W)) (mem_occupiedTriples.mpr ht)

theorem tightenedCap_attained {n : Nat} (μ : Fin n → R) {W : Kernel n R}
    (occ : ∃ t, Occupied W t) :
    ∃ t, Tight μ W (tightenedCap μ W) t := by
  obtain ⟨t, htmem, hteq⟩ :=
    listMax_attained (fun u => slots u (degree μ W)) (occupiedTriples_ne_nil occ)
  exact ⟨t, mem_occupiedTriples.mp htmem, hteq⟩

theorem tightenedCap_le_of_capped {n : Nat} {μ : Fin n → R} {W : Kernel n R} {β : R}
    (occ : ∃ t, Occupied W t) (cap : Capped μ W β) :
    tightenedCap μ W ≤ β := by
  obtain ⟨t, ht⟩ := tightenedCap_attained μ occ
  rw [← ht.2]
  exact cap t ht.1

theorem tightenedCap_eq_of_tight {n : Nat} {μ : Fin n → R} {W : Kernel n R} {β : R}
    (cap : Capped μ W β) (ht : ∃ t, Tight μ W β t) :
    tightenedCap μ W = β := by
  obtain ⟨t, htocc, htslot⟩ := ht
  apply Std.le_antisymm
  · exact tightenedCap_le_of_capped ⟨t, htocc⟩ cap
  · rw [← htslot]
    exact capped_tightenedCap μ W t htocc

theorem tightenedCap_pos {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {W : Kernel n R} (box : Box W) (occ : ∃ t, Occupied W t) :
    0 < tightenedCap μ W := by
  obtain ⟨t, ht⟩ := occ
  have deg_pos : ∀ a b : Fin n, 0 < W a b → 0 < degree μ W a := fun a b hab => by
    unfold degree mean
    exact (fsum_pos_iff fun j =>
      OrderedRing.mul_nonneg (Std.le_of_lt (hp j)) (box a j).1).mpr
      ⟨b, OrderedRing.mul_pos (hp b) hab⟩
  have h1 := deg_pos t.1 t.2.1 ht.1
  have h2 := deg_pos t.2.1 t.2.2 ht.2.1
  have h3 := deg_pos t.2.2 t.1 ht.2.2
  have hslot : 0 < slots t (degree μ W) := by unfold slots; grind only
  exact Std.lt_of_lt_of_le hslot (capped_tightenedCap μ W t ht)

theorem feasibleStep_mono {n : Nat} {μ : Fin n → R} {β₁ β₂ : R} (hβ : β₁ ≤ β₂)
    {U : Kernel n R} (hU : FeasibleStep n μ β₁ U) :
    FeasibleStep n μ β₂ U :=
  ⟨hU.1, hU.2.1, fun t occ => Std.le_trans (hU.2.2 t occ) hβ⟩

theorem cap_tightening_of_occupied {n : Nat} {μ : Fin n → R} {β : R} {W : Kernel n R}
    (best : IsMaximizer μ (FeasibleStep n μ β) W) (occ : ∃ t, Occupied W t) :
    let β' := tightenedCap μ W
    β' ≤ β ∧
    FeasibleStep n μ β' W ∧
    (∀ U, FeasibleStep n μ β' U → FeasibleStep n μ β U) ∧
    IsMaximizer μ (FeasibleStep n μ β') W ∧
    ∃ t, Tight μ W β' t := by
  let β' := tightenedCap μ W
  have hle : β' ≤ β := tightenedCap_le_of_capped occ best.1.2.2
  have hfeas : FeasibleStep n μ β' W := ⟨best.1.1, best.1.2.1, capped_tightenedCap μ W⟩
  have hsub : ∀ U, FeasibleStep n μ β' U → FeasibleStep n μ β U :=
    fun _ hU => feasibleStep_mono hle hU
  have hmax : IsMaximizer μ (FeasibleStep n μ β') W :=
    ⟨hfeas, fun U hU => best.2 U (hsub U hU)⟩
  have htight : ∃ t, Tight μ W β' t := tightenedCap_attained μ occ
  exact ⟨hle, hfeas, hsub, hmax, htight⟩

/-- Exact Cap-Tightening Lemma: any global maximizer `W` of `FeasibleStep n μ β`
with `density μ W > 1/2` automatically has an occupied triangle, and tightening
the cap to `β' := max { s_t(W) : Occupied W t }` preserves feasibility and global
maximality while forcing `0 < β' ≤ β` (so `β < realY0 → β' < realY0`) and at
least one tight occupied triangle at `β'`. -/
theorem cap_tightening_of_density_gt_half {n : Nat} {μ : Fin n → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {β : R} {W : Kernel n R}
    (best : IsMaximizer μ (FeasibleStep n μ β) W) (high : 1 / 2 < density μ W) :
    let β' := tightenedCap μ W
    0 < n ∧
    0 < β' ∧
    β' ≤ β ∧
    (β < realY0 → β' < realY0) ∧
    FeasibleStep n μ β' W ∧
    (∀ U, FeasibleStep n μ β' U → FeasibleStep n μ β U) ∧
    IsMaximizer μ (FeasibleStep n μ β') W ∧
    1 / 2 < density μ W ∧
    ∃ t, Tight μ W β' t := by
  have occ : ∃ t, Occupied W t := occupied_above_half hp one best.1.1 best.1.2.1 high
  have hn : 0 < n := by
    obtain ⟨t, _⟩ := occ
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) t.1.isLt
  have hpos : 0 < tightenedCap μ W := tightenedCap_pos hp best.1.2.1 occ
  obtain ⟨hle, hfeas, hsub, hmax, htight⟩ := cap_tightening_of_occupied best occ
  exact ⟨hn, hpos, hle, fun hlt => Std.lt_of_le_of_lt hle hlt, hfeas, hsub, hmax, high, htight⟩

/-! ## Section 2. Positive-Mass Unconditional KKT and `Calibrated` Bridge -/

/-- The empty zero mask `Z = ∅`. -/
def EmptyMask (n : Nat) : Mask n := fun _ _ => False

theorem emptyMask_compatible {n : Nat} (μ : Fin n → R) (W : Kernel n R) (β : R) :
    Compatible μ W β (EmptyMask n) :=
  ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h,
    fun _ h => .inl ⟨h.1.elim id False.elim, h.2.1.elim id False.elim, h.2.2.elim id False.elim⟩⟩

theorem faceKKT_price_mean_pos {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) (hpos : 0 < totalMarkedMass w) :
    0 < mean μ (price μ w) := by
  rw [c.balance]
  grind only

theorem faceKKT_paid_pos {n : Nat} {μ : Fin n → R} {one : fsum μ = 1}
    {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) (hβ : 0 < β) (hpos : 0 < totalMarkedMass w) :
    0 < mean μ (fun i => price μ w i * degree μ W i) := by
  rw [c.paid]
  exact OrderedRing.mul_pos hβ hpos

theorem faceKKT_complement_paid {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) :
    mean μ (fun i => mean μ (fun j => (1 - W i j) * price μ w i)) =
      3 * totalMarkedMass w - β * totalMarkedMass w :=
  complement_paid μ hp one W β w fun z hz => (c.support z hz).2

theorem faceKKT_average_row_cost {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} (sym : Symmetric W) {β : R}
    {A : Mask n} {w : List (R × Triple n)} (c : FaceKKT μ one W β A w) :
    mean μ (rowCost μ W (price μ w)) = density μ W - β * totalMarkedMass w :=
  average_row_cost μ hp W sym β w fun z hz => (c.support z hz).2

/-- Any global maximizer with `density μ W > 1/2` yields, at its tightened cap
`β' := tightenedCap μ W ≤ β`, a strictly positive-mass `FaceKKT` marked measure
for EVERY jointly admissible zero mask `A` (including `EmptyMask n` and
`AdmissibleZero μ W β'`). -/
theorem maximizer_above_half_to_positive_mass_kkt {n : Nat} {μ : Fin n → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {β : R} {W : Kernel n R}
    (best : IsMaximizer μ (FeasibleStep n μ β) W) (high : 1 / 2 < density μ W) :
    let β' := tightenedCap μ W
    0 < β' ∧
    β' ≤ β ∧
    IsMaximizer μ (FeasibleStep n μ β') W ∧
    1 / 2 < density μ W ∧
    (∃ t, Tight μ W β' t) ∧
    ∀ A : Mask n, Compatible μ W β' A →
      ∃ w : List (R × Triple n),
        FaceKKT μ one W β' A w ∧
        0 < totalMarkedMass w ∧
        mean μ (price μ w) = 3 * totalMarkedMass w ∧
        0 < mean μ (price μ w) := by
  obtain ⟨_, hpos, hle, _, _, _, hmax, _, htight⟩ :=
    cap_tightening_of_density_gt_half hp one best high
  refine ⟨hpos, hle, hmax, high, htight, fun A hA => ?_⟩
  obtain ⟨w, c, hm⟩ := (positive_mass_iff_tight hp one hmax hA).mpr htight
  exact ⟨w, c, hm, c.balance, faceKKT_price_mean_pos c hm⟩

/-- Exact characterization of when a `FaceKKT` measure upgrades to the unmasked
`ExtremalKKT.Calibrated` interface consumed by `KKTMarkedMeasureToSelectedProfile`:
precisely when blocked zero pairs `(i, j)` (`¬ Allowed W A i j`) also satisfy
`1 ≤ p i + p j`. -/
theorem faceKKT_calibrated_iff {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} (sym : Symmetric W) (box : Box W)
    {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) :
    Calibrated μ one W β w ↔
      ∀ i j, ¬ Allowed W A i j → 1 ≤ price μ w i + price μ w j := by
  constructor
  · intro cal i j hblk
    have hle0 : ¬ (0 < W i j) := fun hp0 => hblk (.inl hp0)
    have hlt1 : W i j < 1 := by
      have hlo := (box i j).1
      grind only
    exact (cal.2.2.2.1 i j).1 hlt1
  · intro hblk
    have comp : Complementary W (price μ w) := fun i j =>
      ⟨fun hlt => (Classical.em (Allowed W A i j)).elim
          (fun hallow => c.signs.nonfull i j hallow hlt)
          (fun hnot => hblk i j hnot),
        fun hpos => c.signs.occupied i j hpos⟩
    have hrow := faceKKT_average_row_cost hp sym c
    refine ⟨c.table,
      fun i => ⟨(c.prices i).1, price_as_table μ w i⟩,
      c.total,
      comp,
      fun i j lo hi => c.signs.fractional lo hi,
      c.balance,
      c.paid,
      faceKKT_complement_paid hp c,
      hrow,
      fun hd => by rw [hrow, hd],
      fun a => ?_⟩
    have inp := anchored_inputs μ hp one W box w comp a
    exact ⟨inp, MasterGlue.s2_star_filling inp⟩

/-- Equivalent anchor-wise formulation of `faceKKT_calibrated_iff`: `Calibrated`
holds if and only if the unmasked `MasterGlue.StarLaws` hold at every anchor `a`. -/
theorem faceKKT_calibrated_iff_all_starLaws {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n R} (sym : Symmetric W) (box : Box W)
    {β : R} {A : Mask n} {w : List (R × Triple n)}
    (c : FaceKKT μ one W β A w) :
    Calibrated μ one W β w ↔
      ∀ a, MasterGlue.StarLaws (anchorStar μ one W w a) (degree μ W a)
        (rowCost μ W (price μ w) a) (totalMarkedMass w) := by
  rw [faceKKT_calibrated_iff hp sym box c]
  constructor
  · intro h a
    exact (imported_star_iff (c.anchors a).1).mpr (h a)
  · intro h a i hblk
    exact (imported_star_iff (c.anchors a).1).mp (h a) i hblk

/-- Under either classical qualification from `StepGraphonMaximizationToKKT`
(`DormantSlack` or `FreeDegreeLift`) at the tightened cap `β'`, any global
maximizer with `density μ W > 1/2` admits a full unmasked `ExtremalKKT.Calibrated`
marked measure with strictly positive total mass (covering both nonfull and
completely saturated kernels). -/
theorem calibrated_positive_mass_if_qualified {n : Nat} {μ : Fin n → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {β : R} {W : Kernel n R}
    (best : IsMaximizer μ (FeasibleStep n μ β) W) (high : 1 / 2 < density μ W)
    (qual : DormantSlack μ W (tightenedCap μ W) ∨ FreeDegreeLift μ W) :
    ∃ w : List (R × Triple n),
      Calibrated μ one W (tightenedCap μ W) w ∧ 0 < totalMarkedMass w := by
  let β' := tightenedCap μ W
  obtain ⟨_, _, hmax', _, _, hall⟩ :=
    maximizer_above_half_to_positive_mass_kkt hp one best high
  by_cases hnf : ∃ i j, W i j < 1
  · obtain ⟨i, j, hlt⟩ := hnf
    obtain ⟨w, cal⟩ := qual.elim
      (fun hs => calibrated_of_dormant_slack hp one hmax' hs)
      (fun hl => calibrated_of_free_degree_lift hp one hmax' hl)
    have hsum : 1 ≤ price μ w i + price μ w j := (cal.2.2.2.1 i j).1 hlt
    have hv : ∃ k, 0 < price μ w k := by
      by_cases hi : 0 < price μ w i
      · exact ⟨i, hi⟩
      · exact ⟨j, by grind only⟩
    obtain ⟨k, hk⟩ := hv
    have hpos : 0 < mean μ (price μ w) :=
      (fsum_pos_iff fun r => OrderedRing.mul_nonneg (Std.le_of_lt (hp r)) (cal.2.1 r).1).mpr
        ⟨k, OrderedRing.mul_pos (hp k) hk⟩
    have hbal : mean μ (price μ w) = 3 * totalMarkedMass w := cal.2.2.2.2.2.1
    rw [hbal] at hpos
    exact ⟨w, cal, by grind only⟩
  · obtain ⟨w, c, hm, _, _⟩ := hall (AdmissibleZero μ W β') (admissible_compatible μ W β')
    refine ⟨w, (faceKKT_calibrated_iff hp hmax'.1.1 hmax'.1.2.1 c).mpr ?_, hm⟩
    intro i j hblk
    have hge1 : 1 ≤ W i j := by
      apply Std.not_lt.mp
      intro hlt
      exact hnf ⟨i, j, hlt⟩
    have hpos : 0 < W i j := Std.lt_of_lt_of_le OrderedRing.zero_lt_one hge1
    exact (hblk (.inl hpos)).elim

/-! ## Section 3. Unconditional All-`n` Finite-Graph → Strictly Positive-Mass KKT Master Theorem -/

/-- `FiniteStepExactAllNBridge.edgeDensity` and `ExtremalKKT.density (uniform n)`
are definitionally equal. -/
theorem edgeDensity_eq_density {n : Nat} (U : Kernel n R) :
    FiniteStepExactAllNBridge.edgeDensity U =
      density (FiniteGraphToStepGraphon.uniform n) U :=
  rfl

/-- Unconditional all-`n` finite-graph to strictly positive-mass KKT master
theorem (general cap `β`). Given ANY `n ≥ 1`, ANY cap `β : Real1033`, and ANY
finite simple graph `G` with `4 * edgeCount G > n^2` and triangle degree-sum cap
`β * n`, there exist a tightened cap `β' ≤ β` and a global `n`-cell step-graphon
maximizer `W*` at `β'` with `ρ(W*) ≥ ρ(W_G) > 1/2`, a tight occupied triangle at
`β'`, and for EVERY jointly admissible zero mask `A` (including `EmptyMask n`
and `AdmissibleZero (uniform n) W* β'`), a `FaceKKT` marked measure `w` with
strictly positive total marked mass `totalMarkedMass w > 0`, exact price mass
`mean (uniform n) (price (uniform n) w) = 3 * totalMarkedMass w > 0`,
admissible-pair complementarity (`PairSigns`), and `FaceStarLaws` at every anchor. -/
theorem finite_graph_to_positive_mass_kkt {n : Nat} (hn : 0 < n) {β : R}
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    (he : 4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2)
    (cap : ∀ u v w, FiniteGraphToStepGraphon.Triangle G u v w →
      (FiniteGraphToStepGraphon.deg G u : R) +
        (FiniteGraphToStepGraphon.deg G v : R) +
        (FiniteGraphToStepGraphon.deg G w : R) ≤ β * (n : R)) :
    ∃ (β' : R) (W : Kernel n R),
      β' = tightenedCap (FiniteGraphToStepGraphon.uniform n) W ∧
      0 < β' ∧
      β' ≤ β ∧
      FiniteStepExactAllNBridge.GlobalMaximizer n β' W ∧
      1 / 2 < density (FiniteGraphToStepGraphon.uniform n) (FiniteGraphToStepGraphon.W G) ∧
      density (FiniteGraphToStepGraphon.uniform n) (FiniteGraphToStepGraphon.W G) ≤
        density (FiniteGraphToStepGraphon.uniform n) W ∧
      1 / 2 < density (FiniteGraphToStepGraphon.uniform n) W ∧
      (∃ t, Tight (FiniteGraphToStepGraphon.uniform n) W β' t) ∧
      ∀ A : Mask n, Compatible (FiniteGraphToStepGraphon.uniform n) W β' A →
        ∃ w : List (R × Triple n),
          FaceKKT (FiniteGraphToStepGraphon.uniform n)
            (FiniteGraphToStepGraphon.uniform_probability hn).2 W β' A w ∧
          0 < totalMarkedMass w ∧
          mean (FiniteGraphToStepGraphon.uniform n)
            (price (FiniteGraphToStepGraphon.uniform n) w) = 3 * totalMarkedMass w ∧
          0 < mean (FiniteGraphToStepGraphon.uniform n)
            (price (FiniteGraphToStepGraphon.uniform n) w) := by
  obtain ⟨_, hGhalf, W, best, hle, hWhalf⟩ :=
    FiniteStepExactAllNBridge.finite_graph_to_maximizer hn G he cap
  obtain ⟨hpos, hβ', hmax', _, htight, hkkt⟩ :=
    maximizer_above_half_to_positive_mass_kkt
      (FiniteStepExactAllNBridge.uniform_pos hn)
      (FiniteGraphToStepGraphon.uniform_probability hn).2
      best hWhalf
  exact ⟨tightenedCap (FiniteGraphToStepGraphon.uniform n) W, W,
    rfl, hpos, hβ', hmax', hGhalf, hle, hWhalf, htight, hkkt⟩

/-- Unpacked master theorem instantiating BOTH the maximal jointly admissible
zero mask `AdmissibleZero (uniform n) W* β'` AND the empty zero mask `EmptyMask n`,
with all KKT mass, paid-degree, row-cost, complementarity, and `FaceStarLaws`
identities exposed directly. -/
theorem finite_graph_to_maximal_admissible_positive_mass_kkt {n : Nat} (hn : 0 < n) {β : R}
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    (he : 4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2)
    (cap : ∀ u v w, FiniteGraphToStepGraphon.Triangle G u v w →
      (FiniteGraphToStepGraphon.deg G u : R) +
        (FiniteGraphToStepGraphon.deg G v : R) +
        (FiniteGraphToStepGraphon.deg G w : R) ≤ β * (n : R)) :
    let μ := FiniteGraphToStepGraphon.uniform n
    let one := (FiniteGraphToStepGraphon.uniform_probability hn).2
    ∃ (β' : R) (W : Kernel n R) (w w₀ : List (R × Triple n)),
      β' = tightenedCap μ W ∧
      0 < β' ∧
      β' ≤ β ∧
      FiniteStepExactAllNBridge.GlobalMaximizer n β' W ∧
      1 / 2 < density μ (FiniteGraphToStepGraphon.W G) ∧
      density μ (FiniteGraphToStepGraphon.W G) ≤ density μ W ∧
      1 / 2 < density μ W ∧
      (∃ t, Tight μ W β' t) ∧
      FaceKKT μ one W β' (AdmissibleZero μ W β') w ∧
      0 < totalMarkedMass w ∧
      mean μ (price μ w) = 3 * totalMarkedMass w ∧
      0 < mean μ (price μ w) ∧
      mean μ (fun i => price μ w i * degree μ W i) = β' * totalMarkedMass w ∧
      0 < mean μ (fun i => price μ w i * degree μ W i) ∧
      mean μ (rowCost μ W (price μ w)) = density μ W - β' * totalMarkedMass w ∧
      PairSigns W (AdmissibleZero μ W β') (price μ w) ∧
      (∀ a, FaceStarLaws μ one W (AdmissibleZero μ W β') w a) ∧
      FaceKKT μ one W β' (EmptyMask n) w₀ ∧
      0 < totalMarkedMass w₀ := by
  let μ := FiniteGraphToStepGraphon.uniform n
  let one := (FiniteGraphToStepGraphon.uniform_probability hn).2
  obtain ⟨β', W, hdef, hpos, hβ', hmax, hGhalf, hle, hWhalf, htight, hall⟩ :=
    finite_graph_to_positive_mass_kkt hn G he cap
  obtain ⟨w, c, hm, hbal, hmp⟩ := hall (AdmissibleZero μ W β') (admissible_compatible μ W β')
  obtain ⟨w₀, c₀, hm₀, _, _⟩ := hall (EmptyMask n) (emptyMask_compatible μ W β')
  exact ⟨β', W, w, w₀, hdef, hpos, hβ', hmax, hGhalf, hle, hWhalf, htight,
    c, hm, hbal, hmp, c.paid, faceKKT_paid_pos c hpos hm,
    faceKKT_average_row_cost (FiniteStepExactAllNBridge.uniform_pos hn) hmax.1.1 c,
    c.signs, fun a => (c.anchors a).2, c₀, hm₀⟩

/-- Specialized corollary at `β < realY0`: the tightened cap satisfies
`0 < β' ≤ β < realY0 < 1.463878 < 3/2`, with all unconditional strictly
positive-mass KKT and `FaceStarLaws` conclusions intact. -/
theorem finite_graph_to_positive_mass_kkt_below_realY0 {n : Nat} (hn : 0 < n) {β : R}
    (hβ : β < realY0)
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    (he : 4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2)
    (cap : ∀ u v w, FiniteGraphToStepGraphon.Triangle G u v w →
      (FiniteGraphToStepGraphon.deg G u : R) +
        (FiniteGraphToStepGraphon.deg G v : R) +
        (FiniteGraphToStepGraphon.deg G w : R) ≤ β * (n : R)) :
    let μ := FiniteGraphToStepGraphon.uniform n
    let one := (FiniteGraphToStepGraphon.uniform_probability hn).2
    ∃ (β' : R) (W : Kernel n R),
      β' = tightenedCap μ W ∧
      0 < β' ∧
      β' ≤ β ∧
      β' < realY0 ∧
      β' < (1463878 : R) / 1000000 ∧
      β' < (3 : R) / 2 ∧
      FiniteStepExactAllNBridge.GlobalMaximizer n β' W ∧
      1 / 2 < density μ (FiniteGraphToStepGraphon.W G) ∧
      density μ (FiniteGraphToStepGraphon.W G) ≤ density μ W ∧
      1 / 2 < density μ W ∧
      (∃ t, Tight μ W β' t) ∧
      ∀ A : Mask n, Compatible μ W β' A →
        ∃ w : List (R × Triple n),
          FaceKKT μ one W β' A w ∧
          0 < totalMarkedMass w ∧
          mean μ (price μ w) = 3 * totalMarkedMass w ∧
          0 < mean μ (price μ w) := by
  obtain ⟨β', W, hdef, hpos, hleβ, hmax, hGhalf, hle, hWhalf, htight, hall⟩ :=
    finite_graph_to_positive_mass_kkt hn G he cap
  have hltY0 : β' < realY0 := Std.lt_of_le_of_lt hleβ hβ
  have hltDec : β' < (1463878 : R) / 1000000 :=
    Std.lt_trans (Std.lt_trans hltY0 Real1033.decimal_enclosure.2) (by grind only)
  have hltThreeHalves : β' < (3 : R) / 2 :=
    Std.lt_trans hltDec (by grind only)
  exact ⟨β', W, hdef, hpos, hleβ, hltY0, hltDec, hltThreeHalves,
    hmax, hGhalf, hle, hWhalf, htight, hall⟩

/-- Unconditional all-`n` reduction of Erdős Problem 1033 at `realY0` to excluding
strictly positive-mass maximal-admissible KKT global maximizers with `β' < realY0`
and `ρ(W*) > 1/2`. -/
def NoPositiveMassDenseKKT (n : Nat) (β : R) : Prop :=
  ∀ (hn : 0 < n), ¬ ∃ (W : Kernel n R) (w : List (R × Triple n)),
    FiniteStepExactAllNBridge.GlobalMaximizer n β W ∧
    1 / 2 < density (FiniteGraphToStepGraphon.uniform n) W ∧
    FaceKKT (FiniteGraphToStepGraphon.uniform n)
      (FiniteGraphToStepGraphon.uniform_probability hn).2 W β
      (AdmissibleZero (FiniteGraphToStepGraphon.uniform n) W β) w ∧
    0 < totalMarkedMass w

theorem exact_all_n_at_realY0_of_no_positive_mass_kkt
    (hno : ∀ n : Nat, 0 < n → ∀ β' : R, β' < realY0 → NoPositiveMassDenseKKT n β') :
    ∀ {n : Nat}, 0 < n → ∀ (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n),
      4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2 →
      ∃ u v w, FiniteGraphToStepGraphon.Triangle G u v w ∧
        realY0 * (n : R) ≤ (G.triDegSum u v w : R) := by
  intro n hn G he
  refine FiniteStepExactAllNBridge.exact_all_n_at_realY0 ?_ n hn G he
  intro m hm β hβ ⟨W, best, high⟩
  let μ := FiniteGraphToStepGraphon.uniform m
  let one := (FiniteGraphToStepGraphon.uniform_probability hm).2
  obtain ⟨_, hle, hmax', _, _, hall⟩ :=
    maximizer_above_half_to_positive_mass_kkt
      (FiniteStepExactAllNBridge.uniform_pos hm) one best high
  let β' := tightenedCap μ W
  have hβ' : β' < realY0 := Std.lt_of_le_of_lt hle hβ
  obtain ⟨w, c, hm', _, _⟩ := hall (AdmissibleZero μ W β') (admissible_compatible μ W β')
  exact hno m hm β' hβ' hm ⟨W, w, hmax', high, c, hm'⟩

/-! ## Section 4. Concrete Non-Vacuity Checks (`K_3` at `β = 2`, plus `n = 1` Slack Tightening) -/

private theorem uniform3_val (i : Fin 3) :
    FiniteGraphToStepGraphon.uniform 3 i = (3 : R)⁻¹ := by
  change ((3 : Nat) : R)⁻¹ = (3 : R)⁻¹
  have h3 : ((3 : Nat) : R) = 3 := by
    simp only [Semiring.natCast_succ, Semiring.natCast_zero]
    grind only
  rw [h3]

private theorem mean_uniform3 (f : Fin 3 → R) :
    mean (FiniteGraphToStepGraphon.uniform 3) f = (f 0 + f 1 + f 2) / 3 := by
  unfold mean
  change FiniteGraphToStepGraphon.uniform 3 0 * f 0 +
    (FiniteGraphToStepGraphon.uniform 3 1 * f 1 +
      (FiniteGraphToStepGraphon.uniform 3 2 * f 2 + 0)) = _
  simp only [uniform3_val, Field.div_eq_mul_inv]
  grind only

private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact (Nat.not_lt_of_ge (Nat.le_add_left 3 k) hk).elim

private theorem fin3_perm_sum (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (f : Fin 3 → R) :
    f 0 + f 1 + f 2 = f a + f b + f c := by
  rcases fin3_eq a with rfl | rfl | rfl <;>
    rcases fin3_eq b with rfl | rfl | rfl <;>
    rcases fin3_eq c with rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | exact (hbc rfl).elim | exact (hca rfl).elim | grind only

private theorem K3_missing_edge_deg_bounds {U : Kernel 3 R}
    (hU : FiniteStepExactAllNBridge.FeasibleStep 3 2 U)
    (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hz : U a b = 0) :
    degree (FiniteGraphToStepGraphon.uniform 3) U a ≤ 2 / 3 ∧
    degree (FiniteGraphToStepGraphon.uniform 3) U b ≤ 2 / 3 ∧
    degree (FiniteGraphToStepGraphon.uniform 3) U c ≤ 2 / 3 := by
  let μ := FiniteGraphToStepGraphon.uniform 3
  have dform : ∀ x, degree μ U x = (U x a + U x b + U x c) / 3 := fun x => by
    unfold degree
    rw [mean_uniform3, fin3_perm_sum a b c hab hbc hca]
  have hba : U b a = 0 := by rw [hU.1 b a, hz]
  have hda : degree μ U a ≤ 2 / 3 := by
    rw [dform a, hz]
    have h1 := (hU.2.1 a a).2
    have h2 := (hU.2.1 a c).2
    grind only
  have hdb : degree μ U b ≤ 2 / 3 := by
    rw [dform b, hba]
    have h1 := (hU.2.1 b b).2
    have h2 := (hU.2.1 b c).2
    grind only
  have hdc : degree μ U c ≤ 2 / 3 := by
    by_cases hcc : 0 < U c c
    · have hcap := hU.2.2 (c, c, c) ⟨hcc, hcc, hcc⟩
      unfold slots at hcap
      grind only
    · have hcc0 : U c c = 0 := by
        have hlo := (hU.2.1 c c).1
        grind only
      rw [dform c, hcc0]
      have h1 := (hU.2.1 c a).2
      have h2 := (hU.2.1 c b).2
      grind only
  exact ⟨hda, hdb, hdc⟩

/-- Every kernel in `FeasibleStep 3 2` has edge density at most `2/3`. -/
theorem K3_feasible_density_le {U : Kernel 3 R}
    (hU : FiniteStepExactAllNBridge.FeasibleStep 3 2 U) :
    density (FiniteGraphToStepGraphon.uniform 3) U ≤ 2 / 3 := by
  let μ := FiniteGraphToStepGraphon.uniform 3
  have hdens : density μ U = (degree μ U 0 + degree μ U 1 + degree μ U 2) / 3 :=
    mean_uniform3 (degree μ U)
  by_cases htri : Occupied U (0, 1, 2)
  · have hcap := hU.2.2 (0, 1, 2) htri
    unfold slots at hcap
    rw [hdens]
    grind only
  · have hzero : U 0 1 = 0 ∨ U 1 2 = 0 ∨ U 2 0 = 0 := by
      unfold Occupied at htri
      have h01 := (hU.2.1 0 1).1
      have h12 := (hU.2.1 1 2).1
      have h20 := (hU.2.1 2 0).1
      grind only
    rcases hzero with hz | hz | hz
    · obtain ⟨h0, h1, h2⟩ := K3_missing_edge_deg_bounds hU 0 1 2 (by decide) (by decide) (by decide) hz
      rw [hdens]; grind only
    · obtain ⟨h1, h2, h0⟩ := K3_missing_edge_deg_bounds hU 1 2 0 (by decide) (by decide) (by decide) hz
      rw [hdens]; grind only
    · obtain ⟨h2, h0, h1⟩ := K3_missing_edge_deg_bounds hU 2 0 1 (by decide) (by decide) (by decide) hz
      rw [hdens]; grind only

/-- Every global maximizer of `FeasibleStep 3 2` has density exactly `2/3` and
tightened cap exactly `β' = 2`. -/
theorem K3_every_global_maximizer_tight_at_two {U : Kernel 3 R}
    (best : FiniteStepExactAllNBridge.GlobalMaximizer 3 2 U) :
    density (FiniteGraphToStepGraphon.uniform 3) U = 2 / 3 ∧
    tightenedCap (FiniteGraphToStepGraphon.uniform 3) U = 2 := by
  let μ := FiniteGraphToStepGraphon.uniform 3
  have hK3feas : FiniteStepExactAllNBridge.FeasibleStep 3 2
      (FiniteGraphToStepGraphon.W (FiniteGraphToStepGraphon.complete 3)) :=
    FiniteStepExactAllNBridge.K3_sanity.2.1
  have hK3dens : density μ (FiniteGraphToStepGraphon.W (FiniteGraphToStepGraphon.complete 3)) = 2 / 3 :=
    FiniteStepExactAllNBridge.K3_sanity.2.2.1
  have hge : 2 / 3 ≤ density μ U := by
    rw [← hK3dens]
    exact best.2 _ hK3feas
  have hle : density μ U ≤ 2 / 3 := K3_feasible_density_le best.1
  have hdens : density μ U = 2 / 3 := Std.le_antisymm hle hge
  have hsum : degree μ U 0 + degree μ U 1 + degree μ U 2 = 2 := by
    have hm := mean_uniform3 (degree μ U)
    change density μ U = _ at hm
    rw [hdens] at hm
    grind only
  have htight : ∃ t, Tight μ U 2 t := by
    by_cases htri : Occupied U (0, 1, 2)
    · exact ⟨(0, 1, 2), htri, hsum⟩
    · have hzero : U 0 1 = 0 ∨ U 1 2 = 0 ∨ U 2 0 = 0 := by
        unfold Occupied at htri
        have h01 := (best.1.2.1 0 1).1
        have h12 := (best.1.2.1 1 2).1
        have h20 := (best.1.2.1 2 0).1
        grind only
      have from_missing : ∀ (a b c : Fin 3), a ≠ b → b ≠ c → c ≠ a → U a b = 0 →
          ∃ t, Tight μ U 2 t := fun a b c hab hbc hca hz => by
        obtain ⟨ha, hb, hc⟩ := K3_missing_edge_deg_bounds best.1 a b c hab hbc hca hz
        have hsum' : degree μ U a + degree μ U b + degree μ U c = 2 := by
          rw [← fin3_perm_sum a b c hab hbc hca (degree μ U)]
          exact hsum
        have hda : degree μ U a = 2 / 3 := by
          apply Std.le_antisymm ha
          have hbc_sum : degree μ U b + degree μ U c ≤ 4 / 3 := by grind only
          have htwo : (2 : R) - 4 / 3 = 2 / 3 := by grind only
          grind only
        have hdform : degree μ U a = (U a a + U a b + U a c) / 3 := by
          unfold degree
          rw [mean_uniform3, fin3_perm_sum a b c hab hbc hca]
        have haa : 0 < U a a := by
          have hac := (best.1.2.1 a c).2
          rw [hz] at hdform
          grind only
        refine ⟨(a, a, a), ⟨haa, haa, haa⟩, ?_⟩
        unfold slots
        grind only
      rcases hzero with hz | hz | hz
      · exact from_missing 0 1 2 (by decide) (by decide) (by decide) hz
      · exact from_missing 1 2 0 (by decide) (by decide) (by decide) hz
      · exact from_missing 2 0 1 (by decide) (by decide) (by decide) hz
  exact ⟨hdens, tightenedCap_eq_of_tight best.1.2.2 htight⟩

/-- `W (complete 3)` itself is a global maximizer of `FeasibleStep 3 2` with
`density = 2/3` and `tightenedCap = 2`. -/
theorem K3_global_maximizer :
    let W3 := FiniteGraphToStepGraphon.W (FiniteGraphToStepGraphon.complete 3)
    FiniteStepExactAllNBridge.GlobalMaximizer 3 2 W3 ∧
    density (FiniteGraphToStepGraphon.uniform 3) W3 = 2 / 3 ∧
    tightenedCap (FiniteGraphToStepGraphon.uniform 3) W3 = 2 := by
  let W3 := FiniteGraphToStepGraphon.W (FiniteGraphToStepGraphon.complete 3)
  have hfeas : FiniteStepExactAllNBridge.FeasibleStep 3 2 W3 :=
    FiniteStepExactAllNBridge.K3_sanity.2.1
  have hdens : density (FiniteGraphToStepGraphon.uniform 3) W3 = 2 / 3 :=
    FiniteStepExactAllNBridge.K3_sanity.2.2.1
  have hmax : FiniteStepExactAllNBridge.GlobalMaximizer 3 2 W3 :=
    ⟨hfeas, fun U hU => hdens ▸ K3_feasible_density_le hU⟩
  exact ⟨hmax, hdens, (K3_every_global_maximizer_tight_at_two hmax).2⟩

/-- Explicit strictly positive-mass `FaceKKT` AND full unmasked `Calibrated`
witness on `K_3` (`n = 3`, `β = 2`, `β' = 2`, `totalMarkedMass w = 1/6 > 0`,
`price = 1/2`, `mean μ p = 1/2 = 3 * (1/6) > 0`). -/
theorem K3_explicit_positive_mass_kkt :
    let G := FiniteGraphToStepGraphon.complete 3
    let μ := FiniteGraphToStepGraphon.uniform 3
    let one := (FiniteGraphToStepGraphon.uniform_probability (n := 3) (by decide)).2
    let W3 := FiniteGraphToStepGraphon.W G
    let w : List (R × Triple 3) := cyclic [((1 : R) / 6, (0, 1, 2))]
    4 * FiniteGraphToStepGraphon.edgeCount G > 3 ^ 2 ∧
    tightenedCap μ W3 = 2 ∧
    Tight μ W3 2 (0, 1, 2) ∧
    (∀ i j, ¬ AdmissibleZero μ W3 2 i j) ∧
    FaceKKT μ one W3 2 (AdmissibleZero μ W3 2) w ∧
    Calibrated μ one W3 2 w ∧
    totalMarkedMass w = 1 / 6 ∧
    0 < totalMarkedMass w ∧
    (∀ i, price μ w i = 1 / 2) ∧
    mean μ (price μ w) = 1 / 2 ∧
    0 < mean μ (price μ w) := by
  let G := FiniteGraphToStepGraphon.complete 3
  let μ := FiniteGraphToStepGraphon.uniform 3
  let one := (FiniteGraphToStepGraphon.uniform_probability (n := 3) (by decide)).2
  let hp : ∀ i : Fin 3, 0 < μ i := FiniteStepExactAllNBridge.uniform_pos (by decide)
  let W3 := FiniteGraphToStepGraphon.W G
  let v : List (R × Triple 3) := [((1 : R) / 6, (0, 1, 2))]
  let w : List (R × Triple 3) := cyclic v
  have he : 4 * FiniteGraphToStepGraphon.edgeCount G > 3 ^ 2 := by
    rw [FiniteGraphToStepGraphon.K3_check.1]
    decide
  have hW_entry : ∀ i j : Fin 3, W3 i j = if i = j then 0 else 1 := fun i j => by
    unfold W3 G FiniteGraphToStepGraphon.W FiniteGraphToStepGraphon.complete
    by_cases h : i = j <;> simp [h]
  have hdeg : ∀ i : Fin 3, degree μ W3 i = 2 / 3 := fun i => by
    unfold degree
    rw [mean_uniform3]
    match i with
    | ⟨0, _⟩ => simp [hW_entry]; grind only
    | ⟨1, _⟩ => simp [hW_entry]; grind only
    | ⟨2, _⟩ => simp [hW_entry]; grind only
  have htight012 : Tight μ W3 2 (0, 1, 2) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hW_entry]; simp; exact OrderedRing.zero_lt_one
    · rw [hW_entry]; simp; exact OrderedRing.zero_lt_one
    · rw [hW_entry]; simp; exact OrderedRing.zero_lt_one
    · unfold slots; simp only [hdeg]; grind only
  have htight120 : Tight μ W3 2 (1, 2, 0) :=
    ⟨⟨htight012.1.2.1, htight012.1.2.2, htight012.1.1⟩, by unfold slots; simp only [hdeg]; grind only⟩
  have htight201 : Tight μ W3 2 (2, 0, 1) :=
    ⟨⟨htight012.1.2.2, htight012.1.1, htight012.1.2.1⟩, by unfold slots; simp only [hdeg]; grind only⟩
  have hnoAdm : ∀ i j : Fin 3, ¬ AdmissibleZero μ W3 2 i j := by
    intro i j hadm
    have hcomp := admissible_compatible μ W3 2
    have hzero : W3 i j = 0 := hcomp.zeros i j hadm
    have hij : i = j := by
      rw [hW_entry] at hzero
      by_cases h : i = j
      · exact h
      · simp [h] at hzero
        have h01 : (0 : R) < 1 := OrderedRing.zero_lt_one
        grind only
    subst hij
    rcases hcomp.slack (i, i, i) ⟨.inr hadm, .inr hadm, .inr hadm⟩ with hocc | hlt
    · have hp0 : 0 < W3 i i := hocc.1
      rw [hzero] at hp0
      exact Std.lt_irrefl hp0
    · unfold slots at hlt
      simp only [hdeg] at hlt
      grind only
  have hsupp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W3 2 z.2 := by
    intro z hz
    simp only [w, v, cyclic, rotate, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨by grind only, htight012⟩
    · exact ⟨by grind only, htight120⟩
    · exact ⟨by grind only, htight201⟩
  have hprice_v : ∀ i : Fin 3, price μ v i = 1 / 2 := fun i => by
    unfold price marginal
    change ((1 : R) / 6 * ((if i = 0 then 1 else 0) +
      (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0)) + 0) /
      FiniteGraphToStepGraphon.uniform 3 i = 1 / 2
    rw [uniform3_val]
    rcases fin3_eq i with rfl | rfl | rfl <;>
      simp [Field.div_eq_mul_inv] <;> grind only
  have hprice : ∀ i : Fin 3, price μ w i = 1 / 2 := fun i => by
    rw [cyclic_price]
    exact hprice_v i
  have hsigns : PairSigns W3 (AdmissibleZero μ W3 2) (price μ w) :=
    ⟨fun i j _ => by simp only [hprice]; grind only,
     fun i j _ _ => by simp only [hprice]; grind only⟩
  have hmass : totalMarkedMass w = 1 / 6 := by
    change ((1 : R) / 6 / 3) * 1 + (((1 : R) / 6 / 3) * 1 + (((1 : R) / 6 / 3) * 1 + 0)) = 1 / 6
    grind only
  have hbal : mean μ (price μ w) = 3 * totalMarkedMass w := mean_price μ hp w
  have hmeanp : mean μ (price μ w) = 1 / 2 := by
    rw [hbal, hmass]
    grind only
  have hface : FaceKKT μ one W3 2 (AdmissibleZero μ W3 2) w := by
    refine ⟨hsupp, table_support μ W3 2 w hsupp, cyclic_weight v,
      fun i => ⟨price_nonnegative μ hp w (fun z hz => (hsupp z hz).1) i,
        cyclic_first_price μ v i⟩,
      hsigns, (table_test w (fun _ => 1)).symm, hbal,
      paid_degree μ hp W3 2 w (fun z hz => (hsupp z hz).2), fun a => ?_⟩
    have inp : FaceStarInputs μ one W3 (AdmissibleZero μ W3 2) w a :=
      ⟨marginal_test μ hp w, K3_global_maximizer.1.1.2.1 a, hsigns.occupied a,
        hsigns.nonfull a, hbal⟩
    exact ⟨inp, face_star_filling inp⟩
  have hcal : Calibrated μ one W3 2 w :=
    (faceKKT_calibrated_iff hp K3_global_maximizer.1.1.1 K3_global_maximizer.1.1.2.1 hface).mpr
      fun i j _ => by simp only [hprice]; grind only
  exact ⟨he, K3_global_maximizer.2.2, htight012, hnoAdm, hface, hcal,
    hmass, by rw [hmass]; grind only, hprice, hmeanp, by rw [hmeanp]; grind only⟩

/-- Direct invocation of `finite_graph_to_maximal_admissible_positive_mass_kkt`
on `K_3` (`n = 3`, `β = 2`): automatically forces `β' = 2`, `density = 2/3`,
and strictly positive KKT total mass and price mass. -/
theorem K3_master_theorem_nonvacuity :
    let μ := FiniteGraphToStepGraphon.uniform 3
    let one := (FiniteGraphToStepGraphon.uniform_probability (n := 3) (by decide)).2
    ∃ (β' : R) (W : Kernel 3 R) (w w₀ : List (R × Triple 3)),
      β' = 2 ∧
      density μ W = 2 / 3 ∧
      FiniteStepExactAllNBridge.GlobalMaximizer 3 β' W ∧
      FaceKKT μ one W β' (AdmissibleZero μ W β') w ∧
      0 < totalMarkedMass w ∧
      mean μ (price μ w) = 3 * totalMarkedMass w ∧
      0 < mean μ (price μ w) ∧
      FaceKKT μ one W β' (EmptyMask 3) w₀ ∧
      0 < totalMarkedMass w₀ := by
  let G := FiniteGraphToStepGraphon.complete 3
  have he : 4 * FiniteGraphToStepGraphon.edgeCount G > 3 ^ 2 := by
    rw [FiniteGraphToStepGraphon.K3_check.1]
    decide
  have hcap : ∀ u v w, FiniteGraphToStepGraphon.Triangle G u v w →
      (FiniteGraphToStepGraphon.deg G u : R) +
        (FiniteGraphToStepGraphon.deg G v : R) +
        (FiniteGraphToStepGraphon.deg G w : R) ≤ (2 : R) * (3 : Nat) := by
    have six : ∀ i j k : Fin 3, G.triDegSum i j k = 6 := by decide +kernel
    exact (FiniteStepExactAllNBridge.finite_cap_iff_degrees G 2).mp fun i j k _ => by
      rw [six]
      grind only
  obtain ⟨β', W, w, w₀, hdef, _, hle, hmax, _, hWge, _, _, c, hm, hbal, hmp, _, _, _, _, _, c₀, hm₀⟩ :=
    finite_graph_to_maximal_admissible_positive_mass_kkt (by decide) G he hcap
  have hfeas2 : FiniteStepExactAllNBridge.FeasibleStep 3 2 W :=
    feasibleStep_mono hle hmax.1
  have hK3dens : density (FiniteGraphToStepGraphon.uniform 3)
      (FiniteGraphToStepGraphon.W G) = 2 / 3 :=
    FiniteStepExactAllNBridge.K3_sanity.2.2.1
  have hdens : density (FiniteGraphToStepGraphon.uniform 3) W = 2 / 3 :=
    Std.le_antisymm (K3_feasible_density_le hfeas2) (hK3dens ▸ hWge)
  have hmax2 : FiniteStepExactAllNBridge.GlobalMaximizer 3 2 W :=
    ⟨hfeas2, fun U hU => hdens ▸ K3_feasible_density_le hU⟩
  have hβ2 : β' = 2 := by
    rw [hdef]
    exact (K3_every_global_maximizer_tight_at_two hmax2).2
  exact ⟨β', W, w, w₀, hβ2, hdens, hmax, c, hm, hbal, hmp, c₀, hm₀⟩

/-- Strict cap-tightening control (`n = 1`, `W = 1`, slack cap `β = 4`):
complements `UnconditionalAdmissibleKKT.MassControl.slack_full`, where no tight
triangle exists at `β = 4` (forcing zero KKT mass), by tightening `β = 4` to
`β' = 3 < 4` while preserving global maximality and producing strictly positive
KKT mass at `β' = 3`. -/
theorem slack_full_cap_tightening :
    let μ := FiniteGraphToStepGraphon.uniform 1
    let one := (FiniteGraphToStepGraphon.uniform_probability (n := 1) (by decide)).2
    let W1 : Kernel 1 R := fun _ _ => 1
    FiniteStepExactAllNBridge.GlobalMaximizer 1 4 W1 ∧
    density μ W1 = 1 ∧
    (∀ w : List (R × Triple 1), (∀ z ∈ w, Tight μ W1 4 z.2) → totalMarkedMass w = 0) ∧
    tightenedCap μ W1 = 3 ∧
    tightenedCap μ W1 < 4 ∧
    FiniteStepExactAllNBridge.GlobalMaximizer 1 3 W1 ∧
    Tight μ W1 3 (0, 0, 0) ∧
    ∃ w, FaceKKT μ one W1 3 (AdmissibleZero μ W1 3) w ∧ 0 < totalMarkedMass w := by
  let μ := FiniteGraphToStepGraphon.uniform 1
  let one := (FiniteGraphToStepGraphon.uniform_probability (n := 1) (by decide)).2
  let hp : ∀ i : Fin 1, 0 < μ i := FiniteStepExactAllNBridge.uniform_pos (by decide)
  let W1 : Kernel 1 R := fun _ _ => 1
  have hμ0 : μ 0 = 1 := by
    change ((1 : Nat) : R)⁻¹ = 1
    simp only [Semiring.natCast_succ, Semiring.natCast_zero]
    grind only
  have hmean1 : ∀ f : Fin 1 → R, mean μ f = f 0 := fun f => by
    unfold mean
    change μ 0 * f 0 + 0 = f 0
    rw [hμ0]
    grind only
  have hdeg1 : ∀ i : Fin 1, degree μ W1 i = 1 := fun i => by
    unfold degree
    rw [hmean1]
  have hdens1 : density μ W1 = 1 := by
    unfold density
    rw [hmean1, hdeg1]
  have hcap3 : Capped μ W1 3 := fun t _ => by
    unfold slots
    simp only [hdeg1]
    grind only
  have hfeas3 : FiniteStepExactAllNBridge.FeasibleStep 1 3 W1 :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨Std.le_of_lt OrderedRing.zero_lt_one, Std.le_refl _⟩, hcap3⟩
  have hfeas4 : FiniteStepExactAllNBridge.FeasibleStep 1 4 W1 :=
    feasibleStep_mono (by grind only) hfeas3
  have hmax4 : FiniteStepExactAllNBridge.GlobalMaximizer 1 4 W1 := by
    refine ⟨hfeas4, fun U hU => ?_⟩
    rw [hdens1]
    unfold density degree
    rw [hmean1, hmean1]
    exact (hU.2.1 0 0).2
  have hno4 : ∀ w : List (R × Triple 1), (∀ z ∈ w, Tight μ W1 4 z.2) → totalMarkedMass w = 0 := by
    intro w hw
    cases w with
    | nil => rfl
    | cons z zs =>
      have ht := (hw z (by simp)).2
      unfold slots at ht
      simp only [hdeg1] at ht
      grind only
  have htight3 : Tight μ W1 3 (0, 0, 0) :=
    ⟨⟨OrderedRing.zero_lt_one, OrderedRing.zero_lt_one, OrderedRing.zero_lt_one⟩,
      by unfold slots; simp only [hdeg1]; grind only⟩
  have hcap_eq : tightenedCap μ W1 = 3 := tightenedCap_eq_of_tight hcap3 ⟨(0, 0, 0), htight3⟩
  have hhigh : (1 : R) / 2 < density μ W1 := by rw [hdens1]; grind only
  obtain ⟨_, _, hmax', _, _, hall⟩ := maximizer_above_half_to_positive_mass_kkt hp one hmax4 hhigh
  have hmax3 : FiniteStepExactAllNBridge.GlobalMaximizer 1 3 W1 := hcap_eq ▸ hmax'
  obtain ⟨w, c, hm, _, _⟩ := hall (AdmissibleZero μ W1 (tightenedCap μ W1))
    (admissible_compatible μ W1 (tightenedCap μ W1))
  have hw3 : ∃ w, FaceKKT μ one W1 3 (AdmissibleZero μ W1 3) w ∧ 0 < totalMarkedMass w := by
    rw [hcap_eq] at c
    exact ⟨w, c, hm⟩
  exact ⟨hmax4, hdens1, hno4, hcap_eq, by rw [hcap_eq]; grind only, hmax3, htight3, hw3⟩


end Erdos1033.FiniteGraphToPositiveMassKKT
