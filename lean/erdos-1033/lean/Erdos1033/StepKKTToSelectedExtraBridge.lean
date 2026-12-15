import Erdos1033.UnconditionalAdmissibleKKT
import Erdos1033.SimplexMassMaximizerRowCost
import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws
import Erdos1033.StepKKTToMasterSelectedBridge
import Erdos1033.VariationalSelectorBridge

/-!
# Step KKT to Selected Extra Bridge

This module derives `FaceKKTSelectedExtra`, `MasterGlue.Selected`, and
`MasterGlue.pathA_exhaustion` from equal-row-cost `FaceKKT` data on
`AdmissibleZero`. It uses the finite-step maximizer, row-cost, price-ceiling,
bottom-law, and variational-selector interfaces imported above.

The construction avoids all-pair complementarity. It derives the selected
profile fields from the actual equal-row-cost and blocked-edge hypotheses,
separating unconditional consequences from the one residual high blocked-edge
condition consumed by the final assembly.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace Erdos1033.StepKKTToSelectedExtraBridge

open Lean.Grind Classical
open Erdos1033.FiniteGraphToStarLaws
open Erdos1033.ExtremalKKT
open Erdos1033.StepGraphonMaximizationToKKT
open Erdos1033.UnconditionalAdmissibleKKT
open Erdos1033.StepKKTToMasterSelectedBridge
open EndToEndBridgeV3 (realY0)

local notation "R" => Erdos1033.Real1033

/-!
================================================================================
SECTION 0: LOCAL FINITE-SUM & INTEGRAL HELPERS OVER `Real1033`
================================================================================
-/

section Helpers

variable {K : Nat}

private theorem mean_const_l (μ : Fin K → R) (one : fsum μ = 1) (c : R) :
    mean μ (fun _ => c) = c := by
  unfold mean
  rw [fsum_congr (g := fun i => c * μ i) (fun _ => by grind only), fsum_scale, one]
  grind only

private theorem mean_add_l (μ f g : Fin K → R) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => μ i * f i + μ i * g i) (fun _ => by grind only), fsum_add]

private theorem mean_sub_l (μ f g : Fin K → R) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => μ i * f i + (-1 : R) * (μ i * g i)) (fun _ => by grind only),
    fsum_add, fsum_scale]
  grind only

private theorem mean_scale_l (μ : Fin K → R) (a : R) (f : Fin K → R) :
    mean μ (fun i => a * f i) = a * mean μ f := by
  unfold mean
  rw [fsum_congr (g := fun i => a * (μ i * f i)) (fun _ => by grind only), fsum_scale]

private theorem mean_mono_l {μ f g : Fin K → R} (hp : ∀ i, 0 < μ i) (h : ∀ i, f i ≤ g i) :
    mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i))

private theorem mean_nonneg_l {μ f : Fin K → R} (hp : ∀ i, 0 < μ i) (h : ∀ i, 0 ≤ f i) :
    0 ≤ mean μ f := by
  have h0 : mean μ (fun _ => (0 : R)) ≤ mean μ f := mean_mono_l hp h
  have hz : mean μ (fun _ => (0 : R)) = 0 := by
    unfold mean; simp only [Semiring.mul_zero, fsum_const]
  rw [hz] at h0
  exact h0

private theorem mean_swap_l (μ : Fin K → R) (f : Fin K → Fin K → R) :
    mean μ (fun i => mean μ (f i)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (μ i) (fun j => μ j * f i j)).symm), fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem exists_of_mean_lt_l {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (f : Fin K → R) (c : R) (hlt : mean μ f < c) : ∃ i, f i < c := by
  apply Classical.byContradiction
  intro hno
  have hge : ∀ i, c ≤ f i := fun i => Std.not_lt.mp fun h => hno ⟨i, h⟩
  have hle := mean_mono_l hp hge
  rw [mean_const_l μ one c] at hle
  exact Std.not_lt_of_ge hle hlt

private theorem exists_of_mean_pos_l {μ f : Fin K → R} (hp : ∀ i, 0 < μ i)
    (hnn : ∀ i, 0 ≤ f i) (hpos : 0 < mean μ f) : ∃ i, 0 < f i := by
  have hnn' : ∀ i, 0 ≤ μ i * f i := fun i =>
    OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (hnn i)
  obtain ⟨i, hi⟩ := (fsum_pos_iff hnn').mp hpos
  refine ⟨i, Std.not_le.mp fun hle => ?_⟩
  have h0 := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt (hp i))
  rw [Semiring.mul_zero] at h0
  exact Std.not_lt_of_ge h0 hi

private theorem eq_zero_of_mean_eq_zero_l {μ f : Fin K → R} (hp : ∀ i, 0 < μ i)
    (hnn : ∀ i, 0 ≤ f i) (hz : mean μ f = 0) (i : Fin K) : f i = 0 := by
  apply Std.le_antisymm _ (hnn i)
  apply Std.not_lt.mp; intro hpos
  have hnn' : ∀ j, 0 ≤ μ j * f j := fun j =>
    OrderedRing.mul_nonneg (Std.le_of_lt (hp j)) (hnn j)
  have hsum_pos : 0 < mean μ f :=
    (fsum_pos_iff hnn').mpr ⟨i, OrderedRing.mul_pos (hp i) hpos⟩
  rw [hz] at hsum_pos
  exact Std.lt_irrefl hsum_pos

private theorem tripleIntegral_congr_l (m : Triple K → R) {f g : Triple K → R}
    (h : ∀ t, f t = g t) : tripleIntegral m f = tripleIntegral m g := by
  unfold tripleIntegral
  refine fsum_congr fun i => fsum_congr fun j => fsum_congr fun k => ?_
  rw [h (i, j, k)]

private theorem tripleIntegral_add_l (m f g : Triple K → R) :
    tripleIntegral m (fun t => f t + g t) = tripleIntegral m f + tripleIntegral m g := by
  unfold tripleIntegral
  have step (i j : Fin K) :
      (fsum fun k => m (i, j, k) * (f (i, j, k) + g (i, j, k))) =
      (fsum fun k => m (i, j, k) * f (i, j, k)) +
      (fsum fun k => m (i, j, k) * g (i, j, k)) := by
    rw [fsum_congr (g := fun k => m (i, j, k) * f (i, j, k) + m (i, j, k) * g (i, j, k))
      (fun _ => by grind only), fsum_add]
  rw [fsum_congr fun i => fsum_congr fun j => step i j]
  rw [fsum_congr fun i => fsum_add _ _, fsum_add]

private theorem tripleIntegral_scale_l (m : Triple K → R) (c : R) (f : Triple K → R) :
    tripleIntegral m (fun t => c * f t) = c * tripleIntegral m f := by
  unfold tripleIntegral
  have step (i j : Fin K) :
      (fsum fun k => m (i, j, k) * (c * f (i, j, k))) =
      c * (fsum fun k => m (i, j, k) * f (i, j, k)) := by
    rw [← fsum_scale]; exact fsum_congr fun _ => by grind only
  rw [fsum_congr fun i => fsum_congr fun j => step i j]
  rw [fsum_congr fun i => fsum_scale c _, fsum_scale]

private theorem tripleIntegral_mono_on_supp_l {m f g : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (h : ∀ t, 0 < m t → f t ≤ g t) :
    tripleIntegral m f ≤ tripleIntegral m g := by
  unfold tripleIntegral
  refine fsum_mono fun i => fsum_mono fun j => fsum_mono fun k => ?_
  by_cases hpos : 0 < m (i, j, k)
  · exact OrderedRing.mul_le_mul_of_nonneg_left (h (i, j, k) hpos) (hm (i, j, k))
  · have hz : m (i, j, k) = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (hm (i, j, k))
    rw [hz]; grind only

private theorem tripleIntegral_congr_on_supp_l {m f g : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (h : ∀ t, 0 < m t → f t = g t) :
    tripleIntegral m f = tripleIntegral m g :=
  Std.le_antisymm
    (tripleIntegral_mono_on_supp_l hm fun t ht => Std.le_of_eq (h t ht))
    (tripleIntegral_mono_on_supp_l hm fun t ht => Std.le_of_eq (h t ht).symm)

private theorem exists_of_tripleIntegral_pos_l {m f : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (hf : ∀ t, 0 ≤ f t) (hpos : 0 < tripleIntegral m f) :
    ∃ t, 0 < m t ∧ 0 < f t := by
  unfold tripleIntegral at hpos
  have h1 : ∀ i : Fin K, 0 ≤ fsum fun j => fsum fun k => m (i, j, k) * f (i, j, k) := fun i =>
    fsum_nonneg fun j => fsum_nonneg fun k => OrderedRing.mul_nonneg (hm _) (hf _)
  obtain ⟨i, hi⟩ := (fsum_pos_iff h1).mp hpos
  have h2 : ∀ j : Fin K, 0 ≤ fsum fun k => m (i, j, k) * f (i, j, k) := fun j =>
    fsum_nonneg fun k => OrderedRing.mul_nonneg (hm _) (hf _)
  obtain ⟨j, hj⟩ := (fsum_pos_iff h2).mp hi
  have h3 : ∀ k : Fin K, 0 ≤ m (i, j, k) * f (i, j, k) := fun k =>
    OrderedRing.mul_nonneg (hm _) (hf _)
  obtain ⟨k, hk⟩ := (fsum_pos_iff h3).mp hj
  refine ⟨(i, j, k), ?_, ?_⟩
  · apply Std.not_le.mp; intro hle
    have hz : m (i, j, k) = 0 := Std.le_antisymm hle (hm _)
    rw [hz, Semiring.zero_mul] at hk; exact Std.lt_irrefl hk
  · apply Std.not_le.mp; intro hle
    have hz : f (i, j, k) = 0 := Std.le_antisymm hle (hf _)
    rw [hz, Semiring.mul_zero] at hk; exact Std.lt_irrefl hk

private theorem tight_of_weight_pos_l {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) {t : Triple K} (ht : 0 < weightAt w t) :
    Tight μ W β t := by
  apply Classical.byContradiction; intro hnt
  have hz := (face.table t).2 hnt
  rw [hz] at ht; exact Std.lt_irrefl ht

private theorem multiplicity_nonneg_l (a : Fin K) (t : Triple K) :
    0 ≤ (multiplicity a t : R) := by
  unfold multiplicity slots
  have h1 : 0 ≤ (if a = t.1 then (1 : R) else 0) := by split <;> grind only
  have h2 : 0 ≤ (if a = t.2.1 then (1 : R) else 0) := by split <;> grind only
  have h3 : 0 ≤ (if a = t.2.2 then (1 : R) else 0) := by split <;> grind only
  change 0 ≤ (if a = t.1 then (1 : R) else 0) + (if a = t.2.1 then (1 : R) else 0) +
    (if a = t.2.2 then (1 : R) else 0)
  grind only

private theorem multiplicity_pos_iff_l (a : Fin K) (t : Triple K) :
    0 < (multiplicity a t : R) ↔ t.1 = a ∨ t.2.1 = a ∨ t.2.2 = a := by
  unfold multiplicity slots
  change 0 < (if a = t.1 then (1 : R) else 0) + (if a = t.2.1 then (1 : R) else 0) +
    (if a = t.2.2 then (1 : R) else 0) ↔ _
  by_cases h1 : a = t.1 <;> by_cases h2 : a = t.2.1 <;> by_cases h3 : a = t.2.2
  all_goals simp only [h1, h2, h3, ite_true, ite_false]
  all_goals constructor
  all_goals intro h
  all_goals first
    | exact Or.inl h1.symm
    | exact Or.inr (Or.inl h2.symm)
    | exact Or.inr (Or.inr h3.symm)
    | grind only
    | (rcases h with rfl | rfl | rfl <;> contradiction)

private theorem realY0_lt_1463878_l : realY0 < (1463878 : R) / 1000000 := by
  have h := Real1033.decimal_enclosure.2
  change realY0 < 1463877226962 / 1000000000000 at h
  grind only

private theorem realY0_le_183_div_125_l : realY0 ≤ (183 : R) / 125 := by
  have := realY0_lt_1463878_l; grind only

private theorem realY0_lt_three_halves_l : realY0 < (3 : R) / 2 := by
  have := realY0_lt_1463878_l; grind only

end Helpers

/-!
================================================================================
SECTION 1: ANCHOR RECONCILIATION, UNCONDITIONAL `botRowCost`, CHEAP-BOTTOM
ALLOWEDNESS AT EVERY MINIMUM-DEGREE CELL, AND UNCONDITIONAL `bottomRoot`
================================================================================
-/

section UnconditionalDischarges

variable {K : Nat}

/-- `StepKKTToMasterSelectedBridge.minDeg` and `ExtremalPriceCeilingAndBottomLaws.minDeg`
are equal regardless of tie-breaking between minimum-degree cells. -/
theorem minDeg_eq_extremal (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) :
    StepKKTToMasterSelectedBridge.minDeg hK μ W =
      ExtremalPriceCeilingAndBottomLaws.minDeg hK μ W :=
  Std.le_antisymm
    (argMin_le hK (degree μ W) (ExtremalPriceCeilingAndBottomLaws.botAnchor hK μ W))
    (ExtremalPriceCeilingAndBottomLaws.minDeg_le_deg hK μ W
      (StepKKTToMasterSelectedBridge.botAnchor hK μ W))

/-- `StepKKTToMasterSelectedBridge.maxDeg` and `ExtremalPriceCeilingAndBottomLaws.maxDeg`
are equal regardless of tie-breaking between maximum-degree cells. -/
theorem maxDeg_eq_extremal (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) :
    StepKKTToMasterSelectedBridge.maxDeg hK μ W =
      ExtremalPriceCeilingAndBottomLaws.maxDeg hK μ W :=
  Std.le_antisymm
    (ExtremalPriceCeilingAndBottomLaws.deg_le_maxDeg hK μ W
      (StepKKTToMasterSelectedBridge.topAnchor hK μ W))
    (le_argMax hK (degree μ W) (ExtremalPriceCeilingAndBottomLaws.topAnchor hK μ W))

/-- **Field 1 (`botRowCost`) — Discharged Unconditionally**:
Whenever all rows have equal cost `c` (supplied unconditionally on positive support by
`SimplexMassMaximizerRowCost.joint_kkt` / `HalfDensityMaximizerBridge.refresh_on_support`)
and `density μ W = 1/2`, every row — in particular `botAnchor` — has exact row cost
`1/2 - β * totalMarkedMass w`. -/
theorem equalRowCost_eq_half_sub_beta_s {μ : Fin K → R}
    (one : fsum μ = 1) {W : Kernel K R} (sym : Symmetric W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hdens : density μ W = 1 / 2) {c : R}
    (hrc : ∀ i, rowCost μ W (price μ w) i = c) :
    ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w := by
  have havg : mean μ (rowCost μ W (price μ w)) = density μ W - β * totalMarkedMass w := by
    have hmean := KKTToSection.paidRow_eq_deg_sub_rowCost μ W (price μ w)
    have hpt : ∀ i, rowCost μ W (price μ w) i =
        degree μ W i - mean μ (fun j => W i j * price μ w j) := fun i => by
      have hi := hmean i; grind only
    rw [show rowCost μ W (price μ w) =
      fun i => degree μ W i - mean μ (fun j => W i j * price μ w j) from funext hpt]
    rw [mean_sub_l]
    have hswap : mean μ (fun i => mean μ (fun j => W i j * price μ w j)) =
        mean μ (fun j => price μ w j * degree μ W j) := by
      rw [mean_swap_l]
      unfold mean
      refine fsum_congr fun j => ?_
      have hj : mean μ (fun i => W i j * price μ w j) = price μ w j * degree μ W j := by
        unfold degree mean
        rw [fsum_congr (g := fun i => price μ w j * (μ i * W j i)) (fun i => by
          dsimp only; rw [sym i j]; grind only), fsum_scale]
      dsimp only; change μ j * mean μ (fun i => W i j * price μ w j) = _; rw [hj]
    rw [hswap, face.paid]; rfl
  have hc : c = 1 / 2 - β * totalMarkedMass w := by
    rw [show rowCost μ W (price μ w) = fun _ => c from funext hrc,
      mean_const_l μ one c, hdens] at havg
    exact havg
  intro i; rw [hrc i, hc]

/-- **Cheap Half of `botBlockedCheap` — Discharged Unconditionally at EVERY Minimum-Degree Cell**:
For EVERY minimum-degree vertex `l` (`degree μ W l = minDeg`) and EVERY strictly-cheap
vertex `i` (`degree μ W i < β - minDeg - maxDeg`), `(l, i)` is unconditionally
`Allowed W (AdmissibleZero μ W β) l i`. -/
theorem cheap_allowed_at_any_minDeg (hK : 0 < K) {μ : Fin K → R} {W : Kernel K R}
    (sym : Symmetric W) (box : Box W) (β : R) {l i : Fin K}
    (hl : degree μ W l = minDeg hK μ W)
    (hcheap : degree μ W i < β - minDeg hK μ W - maxDeg hK μ W) :
    Allowed W (AdmissibleZero μ W β) l i := by
  by_cases hpos : 0 < W l i
  · exact Or.inl hpos
  · right
    have hz : W l i = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (box l i).1
    refine (admissible_iff_local sym l i).mpr ⟨hz, fun k _ _ => ?_⟩
    have hk : degree μ W k ≤ maxDeg hK μ W := le_argMax hK (degree μ W) k
    unfold slots; rw [hl]; grind only

/-- **Strict Reduction of `botBlockedCheap` on `AdmissibleZero` to High-Degree Blocked Zeros**:
At any minimum-degree cell `l`, `∀ i, ¬ Allowed W (AdmissibleZero μ W β) l i → 1 ≤ p l + p i`
is equivalent to checking ONLY vertices `i` with `t ≤ deg i`, `W l i = 0`, and
`¬ AdmissibleZero μ W β l i`. -/
theorem botBlockedCheap_iff_highBlocked (hK : 0 < K) {μ : Fin K → R} {W : Kernel K R}
    (sym : Symmetric W) (box : Box W) (β : R) (w : List (R × Triple K)) {l : Fin K}
    (hl : degree μ W l = minDeg hK μ W) :
    (∀ i, ¬ Allowed W (AdmissibleZero μ W β) l i → 1 ≤ price μ w l + price μ w i) ↔
    (∀ i, β - minDeg hK μ W - maxDeg hK μ W ≤ degree μ W i →
      W l i = 0 → ¬ AdmissibleZero μ W β l i → 1 ≤ price μ w l + price μ w i) := by
  constructor
  · intro hblk i _ hz hna
    refine hblk i fun hall => ?_
    rcases hall with hpos | ha
    · rw [hz] at hpos; exact Std.lt_irrefl hpos
    · exact hna ha
  · intro hhi i hna
    have hz : W l i = 0 :=
      Std.le_antisymm (Std.not_lt.mp fun hpos => hna (Or.inl hpos)) (box l i).1
    have hnotA : ¬ AdmissibleZero μ W β l i := fun ha => hna (Or.inr ha)
    have hge : β - minDeg hK μ W - maxDeg hK μ W ≤ degree μ W i :=
      Std.not_lt.mp fun hlt => hna (cheap_allowed_at_any_minDeg hK sym box β hl hlt)
    exact hhi i hge hz hnotA

/-- **Unconditional `bottomRoot` (`β ≤ m + 2 * D`, i.e., `t ≤ D`) on `AdmissibleZero`**:
Requires neither `botBlockedCheap`, `priceCeiling`, `equalRowCost`, nor all-pair complementarity. -/
theorem bottomRoot_unconditional_on_admissibleZero (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {w : List (R × Triple K)}
    (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2) :
    β ≤ minDeg hK μ W + 2 * maxDeg hK μ W := by
  by_cases hle : β ≤ minDeg hK μ W + 2 * maxDeg hK μ W
  · exact hle
  · exfalso
    have hlt : maxDeg hK μ W < β - minDeg hK μ W - maxDeg hK μ W := by grind only
    let a := botAnchor hK μ W
    have hm_lt : degree μ W a < 1 / 2 :=
      (faceKKT_minDeg_lt_half_lt_maxDeg hK hp one feas.2.1 face hs hdens hβ).1
    obtain ⟨j, hj⟩ := exists_of_mean_lt_l hp one (W a) 1 (by change degree μ W a < 1; grind only)
    have hcheap : degree μ W j < β - minDeg hK μ W - maxDeg hK μ W :=
      Std.lt_of_le_of_lt (le_argMax hK (degree μ W) j) hlt
    have hall : Allowed W (AdmissibleZero μ W β) a j :=
      cheap_allowed_at_any_minDeg hK feas.1 feas.2.1 β rfl hcheap
    have hge := face.signs.nonfull a j hall hj
    have hj_lt1 := faceKKT_price_lt_one hp face j
    have ha_pos : 0 < price μ w a := by grind only
    exact hle (faceKKT_bottomRoot_of_q_pos hK hp face ha_pos)

end UnconditionalDischarges

/-!
================================================================================
SECTION 2: AUTOMATIC NON-BOTTOM PRICE DOMINANCE, CASE A / CASE B BOTTOM
DICHOTOMY, AND UNIFIED AVERAGE BOTTOM PRICE `qAvg` (ZERO `priceCeiling`!)
================================================================================
-/

section BottomDichotomy

variable {K : Nat}

/-- Blocked-zero complementarity across all minimum-degree cells. -/
def AllBotBlockedCheap (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R)
    (A : Mask K) (w : List (R × Triple K)) : Prop :=
  ∀ l, degree μ W l = minDeg hK μ W →
    ∀ i, ¬ Allowed W A l i → 1 ≤ price μ w l + price μ w i

/-- On `A = AdmissibleZero`, `AllBotBlockedCheap` reduces strictly to high-degree
(`t ≤ deg i`) blocked zeros incident to minimum-degree cells. -/
def AllBotHighBlockedCheap (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R)
    (β : R) (w : List (R × Triple K)) : Prop :=
  ∀ l, degree μ W l = minDeg hK μ W →
    ∀ i, β - minDeg hK μ W - maxDeg hK μ W ≤ degree μ W i →
      W l i = 0 → ¬ AdmissibleZero μ W β l i → 1 ≤ price μ w l + price μ w i

theorem allBotBlockedCheap_of_highBlocked (hK : 0 < K) {μ : Fin K → R} {W : Kernel K R}
    (sym : Symmetric W) (box : Box W) (β : R) (w : List (R × Triple K))
    (hhi : AllBotHighBlockedCheap hK μ W β w) :
    AllBotBlockedCheap hK μ W (AdmissibleZero μ W β) w := fun l hl =>
  (botBlockedCheap_iff_highBlocked hK sym box β w hl).mpr (hhi l hl)

/-- **Strict Bottom-Price Positivity without `priceCeiling`**:
At any minimum-degree cell `l` satisfying blocked-zero complementarity, `0 < p l`. -/
theorem botPrice_pos_of_blockedCheap (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2)
    {l : Fin K} (hl : degree μ W l = minDeg hK μ W)
    (hblk : ∀ i, ¬ Allowed W A l i → 1 ≤ price μ w l + price μ w i) :
    0 < price μ w l := by
  have hm_lt : degree μ W l < 1 / 2 := by
    rw [hl]; exact (faceKKT_minDeg_lt_half_lt_maxDeg hK hp one box face hs hdens hβ).1
  obtain ⟨j, hj⟩ := exists_of_mean_lt_l hp one (W l) 1 (by change degree μ W l < 1; grind only)
  have hge : 1 ≤ price μ w l + price μ w j := by
    by_cases hall : Allowed W A l j
    · exact face.signs.nonfull l j hall hj
    · exact hblk j hall
  have hj_lt1 := faceKKT_price_lt_one hp face j
  grind only

/-- **Universal Row-Inclusion / Price-Dominance Lemma**:
If `l` is a minimum-degree cell with blocked-zero complementarity and ANY vertex `i` has
strictly larger price `p l < p i`, then `i` MUST ALSO be a minimum-degree cell AND an
exact row-twin of `l` (`∀ j, W i j = W l j`)! -/
theorem strictly_higher_price_is_minDeg_twin (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) {one : fsum μ = 1} {W : Kernel K R} (box : Box W)
    {β : R} {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    {l : Fin K} (hl : degree μ W l = minDeg hK μ W)
    (hblk : ∀ j, ¬ Allowed W A l j → 1 ≤ price μ w l + price μ w j)
    {i : Fin K} (hlt : price μ w l < price μ w i) :
    degree μ W i = minDeg hK μ W ∧ ∀ j, W i j = W l j := by
  have hle_row : ∀ j, W i j ≤ W l j := fun j => by
    by_cases hpos : 0 < W i j
    · have hocc := face.signs.occupied i j hpos
      have hfull : W l j = 1 := by
        apply Std.le_antisymm (box l j).2
        apply Std.not_lt.mp; intro hnf
        have hge : 1 ≤ price μ w l + price μ w j := by
          by_cases hall : Allowed W A l j
          · exact face.signs.nonfull l j hall hnf
          · exact hblk j hall
        grind only
      rw [hfull]; exact (box i j).2
    · have hz : W i j = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (box i j).1
      rw [hz]; exact (box l j).1
  have hdeg_le : degree μ W i ≤ minDeg hK μ W := by
    rw [← hl]; exact mean_mono_l hp hle_row
  have hdeg_eq : degree μ W i = minDeg hK μ W :=
    Std.le_antisymm hdeg_le (argMin_le hK (degree μ W) i)
  have hdiff0 : mean μ (fun j => W l j - W i j) = 0 := by
    rw [mean_sub_l]
    change degree μ W l - degree μ W i = 0
    rw [hl, hdeg_eq]; grind only
  refine ⟨hdeg_eq, fun j => ?_⟩
  have h0 := eq_zero_of_mean_eq_zero_l hp (fun u => by have := hle_row u; grind only) hdiff0 j
  grind only

/-- **Automatic Non-Bottom Price Dominance**:
Every vertex `i` with `minDeg < deg i` automatically satisfies `p i ≤ p l` at every
minimum-degree cell `l` having blocked-zero complementarity! -/
theorem price_le_minDeg_of_deg_gt (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    {l : Fin K} (hl : degree μ W l = minDeg hK μ W)
    (hblk : ∀ j, ¬ Allowed W A l j → 1 ≤ price μ w l + price μ w j)
    {i : Fin K} (hgt : minDeg hK μ W < degree μ W i) :
    price μ w i ≤ price μ w l := by
  apply Std.not_lt.mp; intro hlt
  have htwin := strictly_higher_price_is_minDeg_twin hK hp box face hl hblk hlt
  rw [htwin.1] at hgt
  exact Std.lt_irrefl hgt

/-- **Automatic `priceCeiling` whenever `botAnchor` maximizes bottom price** (in particular,
whenever the minimum-degree cell is unique OR whenever bottom cells are not all row-twins!). -/
theorem priceCeiling_of_botMaxPrice (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hblk : ∀ j, ¬ Allowed W A (botAnchor hK μ W) j →
      1 ≤ price μ w (botAnchor hK μ W) + price μ w j)
    (hbotMax : ∀ i, degree μ W i = minDeg hK μ W →
      price μ w i ≤ price μ w (botAnchor hK μ W)) :
    ∀ i, price μ w i ≤ price μ w (botAnchor hK μ W) := fun i => by
  by_cases hEq : degree μ W i = minDeg hK μ W
  · exact hbotMax i hEq
  · have hgt : minDeg hK μ W < degree μ W i :=
      Std.lt_of_le_of_ne (argMin_le hK (degree μ W) i) (Ne.symm hEq)
    exact price_le_minDeg_of_deg_gt hK hp box face rfl hblk hgt

/-- **Case A / Case B Bottom-Level Dichotomy under `AllBotBlockedCheap`**:
Either (Case A) ALL minimum-degree cells are exact row-twins in `W`, OR (Case B) ALL
minimum-degree cells have IDENTICAL price `p l = p botAnchor` AND `priceCeiling`
(`∀ i, p i ≤ p botAnchor`) holds globally! -/
theorem allBotBlockedCheap_dichotomy (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hblk : AllBotBlockedCheap hK μ W A w) :
    (∀ l₁ l₂, degree μ W l₁ = minDeg hK μ W → degree μ W l₂ = minDeg hK μ W →
      ∀ j, W l₁ j = W l₂ j) ∨
    ((∀ l, degree μ W l = minDeg hK μ W →
      price μ w l = price μ w (botAnchor hK μ W)) ∧
     (∀ i, price μ w i ≤ price μ w (botAnchor hK μ W))) := by
  by_cases hconst : ∀ l, degree μ W l = minDeg hK μ W →
      price μ w l = price μ w (botAnchor hK μ W)
  · right
    refine ⟨hconst, priceCeiling_of_botMaxPrice hK hp box face (hblk _ rfl) fun i hi =>
      Std.le_of_eq (hconst i hi)⟩
  · left
    have hex : ∃ l₀, degree μ W l₀ = minDeg hK μ W ∧
        price μ w l₀ ≠ price μ w (botAnchor hK μ W) := by
      apply Classical.byContradiction; intro hno
      exact hconst fun l hl => Classical.byContradiction fun hne => hno ⟨l, hl, hne⟩
    obtain ⟨l₀, hl₀, hne₀⟩ := hex
    let b0 := botAnchor hK μ W
    have htwin0 : ∀ j, W l₀ j = W b0 j := by
      rcases Std.lt_trichotomy (price μ w b0) (price μ w l₀) with hlt | heq | hgt
      · exact (strictly_higher_price_is_minDeg_twin hK hp box face rfl (hblk b0 rfl) hlt).2
      · exact (hne₀ heq.symm).elim
      · intro j
        exact ((strictly_higher_price_is_minDeg_twin hK hp box face hl₀ (hblk l₀ hl₀) hgt).2 j).symm
    have htwin_any : ∀ l, degree μ W l = minDeg hK μ W → ∀ j, W l j = W b0 j := fun l hl => by
      rcases Std.lt_trichotomy (price μ w l) (price μ w b0) with hlt | heq | hgt
      · intro j
        exact ((strictly_higher_price_is_minDeg_twin hK hp box face hl (hblk l hl) hlt).2 j).symm
      · rcases Std.lt_trichotomy (price μ w l) (price μ w l₀) with hlt' | heq' | hgt'
        · intro j
          have h1 := (strictly_higher_price_is_minDeg_twin hK hp box face hl (hblk l hl) hlt').2 j
          rw [← h1, htwin0 j]
        · exfalso; exact hne₀ (heq'.symm.trans heq)
        · intro j
          have h1 := (strictly_higher_price_is_minDeg_twin hK hp box face hl₀ (hblk l₀ hl₀) hgt').2 j
          rw [h1, htwin0 j]
      · exact (strictly_higher_price_is_minDeg_twin hK hp box face rfl (hblk b0 rfl) hgt).2
    intro l₁ l₂ hl₁ hl₂ j
    rw [htwin_any l₁ hl₁ j, htwin_any l₂ hl₂ j]

/-- **Universal Bottom-Price Lower & Upper Bounds (`1/2 ≤ p l < 1`) under `AllBotBlockedCheap`**:
Holds for EVERY minimum-degree cell `l` in BOTH Case A (row-twin bottom cells) AND Case B
(constant bottom price), with ZERO `priceCeiling` assumption! -/
theorem allBot_price_ge_half (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} (sym : Symmetric W) (box : Box W)
    {β : R} {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2)
    (hblk : AllBotBlockedCheap hK μ W A w) :
    ∀ l, degree μ W l = minDeg hK μ W → 1 / 2 ≤ price μ w l ∧ price μ w l < 1 := by
  have hm_lt : minDeg hK μ W < 1 / 2 :=
    (faceKKT_minDeg_lt_half_lt_maxDeg hK hp one box face hs hdens hβ).1
  rcases allBotBlockedCheap_dichotomy hK hp box face hblk with htwins | ⟨hconst, hceil⟩
  · -- Case A: all minimum-degree cells are row-twins in `W`
    let g : Fin K → R := fun i => if degree μ W i = minDeg hK μ W then price μ w i else 1
    let lmin := argMinAux K hK g
    have hlmin_le : ∀ i, g lmin ≤ g i := fun i => argMin_le hK g i
    have hlmin_lt1 : g lmin < 1 := by
      have h1 := hlmin_le (botAnchor hK μ W)
      have hlt1 := faceKKT_price_lt_one hp face (botAnchor hK μ W)
      have hbotg : g (botAnchor hK μ W) = price μ w (botAnchor hK μ W) := by
        dsimp [g]; simp only [minDeg, ite_true]
      rw [hbotg] at h1; exact Std.lt_of_le_of_lt h1 hlt1
    have hlmin_deg : degree μ W lmin = minDeg hK μ W := by
      apply Classical.byContradiction; intro hne
      have h1 : g lmin = 1 := by dsimp [g]; simp only [hne, ite_false]
      rw [h1] at hlmin_lt1; exact Std.lt_irrefl hlmin_lt1
    have hlmin_min : ∀ l, degree μ W l = minDeg hK μ W → price μ w lmin ≤ price μ w l := by
      intro l hl
      have h1 := hlmin_le l
      dsimp [g] at h1
      simp only [hlmin_deg, hl, ite_true] at h1
      exact h1
    obtain ⟨j, hj⟩ := exists_of_mean_lt_l hp one (W lmin) 1 (by
      change degree μ W lmin < 1; rw [hlmin_deg]; grind only)
    have hge_half : 1 / 2 ≤ price μ w lmin := by
      by_cases hjL : degree μ W j = minDeg hK μ W
      · have hloop : W lmin lmin < 1 := by
          have h1 : W j lmin = W lmin lmin := htwins j lmin hjL hlmin_deg lmin
          rw [sym j lmin] at h1; rw [← h1]; exact hj
        have hcomp : 1 ≤ price μ w lmin + price μ w lmin := by
          by_cases hall : Allowed W A lmin lmin
          · exact face.signs.nonfull lmin lmin hall hloop
          · exact hblk lmin hlmin_deg lmin hall
        grind only
      · have hgt : minDeg hK μ W < degree μ W j :=
          Std.lt_of_le_of_ne (argMin_le hK (degree μ W) j) (Ne.symm hjL)
        have hple := price_le_minDeg_of_deg_gt hK hp box face hlmin_deg (hblk lmin hlmin_deg) hgt
        have hcomp : 1 ≤ price μ w lmin + price μ w j := by
          by_cases hall : Allowed W A lmin j
          · exact face.signs.nonfull lmin j hall hj
          · exact hblk lmin hlmin_deg j hall
        grind only
    intro l hl
    exact ⟨Std.le_trans hge_half (hlmin_min l hl), faceKKT_price_lt_one hp face l⟩
  · -- Case B: constant bottom price + global price ceiling
    have hq := faceKKT_q_ge_half_of_botBlockedCheap hK hp one box face hs hdens hβ
      (hblk _ rfl) hceil
    intro l hl
    rw [hconst l hl]
    exact ⟨hq.1, hq.2.1⟩

/-- Total measure `μ(L)` of minimum-degree cells (`> 0`). -/
def botMeasure (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : R :=
  mean μ fun i => if degree μ W i = minDeg hK μ W then 1 else 0

/-- Unified average bottom price `qAvg := (∑_{l ∈ L} μ l * p l) / μ(L)`.
Equals `p (botAnchor)` in Case B and lies in `[p l_min, p l_max] ⊆ [1/2, 1)` in Case A,
satisfying all bottom-star and zero-`λ` identities uniformly across BOTH cases! -/
def qAvg (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (w : List (R × Triple K)) : R :=
  (mean μ fun i => if degree μ W i = minDeg hK μ W then price μ w i else 0) /
    botMeasure hK μ W

theorem botMeasure_pos (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (W : Kernel K R) :
    0 < botMeasure hK μ W := by
  unfold botMeasure mean
  have hnn : ∀ i, 0 ≤ μ i * (if degree μ W i = minDeg hK μ W then (1 : R) else 0) := fun i => by
    apply OrderedRing.mul_nonneg (Std.le_of_lt (hp i))
    split <;> grind only
  refine (fsum_pos_iff hnn).mpr ⟨botAnchor hK μ W, ?_⟩
  simp only [minDeg, ite_true]
  have := hp (botAnchor hK μ W); grind only

/-- **Unified `qAvg` Structural Laws (Simultaneously Valid in Case A AND Case B!)**:
Bundles all 7 properties needed by Section 3's unified proof of `massR = 0`. -/
theorem qAvg_laws (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} (sym : Symmetric W) (box : Box W)
    {β : R} {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2)
    (hblk : AllBotBlockedCheap hK μ W A w) :
    let q := qAvg hK μ W w
    let m := minDeg hK μ W
    1 / 2 ≤ q ∧ q < 1 ∧
    (∀ i, degree μ W i ≠ m → price μ w i ≤ q) ∧
    (mean μ fun l => if degree μ W l = m then q - price μ w l else 0) = 0 ∧
    (∀ z, (mean μ fun l => if degree μ W l = m then W z l * (q - price μ w l) else 0) = 0) ∧
    (∀ i, W (botAnchor hK μ W) i < 1 → 1 ≤ q + price μ w i) ∧
    (∀ x, (∃ l, degree μ W l = m ∧ 0 < W x l) → price μ w x + q ≤ 1) := by
  let q := qAvg hK μ W w
  let m := minDeg hK μ W
  let μL := botMeasure hK μ W
  have hμL_pos : 0 < μL := botMeasure_pos hK hp W
  have hμL_ne : μL ≠ 0 := by grind only
  have hq_mul : q * μL = mean μ (fun i => if degree μ W i = m then price μ w i else 0) :=
    Field.div_mul_cancel hμL_ne
  have hzero_lam : (mean μ fun l => if degree μ W l = m then q - price μ w l else 0) = 0 := by
    have hsplit : (fun l => if degree μ W l = m then q - price μ w l else 0) =
        (fun l => q * (if degree μ W l = m then (1 : R) else 0) -
                  (if degree μ W l = m then price μ w l else 0)) := by
      funext l; split <;> grind only
    rw [hsplit, mean_sub_l, mean_scale_l]
    change q * μL - mean μ (fun i => if degree μ W i = m then price μ w i else 0) = 0
    rw [hq_mul]; grind only
  -- Min and max prices on L
  let gmin : Fin K → R := fun i => if degree μ W i = m then price μ w i else 1
  let lmin := argMinAux K hK gmin
  have hlmin_deg : degree μ W lmin = m := by
    apply Classical.byContradiction; intro hne
    have h1 : (if degree μ W lmin = m then price μ w lmin else 1) ≤
        (if degree μ W (botAnchor hK μ W) = m then price μ w (botAnchor hK μ W) else 1) :=
      argMin_le hK gmin (botAnchor hK μ W)
    have hlt1 := faceKKT_price_lt_one hp face (botAnchor hK μ W)
    have hbt : degree μ W (botAnchor hK μ W) = m := rfl
    simp only [hne, hbt, ite_true, ite_false] at h1
    exact Std.not_lt_of_ge h1 hlt1
  have hlmin_le : ∀ l, degree μ W l = m → price μ w lmin ≤ price μ w l := fun l hl => by
    have h1 : (if degree μ W lmin = m then price μ w lmin else 1) ≤
        (if degree μ W l = m then price μ w l else 1) := argMin_le hK gmin l
    simp only [hlmin_deg, hl, ite_true] at h1; exact h1
  let gmax : Fin K → R := fun i => if degree μ W i = m then price μ w i else -1
  let lmax := argMaxAux hK gmax
  have hlmax_deg : degree μ W lmax = m := by
    apply Classical.byContradiction; intro hne
    have h1 : (if degree μ W (botAnchor hK μ W) = m then price μ w (botAnchor hK μ W) else -1) ≤
        (if degree μ W lmax = m then price μ w lmax else -1) :=
      le_argMax hK gmax (botAnchor hK μ W)
    have hnn := (face.prices (botAnchor hK μ W)).1
    have hbt : degree μ W (botAnchor hK μ W) = m := rfl
    simp only [hne, hbt, ite_true, ite_false] at h1
    grind only
  have hlmax_ge : ∀ l, degree μ W l = m → price μ w l ≤ price μ w lmax := fun l hl => by
    have h1 : (if degree μ W l = m then price μ w l else -1) ≤
        (if degree μ W lmax = m then price μ w lmax else -1) := le_argMax hK gmax l
    simp only [hlmax_deg, hl, ite_true] at h1; exact h1
  have hlmin_le_q : price μ w lmin ≤ q := by
    have h1 : price μ w lmin * μL ≤ q * μL := by
      rw [hq_mul]
      change price μ w lmin * mean μ (fun i => if degree μ W i = m then (1 : R) else 0) ≤ _
      rw [← mean_scale_l]
      refine mean_mono_l hp fun i => ?_
      by_cases hi : degree μ W i = m
      · simp only [hi, ite_true]; have := hlmin_le i hi; grind only
      · simp only [hi, ite_false]; grind only
    apply Std.not_lt.mp; intro hgt
    have := OrderedRing.mul_lt_mul_of_pos_right hgt hμL_pos
    exact Std.not_lt_of_ge h1 this
  have hq_le_lmax : q ≤ price μ w lmax := by
    have h1 : q * μL ≤ price μ w lmax * μL := by
      rw [hq_mul]
      change _ ≤ price μ w lmax * mean μ (fun i => if degree μ W i = m then (1 : R) else 0)
      rw [← mean_scale_l]
      refine mean_mono_l hp fun i => ?_
      by_cases hi : degree μ W i = m
      · simp only [hi, ite_true]; have := hlmax_ge i hi; grind only
      · simp only [hi, ite_false]; grind only
    apply Std.not_lt.mp; intro hgt
    have := OrderedRing.mul_lt_mul_of_pos_right hgt hμL_pos
    exact Std.not_lt_of_ge h1 this
  have hbotB := allBot_price_ge_half hK hp one sym box face hs hdens hβ hblk
  have hq_half : 1 / 2 ≤ q := Std.le_trans (hbotB lmin hlmin_deg).1 hlmin_le_q
  have hq_lt1 : q < 1 := Std.lt_of_le_of_lt hq_le_lmax (hbotB lmax hlmax_deg).2
  have hnonL : ∀ i, degree μ W i ≠ m → price μ w i ≤ q := fun i hne => by
    have hgt : m < degree μ W i :=
      Std.lt_of_le_of_ne (argMin_le hK (degree μ W) i) (Ne.symm hne)
    exact Std.le_trans
      (price_le_minDeg_of_deg_gt hK hp box face hlmin_deg (hblk lmin hlmin_deg) hgt) hlmin_le_q
  rcases allBotBlockedCheap_dichotomy hK hp box face hblk with htwins | ⟨hconst, _⟩
  · -- Case A: W is row-constant on L
    refine ⟨hq_half, hq_lt1, hnonL, hzero_lam, fun z => ?_, fun i hnf => ?_, fun x ⟨l, hl, hpos⟩ => ?_⟩
    · have hpt : (fun l => if degree μ W l = m then W z l * (q - price μ w l) else 0) =
          (fun l => W z (botAnchor hK μ W) *
            (if degree μ W l = m then q - price μ w l else 0)) := by
        funext l
        by_cases hl : degree μ W l = m
        · simp only [hl, ite_true]
          have hW : W z l = W z (botAnchor hK μ W) := by
            rw [sym z l, htwins l (botAnchor hK μ W) hl rfl z, sym (botAnchor hK μ W) z]
          rw [hW]
        · simp only [hl, ite_false]; grind only
      rw [hpt, mean_scale_l, hzero_lam]; grind only
    · have hnf' : W lmin i < 1 := by
        rw [htwins lmin (botAnchor hK μ W) hlmin_deg rfl i]; exact hnf
      have hcomp : 1 ≤ price μ w lmin + price μ w i := by
        by_cases hall : Allowed W A lmin i
        · exact face.signs.nonfull lmin i hall hnf'
        · exact hblk lmin hlmin_deg i hall
      grind only
    · have hpos' : 0 < W x lmax := by
        rw [sym x lmax, htwins lmax l hlmax_deg hl x, sym l x]; exact hpos
      have hocc := face.signs.occupied x lmax hpos'
      grind only
  · -- Case B: price is constant on L, hence q = price μ w (botAnchor)
    have hq_eq : q = price μ w (botAnchor hK μ W) := by
      have h1 : price μ w lmin = price μ w (botAnchor hK μ W) := hconst lmin hlmin_deg
      have h2 : price μ w lmax = price μ w (botAnchor hK μ W) := hconst lmax hlmax_deg
      exact Std.le_antisymm (h2 ▸ hq_le_lmax) (h1 ▸ hlmin_le_q)
    refine ⟨hq_half, hq_lt1, hnonL, hzero_lam, fun z => ?_, fun i hnf => ?_, fun x ⟨l, hl, hpos⟩ => ?_⟩
    · have hpt : (fun l => if degree μ W l = m then W z l * (q - price μ w l) else 0) =
          (fun _ => (0 : R)) := by
        funext l
        by_cases hl : degree μ W l = m
        · simp only [hl, ite_true]; rw [hq_eq, hconst l hl]; grind only
        · simp only [hl, ite_false]
      rw [hpt]; unfold mean; simp only [Semiring.mul_zero, fsum_const]
    · change 1 ≤ q + price μ w i; rw [hq_eq]
      by_cases hall : Allowed W A (botAnchor hK μ W) i
      · exact face.signs.nonfull (botAnchor hK μ W) i hall hnf
      · exact hblk (botAnchor hK μ W) rfl i hall
    · change price μ w x + q ≤ 1; rw [hq_eq, ← hconst l hl]
      exact face.signs.occupied x l hpos

end BottomDichotomy

/-!
================================================================================
SECTION 3: UNCONDITIONAL PROOF OF `massR = 0` (`noBottomOnly`) AND `0 < massU`
(`mixedPos`) VIA THE FINITE-STEP STRUCTURAL ARGUMENT
================================================================================
-/

section InteriorMassRElimination

variable {K : Nat}

/-- Exact top-degree paid-mass identity `mean (deg = D ? p : 0) = massU + massQ`
whenever `t < D` (every occupied tight triple has at most ONE degree-`D` vertex!). -/
theorem faceKKT_topPaid_eq_massU_add_massQ (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2)
    (htD : β - minDeg hK μ W - maxDeg hK μ W < maxDeg hK μ W) :
    mean μ (fun i => if degree μ W i = maxDeg hK μ W then price μ w i else 0) =
      massU hK μ W w + massQ hK μ W w := by
  let D := maxDeg hK μ W
  have hopp := faceKKT_opposite_unconditional hK hp one feas face hs hdens hβ
  have hnoDD : ∀ a b, degree μ W a = D → degree μ W b = D → 0 < W a b → False := by
    intro a b ha hb hpos
    have hz := highMiss_at_any_maxDeg hK hp one feas ha (by grind only) b (by rw [hb]; exact htD)
    rw [hz] at hpos; exact Std.lt_irrefl hpos
  have heq : mean μ (fun i => if degree μ W i = D then price μ w i else 0) =
      tripleIntegral (weightAt w) (fun τ => slots τ (fun i => if degree μ W i = D then 1 else 0)) := by
    have hfn : (fun i => if degree μ W i = D then price μ w i else 0) =
        (fun i => price μ w i * (if degree μ W i = D then 1 else 0)) := by
      funext i; split <;> grind only
    rw [hfn, marginal_test μ hp w _, ← table_test]
  rw [heq]
  have hpt : ∀ τ : Triple K, 0 < weightAt w τ →
      slots τ (fun i => if degree μ W i = D then (1 : R) else 0) =
        if hasTop hK μ W τ then 1 else 0 := fun τ hτ => by
    have hocc := (tight_of_weight_pos_l face hτ).1
    unfold slots hasTop
    by_cases e1 : degree μ W τ.1 = D <;>
    by_cases e2 : degree μ W τ.2.1 = D <;>
    by_cases e3 : degree μ W τ.2.2 = D
    · exfalso; exact hnoDD τ.1 τ.2.1 e1 e2 hocc.1
    · exfalso; exact hnoDD τ.1 τ.2.1 e1 e2 hocc.1
    · exfalso; exact hnoDD τ.2.2 τ.1 e3 e1 hocc.2.2
    · simp only [e1, e2, e3, ite_true, ite_false]; grind only
    · exfalso; exact hnoDD τ.2.1 τ.2.2 e2 e3 hocc.2.1
    · simp only [e1, e2, e3, ite_true, ite_false]; grind only
    · simp only [e1, e2, e3, ite_true, ite_false]; grind only
    · simp only [e1, e2, e3, ite_false]; grind only
  rw [tripleIntegral_congr_on_supp_l (fun t => (face.table t).1) hpt]
  unfold massU massQ
  rw [← tripleIntegral_add_l]
  refine tripleIntegral_congr_l (weightAt w) fun τ => ?_
  by_cases h1 : hasTop hK μ W τ <;> by_cases h2 : hasBot hK μ W τ <;>
    simp only [h1, h2, and_true, and_false, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false] <;> grind only

/-- Bottom paid neighborhood `F_bot z := ∑_{l ∈ L} μ l * W z l * p l`. -/
private def botPaidNbr (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R)
    (w : List (R × Triple K)) (z : Fin K) : R :=
  mean μ fun l => if degree μ W l = minDeg hK μ W then W z l * price μ w l else 0

private theorem botPaidNbr_bounds (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (h2m : 2 * minDeg hK μ W + maxDeg hK μ W < β) (z : Fin K) :
    0 ≤ botPaidNbr hK μ W w z ∧ botPaidNbr hK μ W w z ≤ massU hK μ W w + massR hK μ W w := by
  have hb := faceKKT_bottomPaid_eq_massU_add_massR hK hp face h2m
  refine ⟨mean_nonneg_l hp fun l => ?_, ?_⟩
  · split
    · exact OrderedRing.mul_nonneg (box z l).1 (face.prices l).1
    · grind only
  · rw [← hb]
    refine mean_mono_l hp fun l => ?_
    split
    · have h1 := OrderedRing.mul_le_mul_of_nonneg_right (box z l).2 (face.prices l).1
      grind only
    · grind only

private theorem ext_disjoint_of_tight_pair (hK : 0 < K) {μ : Fin K → R} {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {u v : Fin K} (huv : 0 < W u v)
    (hsum : degree μ W u + degree μ W v = β - minDeg hK μ W)
    {z : Fin K} (hgt : minDeg hK μ W < degree μ W z) :
    W u z + W v z ≤ 1 := by
  by_cases huz : 0 < W u z
  · by_cases hvz : 0 < W v z
    · exfalso
      have hcap := feas.2.2 (u, v, z) ⟨huv, hvz, by change 0 < W z u; rw [feas.1]; exact huz⟩
      unfold slots at hcap; grind only
    · have hz : W v z = 0 := Std.le_antisymm (Std.not_lt.mp hvz) (feas.2.1 v z).1
      have h1 := (feas.2.1 u z).2; rw [hz]; grind only
  · have hz : W u z = 0 := Std.le_antisymm (Std.not_lt.mp huz) (feas.2.1 u z).1
    have h1 := (feas.2.1 v z).2; rw [hz]; grind only

private theorem pair_pi_identity (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w)
    (hrc : ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w)
    (h2m : 2 * minDeg hK μ W + maxDeg hK μ W < β) (hp : ∀ i, 0 < μ i)
    {u v : Fin K} (hsum : degree μ W u + degree μ W v = β - minDeg hK μ W) :
    let m := minDeg hK μ W
    let D := maxDeg hK μ W
    let t := β - m - D
    let s := totalMarkedMass w
    let b := massU hK μ W w + massR hK μ W w
    let Aval := (D + t - 1) - 2 * (3 / 2 - β) * s
    mean μ (fun z => if m < degree μ W z then (1 - W u z - W v z) * price μ w z else 0) =
      botPaidNbr hK μ W w u + botPaidNbr hK μ W w v - b - Aval := by
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  let t := β - m - D
  let s := totalMarkedMass w
  let c := 1 / 2 - β * s
  let b := massU hK μ W w + massR hK μ W w
  have hpaid_row : ∀ a, mean μ (fun z => W a z * price μ w z) = degree μ W a - c := fun a => by
    have h1 := KKTToSection.paidRow_eq_deg_sub_rowCost μ W (price μ w) a
    rw [hrc a] at h1
    change mean μ (fun z => W a z * price μ w z) = degree μ W a - c
    have h2 : mean μ (fun z => W a z * price μ w z) = mean μ (fun z => price μ w z * W a z) := by
      unfold mean; exact fsum_congr fun z => by grind only
    rw [h2]; exact h1
  have hfull : mean μ (fun z => (1 - W u z - W v z) * price μ w z) =
      2 * (3 / 2 - β) * s - (D + t - 1) := by
    have hpt : (fun z => (1 - W u z - W v z) * price μ w z) =
        (fun z => (price μ w z - W u z * price μ w z) - W v z * price μ w z) := by
      funext z; grind only
    rw [hpt, mean_sub_l, mean_sub_l, hpaid_row u, hpaid_row v, face.balance]
    dsimp [t, s, c] at hsum ⊢; grind only
  have hsplit : mean μ (fun z => (1 - W u z - W v z) * price μ w z) =
      mean μ (fun z => if m < degree μ W z then (1 - W u z - W v z) * price μ w z else 0) +
      mean μ (fun z => if degree μ W z = m then (1 - W u z - W v z) * price μ w z else 0) := by
    rw [← mean_add_l]
    unfold mean; refine fsum_congr fun z => ?_
    have hge : m ≤ degree μ W z := argMin_le hK (degree μ W) z
    by_cases heq : degree μ W z = m
    · have hnot : ¬ (m < m) := Std.lt_irrefl
      simp only [heq, hnot, ite_true, ite_false]; grind only
    · have hgt : m < degree μ W z := Std.lt_of_le_of_ne hge (Ne.symm heq)
      simp only [heq, hgt, ite_true, ite_false]; grind only
  have hbot : mean μ (fun z => if degree μ W z = m then (1 - W u z - W v z) * price μ w z else 0) =
      b - botPaidNbr hK μ W w u - botPaidNbr hK μ W w v := by
    have hpt : (fun z => if degree μ W z = m then (1 - W u z - W v z) * price μ w z else 0) =
        (fun z => ((if degree μ W z = m then price μ w z else 0) -
                   (if degree μ W z = m then W u z * price μ w z else 0)) -
                  (if degree μ W z = m then W v z * price μ w z else 0)) := by
      funext z; split <;> grind only
    rw [hpt, mean_sub_l, mean_sub_l]
    have hb := faceKKT_bottomPaid_eq_massU_add_massR hK hp face h2m
    change mean μ (fun z => if degree μ W z = m then price μ w z else 0) -
      botPaidNbr hK μ W w u - botPaidNbr hK μ W w v = _
    rw [hb]
  rw [hsplit, hbot] at hfull
  dsimp [t, s, b] at hfull ⊢; grind only

private theorem pair_lam_identity (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w)
    (hrc : ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w)
    {q : R}
    (hzero_lam : (mean μ fun l => if degree μ W l = minDeg hK μ W then q - price μ w l else 0) = 0)
    (hzero_wlam : ∀ z, (mean μ fun l => if degree μ W l = minDeg hK μ W then W z l * (q - price μ w l) else 0) = 0)
    {u v : Fin K} (hsum : degree μ W u + degree μ W v = β - minDeg hK μ W) :
    let m := minDeg hK μ W
    let D := maxDeg hK μ W
    let t := β - m - D
    let s := totalMarkedMass w
    mean μ (fun z => if m < degree μ W z then (1 - W u z - W v z) * (q - price μ w z) else 0) =
      (1 - q) * (D + t - 1) - 2 * (3 / 2 - β) * s := by
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  let t := β - m - D
  let s := totalMarkedMass w
  let c := 1 / 2 - β * s
  have hlam_row : ∀ a, mean μ (fun z => W a z * (q - price μ w z)) = c - (1 - q) * degree μ W a := by
    intro a
    have hpt : (fun z => W a z * (q - price μ w z)) =
        (fun z => q * W a z - price μ w z * W a z) := by funext z; grind only
    rw [hpt, mean_sub_l, mean_scale_l, KKTToSection.paidRow_eq_deg_sub_rowCost, hrc a]
    change q * degree μ W a - (degree μ W a - c) = c - (1 - q) * degree μ W a
    grind only
  have hfull : mean μ (fun z => (1 - W u z - W v z) * (q - price μ w z)) =
      (1 - q) * (D + t - 1) - 2 * (3 / 2 - β) * s := by
    have hpt : (fun z => (1 - W u z - W v z) * (q - price μ w z)) =
        (fun z => ((q - price μ w z) - W u z * (q - price μ w z)) - W v z * (q - price μ w z)) := by
      funext z; grind only
    rw [hpt, mean_sub_l, mean_sub_l, mean_sub_l, mean_const_l μ one q,
      face.balance, hlam_row u, hlam_row v]
    dsimp [t, s, c] at hsum ⊢; grind only
  have hbot0 : mean μ (fun z => if degree μ W z = m then (1 - W u z - W v z) * (q - price μ w z) else 0) = 0 := by
    have hpt : (fun z => if degree μ W z = m then (1 - W u z - W v z) * (q - price μ w z) else 0) =
        (fun z => ((if degree μ W z = m then q - price μ w z else 0) -
                   (if degree μ W z = m then W u z * (q - price μ w z) else 0)) -
                  (if degree μ W z = m then W v z * (q - price μ w z) else 0)) := by
      funext z; split <;> grind only
    rw [hpt, mean_sub_l, mean_sub_l, hzero_lam, hzero_wlam u, hzero_wlam v]; grind only
  have hsplit : mean μ (fun z => (1 - W u z - W v z) * (q - price μ w z)) =
      mean μ (fun z => if m < degree μ W z then (1 - W u z - W v z) * (q - price μ w z) else 0) +
      mean μ (fun z => if degree μ W z = m then (1 - W u z - W v z) * (q - price μ w z) else 0) := by
    rw [← mean_add_l]
    unfold mean; refine fsum_congr fun z => ?_
    have hge : m ≤ degree μ W z := argMin_le hK (degree μ W) z
    by_cases heq : degree μ W z = m
    · have hnot : ¬ (m < m) := Std.lt_irrefl
      simp only [heq, hnot, ite_true, ite_false]; grind only
    · have hgt : m < degree μ W z := Std.lt_of_le_of_ne hge (Ne.symm heq)
      simp only [heq, hgt, ite_true, ite_false]; grind only
  rw [hsplit, hbot0] at hfull; grind only

private theorem r_triangle_extract (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w)
    (h2m : 2 * minDeg hK μ W + maxDeg hK μ W < β)
    {τ : Triple K} (hτ : 0 < weightAt w τ)
    (hnoTop : ¬ hasTop hK μ W τ) (hbot : hasBot hK μ W τ) :
    ∃ (l i j : Fin K),
      0 < W i j ∧
      degree μ W l = minDeg hK μ W ∧
      β - minDeg hK μ W - maxDeg hK μ W < degree μ W i ∧ degree μ W i < maxDeg hK μ W ∧
      β - minDeg hK μ W - maxDeg hK μ W < degree μ W j ∧ degree μ W j < maxDeg hK μ W ∧
      degree μ W i + degree μ W j = β - minDeg hK μ W ∧
      ∀ f : Fin K → R, (∀ v, 0 ≤ f v) → f i + f j ≤ slots τ f := by
  have htight := tight_of_weight_pos_l face hτ
  have hocc := htight.1
  have hsum := htight.2
  have h1le : degree μ W τ.1 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) τ.1
  have h2le : degree μ W τ.2.1 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) τ.2.1
  have h3le : degree μ W τ.2.2 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) τ.2.2
  have h1lt : degree μ W τ.1 < maxDeg hK μ W :=
    Std.lt_of_le_of_ne h1le fun e => hnoTop (Or.inl e)
  have h2lt : degree μ W τ.2.1 < maxDeg hK μ W :=
    Std.lt_of_le_of_ne h2le fun e => hnoTop (Or.inr (Or.inl e))
  have h3lt : degree μ W τ.2.2 < maxDeg hK μ W :=
    Std.lt_of_le_of_ne h3le fun e => hnoTop (Or.inr (Or.inr e))
  unfold slots at hsum
  have _ := h2m
  rcases hbot with hb1 | hb2 | hb3
  · refine ⟨τ.1, τ.2.1, τ.2.2, hocc.2.1, hb1, by grind only, h2lt, by grind only, h3lt,
      by grind only, fun f hf => by unfold slots; have := hf τ.1; grind only⟩
  · refine ⟨τ.2.1, τ.2.2, τ.1, hocc.2.2, hb2, by grind only, h3lt, by grind only, h1lt,
      by grind only, fun f hf => by unfold slots; have := hf τ.2.1; grind only⟩
  · refine ⟨τ.2.2, τ.1, τ.2.1, hocc.1, hb3, by grind only, h1lt, by grind only, h2lt,
      by grind only, fun f hf => by unfold slots; have := hf τ.2.2; grind only⟩

private theorem u_triangle_extract_sym (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} (sym : Symmetric W) {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w)
    (h2m : 2 * minDeg hK μ W + maxDeg hK μ W < β)
    (htD : β - minDeg hK μ W - maxDeg hK μ W < maxDeg hK μ W)
    {τ : Triple K} (hτ : 0 < weightAt w τ)
    (htop : hasTop hK μ W τ) (hbot : hasBot hK μ W τ) :
    ∃ (l yt yD : Fin K),
      0 < W yt yD ∧
      degree μ W l = minDeg hK μ W ∧
      degree μ W yt = β - minDeg hK μ W - maxDeg hK μ W ∧
      degree μ W yD = maxDeg hK μ W ∧
      degree μ W yt + degree μ W yD = β - minDeg hK μ W ∧
      ∀ f : Fin K → R, (∀ v, 0 ≤ f v) → f yt + f yD ≤ slots τ f := by
  have htight := tight_of_weight_pos_l face hτ
  have hocc := htight.1
  have hsum := htight.2
  have hm_lt_D : minDeg hK μ W < maxDeg hK μ W := by grind only
  unfold slots at hsum
  rcases hbot with hb1 | hb2 | hb3
  · rcases htop with ht1 | ht2 | ht3
    · exfalso; rw [hb1] at ht1; grind only
    · refine ⟨τ.1, τ.2.2, τ.2.1, by rw [sym]; exact hocc.2.1, hb1,
        by grind only, ht2, by grind only, fun f hf => by unfold slots; have := hf τ.1; grind only⟩
    · refine ⟨τ.1, τ.2.1, τ.2.2, hocc.2.1, hb1,
        by grind only, ht3, by grind only, fun f hf => by unfold slots; have := hf τ.1; grind only⟩
  · rcases htop with ht1 | ht2 | ht3
    · refine ⟨τ.2.1, τ.2.2, τ.1, hocc.2.2, hb2,
        by grind only, ht1, by grind only, fun f hf => by unfold slots; have := hf τ.2.1; grind only⟩
    · exfalso; rw [hb2] at ht2; grind only
    · refine ⟨τ.2.1, τ.1, τ.2.2, by rw [sym]; exact hocc.2.2, hb2,
        by grind only, ht3, by grind only, fun f hf => by unfold slots; have := hf τ.2.1; grind only⟩
  · rcases htop with ht1 | ht2 | ht3
    · refine ⟨τ.2.2, τ.2.1, τ.1, by rw [sym]; exact hocc.1, hb3,
        by grind only, ht1, by grind only, fun f hf => by unfold slots; have := hf τ.2.2; grind only⟩
    · refine ⟨τ.2.2, τ.1, τ.2.1, hocc.1, hb3,
        by grind only, ht2, by grind only, fun f hf => by unfold slots; have := hf τ.2.2; grind only⟩
    · exfalso; rw [hb3] at ht3; grind only

/-- **Top-Row Bottom-Payment Floor**:
At EVERY maximum-degree vertex `x` (`deg x = D`) on an interior equal-row-cost profile,
`(D - c - s) + massR - massQ ≤ botPaidNbr x`. -/
private theorem top_row_botPaid_lower (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2)
    (htD : β - minDeg hK μ W - maxDeg hK μ W < maxDeg hK μ W)
    (hrc : ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w)
    {x : Fin K} (hx : degree μ W x = maxDeg hK μ W) :
    (maxDeg hK μ W - (1 / 2 - β * totalMarkedMass w) - totalMarkedMass w) +
      massR hK μ W w - massQ hK μ W w ≤ botPaidNbr hK μ W w x := by
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  let t := β - m - D
  let c := 1 / 2 - β * totalMarkedMass w
  have hopp := faceKKT_opposite_unconditional hK hp one feas face hs hdens hβ
  have hmiss : ∀ v, t < degree μ W v → W x v = 0 := fun v hv =>
    highMiss_at_any_maxDeg hK hp one feas hx (by grind only) v hv
  have hdiff : D - c = tripleIntegral (weightAt w) (fun τ => slots τ (W x)) := by
    have h1 : mean μ (fun i => price μ w i * W x i) = D - c := by
      have hpaid := KKTToSection.paidRow_eq_deg_sub_rowCost μ W (price μ w) x
      rw [hx, hrc x] at hpaid
      exact hpaid
    rw [← h1, marginal_test μ hp w (W x), ← table_test]
  have hbotInt : botPaidNbr hK μ W w x =
      tripleIntegral (weightAt w)
        (fun τ => slots τ (fun z => if degree μ W z = m then W x z else 0)) := by
    unfold botPaidNbr
    have hfn : (fun l => if degree μ W l = m then W x l * price μ w l else 0) =
        (fun l => price μ w l * (if degree μ W l = m then W x l else 0)) := by
      funext l; split <;> grind only
    rw [hfn, marginal_test μ hp w _, ← table_test]
  have hslot_le : ∀ τ : Triple K, 0 < weightAt w τ →
      slots τ (W x) ≤
        (if hasTop hK μ W τ ∧ hasBot hK μ W τ then (1 : R) else 0) +
        (if hasTop hK μ W τ ∧ ¬ hasBot hK μ W τ then (2 : R) else 0) +
        (if ¬ hasTop hK μ W τ ∧ ¬ hasBot hK μ W τ then (1 : R) else 0) +
        slots τ (fun z => if degree μ W z = m then W x z else 0) := fun τ hτ => by
    have htight := tight_of_weight_pos_l face hτ
    have hocc := htight.1
    have hsum_eq := htight.2
    have hb1 := feas.2.1 x τ.1; have hb2 := feas.2.1 x τ.2.1; have hb3 := feas.2.1 x τ.2.2
    by_cases hT : hasTop hK μ W τ
    · by_cases hB : hasBot hK μ W τ
      · -- u-triangle: 1 bottom (deg m), 1 top (deg D → W x = 0), 1 mid (W x ≤ 1)
        simp only [hT, hB, and_true, and_false, not_true_eq_false, ite_true, ite_false]
        have hm_lt_D : m < D := by grind only
        have h1le : ∀ z : Fin K, degree μ W z = D → W x z = 0 := fun z hz =>
          hmiss z (by rw [hz]; exact htD)
        unfold slots at hsum_eq ⊢
        rcases hB with e1 | e2 | e3 <;> rcases hT with t1 | t2 | t3
        · exfalso; rw [e1] at t1; grind only
        · rw [h1le τ.2.1 t2]; simp only [e1]
          have hnn2 : 0 ≤ (if degree μ W τ.2.1 = m then W x τ.2.1 else 0) := by
            split <;> grind only
          have hnn3 : 0 ≤ (if degree μ W τ.2.2 = m then W x τ.2.2 else 0) := by
            split <;> grind only
          grind only
        · rw [h1le τ.2.2 t3]; simp only [e1]
          have hnn2 : 0 ≤ (if degree μ W τ.2.1 = m then W x τ.2.1 else 0) := by
            split <;> grind only
          have hnn3 : 0 ≤ (if degree μ W τ.2.2 = m then W x τ.2.2 else 0) := by
            split <;> grind only
          grind only
        · rw [h1le τ.1 t1]; simp only [e2]
          have hnn1 : 0 ≤ (if degree μ W τ.1 = m then W x τ.1 else 0) := by
            split <;> grind only
          have hnn3 : 0 ≤ (if degree μ W τ.2.2 = m then W x τ.2.2 else 0) := by
            split <;> grind only
          grind only
        · exfalso; rw [e2] at t2; grind only
        · rw [h1le τ.2.2 t3]; simp only [e2]
          have hnn1 : 0 ≤ (if degree μ W τ.1 = m then W x τ.1 else 0) := by
            split <;> grind only
          have hnn3 : 0 ≤ (if degree μ W τ.2.2 = m then W x τ.2.2 else 0) := by
            split <;> grind only
          grind only
        · rw [h1le τ.1 t1]; simp only [e3]
          have hnn1 : 0 ≤ (if degree μ W τ.1 = m then W x τ.1 else 0) := by
            split <;> grind only
          have hnn2 : 0 ≤ (if degree μ W τ.2.1 = m then W x τ.2.1 else 0) := by
            split <;> grind only
          grind only
        · rw [h1le τ.2.1 t2]; simp only [e3]
          have hnn1 : 0 ≤ (if degree μ W τ.1 = m then W x τ.1 else 0) := by
            split <;> grind only
          have hnn2 : 0 ≤ (if degree μ W τ.2.1 = m then W x τ.2.1 else 0) := by
            split <;> grind only
          grind only
        · exfalso; rw [e3] at t3; grind only
      · -- Q-triangle: at least 1 top (W x = 0), remaining two ≤ 2
        simp only [hT, hB, and_true, and_false, not_true_eq_false, not_false_eq_true,
          ite_true, ite_false]
        have hnn : ∀ z : Fin K, 0 ≤ (if degree μ W z = m then W x z else 0) := fun z => by
          split
          · exact (feas.2.1 x z).1
          · grind only
        have h1 := hnn τ.1; have h2 := hnn τ.2.1; have h3 := hnn τ.2.2
        unfold slots
        rcases hT with t1 | t2 | t3
        · rw [hmiss τ.1 (by rw [t1]; exact htD)]; grind only
        · rw [hmiss τ.2.1 (by rw [t2]; exact htD)]; grind only
        · rw [hmiss τ.2.2 (by rw [t3]; exact htD)]; grind only
    · by_cases hB : hasBot hK μ W τ
      · -- r-triangle: 1 bottom vertex, other two have deg > t → W x = 0!
        simp only [hT, hB, and_true, and_false, not_true_eq_false, not_false_eq_true,
          ite_false]
        have h1lt : degree μ W τ.1 < D :=
          Std.lt_of_le_of_ne (le_argMax hK (degree μ W) τ.1) fun e => hT (Or.inl e)
        have h2lt : degree μ W τ.2.1 < D :=
          Std.lt_of_le_of_ne (le_argMax hK (degree μ W) τ.2.1) fun e => hT (Or.inr (Or.inl e))
        have h3lt : degree μ W τ.2.2 < D :=
          Std.lt_of_le_of_ne (le_argMax hK (degree μ W) τ.2.2) fun e => hT (Or.inr (Or.inr e))
        unfold slots at hsum_eq ⊢
        rcases hB with e1 | e2 | e3
        · have hz2 := hmiss τ.2.1 (by dsimp [t]; grind only)
          have hz3 := hmiss τ.2.2 (by dsimp [t]; grind only)
          simp only [e1, hz2, hz3]
          have hnn2 : 0 ≤ (if degree μ W τ.2.1 = m then (0 : R) else 0) := by split <;> grind only
          have hnn3 : 0 ≤ (if degree μ W τ.2.2 = m then (0 : R) else 0) := by split <;> grind only
          grind only
        · have hz1 := hmiss τ.1 (by dsimp [t]; grind only)
          have hz3 := hmiss τ.2.2 (by dsimp [t]; grind only)
          simp only [e2, hz1, hz3]
          have hnn1 : 0 ≤ (if degree μ W τ.1 = m then (0 : R) else 0) := by split <;> grind only
          have hnn3 : 0 ≤ (if degree μ W τ.2.2 = m then (0 : R) else 0) := by split <;> grind only
          grind only
        · have hz1 := hmiss τ.1 (by dsimp [t]; grind only)
          have hz2 := hmiss τ.2.1 (by dsimp [t]; grind only)
          simp only [e3, hz1, hz2]
          have hnn1 : 0 ≤ (if degree μ W τ.1 = m then (0 : R) else 0) := by split <;> grind only
          have hnn2 : 0 ≤ (if degree μ W τ.2.1 = m then (0 : R) else 0) := by split <;> grind only
          grind only
      · -- w-triangle: at most 1 vertex visible from x (else occupied triangle exceeds β!)
        simp only [hT, hB, and_true, and_false, not_false_eq_true, ite_true, ite_false]
        have hpair_zero : ∀ (u v z : Fin K),
            0 < W u v → degree μ W u + degree μ W v + degree μ W z = β →
            degree μ W z ≠ D → W x u = 0 ∨ W x v = 0 := fun u v z huv hdeg hne => by
          by_cases hu : 0 < W x u
          · by_cases hv : 0 < W x v
            · have hcap := feas.2.2 (x, u, v) ⟨hu, huv, by rw [feas.1]; exact hv⟩
              unfold slots at hcap; rw [hx] at hcap
              have hzD : degree μ W z ≤ D := le_argMax hK (degree μ W) z
              exfalso; exact hne (Std.le_antisymm hzD (by grind only))
            · exact Or.inr (Std.le_antisymm (Std.not_lt.mp hv) (feas.2.1 x v).1)
          · exact Or.inl (Std.le_antisymm (Std.not_lt.mp hu) (feas.2.1 x u).1)
        have hne1 : degree μ W τ.1 ≠ D := fun e => hT (Or.inl e)
        have hne2 : degree μ W τ.2.1 ≠ D := fun e => hT (Or.inr (Or.inl e))
        have hne3 : degree μ W τ.2.2 ≠ D := fun e => hT (Or.inr (Or.inr e))
        have hnn : ∀ z : Fin K, 0 ≤ (if degree μ W z = m then W x z else 0) := fun z => by
          split
          · exact (feas.2.1 x z).1
          · grind only
        have hn1 := hnn τ.1; have hn2 := hnn τ.2.1; have hn3 := hnn τ.2.2
        unfold slots at hsum_eq ⊢
        have h12 := hpair_zero τ.1 τ.2.1 τ.2.2 hocc.1 hsum_eq hne3
        have h23 := hpair_zero τ.2.1 τ.2.2 τ.1 hocc.2.1 (by grind only) hne1
        have h31 := hpair_zero τ.2.2 τ.1 τ.2.1 hocc.2.2 (by grind only) hne2
        rcases h12 with h1 | h2 <;> rcases h31 with h3 | h1' <;> rcases h23 with h2' | h3'
        all_goals try rw [h1]
        all_goals try rw [h2]
        all_goals try rw [h3]
        all_goals try rw [h1']
        all_goals try rw [h2']
        all_goals try rw [h3']
        all_goals grind only
  have hbound := tripleIntegral_mono_on_supp_l (fun t => (face.table t).1) hslot_le
  rw [← hdiff] at hbound
  rw [tripleIntegral_add_l, tripleIntegral_add_l, tripleIntegral_add_l, ← hbotInt] at hbound
  have hQ2 : tripleIntegral (weightAt w)
      (fun τ => if hasTop hK μ W τ ∧ ¬ hasBot hK μ W τ then (2 : R) else 0) =
      2 * massQ hK μ W w := by
    unfold massQ
    rw [← tripleIntegral_scale_l]
    refine tripleIntegral_congr_l (weightAt w) fun τ => ?_
    split <;> grind only
  change D - c ≤ massU hK μ W w +
      tripleIntegral (weightAt w) (fun τ => if hasTop hK μ W τ ∧ ¬ hasBot hK μ W τ then (2 : R) else 0) +
      massW hK μ W w + botPaidNbr hK μ W w x at hbound
  rw [hQ2] at hbound
  have hpart := (faceKKT_mass_partition hK face).2.2.2.2
  dsimp [D, c] at hbound ⊢
  grind only

/-- **Main Section 3 theorem: unconditional `massR = 0` for finite steps**
On EVERY interior equal-row-cost `FaceKKT` profile with `density = 1/2`, `β ≤ 183/125`, and
`AllBotBlockedCheap`, bottom-only mass vanishes identically: **`massR hK μ W w = 0`**!
Requires ZERO `0 < massQ`, ZERO `priceCeiling`, and ZERO constant-bottom-price hypothesis! -/
theorem faceKKT_equalRowCost_massR_eq_zero (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w)
    (hdens : density μ W = 1 / 2) (hβ : β ≤ 183 / 125)
    (hrc : ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w)
    (hblk : AllBotBlockedCheap hK μ W A w)
    (hInt : MasterGlue.Interior (faceBotProfile hK μ one W β w)) :
    massR hK μ W w = 0 := by
  have hpart := faceKKT_mass_partition hK face
  have hr_nn : 0 ≤ massR hK μ W w := hpart.2.2.1
  apply Std.le_antisymm _ hr_nn
  apply Std.not_lt.mp; intro hr_pos
  -- Core invariants & abbreviations
  have hβ32 : β < 3 / 2 := by grind only
  have hdens_ge : 1 / 2 ≤ density μ W := Std.le_of_eq hdens.symm
  have hsep := faceKKT_minDeg_lt_half_lt_maxDeg hK hp one feas.2.1 face hs hdens_ge hβ32
  have h2m := faceKKT_twoBottom_unconditional hK hp one feas face hs hdens_ge hβ
  have hopp := faceKKT_opposite_unconditional hK hp one feas face hs hdens_ge hβ32
  have hpm := faceKKT_priceMass_unconditional hp one face hs hdens_ge hβ32
  have htD : β - minDeg hK μ W - maxDeg hK μ W < maxDeg hK μ W := hInt.2
  have hqL := qAvg_laws hK hp one feas.1 feas.2.1 face hs hdens_ge hβ32 hblk
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  let t := β - m - D
  let s := totalMarkedMass w
  let c := 1 / 2 - β * s
  let q := qAvg hK μ W w
  let ε := 3 / 2 - β
  let γ := D + t - 1
  let Aval := γ - 2 * ε * s
  let Kval := (1 - q) * γ - 2 * ε * s
  let α := D - c - s
  let u := massU hK μ W w
  let Q := massQ hK μ W w
  let r := massR hK μ W w
  let b := u + r
  let hmass := u + Q
  have hq_half : 1 / 2 ≤ q := hqL.1
  have hq_lt1 : q < 1 := hqL.2.1
  have hnonL : ∀ i, degree μ W i ≠ m → price μ w i ≤ q := hqL.2.2.1
  have hzero_lam := hqL.2.2.2.1
  have hzero_wlam := hqL.2.2.2.2.1
  have hbot_nf := hqL.2.2.2.2.2.1
  have hbot_hit := hqL.2.2.2.2.2.2
  have htopPaid : mean μ (fun i => if degree μ W i = D then price μ w i else 0) = hmass :=
    faceKKT_topPaid_eq_massU_add_massQ hK hp one feas face hs hdens_ge hβ32 htD
  -- Step 1: r-triangle pair inequalities (`b + hmass + Aval ≤ F_bot i + F_bot j` and `∑_H λ ≤ Kval`)
  have hr_pair : ∀ τ, 0 < weightAt w τ → ¬ hasTop hK μ W τ → hasBot hK μ W τ →
      b + hmass + Aval ≤ tripleIntegral (weightAt w) (fun _ => 0) +
        slots τ (botPaidNbr hK μ W w) ∧
      hmass + Aval ≤ b ∧
      mean μ (fun z => if degree μ W z = D then q - price μ w z else 0) ≤ Kval := by
    intro τ hτ hnoT hB
    obtain ⟨_, i, j, hij, _, hi_lo, _, hj_lo, _, hsum_ij, hslot_ij⟩ :=
      r_triangle_extract hK face h2m hτ hnoT hB
    have hdisj : ∀ z, m < degree μ W z → W i z + W j z ≤ 1 := fun z hz =>
      ext_disjoint_of_tight_pair hK feas hij hsum_ij hz
    have hmiss_ij : ∀ z, degree μ W z = D → W i z = 0 ∧ W j z = 0 := fun z hz =>
      ⟨by rw [feas.1]; exact highMiss_at_any_maxDeg hK hp one feas hz (by grind only) i hi_lo,
       by rw [feas.1]; exact highMiss_at_any_maxDeg hK hp one feas hz (by grind only) j hj_lo⟩
    have hpi := pair_pi_identity hK face hrc h2m hp hsum_ij
    have hpi_ge : hmass ≤
        mean μ (fun z => if m < degree μ W z then (1 - W i z - W j z) * price μ w z else 0) := by
      rw [← htopPaid]
      refine mean_mono_l hp fun z => ?_
      by_cases hzD : degree μ W z = D
      · have hgt : m < degree μ W z := by rw [hzD]; grind only
        have hm0 := hmiss_ij z hzD
        simp only [hzD, ite_true, hm0.1, hm0.2]; grind only
      · simp only [hzD, ite_false]
        split
        · rename_i hgt
          exact OrderedRing.mul_nonneg (by have := hdisj z hgt; grind only) (face.prices z).1
        · grind only
    have hFi_le := (botPaidNbr_bounds hK hp feas.2.1 face h2m i).2
    have hFj_le := (botPaidNbr_bounds hK hp feas.2.1 face h2m j).2
    have hF_sum : b + hmass + Aval ≤ botPaidNbr hK μ W w i + botPaidNbr hK μ W w j := by
      dsimp [b, hmass, Aval, γ, ε, s, t, D, m] at hpi hpi_ge ⊢; grind only
    have hslot_le := hslot_ij (botPaidNbr hK μ W w)
      (fun v => (botPaidNbr_bounds hK hp feas.2.1 face h2m v).1)
    have htri0 : tripleIntegral (weightAt w) (fun _ => (0 : R)) = 0 := by
      unfold tripleIntegral; simp only [Semiring.mul_zero, fsum_const]
    have hlam := pair_lam_identity hK face hrc hzero_lam hzero_wlam hsum_ij
    have hlam_ge : mean μ (fun z => if degree μ W z = D then q - price μ w z else 0) ≤
        mean μ (fun z => if m < degree μ W z then (1 - W i z - W j z) * (q - price μ w z) else 0) := by
      refine mean_mono_l hp fun z => ?_
      by_cases hzD : degree μ W z = D
      · have hgt : m < degree μ W z := by rw [hzD]; grind only
        have hm0 := hmiss_ij z hzD
        simp only [hzD, ite_true, hm0.1, hm0.2]; grind only
      · simp only [hzD, ite_false]
        split
        · rename_i hgt
          have hne : degree μ W z ≠ m := by grind only
          exact OrderedRing.mul_nonneg (by have := hdisj z hgt; grind only)
            (by have := hnonL z hne; grind only)
        · grind only
    refine ⟨by rw [htri0]; grind only, by dsimp [b, hmass, Aval] at hF_sum hFi_le hFj_le ⊢; grind only,
      by rw [hlam] at hlam_ge; exact hlam_ge⟩
  -- Extract one concrete r-triangle to get global bounds `Q + Aval ≤ r`, `∑_H λ ≤ Kval`, `0 < Aval`, `4*ε*s ≤ γ`
  obtain ⟨τr, hτr_pos, hτr_ind⟩ := exists_of_tripleIntegral_pos_l
    (fun t => (face.table t).1)
    (fun t => by split <;> grind only) hr_pos
  have hτr_flags : ¬ hasTop hK μ W τr ∧ hasBot hK μ W τr := by
    apply Classical.byContradiction; intro hno
    simp only [hno, ite_false] at hτr_ind; exact Std.lt_irrefl hτr_ind
  obtain ⟨_, hQ_A_le_r, hHlam_le_K⟩ := hr_pair τr hτr_pos hτr_flags.1 hτr_flags.2
  have hHlam_nn : 0 ≤ mean μ (fun z => if degree μ W z = D then q - price μ w z else 0) := by
    refine mean_nonneg_l hp fun z => ?_
    split
    · rename_i hzD
      have hne : degree μ W z ≠ m := by rw [hzD]; grind only
      have := hnonL z hne; grind only
    · grind only
  have hK_nn : 0 ≤ Kval := Std.le_trans hHlam_nn hHlam_le_K
  have h4εs_le_γ : 4 * ε * s ≤ γ := by
    have h1 : 1 - q ≤ 1 / 2 := by grind only
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (Std.le_of_lt hopp)
    dsimp [Kval, γ, ε, s, t, D, m] at hK_nn h2 ⊢; grind only
  have hAval_pos : 0 < Aval := by
    have h1 : 1 - q < 1 := by grind only
    have h2 := OrderedRing.mul_lt_mul_of_pos_right h1 hopp
    dsimp [Aval, Kval, γ, ε, s, t, D, m] at hK_nn h2 ⊢; grind only
  -- Step 2: Top-row floor `α + r - Q ≤ F_bot x` for all deg x = D, hence `α ≤ hmass`
  have htop_floor : ∀ x, degree μ W x = D → α + r - Q ≤ botPaidNbr hK μ W w x := fun x hx =>
    top_row_botPaid_lower hK hp one feas face hs hdens_ge hβ32 htD hrc hx
  have hα_le_hmass : α ≤ hmass := by
    have h1 := htop_floor (topAnchor hK μ W) rfl
    have h2 := (botPaidNbr_bounds hK hp feas.2.1 face h2m (topAnchor hK μ W)).2
    dsimp [hmass, b, u, Q, r] at h1 h2 ⊢; grind only
  -- Step 3: Rule out `u = 0` in 4 lines!
  have hu_pos : 0 < u := by
    have hu_nn : 0 ≤ u := hpart.1
    apply Std.not_le.mp; intro hu_le
    have hu0 : u = 0 := Std.le_antisymm hu_le hu_nn
    have hQr_le_s : Q + r ≤ s := by
      have hw_nn : 0 ≤ massW hK μ W w := hpart.2.2.2.1
      have hsum := hpart.2.2.2.2
      dsimp [u, Q, r, s] at hu0 hsum ⊢; grind only
    -- 2*α + Aval ≤ 2*Q + Aval ≤ Q + r ≤ s contradicts 2*(D - 1/2) + (γ - 4*ε*s) > 0!
    have hcontr : 2 * α + Aval ≤ s := by
      dsimp [hmass, b, u, Q, r] at hu0 hα_le_hmass hQ_A_le_r ⊢; grind only
    have hDhalf : 0 < D - 1 / 2 := by dsimp [D]; grind only
    dsimp [α, Aval, c, γ, ε, s] at hcontr h4εs_le_γ ⊢
    grind only
  -- Step 4: Derive `hV0` and `hExcess` for `qAvg`
  have hV0 : ε * s ≤ (q - 3 * s) * (D - 1 / 2) := by
    have hnn : 0 ≤ mean μ (fun z => (D - degree μ W z) * (q - price μ w z)) := by
      have hsplit : mean μ (fun z => (D - degree μ W z) * (q - price μ w z)) =
          mean μ (fun z => if degree μ W z = m then (D - degree μ W z) * (q - price μ w z) else 0) +
          mean μ (fun z => if degree μ W z ≠ m then (D - degree μ W z) * (q - price μ w z) else 0) := by
        rw [← mean_add_l]; unfold mean; refine fsum_congr fun z => ?_
        by_cases hz : degree μ W z = m <;> simp only [hz, ne_eq, not_true_eq_false,
          not_false_eq_true, ite_true, ite_false] <;> grind only
      have hL0 : mean μ (fun z => if degree μ W z = m then (D - degree μ W z) * (q - price μ w z) else 0) = 0 := by
        have hpt : (fun z => if degree μ W z = m then (D - degree μ W z) * (q - price μ w z) else 0) =
            (fun z => (D - m) * (if degree μ W z = m then q - price μ w z else 0)) := by
          funext z; by_cases hz : degree μ W z = m
          · simp only [hz, ite_true]
          · simp only [hz, ite_false]; grind only
        rw [hpt, mean_scale_l, hzero_lam]; grind only
      rw [hsplit, hL0]
      have hrest : 0 ≤ mean μ (fun z => if degree μ W z ≠ m then (D - degree μ W z) * (q - price μ w z) else 0) := by
        refine mean_nonneg_l hp fun z => ?_
        split
        · rename_i hne
          exact OrderedRing.mul_nonneg
            (by have hzd : degree μ W z ≤ D := le_argMax hK (degree μ W) z; grind only)
            (by have := hnonL z hne; grind only)
        · grind only
      grind only
    have hexpand : mean μ (fun z => (D - degree μ W z) * (q - price μ w z)) =
        (q - 3 * s) * (D - 1 / 2) - ε * s := by
      have hpt : (fun z => (D - degree μ W z) * (q - price μ w z)) =
          (fun z => (D * q - D * price μ w z) - (q * degree μ W z - price μ w z * degree μ W z)) := by
        funext z; grind only
      rw [hpt, mean_sub_l, mean_sub_l, mean_sub_l, mean_const_l μ one (D * q),
        mean_scale_l, mean_scale_l, face.balance, face.paid]
      change D * q - D * (3 * s) - (q * density μ W - β * s) = _
      rw [hdens]; dsimp [ε, s]; grind only
    rw [hexpand] at hnn; grind only
  have hExcess : 0 ≤ c - q * m + 3 * s - (1 - q) := by
    have hnn : 0 ≤ mean μ (fun i => (1 - W (botAnchor hK μ W) i) * (price μ w i - (1 - q))) := by
      refine mean_nonneg_l hp fun i => ?_
      by_cases hfull : W (botAnchor hK μ W) i = 1
      · rw [hfull]; grind only
      · have hnf : W (botAnchor hK μ W) i < 1 :=
          Std.lt_of_le_of_ne (feas.2.1 (botAnchor hK μ W) i).2 hfull
        have hcomp := hbot_nf i hnf
        exact OrderedRing.mul_nonneg (by grind only) (by grind only)
    have hexpand : mean μ (fun i => (1 - W (botAnchor hK μ W) i) * (price μ w i - (1 - q))) =
        c - q * m + 3 * s - (1 - q) := by
      have hpt : (fun i => (1 - W (botAnchor hK μ W) i) * (price μ w i - (1 - q))) =
          (fun i => (price μ w i - (1 - q)) -
            (price μ w i * W (botAnchor hK μ W) i - (1 - q) * W (botAnchor hK μ W) i)) := by
        funext i; grind only
      rw [hpt, mean_sub_l, mean_sub_l, mean_const_l μ one (1 - q), mean_sub_l,
        face.balance, KKTToSection.paidRow_eq_deg_sub_rowCost, hrc (botAnchor hK μ W),
        mean_scale_l]
      change 3 * s - (1 - q) - (m - c - (1 - q) * m) = _
      dsimp [c, s, m]; grind only
    rw [hexpand] at hnn; exact hnn
  -- Step 5: Derive `hCheapK` from `0 < α + Aval ≤ F_bot x` for EVERY `x ∈ H`!
  have hhalf_s_lt_α : (1 / 2) * s < α := by
    have hεs_lt : ε * s < D - 1 / 2 := by
      have h1 : q - 3 * s < 1 := by grind only
      have h2 := OrderedRing.mul_lt_mul_of_pos_right h1 (show 0 < D - 1 / 2 by dsimp [D]; grind only)
      grind only
    dsimp [α, c, ε, s] at hεs_lt ⊢; grind only
  have hCheapK : (2 * q - 1) * s ≤ 2 * (1 - q) * Kval := by
    have hH_px_le : ∀ x, degree μ W x = D → price μ w x + q ≤ 1 := fun x hx => by
      have hFpos : 0 < botPaidNbr hK μ W w x := by
        have h1 := htop_floor x hx
        dsimp [hmass, b, u, Q, r] at hQ_A_le_r ⊢; grind only
      obtain ⟨l, hl_pos⟩ := exists_of_mean_pos_l hp
        (fun l => by
          split
          · exact OrderedRing.mul_nonneg (feas.2.1 x l).1 (face.prices l).1
          · grind only)
        hFpos
      change 0 < (if degree μ W l = m then W x l * price μ w l else 0) at hl_pos
      by_cases hl : degree μ W l = m
      · simp only [hl, ite_true] at hl_pos
        have hWpos : 0 < W x l := by
          apply Std.not_le.mp; intro hle
          have hz : W x l = 0 := Std.le_antisymm hle (feas.2.1 x l).1
          rw [hz, Semiring.zero_mul] at hl_pos; exact Std.lt_irrefl hl_pos
        exact hbot_hit x ⟨l, hl, hWpos⟩
      · simp only [hl, ite_false] at hl_pos; exfalso; exact Std.lt_irrefl hl_pos
    have hpt_le : ∀ x, (2 * q - 1) * (if degree μ W x = D then price μ w x else 0) ≤
        (1 - q) * (if degree μ W x = D then q - price μ w x else 0) := fun x => by
      by_cases hx : degree μ W x = D
      · simp only [hx, ite_true]
        have hpx := hH_px_le x hx
        have hqpos : 0 < q := by grind only
        have hmul := OrderedRing.mul_nonneg (Std.le_of_lt hqpos) (show 0 ≤ 1 - q - price μ w x by grind only)
        grind only
      · simp only [hx, ite_false]; grind only
    have havg := mean_mono_l hp hpt_le
    rw [mean_scale_l, mean_scale_l, htopPaid] at havg
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hHlam_le_K (show 0 ≤ 1 - q by grind only)
    have h2 : (2 * q - 1) * ((1 / 2) * s) ≤ (2 * q - 1) * hmass :=
      OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans (Std.le_of_lt hhalf_s_lt_α) hα_le_hmass)
        (show 0 ≤ 2 * q - 1 by grind only)
    grind only
  -- Step 6: u-triangle pair inequality (`b + Aval + r ≤ F_bot yt + F_bot yD` and `Aval ≤ u`)
  have hu_pair : ∀ τ, 0 < weightAt w τ → hasTop hK μ W τ → hasBot hK μ W τ →
      b + Aval + r ≤ slots τ (botPaidNbr hK μ W w) ∧ Aval ≤ u := by
    intro τ hτ hT hB
    obtain ⟨_, yt, yD, hytD, _, hyt, hyD, hsum_u, hslot_u⟩ :=
      u_triangle_extract_sym hK feas.1 face h2m htD hτ hT hB
    have hdisj_u : ∀ z, m < degree μ W z → W yt z + W yD z ≤ 1 := fun z hz =>
      ext_disjoint_of_tight_pair hK feas hytD hsum_u hz
    have hpi_u : mean μ (fun z => if m < degree μ W z then (1 - W yt z - W yD z) * price μ w z else 0) =
        botPaidNbr hK μ W w yt + botPaidNbr hK μ W w yD - b - Aval :=
      pair_pi_identity hK face hrc h2m hp hsum_u
    have hpi_as_int : mean μ (fun z => if m < degree μ W z then (1 - W yt z - W yD z) * price μ w z else 0) =
        tripleIntegral (weightAt w)
          (fun τ' => slots τ' (fun z => if m < degree μ W z then 1 - W yt z - W yD z else 0)) := by
      have hfn : (fun z => if m < degree μ W z then (1 - W yt z - W yD z) * price μ w z else 0) =
          (fun z => price μ w z * (if m < degree μ W z then 1 - W yt z - W yD z else 0)) := by
        funext z; split <;> grind only
      rw [hfn, marginal_test μ hp w _, ← table_test]
    have hr_le_int : r ≤ tripleIntegral (weightAt w)
        (fun τ' => slots τ' (fun z => if m < degree μ W z then 1 - W yt z - W yD z else 0)) := by
      unfold r massR
      refine tripleIntegral_mono_on_supp_l (fun t => (face.table t).1) fun τ' hτ' => ?_
      have hnn_g : ∀ z, 0 ≤ (if m < degree μ W z then 1 - W yt z - W yD z else 0) := fun z => by
        split
        · rename_i hgt; have := hdisj_u z hgt; grind only
        · grind only
      by_cases hr' : ¬ hasTop hK μ W τ' ∧ hasBot hK μ W τ'
      · simp only [hr']
        obtain ⟨_, i, j, hij, _, hi_lo, _, hj_lo, _, hsum_ij, hslot_ij⟩ :=
          r_triangle_extract hK face h2m hτ' hr'.1 hr'.2
        have hD_i : W yD i = 0 := highMiss_at_any_maxDeg hK hp one feas hyD (by grind only) i hi_lo
        have hD_j : W yD j = 0 := highMiss_at_any_maxDeg hK hp one feas hyD (by grind only) j hj_lo
        have hyt_miss : W yt i = 0 ∨ W yt j = 0 := by
          by_cases hi : 0 < W yt i
          · by_cases hj : 0 < W yt j
            · exfalso
              have hcap := feas.2.2 (yt, i, j) ⟨hi, hij, by rw [feas.1]; exact hj⟩
              unfold slots at hcap; rw [hyt] at hcap
              have hmt : m < t := by dsimp [m, t]; grind only
              grind only
            · exact Or.inr (Std.le_antisymm (Std.not_lt.mp hj) (feas.2.1 yt j).1)
          · exact Or.inl (Std.le_antisymm (Std.not_lt.mp hi) (feas.2.1 yt i).1)
        have hi_gt : m < degree μ W i := by dsimp [m]; grind only
        have hj_gt : m < degree μ W j := by dsimp [m]; grind only
        have hsum1 : 1 ≤ (if m < degree μ W i then 1 - W yt i - W yD i else 0) +
            (if m < degree μ W j then 1 - W yt j - W yD j else 0) := by
          simp only [hi_gt, hj_gt, ite_true, hD_i, hD_j]
          have hbi := feas.2.1 yt i; have hbj := feas.2.1 yt j
          rcases hyt_miss with h0 | h0 <;> rw [h0] <;> grind only
        exact Std.le_trans hsum1 (hslot_ij _ hnn_g)
      · simp only [hr', ite_false]
        unfold slots
        have := hnn_g τ'.1; have := hnn_g τ'.2.1; have := hnn_g τ'.2.2; grind only
    have hF_sum_u : b + Aval + r ≤ botPaidNbr hK μ W w yt + botPaidNbr hK μ W w yD := by
      rw [hpi_as_int] at hpi_u
      grind only
    have hFyt_le := (botPaidNbr_bounds hK hp feas.2.1 face h2m yt).2
    have hFyD_le := (botPaidNbr_bounds hK hp feas.2.1 face h2m yD).2
    have hslot_le := hslot_u (botPaidNbr hK μ W w)
      (fun v => (botPaidNbr_bounds hK hp feas.2.1 face h2m v).1)
    exact ⟨Std.le_trans hF_sum_u hslot_le,
      by dsimp [b, Aval, u, r] at hF_sum_u hFyt_le hFyD_le ⊢; grind only⟩
  -- Extract one concrete u-triangle to get global `Aval ≤ u`
  obtain ⟨τu, hτu_pos, hτu_ind⟩ := exists_of_tripleIntegral_pos_l
    (fun t => (face.table t).1)
    (fun t => by split <;> grind only) hu_pos
  have hτu_flags : hasTop hK μ W τu ∧ hasBot hK μ W τu := by
    apply Classical.byContradiction; intro hno
    simp only [hno, ite_false] at hτu_ind; exact Std.lt_irrefl hτu_ind
  have hAval_le_u : Aval ≤ u := (hu_pair τu hτu_pos hτu_flags.1 hτu_flags.2).2
  -- Step 7: Bottom charge budget `b * (m - c) = ∫ slots F_bot ≥ b * (hmass + 3 * Aval)` → `hBudget`!
  have hbot_charge_eq : b * (m - c) =
      tripleIntegral (weightAt w) (fun τ => slots τ (botPaidNbr hK μ W w)) := by
    have hb_eq := faceKKT_bottomPaid_eq_massU_add_massR hK hp face h2m
    have h1 : b * (m - c) =
        mean μ (fun l => if degree μ W l = m then price μ w l * (m - c) else 0) := by
      change (massU hK μ W w + massR hK μ W w) * (m - c) = _
      rw [← hb_eq]
      have hfn : (fun l => if degree μ W l = m then price μ w l * (m - c) else 0) =
          (fun l => (m - c) * (if degree μ W l = m then price μ w l else 0)) := by
        funext l; split <;> grind only
      rw [hfn, mean_scale_l]; grind only
    have h2 : mean μ (fun l => if degree μ W l = m then price μ w l * (m - c) else 0) =
        mean μ (fun l => if degree μ W l = m then price μ w l * mean μ (fun z => W l z * price μ w z) else 0) := by
      apply congrArg (mean μ); funext l
      by_cases hl : degree μ W l = m
      · simp only [hl, ite_true]
        have hr_l := KKTToSection.paidRow_eq_deg_sub_rowCost μ W (price μ w) l
        rw [hl, hrc l] at hr_l
        have hcomm : mean μ (fun z => W l z * price μ w z) = mean μ (fun z => price μ w z * W l z) := by
          unfold mean; exact fsum_congr fun z => by grind only
        rw [hcomm, hr_l]
      · simp only [hl, ite_false]
    have h3 : mean μ (fun l => if degree μ W l = m then price μ w l * mean μ (fun z => W l z * price μ w z) else 0) =
        mean μ (fun z => price μ w z * botPaidNbr hK μ W w z) := by
      have hL : mean μ (fun l => if degree μ W l = m then price μ w l * mean μ (fun z => W l z * price μ w z) else 0) =
          mean μ (fun l => mean μ (fun z => if degree μ W l = m then price μ w l * (W l z * price μ w z) else 0)) := by
        apply congrArg (mean μ); funext l
        by_cases hl : degree μ W l = m
        · simp only [hl, ite_true]
          rw [← mean_scale_l]
        · simp only [hl, ite_false]
          have hz : mean μ (fun _ : Fin K => (0 : R)) = 0 := by
            unfold mean; simp only [Semiring.mul_zero, fsum_const]
          rw [hz]
      rw [hL, mean_swap_l]
      apply congrArg (mean μ); funext z
      unfold botPaidNbr
      rw [← mean_scale_l]
      apply congrArg (mean μ); funext l
      dsimp only [m]
      by_cases hl : degree μ W l = minDeg hK μ W
      · simp only [hl, ite_true]; rw [feas.1 l z]; grind only
      · simp only [hl, ite_false]; grind only
    rw [h1, h2, h3, marginal_test μ hp w (botPaidNbr hK μ W w), ← table_test]
  have hbot_charge_lb : u * (b + Aval + r) + r * (b + Aval + hmass) ≤
      tripleIntegral (weightAt w) (fun τ => slots τ (botPaidNbr hK μ W w)) := by
    have htri_lb : u * (b + Aval + r) + r * (b + Aval + hmass) =
        tripleIntegral (weightAt w) (fun τ =>
          (b + Aval + r) * (if hasTop hK μ W τ ∧ hasBot hK μ W τ then (1 : R) else 0) +
          (b + Aval + hmass) * (if ¬ hasTop hK μ W τ ∧ hasBot hK μ W τ then (1 : R) else 0)) := by
      rw [tripleIntegral_add_l, tripleIntegral_scale_l, tripleIntegral_scale_l]
      change u * (b + Aval + r) + r * (b + Aval + hmass) =
        (b + Aval + r) * u + (b + Aval + hmass) * r
      grind only
    rw [htri_lb]
    refine tripleIntegral_mono_on_supp_l (fun t => (face.table t).1) fun τ hτ => ?_
    by_cases hT : hasTop hK μ W τ
    · by_cases hB : hasBot hK μ W τ
      · simp only [hT, hB, and_true, not_true_eq_false, ite_true, ite_false]
        have h1 := (hu_pair τ hτ hT hB).1
        grind only
      · simp only [hT, hB, and_false, not_true_eq_false, ite_false]
        unfold slots
        have h1 := (botPaidNbr_bounds hK hp feas.2.1 face h2m τ.1).1
        have h2 := (botPaidNbr_bounds hK hp feas.2.1 face h2m τ.2.1).1
        have h3 := (botPaidNbr_bounds hK hp feas.2.1 face h2m τ.2.2).1
        grind only
    · by_cases hB : hasBot hK μ W τ
      · simp only [hT, hB, and_true, not_false_eq_true, ite_true, ite_false]
        have h1 := (hr_pair τ hτ hT hB).1
        have htri0 : tripleIntegral (weightAt w) (fun _ => (0 : R)) = 0 := by
          unfold tripleIntegral; simp only [Semiring.mul_zero, fsum_const]
        rw [htri0] at h1; grind only
      · simp only [hT, hB, and_false, ite_false]
        unfold slots
        have h1 := (botPaidNbr_bounds hK hp feas.2.1 face h2m τ.1).1
        have h2 := (botPaidNbr_bounds hK hp feas.2.1 face h2m τ.2.1).1
        have h3 := (botPaidNbr_bounds hK hp feas.2.1 face h2m τ.2.2).1
        grind only
  have hQ_nn : 0 ≤ Q := hpart.2.1
  have hb_pos : 0 < b := by dsimp [b]; grind only
  have halg_lb : b * (hmass + 3 * Aval) ≤ u * (b + Aval + r) + r * (b + Aval + hmass) := by
    have t1 : 0 ≤ u * (r - Q - Aval) :=
      OrderedRing.mul_nonneg (Std.le_of_lt hu_pos) (by dsimp [hmass, b, u, Q, r] at hQ_A_le_r ⊢; grind only)
    have t2 : 0 ≤ u * (r - Aval) :=
      OrderedRing.mul_nonneg (Std.le_of_lt hu_pos) (by dsimp [hmass, b, u, Q, r] at hQ_A_le_r hQ_nn ⊢; grind only)
    have t3 : 0 ≤ r * (u - Aval) :=
      OrderedRing.mul_nonneg (Std.le_of_lt hr_pos) (by grind only)
    have t4 : 0 ≤ r * (r - Aval) :=
      OrderedRing.mul_nonneg (Std.le_of_lt hr_pos) (by dsimp [hmass, b, u, Q, r] at hQ_A_le_r hQ_nn ⊢; grind only)
    have hid : (u * (b + Aval + r) + r * (b + Aval + hmass)) - b * (hmass + 3 * Aval) =
        u * (r - Q - Aval) + u * (r - Aval) + r * (u - Aval) + r * (r - Aval) := by
      dsimp [b, hmass]; grind only
    grind only
  have hbm_ge : b * (hmass + 3 * Aval) ≤ b * (m - c) := by
    rw [hbot_charge_eq]; exact Std.le_trans halg_lb hbot_charge_lb
  have hhm_le : hmass + 3 * Aval ≤ m - c := by
    apply Std.not_lt.mp; intro hgt
    have := OrderedRing.mul_lt_mul_of_pos_left hgt hb_pos
    exact Std.not_lt_of_ge hbm_ge this
  have hBudget : (D - 1 / 2) + 4 * γ + ε ≤ (1 + 6 * ε) * s := by
    have h1 : α + 3 * Aval ≤ m - c := by grind only
    dsimp [α, Aval, c, γ, ε, t, m, D, s] at h1 ⊢; grind only
  -- Step 8: Invoke `VariationalSelectorBridge.interior_noBottomOnly_of_bills` on `profileWithQAvg`!
  let xBase := faceBotProfile hK μ one W β w
  let xAvg : MasterGlue.Profile R := { xBase with star := { xBase.star with q := q } }
  exact VariationalSelectorBridge.interior_noBottomOnly_of_bills (x := xAvg)
    hβ hInt hpm hq_half hq_lt1 hExcess hopp hCheapK hBudget hV0

/-- **Field 3 (`noBottomOnly`) — Discharged Unconditionally** from equal row cost +
`AllBotBlockedCheap`. -/
theorem faceKKT_equalRowCost_noBottomOnly (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w)
    (hdens : density μ W = 1 / 2) (hβ : β ≤ 183 / 125)
    (hrc : ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w)
    (hblk : AllBotBlockedCheap hK μ W A w) :
    MasterGlue.Interior (faceBotProfile hK μ one W β w) →
    0 < massQ hK μ W w → 0 < massR hK μ W w → False := fun hInt _ hr => by
  have hr0 := faceKKT_equalRowCost_massR_eq_zero hK hp one feas face hs hdens hβ hrc hblk hInt
  rw [hr0] at hr; exact Std.lt_irrefl hr

/-- **Field 4 (`mixedPos`) — Discharged Unconditionally** from equal row cost +
`AllBotBlockedCheap`. -/
theorem faceKKT_equalRowCost_mixedPos (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w)
    (hdens : density μ W = 1 / 2) (hβ : β ≤ 183 / 125)
    (hrc : ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w)
    (hblk : AllBotBlockedCheap hK μ W A w) :
    MasterGlue.Interior (faceBotProfile hK μ one W β w) → 0 < massU hK μ W w := fun hInt => by
  have hr0 := faceKKT_equalRowCost_massR_eq_zero hK hp one feas face hs hdens hβ hrc hblk hInt
  have h2m := faceKKT_twoBottom_unconditional hK hp one feas face hs (Std.le_of_eq hdens.symm) hβ
  have hqpos := botPrice_pos_of_blockedCheap hK hp one feas.2.1 face hs
    (Std.le_of_eq hdens.symm) (by grind only) rfl (hblk _ rfl)
  exact faceKKT_massU_pos_of_noBotOnly hK hp face h2m hr0 hqpos

end InteriorMassRElimination

/-!
================================================================================
SECTION 4: ENDPOINT (`t = D`) UNCONDITIONAL GEOMETRY & MINIMAL FRESH-CUT S4
BRIDGE TO `MasterGlue.Saturated`
================================================================================
-/

section EndpointSaturation

variable {K : Nat}

/-- **Unconditional Endpoint Top-Edge Extraction**:
Whenever `t = D` (`β = m + 2 * D`) and `0 < price μ w (botAnchor)` (which follows from
`botBlockedCheap` at `botAnchor` alone!), there exist two maximum-degree vertices `b, d`
forming an occupied edge `0 < W b d` whose neighborhoods outside `L` are disjoint
(`W b u + W d u ≤ 1` for all `m < deg u`). -/
theorem endpoint_occupied_top_edge_of_botPrice_pos (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) {one : fsum μ = 1} {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w)
    (hEnd : β - minDeg hK μ W - maxDeg hK μ W = maxDeg hK μ W)
    (hqpos : 0 < price μ w (botAnchor hK μ W)) :
    ∃ b d : Fin K,
      degree μ W b = maxDeg hK μ W ∧
      degree μ W d = maxDeg hK μ W ∧
      0 < W b d ∧
      ∀ u : Fin K, minDeg hK μ W < degree μ W u → W b u + W d u ≤ 1 := by
  let a := botAnchor hK μ W
  have hinv : 0 < (μ a)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr (hp a)
  have hpt := price_as_table μ w a
  have hint : 0 < tripleIntegral (weightAt w) (multiplicity a) := by
    apply Std.not_le.mp; intro hle
    have := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hinv)
    rw [Semiring.mul_zero, ← hpt] at this
    exact Std.not_lt_of_ge this hqpos
  obtain ⟨τ, hτ_pos, hm_pos⟩ :=
    exists_of_tripleIntegral_pos_l (fun u => (face.table u).1) (multiplicity_nonneg_l a) hint
  have htight := tight_of_weight_pos_l face hτ_pos
  have hocc := htight.1
  have hsum := htight.2
  have h1le : degree μ W τ.1 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) τ.1
  have h2le : degree μ W τ.2.1 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) τ.2.1
  have h3le : degree μ W τ.2.2 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) τ.2.2
  unfold slots at hsum
  have hdisj : ∀ b d : Fin K, degree μ W b = maxDeg hK μ W → degree μ W d = maxDeg hK μ W →
      0 < W b d → ∀ u, minDeg hK μ W < degree μ W u → W b u + W d u ≤ 1 := by
    intro b d hb hd hbd u hu
    exact ext_disjoint_of_tight_pair hK feas hbd (by rw [hb, hd]; grind only) hu
  rcases (multiplicity_pos_iff_l a τ).mp hm_pos with heq | heq | heq
  · rw [heq] at hsum
    have hb : degree μ W τ.2.1 = maxDeg hK μ W := by change minDeg hK μ W + _ + _ = β at hsum; grind only
    have hd : degree μ W τ.2.2 = maxDeg hK μ W := by change minDeg hK μ W + _ + _ = β at hsum; grind only
    exact ⟨τ.2.1, τ.2.2, hb, hd, hocc.2.1, hdisj τ.2.1 τ.2.2 hb hd hocc.2.1⟩
  · rw [heq] at hsum
    have hb : degree μ W τ.2.2 = maxDeg hK μ W := by change _ + minDeg hK μ W + _ = β at hsum; grind only
    have hd : degree μ W τ.1 = maxDeg hK μ W := by change _ + minDeg hK μ W + _ = β at hsum; grind only
    exact ⟨τ.2.2, τ.1, hb, hd, hocc.2.2, hdisj τ.2.2 τ.1 hb hd hocc.2.2⟩
  · rw [heq] at hsum
    have hb : degree μ W τ.1 = maxDeg hK μ W := by change _ + _ + minDeg hK μ W = β at hsum; grind only
    have hd : degree μ W τ.2.1 = maxDeg hK μ W := by change _ + _ + minDeg hK μ W = β at hsum; grind only
    exact ⟨τ.1, τ.2.1, hb, hd, hocc.1, hdisj τ.1 τ.2.1 hb hd hocc.1⟩

/-- **Unconditional Endpoint Codegree Inequality `2 * (D - 1/2) ≤ ℓ`** at `t = D`. -/
theorem endpoint_codegree_unconditional (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w)
    (hEnd : β - minDeg hK μ W - maxDeg hK μ W = maxDeg hK μ W)
    (hqpos : 0 < price μ w (botAnchor hK μ W)) :
    2 * (maxDeg hK μ W - 1 / 2) ≤ botMeasure hK μ W := by
  obtain ⟨b, d, hb, hd, _, hdisj⟩ :=
    endpoint_occupied_top_edge_of_botPrice_pos hK hp feas face hEnd hqpos
  have hpt : ∀ u : Fin K,
      W b u + W d u ≤ 1 + (if degree μ W u = minDeg hK μ W then (1 : R) else 0) := fun u => by
    by_cases hu : degree μ W u = minDeg hK μ W
    · simp only [hu, ite_true]
      have h1 := (feas.2.1 b u).2; have h2 := (feas.2.1 d u).2; grind only
    · simp only [hu, ite_false]
      have hgt : minDeg hK μ W < degree μ W u :=
        Std.lt_of_le_of_ne (argMin_le hK (degree μ W) u) (Ne.symm hu)
      have := hdisj u hgt; grind only
  have havg := mean_mono_l hp hpt
  rw [mean_add_l, mean_add_l, mean_const_l μ one 1] at havg
  change degree μ W b + degree μ W d ≤ 1 + botMeasure hK μ W at havg
  rw [hb, hd] at havg; grind only

/-- **Unconditional Endpoint Shore Capacities & Room Bounds (`D ≤ cap₀ = ℓ + E₁` and
`D ≤ cap₁ = ℓ + E₀`)** for EVERY global high-edge cut `k` at `t = D` whenever `m < D`
and `0 < p bot`. -/
theorem endpoint_shore_rooms_unconditional (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w)
    (hmD : minDeg hK μ W < maxDeg hK μ W)
    (hEnd : β - minDeg hK μ W - maxDeg hK μ W = maxDeg hK μ W)
    (hqpos : 0 < price μ w (botAnchor hK μ W))
    (k : (faceBotProfile hK μ one W β w).Cut)
    (hk : (faceBotProfile hK μ one W β w).globalCut k) :
    let ℓ := botMeasure hK μ W
    let E₀ := mean μ fun i => if minDeg hK μ W < degree μ W i ∧ k.val i = true then 1 else 0
    let E₁ := mean μ fun i => if minDeg hK μ W < degree μ W i ∧ k.val i = false then 1 else 0
    (faceBotProfile hK μ one W β w).capacity₀ k = ℓ + E₁ ∧
    (faceBotProfile hK μ one W β w).capacity₁ k = ℓ + E₀ ∧
    maxDeg hK μ W ≤ ℓ + E₁ ∧
    maxDeg hK μ W ≤ ℓ + E₀ := by
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  let ℓ := botMeasure hK μ W
  let E₀ := mean μ fun i => if m < degree μ W i ∧ k.val i = true then 1 else 0
  let E₁ := mean μ fun i => if m < degree μ W i ∧ k.val i = false then 1 else 0
  have hcap₀ : (faceBotProfile hK μ one W β w).capacity₀ k = ℓ + E₁ := by
    dsimp [faceBotProfile, ℓ, botMeasure, E₁]
    rw [← mean_add_l]; unfold mean; refine fsum_congr fun i => ?_
    have hge : m ≤ degree μ W i := argMin_le hK (degree μ W) i
    by_cases heq : degree μ W i = m
    · have hnot : ¬ (m < m) := Std.lt_irrefl
      simp only [heq, hnot, false_and, ite_false]; grind only
    · have hgt : m < degree μ W i := Std.lt_of_le_of_ne hge (Ne.symm heq)
      cases hki : k.val i
      · have h1 : ¬ (m < degree μ W i ∧ k.val i = true) := fun h => Bool.noConfusion (hki.symm.trans h.2)
        have h2 : m < degree μ W i ∧ k.val i = false := ⟨hgt, hki⟩
        simp only [h2]; grind only
      · have h1 : m < degree μ W i ∧ k.val i = true := ⟨hgt, hki⟩
        have h2 : ¬ (m < degree μ W i ∧ k.val i = false) := fun h => Bool.noConfusion (hki.symm.trans h.2)
        simp only [h1]; grind only
  have hcap₁ : (faceBotProfile hK μ one W β w).capacity₁ k = ℓ + E₀ := by
    dsimp [faceBotProfile, ℓ, botMeasure, E₀]
    rw [← mean_add_l]; unfold mean; refine fsum_congr fun i => ?_
    have hge : m ≤ degree μ W i := argMin_le hK (degree μ W) i
    by_cases heq : degree μ W i = m
    · have hnot : ¬ (m < m) := Std.lt_irrefl
      simp only [heq, hnot, false_and, ite_false]; grind only
    · have hgt : m < degree μ W i := Std.lt_of_le_of_ne hge (Ne.symm heq)
      cases hki : k.val i
      · have h1 : ¬ (m < degree μ W i ∧ k.val i = true) := fun h => Bool.noConfusion (hki.symm.trans h.2)
        have h2 : m < degree μ W i ∧ k.val i = false := ⟨hgt, hki⟩
        simp only [h2]; grind only
      · have h1 : m < degree μ W i ∧ k.val i = true := ⟨hgt, hki⟩
        have h2 : ¬ (m < degree μ W i ∧ k.val i = false) := fun h => Bool.noConfusion (hki.symm.trans h.2)
        simp only [h1]; grind only
  obtain ⟨b, d, hb, hd, hbd, _⟩ :=
    endpoint_occupied_top_edge_of_botPrice_pos hK hp feas face hEnd hqpos
  have hhigh_bd : (faceBotProfile hK μ one W β w).high b d := by
    refine ⟨hbd, ?_⟩
    change m + D < degree μ W b + degree μ W d
    rw [hb, hd]; grind only
  have hne_bd : k.val b ≠ k.val d := hk b d hhigh_bd
  have hshore_bound : ∀ x : Fin K, degree μ W x = D →
      (k.val x = true → D ≤ ℓ + E₁) ∧ (k.val x = false → D ≤ ℓ + E₀) := by
    intro x hx
    refine ⟨fun hxt => ?_, fun hxf => ?_⟩
    · rw [← hcap₀]
      have hpt : ∀ j : Fin K, W x j ≤ if m < degree μ W j ∧ k.val j = true then 0 else 1 := fun j => by
        by_cases hcond : m < degree μ W j ∧ k.val j = true
        · simp only [hcond]
          apply Std.not_lt.mp; intro hpos
          have hhigh : (faceBotProfile hK μ one W β w).high x j := by
            refine ⟨hpos, ?_⟩; change m + D < degree μ W x + degree μ W j; rw [hx]; grind only
          have hne := hk x j hhigh
          rw [hxt, hcond.2] at hne; exact hne rfl
        · simp only [hcond, ite_false]; exact (feas.2.1 x j).2
      have havg := mean_mono_l hp hpt
      change degree μ W x ≤ (faceBotProfile hK μ one W β w).capacity₀ k at havg
      rw [hx] at havg; exact havg
    · rw [← hcap₁]
      have hpt : ∀ j : Fin K, W x j ≤ if m < degree μ W j ∧ k.val j = false then 0 else 1 := fun j => by
        by_cases hcond : m < degree μ W j ∧ k.val j = false
        · simp only [hcond]
          apply Std.not_lt.mp; intro hpos
          have hhigh : (faceBotProfile hK μ one W β w).high x j := by
            refine ⟨hpos, ?_⟩; change m + D < degree μ W x + degree μ W j; rw [hx]; grind only
          have hne := hk x j hhigh
          rw [hxf, hcond.2] at hne; exact hne rfl
        · simp only [hcond, ite_false]; exact (feas.2.1 x j).2
      have havg := mean_mono_l hp hpt
      change degree μ W x ≤ (faceBotProfile hK μ one W β w).capacity₁ k at havg
      rw [hx] at havg; exact havg
  cases hkb : k.val b <;> cases hkd : k.val d
  · exfalso; exact hne_bd (by rw [hkb, hkd])
  · exact ⟨hcap₀, hcap₁, (hshore_bound d hd).1 hkd, (hshore_bound b hb).2 hkb⟩
  · exact ⟨hcap₀, hcap₁, (hshore_bound b hb).1 hkb, (hshore_bound d hd).2 hkd⟩
  · exfalso; exact hne_bd (by rw [hkb, hkd])

/-- **Strictly Reduced Fresh-Cut S4 Data on Finite Steps**:
All 13 geometric / integrability / indicator / capacity / room / codegree fields of
`VariationalSelectorBridge.FreshCutBillsS4` are discharged automatically by
`endpoint_codegree_unconditional` and `endpoint_shore_rooms_unconditional`; ONLY the
genuinely non-geometric fresh cut-price (`A_cut, v_cut`) multiplier bills remain here. -/
structure EndpointFreshCutS4Data (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K))
    (k : (faceBotProfile hK μ one W β w).Cut) : Type where
  A_cut : R
  v_cut : Fin K → R
  b : R
  Γ : R
  g₀ : R
  g₁ : R
  p₀ : R
  p₁ : R
  A_pos : 0 < A_cut
  A_le : A_cut ≤ 1
  v_le_q : ∀ i, v_cut i ≤ 1 - A_cut
  v_total : mean μ v_cut = 3 * totalMarkedMass w
  paidDeg : mean μ (fun i => degree μ W i * v_cut i) ≤ β * totalMarkedMass w
  balance : A_cut * (maxDeg hK μ W - 1 / 2) = (3 / 2 - β) * totalMarkedMass w
  bottom : b = (1 - A_cut) * botMeasure hK μ W
  mid_price :
    mean μ (fun i =>
      (if minDeg hK μ W < degree μ W i ∧ degree μ W i < maxDeg hK μ W then (1 : R) else 0) *
      v_cut i) = 2 * (totalMarkedMass w - b)
  mid_second :
    mean μ (fun i =>
      (v_cut i *
        (if minDeg hK μ W < degree μ W i ∧ degree μ W i < maxDeg hK μ W then (1 : R) else 0)) *
      (v_cut i *
        (if minDeg hK μ W < degree μ W i ∧ degree μ W i < maxDeg hK μ W then (1 : R) else 0))) ≤
      totalMarkedMass w - b
  gapDef : Γ = (1 / 2 - β * totalMarkedMass w) - (1 - A_cut) * minDeg hK μ W
  cheap : 0 ≤ Γ
  zeroPrices : Γ = 0 →
    A_cut * (mean μ fun i => if degree μ W i = maxDeg hK μ W then (1 : R) else 0) =
      totalMarkedMass w + b
  g₀p : 0 ≤ g₀
  g₁p : 0 ≤ g₁
  split : Γ = g₀ + g₁
  cheapCost :
    g₀ * (faceBotProfile hK μ one W β w).capacity₀ k +
    g₁ * (faceBotProfile hK μ one W β w).capacity₁ k ≤ maxDeg hK μ W * Γ
  missed :
    botMeasure hK μ W * (2 * (totalMarkedMass w + b) -
      (3 - 2 * (3 / 2 - β)) * totalMarkedMass w +
      2 * (3 / 2 - β) + 4 * (maxDeg hK μ W - 1 / 2)) ≤
    2 * (((faceBotProfile hK μ one W β w).capacity₀ k - maxDeg hK μ W) * p₀ +
         ((faceBotProfile hK μ one W β w).capacity₁ k - maxDeg hK μ W) * p₁)

/-- **Direct Bridge from `EndpointFreshCutS4Data` to `MasterGlue.Saturated`** via
`VariationalSelectorBridge.saturated_of_freshCutBills`, discharging all geometric,
codegree, shore-room, and middle-indicator fields automatically! -/
theorem faceKKT_endpoint_saturated_of_freshCut (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w)
    (hdens : density μ W = 1 / 2) {y₀ : R}
    (hAct : MasterGlue.Active (faceBotProfile hK μ one W β w) y₀)
    (hEnd : (faceBotProfile hK μ one W β w).t = (faceBotProfile hK μ one W β w).D)
    (hqpos : 0 < price μ w (botAnchor hK μ W))
    {k : (faceBotProfile hK μ one W β w).Cut}
    (hk : (faceBotProfile hK μ one W β w).globalCut k)
    (s4 : EndpointFreshCutS4Data hK μ one W β w k) :
    MasterGlue.Saturated (faceBotProfile hK μ one W β w) k := by
  have hβ32 : β < 3 / 2 := by
    have hhi : β ≤ 183 / 125 := hAct.masterHi
    grind only
  have hdens_ge : 1 / 2 ≤ density μ W := Std.le_of_eq hdens.symm
  have hsep := faceKKT_minDeg_lt_half_lt_maxDeg hK hp one feas.2.1 face hs hdens_ge hβ32
  have hmD : minDeg hK μ W < maxDeg hK μ W := Std.lt_trans hsep.1 hsep.2
  have hpm := faceKKT_priceMass_unconditional hp one face hs hdens_ge hβ32
  have hcodeg := endpoint_codegree_unconditional hK hp one feas face hEnd hqpos
  have hrooms := endpoint_shore_rooms_unconditional hK hp one feas face hmD hEnd hqpos k hk
  let x := faceBotProfile hK μ one W β w
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  let ℓ := botMeasure hK μ W
  let h := mean μ fun i => if degree μ W i = D then (1 : R) else 0
  let indI : Fin K → R := fun i => if m < degree μ W i ∧ degree μ W i < D then 1 else 0
  let E₀ := mean μ fun i => if m < degree μ W i ∧ k.val i = true then 1 else 0
  let E₁ := mean μ fun i => if m < degree μ W i ∧ k.val i = false then 1 else 0
  have hind_mass : mean μ indI = 1 - ℓ - h := by
    have hsum : mean μ indI + ℓ + h = 1 := by
      apply Eq.trans _ (mean_const_l μ one 1)
      change mean μ indI + mean μ (fun i => if degree μ W i = m then 1 else 0) +
        mean μ (fun i => if degree μ W i = D then 1 else 0) = _
      rw [← mean_add_l, ← mean_add_l]
      apply congrArg (mean μ); funext i
      have hge : m ≤ degree μ W i := argMin_le hK (degree μ W) i
      have hle : degree μ W i ≤ D := le_argMax hK (degree μ W) i
      change m < D at hmD
      dsimp only [indI]
      split <;> split <;> split <;> grind only
    grind only
  have hind_nn : 0 ≤ 1 - ℓ - h := by
    rw [← hind_mass]
    exact mean_nonneg_l hp fun i => by dsimp [indI]; split <;> grind only
  have hposMean : VariationalSelectorBridge.MeanPositive x.star.μ :=
    ⟨trivial, fun f _ hf => mean_nonneg_l hp fun i => hf i trivial⟩
  have hbills : VariationalSelectorBridge.FreshCutBillsS4 x k := {
    A_cut := s4.A_cut
    v_cut := s4.v_cut
    indI := indI
    ℓ := ℓ
    h := h
    b := s4.b
    Γ := s4.Γ
    E₀ := E₀
    E₁ := E₁
    g₀ := s4.g₀
    g₁ := s4.g₁
    p₀ := s4.p₀
    p₁ := s4.p₁
    A_pos := s4.A_pos
    A_le := s4.A_le
    intV := trivial
    intDV := trivial
    v_le_q := fun i _ => s4.v_le_q i
    v_total := s4.v_total
    paidDeg := s4.paidDeg
    balance := s4.balance
    bottom := s4.bottom
    codegree := hcodeg
    intIndI := trivial
    intIndI2 := trivial
    intVIndI := trivial
    intV2IndI := trivial
    indI_01 := fun i _ => by dsimp [indI]; split <;> grind only
    indI_mass := hind_mass
    indI_nonneg := hind_nn
    mid_price := s4.mid_price
    mid_second := s4.mid_second
    gapDef := s4.gapDef
    cheap := s4.cheap
    zeroPrices := s4.zeroPrices
    cap₀_eq := hrooms.1
    cap₁_eq := hrooms.2.1
    room₀ := hrooms.2.2.1
    room₁ := hrooms.2.2.2
    g₀p := s4.g₀p
    g₁p := s4.g₁p
    split := s4.split
    cheapCost := by rw [← hrooms.1, ← hrooms.2.1]; exact s4.cheapCost
    missed := by rw [← hrooms.1, ← hrooms.2.1]; exact s4.missed
  }
  exact VariationalSelectorBridge.saturated_of_freshCutBills hposMean hAct
    (fun i _ => le_argMax hK (degree μ W) i) trivial hdens hpm hEnd hbills

end EndpointSaturation

/-!
================================================================================
SECTION 5: MINIMAL-RESIDUAL CONSTRUCTORS FOR `MasterGlue.Selected`,
`FaceKKTSelectedExtra`, `MasterGlue.pathA_exhaustion`, AND END-TO-END
COMPOSITION WITH `HalfDensityMaximizerBridge.finite_graph_half_density_maximizer`
================================================================================
-/

section ComposedMasterBridges

variable {K : Nat}

/-- **Strictly Minimal Residual Package Beyond  +  (`HalfDensityMaximizerBridge`)**:
Only TWO obligations remain to enter `MasterGlue.Selected` & `MasterGlue.pathA_exhaustion`:
1. `highBlockedBottomCheap`: blocked-zero complementarity `1 ≤ p l + p i` ONLY on high-degree
   (`t ≤ deg i`) zero edges off `AdmissibleZero` incident to minimum-degree cells `l`.
2. `endpointSaturation`: global-cut saturation at the endpoint `t = D` (which itself reduces
   via `faceKKT_endpoint_saturated_of_freshCut` to `EndpointFreshCutS4Data`).

Completely ELIMINATED (zero hypotheses required here):
- `botRowCost`, `priceCeiling`, `noBottomOnly`, `mixedPos`, `bottomRoot`, `twoBottom`,
  `priceMass`, `opposite`, `minRow`, cheap-vertex `botBlockedCheap` (`deg i < t`),
  and all-pair complementarity. -/
structure MinimalSelectedResidual (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K)) : Prop where
  highBlockedBottomCheap : AllBotHighBlockedCheap hK μ W β w
  endpointSaturation :
    (faceBotProfile hK μ one W β w).t = (faceBotProfile hK μ one W β w).D →
    ∀ k, (faceBotProfile hK μ one W β w).globalCut k →
      MasterGlue.Saturated (faceBotProfile hK μ one W β w) k

/-- Direct construction of `MasterGlue.Selected` without `priceCeiling`.
It discharges `botRowCost`, `noBottomOnly`, `mixedPos`, and the cheap half of
`botBlockedCheap` unconditionally. -/
theorem faceKKT_equalRowCost_to_selected (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {w : List (R × Triple K)}
    (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    (hs : 0 < totalMarkedMass w) (hdens : density μ W = 1 / 2) (hβ : β ≤ 183 / 125)
    {c : R} (hrc_const : ∀ i, rowCost μ W (price μ w) i = c)
    (res : MinimalSelectedResidual hK μ one W β w) :
    MasterGlue.Selected (faceBotProfile hK μ one W β w) := by
  have hrc := equalRowCost_eq_half_sub_beta_s one feas.1 face hdens hrc_const
  have hblk := allBotBlockedCheap_of_highBlocked hK feas.1 feas.2.1 β w res.highBlockedBottomCheap
  have hdens_ge : 1 / 2 ≤ density μ W := Std.le_of_eq hdens.symm
  have hβ32 : β < 3 / 2 := by grind only
  exact {
    starInputs := by
      have hst := (faceKKT_starInputs_of_blockedCheap face (botAnchor hK μ W) (hblk _ rfl)).1
      rw [hrc (botAnchor hK μ W)] at hst
      exact hst
    twoBottom := faceKKT_twoBottom_unconditional hK hp one feas face hs hdens_ge hβ
    bottomRoot := bottomRoot_unconditional_on_admissibleZero hK hp one feas face hs hdens_ge hβ32
    priceMass := faceKKT_priceMass_unconditional hp one face hs hdens_ge hβ32
    minRow := by
      change 1 / 2 - β * totalMarkedMass w ≤ minDeg hK μ W
      rw [← hrc (botAnchor hK μ W)]
      exact (faceKKT_rowCost_bounds hp feas.2.1 face (botAnchor hK μ W)).2
    saturation := res.endpointSaturation
    masses := fun hInt => by
      have hp4 := faceKKT_mass_partition hK face
      exact ⟨faceKKT_equalRowCost_mixedPos hK hp one feas face hs hdens hβ hrc hblk hInt,
        hp4.2.1, hp4.2.2.1, hp4.2.2.2.1, hp4.2.2.2.2⟩
    noBottomOnly := faceKKT_equalRowCost_noBottomOnly hK hp one feas face hs hdens hβ hrc hblk
    opposite := fun _ _ _ =>
      faceKKT_opposite_unconditional hK hp one feas face hs hdens_ge hβ32
  }

/-- **Full  `FaceKKTSelectedExtra` Constructor** from `MinimalSelectedResidual` plus
only bottom-anchor tie-breaking `hbotMax` (automatically discharged whenever the minimum-degree
cell is unique or bottom cells are not all row-twins!). -/
theorem faceKKT_equalRowCost_to_selectedExtra (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {w : List (R × Triple K)}
    (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    (hs : 0 < totalMarkedMass w) (hdens : density μ W = 1 / 2) (hβ : β ≤ 183 / 125)
    {c : R} (hrc_const : ∀ i, rowCost μ W (price μ w) i = c)
    (res : MinimalSelectedResidual hK μ one W β w)
    (hbotMax : ∀ i, degree μ W i = minDeg hK μ W →
      price μ w i ≤ price μ w (botAnchor hK μ W)) :
    FaceKKTSelectedExtra hK μ one W β (AdmissibleZero μ W β) w := by
  have hrc := equalRowCost_eq_half_sub_beta_s one feas.1 face hdens hrc_const
  have hblk := allBotBlockedCheap_of_highBlocked hK feas.1 feas.2.1 β w res.highBlockedBottomCheap
  exact {
    botBlockedCheap := hblk _ rfl
    botRowCost := hrc (botAnchor hK μ W)
    priceCeiling := priceCeiling_of_botMaxPrice hK hp feas.2.1 face (hblk _ rfl) hbotMax
    saturation := res.endpointSaturation
    noBottomOnly := faceKKT_equalRowCost_noBottomOnly hK hp one feas face hs hdens hβ hrc hblk
    mixedPos := faceKKT_equalRowCost_mixedPos hK hp one feas face hs hdens hβ hrc hblk
  }

/-- **`MasterGlue.pathA_exhaustion` Directly from `MinimalSelectedResidual` — ZERO `priceCeiling`!**
Also delivers `1/2 ≤ p bot < 1` unconditionally in all branches AND `massR = 0`, `0 < massU`
in every interior branch! -/
theorem faceKKT_equalRowCost_pathA_exhaustion_realY0 (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {w : List (R × Triple K)}
    (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    (hs : 0 < totalMarkedMass w) (hdens : density μ W = 1 / 2) (hhi : β < realY0)
    {c : R} (hrc_const : ∀ i, rowCost μ W (price μ w) i = c)
    (res : MinimalSelectedResidual hK μ one W β w) :
    let x := faceBotProfile hK μ one W β w
    (x.m < 1 / 2 ∧ 1 / 2 < x.D ∧ x.m < x.t ∧ x.t ≤ x.D ∧
      1 / 2 ≤ x.star.q ∧ x.star.q < 1 ∧ 0 < x.D + x.t - 1 ∧
      0 < 3 * x.s ∧ 3 * x.s < 1 / 2) ∧
    (MasterGlue.Interior x → massR hK μ W w = 0 ∧ 0 < massU hK μ W w) ∧
    (x.β ≤ 263 / 182 ∨
     MasterGlue.MasterContext x realY0 ∧
       (MasterGlue.Leaf1 x ∨ MasterGlue.Leaf2 x ∨ MasterGlue.Leaf3 x ∨ MasterGlue.Leaf4 x)) := by
  have hβ183 : β ≤ 183 / 125 := Std.le_trans (Std.le_of_lt hhi) realY0_le_183_div_125_l
  have hβ32 : β < 3 / 2 := Std.lt_trans hhi realY0_lt_three_halves_l
  have hdens_ge : 1 / 2 ≤ density μ W := Std.le_of_eq hdens.symm
  have hrc := equalRowCost_eq_half_sub_beta_s one feas.1 face hdens hrc_const
  have hblk := allBotBlockedCheap_of_highBlocked hK feas.1 feas.2.1 β w res.highBlockedBottomCheap
  have hsep := faceKKT_minDeg_lt_half_lt_maxDeg hK hp one feas.2.1 face hs hdens_ge hβ32
  have h2m := faceKKT_twoBottom_unconditional hK hp one feas face hs hdens_ge hβ183
  have hroot := bottomRoot_unconditional_on_admissibleZero hK hp one feas face hs hdens_ge hβ32
  have hbotB := allBot_price_ge_half hK hp one feas.1 feas.2.1 face hs hdens_ge hβ32 hblk _ rfl
  have hopp := faceKKT_opposite_unconditional hK hp one feas face hs hdens_ge hβ32
  have hpm := faceKKT_priceMass_unconditional hp one face hs hdens_ge hβ32
  refine ⟨⟨hsep.1, hsep.2, ?_, ?_, hbotB.1, hbotB.2, hopp, hpm.1, hpm.2⟩,
    fun hInt => ⟨faceKKT_equalRowCost_massR_eq_zero hK hp one feas face hs hdens hβ183 hrc hblk hInt,
                 faceKKT_equalRowCost_mixedPos hK hp one feas face hs hdens hβ183 hrc hblk hInt⟩,
    MasterGlue.pathA_exhaustion (x := faceBotProfile hK μ one W β w)
      hhi realY0_lt_1463878_l
      (fun _ => faceKKT_equalRowCost_to_selected hK hp one feas face hs hdens hβ183 hrc_const res)⟩
  · change minDeg hK μ W < β - minDeg hK μ W - maxDeg hK μ W; grind only
  · change β - minDeg hK μ W - maxDeg hK μ W ≤ maxDeg hK μ W; grind only

/-- **Full  `faceKKT_honest_dichotomy_realY0` (with `Leaf4RawBills.VertexLaws`)**
directly from `MinimalSelectedResidual` + `hbotMax` (using `faceKKT_equalRowCost_to_selectedExtra`). -/
theorem faceKKT_equalRowCost_honest_dichotomy_realY0 (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {w : List (R × Triple K)}
    (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    (hs : 0 < totalMarkedMass w) (hdens : density μ W = 1 / 2) (hhi : β < realY0)
    {c : R} (hrc_const : ∀ i, rowCost μ W (price μ w) i = c)
    (res : MinimalSelectedResidual hK μ one W β w)
    (hbotMax : ∀ i, degree μ W i = minDeg hK μ W →
      price μ w i ≤ price μ w (botAnchor hK μ W)) :
    let x := faceBotProfile hK μ one W β w
    let st := faceState hK μ one W β w
    (x.m < 1 / 2 ∧ 1 / 2 < x.D ∧ x.m < x.t ∧ x.t ≤ x.D ∧
      1 / 2 ≤ x.star.q ∧ x.star.q < 1 ∧ 0 < x.D + x.t - 1 ∧
      0 < 3 * x.s ∧ 3 * x.s < 1 / 2) ∧
    (x.β ≤ 263 / 182 ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf1 x) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf2 x) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf3 x) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf4 x ∧ x.star.q = 1 / 2) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf4 x ∧ x.w = 0) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf4 x ∧ st.Interior ∧
      1 / 2 < x.star.q ∧ x.star.q < 1 ∧ 0 < x.w ∧ 0 < x.u ∧ 0 < x.q_m ∧
      x.r = 0 ∧ 0 < x.D + x.t - 1 ∧
      Leaf4RawBills.VertexLaws st (faceObserved hK μ one W β w))) :=
  faceKKT_honest_dichotomy_realY0 hK hp one feas face hs hdens hhi
    (faceKKT_equalRowCost_to_selectedExtra hK hp one feas face hs hdens
      (Std.le_trans (Std.le_of_lt hhi) realY0_le_183_div_125_l) hrc_const res hbotMax)

/-- **END-TO-END FINITE-GRAPH HALF-DENSITY BRIDGE INTO `MasterGlue.Selected` & `pathA_exhaustion`**:
Starts solely from ANY finite simple graph `G` (`n ≥ 1`) with `4 * e(G) > n^2` and
triangle degree-sum cap `B * n` (`B < realY0`). Invokes
`HalfDensityMaximizerBridge.finite_graph_half_density_maximizer` to produce a positive-support
exact `density = 1/2` critical-cap maximizer `(μ, W)` + `the imported interfaces` witness `w` on
`AdmissibleZero`, discharges ALL unconditional invariants (`botRowCost`, `bottomRoot`,
`twoBottom`, `minDeg < 1/2 < maxDeg`, `1 < D + t`, `0 < 3*s < 1/2`, `cheap_allowed_at_any_minDeg`),
and supplies the direct constructor into `MasterGlue.Selected` and `MasterGlue.pathA_exhaustion`
requiring only `MinimalSelectedResidual`, without `priceCeiling`, `noBottomOnly`,
`mixedPos`, or all-pair complementarity. -/
theorem finite_graph_half_density_to_selected_and_pathA {n : Nat} (hn : 0 < n)
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n) {B : R}
    (he : 4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2)
    (cap : FiniteGraphToStepGraphon.FiniteCap G B) (hB : B < realY0) :
    ∃ (β : R) (m : Nat) (hm : 0 < m) (μ : Fin m → R) (one : fsum μ = 1)
      (W : Kernel m R) (w : List (R × Triple m)),
      1 ≤ β ∧ β < B ∧ β < realY0 ∧
      (∀ i, 0 < μ i) ∧
      FeasibleStep m μ β W ∧
      density μ W = 1 / 2 ∧
      FaceKKT μ one W β (AdmissibleZero μ W β) w ∧
      0 < totalMarkedMass w ∧
      (∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w) ∧
      minDeg hm μ W < 1 / 2 ∧ 1 / 2 < maxDeg hm μ W ∧
      2 * minDeg hm μ W + maxDeg hm μ W < β ∧
      β ≤ minDeg hm μ W + 2 * maxDeg hm μ W ∧
      0 < maxDeg hm μ W + (β - minDeg hm μ W - maxDeg hm μ W) - 1 ∧
      0 < 3 * totalMarkedMass w ∧ 3 * totalMarkedMass w < 1 / 2 ∧
      (∀ l i, degree μ W l = minDeg hm μ W →
        degree μ W i < β - minDeg hm μ W - maxDeg hm μ W →
        Allowed W (AdmissibleZero μ W β) l i) ∧
      (MinimalSelectedResidual hm μ one W β w →
        MasterGlue.Selected (faceBotProfile hm μ one W β w) ∧
        (MasterGlue.Interior (faceBotProfile hm μ one W β w) →
          massR hm μ W w = 0 ∧ 0 < massU hm μ W w) ∧
        (β ≤ 263 / 182 ∨
         MasterGlue.MasterContext (faceBotProfile hm μ one W β w) realY0 ∧
           (MasterGlue.Leaf1 (faceBotProfile hm μ one W β w) ∨
            MasterGlue.Leaf2 (faceBotProfile hm μ one W β w) ∨
            MasterGlue.Leaf3 (faceBotProfile hm μ one W β w) ∨
            MasterGlue.Leaf4 (faceBotProfile hm μ one W β w)))) := by
  obtain ⟨β, h1β, hβB, hβY0, _, _, _, Y, _, _, _, hSupp⟩ :=
    HalfDensityMaximizerBridge.finite_graph_half_density_maximizer hn G he cap hB
  obtain ⟨m, e, _, _, best, w, hp, hdens, ⟨k0, _⟩, face, hrc, hch_pos, hch_le, _⟩ := hSupp
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le k0.val) k0.isLt
  let μ : Fin m → R := fun k => Y.1 (e k)
  let W : Kernel m R := fun k l => Y.2 (e k) (e l)
  let one : fsum μ = 1 := best.1.1.2
  have feas : FeasibleStep m μ β W := best.1.2
  have hs : 0 < totalMarkedMass w := Std.lt_of_lt_of_le hch_pos hch_le
  have hβ183 : β ≤ 183 / 125 := Std.le_trans (Std.le_of_lt hβY0) realY0_le_183_div_125_l
  have hβ32 : β < 3 / 2 := Std.lt_trans hβY0 realY0_lt_three_halves_l
  have hdens_ge : 1 / 2 ≤ density μ W := Std.le_of_eq hdens.symm
  have hsep := faceKKT_minDeg_lt_half_lt_maxDeg hm hp one feas.2.1 face hs hdens_ge hβ32
  have h2m := faceKKT_twoBottom_unconditional hm hp one feas face hs hdens_ge hβ183
  have hroot := bottomRoot_unconditional_on_admissibleZero hm hp one feas face hs hdens_ge hβ32
  have hopp := faceKKT_opposite_unconditional hm hp one feas face hs hdens_ge hβ32
  have hpm := faceKKT_priceMass_unconditional hp one face hs hdens_ge hβ32
  refine ⟨β, m, hm, μ, one, W, w, h1β, hβB, hβY0, hp, feas, hdens, face, hs, hrc,
    hsep.1, hsep.2, h2m, hroot, hopp, hpm.1, hpm.2,
    fun l i hl hi => cheap_allowed_at_any_minDeg hm feas.1 feas.2.1 β hl hi,
    fun res => ?_⟩
  have hsel := faceKKT_equalRowCost_to_selected hm hp one feas face hs hdens hβ183 hrc res
  have hexh := faceKKT_equalRowCost_pathA_exhaustion_realY0 hm hp one feas face hs hdens hβY0 hrc res
  exact ⟨hsel, hexh.2.1, hexh.2.2⟩

end ComposedMasterBridges

/-!
================================================================================
SECTION 6: CONCRETE NON-VACUOUS & SHARPNESS FINITE CONTROLS
================================================================================
-/

section ConcreteControls

open Erdos1033.ExtremalPriceCeilingAndBottomLaws.ThreeCellSubThreeHalvesControl

private theorem fin3_cases_l (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨k, hk⟩
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | _ + 3 => omega

private theorem single_cycle_face {K : Nat} {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} (box : Box W) {β a : R} {t : Triple K} {A : Mask K}
    (ha : 0 ≤ a) (ht : Tight μ W β t)
    (signs : PairSigns W A (price μ (cyclic [(a, t)]))) :
    FaceKKT μ one W β A (cyclic [(a, t)]) := by
  let w := cyclic [(a, t)]
  have rot : ∀ u, Tight μ W β u → Tight μ W β (rotate u) := fun ⟨i, j, k⟩ ⟨⟨ij, jk, ki⟩, hs⟩ =>
    ⟨⟨jk, ki, ij⟩, by unfold slots at hs ⊢; dsimp [rotate]; grind only⟩
  have supp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
    intro z hz
    have third : 0 ≤ a / 3 := by grind only
    simp only [w, cyclic, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨third, ht⟩
    · exact ⟨third, rot t ht⟩
    · exact ⟨third, rot _ (rot t ht)⟩
  have total := mean_price μ hp w
  refine ⟨supp, table_support μ W β w supp, cyclic_weight [(a, t)], fun i =>
    ⟨price_nonnegative μ hp w (fun z hz => (supp z hz).1) i, cyclic_first_price μ [(a, t)] i⟩,
    signs, (table_test w (fun _ => 1)).symm, total,
    paid_degree μ hp W β w (fun z hz => (supp z hz).2), fun i => ?_⟩
  have inputs : FaceStarInputs μ one W A w i :=
    ⟨marginal_test μ hp w, box i, signs.occupied i, signs.nonfull i, total⟩
  exact ⟨inputs, face_star_filling inputs⟩

private theorem threeCell_allPair_impossible (w' : List (R × Triple 3))
    (allPairs : Complementary WS (price μS w'))
    (balance : mean μS (price μS w') = 3 * totalMarkedMass w')
    (paid : mean μS (fun i => price μS w' i * degree μS WS i) = βS * totalMarkedMass w') :
    False := by
  have diag (i : Fin 3) := (allPairs i i).1 (by simp [WS]; grind only)
  have d0 := diag 0; have d1 := diag 1; have d2 := diag 2
  have edge01 := (allPairs 0 1).2 (by change (0 : R) < 1; grind only)
  have edge02 := (allPairs 0 2).2 (by change (0 : R) < 1; grind only)
  have twice (i : Fin 3) : 2 * price μS w' i = 1 := by
    rcases fin3_cases_l i with rfl | rfl | rfl <;> apply Std.le_antisymm <;> grind only
  have half : price μS w' = fun _ => 1 / 2 := by
    funext i; have := twice i; grind only
  rw [half, mean_const_l μS μS_one (1 / 2)] at balance
  rw [half, mean_scale_l] at paid
  change (1 / 2 : R) * density μS WS = βS * totalMarkedMass w' at paid
  rw [WS_density] at paid
  dsimp only [βS] at paid
  grind only

/-- **Positive Non-Vacuous Control (`ThreeCellSubThreeHalvesControl`, `β = 46/31 < 3/2`)**:
Checks `AllBotBlockedCheap`, the bottom-price bounds, `bottomRoot_unconditional_on_admissibleZero`,
`priceCeiling_of_botMaxPrice`, and the exact `qAvg` on the explicit sub-`3/2` witness.
No marked table satisfies the
full all-pair laws, written out in the last conjunct. -/
theorem control_subThreeHalves_allBotBlockedCheap_and_qAvg :
    let h3 : 0 < 3 := by omega
    let μ := μS
    let one := μS_one
    let W := WS
    let β := βS
    let w := wS
    β < 3 / 2 ∧
    AllBotBlockedCheap h3 μ W (AdmissibleZero μ W β) w ∧
    (∀ l, degree μ W l = minDeg h3 μ W → 1 / 2 ≤ price μ w l ∧ price μ w l < 1) ∧
    (∀ i, price μ w i ≤ price μ w (botAnchor h3 μ W)) ∧
    β ≤ minDeg h3 μ W + 2 * maxDeg h3 μ W ∧
    qAvg h3 μ W w = 1 / 2 ∧
    (∀ w' : List (R × Triple 3),
      let mass := weightAt w'
      let p := price μ w'
      let s := totalMarkedMass w'
      ¬ ((∀ t, 0 ≤ mass t ∧ (¬ Tight μ W β t → mass t = 0)) ∧
        (∀ i, 0 ≤ p i ∧ p i = (μ i)⁻¹ * tripleIntegral mass (multiplicity i)) ∧
        s = tripleIntegral mass (fun _ => 1) ∧ Complementary W p ∧
        (∀ i j, 0 < W i j → W i j < 1 → p i + p j = 1) ∧
        mean μ p = 3 * s ∧ mean μ (fun i => p i * degree μ W i) = β * s ∧
        mean μ (fun i => mean μ (fun j => (1 - W i j) * p i)) = 3 * s - β * s ∧
        mean μ (rowCost μ W p) = density μ W - β * s ∧
        (density μ W = 1/2 → mean μ (rowCost μ W p) = 1/2 - β * s) ∧
        ∀ a, MasterGlue.StarInputs (anchorStar μ one W w' a) (degree μ W a) (rowCost μ W p a) s ∧
          MasterGlue.StarLaws (anchorStar μ one W w' a) (degree μ W a) (rowCost μ W p a) s)) := by
  let h3 : 0 < 3 := by omega
  have hdegs := WS_degs
  have hfeas : FeasibleStep 3 μS βS WS := ⟨WS_symm, WS_box, WS_cap⟩
  have hsmall : βS < 3 / 2 := by unfold βS; grind only
  have hdens : 1 / 2 ≤ density μS WS := by rw [WS_density]; grind only
  have hprices : price μS wS 0 = 9 / 26 ∧ price μS wS 1 = 1 / 2 ∧ price μS wS 2 = 1 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [wS, cyclic_price]
    · change ((9 / 62 : R) * (1 + 0 + 0) + 0) / (13 / 31) = 9 / 26; grind only
    · change ((9 / 62 : R) * (0 + 1 + 0) + 0) / (9 / 31) = 1 / 2; grind only
    · change ((9 / 62 : R) * (0 + 0 + 1) + 0) / (9 / 31) = 1 / 2; grind only
  have htight : Tight μS WS βS (0, 1, 2) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · change (0 : R) < 1; grind only
    · change (0 : R) < 1 / 9; grind only
    · change (0 : R) < 1; grind only
    · change degree μS WS 0 + degree μS WS 1 + degree μS WS 2 = 46 / 31
      rw [hdegs.1, hdegs.2.1, hdegs.2.2]; grind only
  have signs : PairSigns WS (AdmissibleZero μS WS βS) (price μS wS) := by
    have half (i : Fin 3) : price μS wS i ≤ 1 / 2 := by
      rcases fin3_cases_l i with rfl | rfl | rfl
      · rw [hprices.1]; grind only
      · exact Std.le_of_eq hprices.2.1
      · exact Std.le_of_eq hprices.2.2
    refine ⟨fun i j _ => by have := half i; have := half j; grind only, fun i j hall nf => ?_⟩
    rcases hall with pos | extra
    · rcases fin3_cases_l i with rfl | rfl | rfl <;> rcases fin3_cases_l j with rfl | rfl | rfl
      all_goals first
        | exact (Std.lt_irrefl (show (0 : R) < 0 from pos)).elim
        | exact (Std.lt_irrefl (show (1 : R) < 1 from nf)).elim
        | (rw [hprices.2.1, hprices.2.2]; grind only)
    · exact (WS_admissibleZero_empty i j extra).elim
  have face : FaceKKT μS μS_one WS βS (AdmissibleZero μS WS βS) wS :=
    single_cycle_face μS_pos μS_one WS_box (a := 9 / 62) (by grind only) htight signs
  have hs : 0 < totalMarkedMass wS := positive_mass_of_allowed_nonfull (i := 1) (j := 2)
    μS_pos face (.inl htight.1.2.1) (by change (1 / 9 : R) < 1; grind only)
  have hm_eq : minDeg h3 μS WS = 14 / 31 := by
    apply Std.le_antisymm
    · have h := argMin_le h3 (degree μS WS) 1; rw [hdegs.2.1] at h; exact h
    · unfold minDeg
      rcases fin3_cases_l (botAnchor h3 μS WS) with h | h | h
      · rw [h, hdegs.1]; grind only
      · exact Std.le_of_eq (h ▸ hdegs.2.1.symm)
      · exact Std.le_of_eq (h ▸ hdegs.2.2.symm)
  have hp_eval : ∀ l : Fin 3, degree μS WS l = 14 / 31 → price μS wS l = 1 / 2 := by
    intro l hl
    have hnot0 : l ≠ 0 := by intro h0; rw [h0, hdegs.1] at hl; grind only
    rcases fin3_cases_l l with rfl | rfl | rfl
    · exact (hnot0 rfl).elim
    · exact hprices.2.1
    · exact hprices.2.2
  have hblk : AllBotBlockedCheap h3 μS WS (AdmissibleZero μS WS βS) wS := by
    intro l hl i hna
    have hl_eq : degree μS WS l = 14 / 31 := by rw [hl, hm_eq]
    have hpl : price μS wS l = 1 / 2 := hp_eval l hl_eq
    have hi_ne0 : i ≠ 0 := by
      intro h0; subst h0
      have hl_ne0 : l ≠ 0 := by intro e; rw [e, hdegs.1] at hl_eq; grind only
      apply hna; left
      rcases fin3_cases_l l with rfl | rfl | rfl
      · exact (hl_ne0 rfl).elim
      · change (0 : R) < 1; grind only
      · change (0 : R) < 1; grind only
    have hi_deg : degree μS WS i = 14 / 31 := by
      rcases fin3_cases_l i with rfl | rfl | rfl
      · exact (hi_ne0 rfl).elim
      · exact hdegs.2.1
      · exact hdegs.2.2
    have hpi := hp_eval i hi_deg
    grind only
  have hbotB := allBot_price_ge_half h3 μS_pos μS_one WS_symm WS_box
    face hs hdens hsmall hblk
  have hbot_p : price μS wS (botAnchor h3 μS WS) = 1 / 2 := hp_eval _ hm_eq
  have hceil := priceCeiling_of_botMaxPrice h3 μS_pos WS_box face (hblk _ rfl) fun i hi =>
    Std.le_of_eq ((hp_eval i (hi.trans hm_eq)).trans hbot_p.symm)
  have hroot := bottomRoot_unconditional_on_admissibleZero h3 μS_pos μS_one
    hfeas face hs hdens hsmall
  have hq_val : qAvg h3 μS WS wS = 1 / 2 := by
    unfold qAvg
    have hnum : mean μS (fun i => if degree μS WS i = minDeg h3 μS WS then price μS wS i else 0) =
        (1 / 2 : R) * botMeasure h3 μS WS := by
      unfold botMeasure
      rw [← mean_scale_l]
      unfold mean; refine fsum_congr fun i => ?_
      by_cases hi : degree μS WS i = minDeg h3 μS WS
      · simp only [hi, ite_true]
        rw [hp_eval i (by rw [hi, hm_eq])]; grind only
      · simp only [hi, ite_false]; grind only
    rw [hnum]
    have hμ_ne : botMeasure h3 μS WS ≠ 0 := by
      have := botMeasure_pos h3 μS_pos WS
      grind only
    rw [Field.div_eq_mul_inv]
    have hinv := Field.mul_inv_cancel hμ_ne
    calc ((1 / 2 : R) * botMeasure h3 μS WS) * (botMeasure h3 μS WS)⁻¹
        = (1 / 2 : R) * (botMeasure h3 μS WS * (botMeasure h3 μS WS)⁻¹) := by grind only
      _ = 1 / 2 := by rw [hinv]; grind only
  exact ⟨hsmall, hblk, hbotB, hceil, hroot, hq_val, fun w' h =>
    threeCell_allPair_impossible w' h.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1⟩

/-- **Endpoint Geometry Tightness Control (3-Cell `t = D`, Exact Equality in `codegree`,
`room₀`, AND `room₁`)**:
`μ = (3/5, 1/5, 1/5)`, `W = K_3`, `β = 2`, `w = cyclic [(1/10, (0, 1, 2))]` on `emptyMask`.
Verifies that `endpoint_codegree_unconditional` and `endpoint_shore_rooms_unconditional` are
non-vacuous and achieve exact equality `2 * (D - 1/2) = 3/5 = ℓ` and
`D = 4/5 = capacity₀ k = capacity₁ k`! -/
theorem control_endpoint_geometry_sharp_equality :
    let h3 : 0 < 3 := by omega
    let μ : Fin 3 → R := fun i => if i = 0 then 3 / 5 else 1 / 5
    let W : Kernel 3 R := fun i j => if i = j then 0 else 1
    let β : R := 2
    let w : List (R × Triple 3) := cyclic [((1 / 10 : R), (0, 1, 2))]
    ∃ (_ : ∀ i, 0 < μ i) (one : fsum μ = 1) (_ : FeasibleStep 3 μ β W)
      (_ : FaceKKT μ one W β (fun _ _ => False) w)
      (k : (faceBotProfile h3 μ one W β w).Cut),
      (faceBotProfile h3 μ one W β w).globalCut k ∧
      minDeg h3 μ W = 2 / 5 ∧
      maxDeg h3 μ W = 4 / 5 ∧
      β - minDeg h3 μ W - maxDeg h3 μ W = maxDeg h3 μ W ∧
      2 * (maxDeg h3 μ W - 1 / 2) = botMeasure h3 μ W ∧
      (faceBotProfile h3 μ one W β w).capacity₀ k = maxDeg h3 μ W ∧
      (faceBotProfile h3 μ one W β w).capacity₁ k = maxDeg h3 μ W := by
  let h3 : 0 < 3 := by omega
  let μ : Fin 3 → R := fun i => if i = 0 then 3 / 5 else 1 / 5
  let W : Kernel 3 R := fun i j => if i = j then 0 else 1
  let β : R := 2
  let wRaw : List (R × Triple 3) := [((1 / 10 : R), (0, 1, 2))]
  let w : List (R × Triple 3) := cyclic wRaw
  have hp : ∀ i : Fin 3, 0 < μ i := fun i => by dsimp [μ]; split <;> grind only
  have one : fsum μ = 1 := by
    change (3 / 5 : R) + ((1 / 5) + ((1 / 5) + 0)) = 1; grind only
  have hsym : Symmetric W := fun i j => by
    dsimp [W]; by_cases h : i = j <;> simp [h, Ne.symm]
  have hbox : Box W := fun i j => by dsimp [W]; split <;> constructor <;> grind only
  have hd0 : degree μ W 0 = 2 / 5 := by
    change (3 / 5 : R) * 0 + ((1 / 5) * 1 + ((1 / 5) * 1 + 0)) = 2 / 5; grind only
  have hd1 : degree μ W 1 = 4 / 5 := by
    change (3 / 5 : R) * 1 + ((1 / 5) * 0 + ((1 / 5) * 1 + 0)) = 4 / 5; grind only
  have hd2 : degree μ W 2 = 4 / 5 := by
    change (3 / 5 : R) * 1 + ((1 / 5) * 1 + ((1 / 5) * 0 + 0)) = 4 / 5; grind only
  have hcap : Capped μ W β := by
    rintro ⟨a, b, d⟩ ⟨hab, hbd, hda⟩
    unfold slots
    rcases fin3_cases_l a with rfl | rfl | rfl <;>
      rcases fin3_cases_l b with rfl | rfl | rfl <;>
      rcases fin3_cases_l d with rfl | rfl | rfl
    all_goals first
      | (change (0 : R) < 0 at hab; grind only)
      | (change (0 : R) < 0 at hbd; grind only)
      | (change (0 : R) < 0 at hda; grind only)
      | (try rw [hd0]; try rw [hd1]; try rw [hd2]; dsimp [β]; grind only)
  have feas : FeasibleStep 3 μ β W := ⟨hsym, hbox, hcap⟩
  have hpeval : price μ wRaw 0 = 1 / 6 ∧ price μ wRaw 1 = 1 / 2 ∧ price μ wRaw 2 = 1 / 2 := by
    have step : ∀ a : Fin 3, μ a * price μ wRaw a =
        atoms wRaw (fun t => slots t (fun j => if j = a then (1 : R) else 0)) := fun a => by
      have hm := marginal_test μ hp wRaw (fun j => if j = a then (1 : R) else 0)
      have hexp : mean μ (fun j => price μ wRaw j * (if j = a then (1 : R) else 0)) =
          μ a * price μ wRaw a := by
        change μ 0 * _ + (μ 1 * _ + (μ 2 * _ + 0)) = _
        rcases fin3_cases_l a with rfl | rfl | rfl <;>
          (simp only [Fin.isValue]; grind only)
      rw [← hexp]; exact hm
    refine ⟨?_, ?_, ?_⟩
    · have h := step 0
      change (3 / 5 : R) * price μ wRaw 0 = (1 / 10) * (1 + 0 + 0) + 0 at h
      grind only
    · have h := step 1
      change (1 / 5 : R) * price μ wRaw 1 = (1 / 10) * (0 + 1 + 0) + 0 at h
      grind only
    · have h := step 2
      change (1 / 5 : R) * price μ wRaw 2 = (1 / 10) * (0 + 0 + 1) + 0 at h
      grind only
  have tight : Tight μ W β (0, 1, 2) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · change (0 : R) < 1; grind only
    · change (0 : R) < 1; grind only
    · change (0 : R) < 1; grind only
    · unfold slots; rw [hd0, hd1, hd2]; dsimp [β]; grind only
  have hsigns : PairSigns W (fun _ _ => False) (price μ w) := by
    have hp0 : price μ w 0 = 1 / 6 := by rw [cyclic_price, hpeval.1]
    have hp1 : price μ w 1 = 1 / 2 := by rw [cyclic_price, hpeval.2.1]
    have hp2 : price μ w 2 = 1 / 2 := by rw [cyclic_price, hpeval.2.2]
    have half (i : Fin 3) : price μ w i ≤ 1 / 2 := by
      rcases fin3_cases_l i with rfl | rfl | rfl
      · rw [hp0]; grind only
      · exact Std.le_of_eq hp1
      · exact Std.le_of_eq hp2
    refine ⟨fun i j _ => ?_, fun i j hall hnf => ?_⟩
    · have := half i; have := half j; grind only
    · rcases hall with hpos | hfalse
      · by_cases he : i = j
        · rw [show W i j = 0 by simp [W, he]] at hpos
          exact (Std.lt_irrefl hpos).elim
        · rw [show W i j = 1 by simp [W, he]] at hnf
          exact (Std.lt_irrefl hnf).elim
      · exact hfalse.elim
  have face : FaceKKT μ one W β (fun _ _ => False) w :=
    single_cycle_face hp one hbox (a := 1 / 10) (by grind only) tight hsigns
  have hm_eq : minDeg h3 μ W = 2 / 5 := by
    apply Std.le_antisymm
    · have := argMin_le h3 (degree μ W) 0; rw [hd0] at this; exact this
    · unfold minDeg
      rcases fin3_cases_l (botAnchor h3 μ W) with h | h | h
      · rw [h, hd0]; grind only
      · rw [h, hd1]; grind only
      · rw [h, hd2]; grind only
  have hD_eq : maxDeg h3 μ W = 4 / 5 := by
    apply Std.le_antisymm
    · unfold maxDeg
      rcases fin3_cases_l (topAnchor h3 μ W) with h | h | h
      · rw [h, hd0]; grind only
      · rw [h, hd1]; grind only
      · rw [h, hd2]; grind only
    · have := le_argMax h3 (degree μ W) 1; rw [hd1] at this; exact this
  have hEnd : β - minDeg h3 μ W - maxDeg h3 μ W = maxDeg h3 μ W := by
    rw [hm_eq, hD_eq]; dsimp [β]; grind only
  have hbot0 : botAnchor h3 μ W = 0 := by
    rcases fin3_cases_l (botAnchor h3 μ W) with h | h | h
    · exact h
    · exfalso; have h1 : degree μ W 1 = 2 / 5 := by rw [← h]; exact hm_eq
      rw [hd1] at h1; grind only
    · exfalso; have h2 : degree μ W 2 = 2 / 5 := by rw [← h]; exact hm_eq
      rw [hd2] at h2; grind only
  have hqpos : 0 < price μ w (botAnchor h3 μ W) := by
    rw [hbot0, cyclic_price, hpeval.1]; grind only
  let shore (i : Fin 3) := decide (i = 1)
  let k : (faceBotProfile h3 μ one W β w).Cut := ⟨shore, trivial⟩
  have hk : (faceBotProfile h3 μ one W β w).globalCut k := by
    intro i j ⟨hpos, hsum⟩
    change minDeg h3 μ W + maxDeg h3 μ W < degree μ W i + degree μ W j at hsum
    rw [hm_eq, hD_eq] at hsum
    change shore i ≠ shore j
    rcases fin3_cases_l i with rfl | rfl | rfl <;>
      rcases fin3_cases_l j with rfl | rfl | rfl
    all_goals first
      | exact of_decide_eq_true rfl
      | exact (Std.lt_irrefl (show (0 : R) < 0 from hpos)).elim
      | (rw [hd0, hd2] at hsum; exfalso; grind only)
  have hcodeg := endpoint_codegree_unconditional h3 hp one feas face hEnd hqpos
  have hrooms := endpoint_shore_rooms_unconditional h3 hp one feas face
    (by rw [hm_eq, hD_eq]; grind only) hEnd hqpos k hk
  have hℓ : botMeasure h3 μ W = 3 / 5 := by
    unfold botMeasure
    change μ 0 * (if degree μ W 0 = minDeg h3 μ W then (1 : R) else 0) +
      (μ 1 * (if degree μ W 1 = minDeg h3 μ W then (1 : R) else 0) +
       (μ 2 * (if degree μ W 2 = minDeg h3 μ W then (1 : R) else 0) + 0)) = 3 / 5
    rw [hm_eq, hd0, hd1, hd2]
    have h1f : ¬ ((4 / 5 : R) = 2 / 5) := by grind only
    simp only [h1f, ite_true, ite_false]
    change (3 / 5 : R) * 1 + ((1 / 5) * 0 + ((1 / 5) * 0 + 0)) = 3 / 5; grind only
  have hE0 : mean μ (fun i => if minDeg h3 μ W < degree μ W i ∧ k.val i = true then (1 : R) else 0) = 1 / 5 := by
    let f (i : Fin 3) : R := if minDeg h3 μ W < degree μ W i ∧ k.val i = true then 1 else 0
    change μ 0 * f 0 + (μ 1 * f 1 + (μ 2 * f 2 + 0)) = 1 / 5
    dsimp only [f]
    rw [hm_eq, hd0, hd1, hd2]
    have hf0 : ¬ ((2 / 5 : R) < 2 / 5 ∧ k.val (0 : Fin 3) = true) := by intro h; exact Std.lt_irrefl h.1
    have ht1 : (2 / 5 : R) < 4 / 5 ∧ k.val (1 : Fin 3) = true := ⟨by grind only, rfl⟩
    simp only [hf0, ht1, ite_false]
    change (3 / 5 : R) * 0 + ((1 / 5) * 1 + ((1 / 5) * 0 + 0)) = 1 / 5; grind only
  have hE1 : mean μ (fun i => if minDeg h3 μ W < degree μ W i ∧ k.val i = false then (1 : R) else 0) = 1 / 5 := by
    let f (i : Fin 3) : R := if minDeg h3 μ W < degree μ W i ∧ k.val i = false then 1 else 0
    change μ 0 * f 0 + (μ 1 * f 1 + (μ 2 * f 2 + 0)) = 1 / 5
    dsimp only [f]
    rw [hm_eq, hd0, hd1, hd2]
    have hf0 : ¬ ((2 / 5 : R) < 2 / 5 ∧ k.val (0 : Fin 3) = false) := by intro h; exact Std.lt_irrefl h.1
    have ht2 : (2 / 5 : R) < 4 / 5 ∧ k.val (2 : Fin 3) = false := ⟨by grind only, rfl⟩
    simp only [hf0, ht2, ite_false]
    change (3 / 5 : R) * 0 + ((1 / 5) * 0 + ((1 / 5) * 1 + 0)) = 1 / 5; grind only
  have _ := hcodeg
  refine ⟨hp, one, feas, face, k, hk, hm_eq, hD_eq, hEnd, ?_, ?_, ?_⟩
  · rw [hD_eq, hℓ]; grind only
  · rw [hrooms.1, hℓ, hE1, hD_eq]; grind only
  · rw [hrooms.2.1, hℓ, hE0, hD_eq]; grind only

end ConcreteControls

/-!
================================================================================
SECTION 7: DEPENDENCY AUDIT ON EVERY PUBLIC THEOREM
================================================================================
-/


end Erdos1033.StepKKTToSelectedExtraBridge
