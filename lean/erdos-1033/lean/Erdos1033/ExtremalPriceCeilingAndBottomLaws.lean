import Erdos1033.UnconditionalAdmissibleKKT

/-!
# Extremal Price Ceiling, Strict Degree Separation, and Cheap-Vertex Bottom Laws

Built on `Erdos1033.UnconditionalAdmissibleKKT.FaceKKT`, with
**zero** all-pair `Complementary` / `Calibrated` assumption (which forces
`3 * density ≤ β` and is vacuous below `3/2`).

Given `EqualRowCostFaceKKT` — positive normalized cell weights `μ`, a symmetric
boxed capped kernel `W` at cap `β` with `density μ W ≥ 1/2`, a genuinely
`Compatible` face `A`, a positive-mass `FaceKKT` witness `w` on `A`, and
equal row cost `∀ i, rowCost μ W (price μ w) i = c` — this module proves:

1. **Row-cost, mass, and degree separation (`m < t ≤ D`, `m < 1/2 < D`, `1 < D + t`):**
   - Unconditionally: `c = density μ W - β * s`, `2 * β * s ≤ density μ W`,
     `1/4 ≤ density μ W / 2 ≤ c ≤ m`, `mean μ (p^2) ≤ (3/2) * s`, and `∀ i, p i < 1`.
   - For `β < 3/2`: `0 < 3 * s < 1/2`, `m < 1/2 < D`, `1 < D + t`, and
     `highMiss` (`∀ i, t < deg i → W (topAnchor) i = 0`).
   - For `β ≤ 14641/10000` (and hence `β < realY0`): **`m < t`** (`2 * m + D < β`)
     unconditionally via the exact quadratic coverage bound
     `1 ≤ D * (2 + β - 3 * D) ≤ (2 + β)^2 / 12 < 1` (margin `1119 / 10^8 > 0`).
   - Whenever `cheapBottomMask ⊆ A` (in particular `A = AdmissibleZero`) or
     `0 < botPrice`: **`t ≤ D`** (`β ≤ m + 2 * D`), giving the exact `MasterGlue`
     dichotomy `(m < t ∧ t < D) ∨ (m < t ∧ t = D)`, plus exact criteria separating
     strict interior `m < t < D` from the `t = D` endpoint.
2. **Exact price ceiling (`1/2 ≤ q < 1`):**
   - `maxPrice < 1` and `botPrice < 1` unconditionally from `FaceKKT`.
   - `1/2 ≤ maxPrice < 1` whenever ANY allowed pair is nonfull (`∃ i j, Allowed W A i j ∧ W i j < 1`),
     in particular whenever `A` is nonempty, `W` has a fractional edge, or on any
     `cheapBottomMask`-containing face at `β ≤ 14641/10000` whenever `W l l < 1`
     (which gives `1/2 ≤ botPrice ≤ maxPrice < 1`) or `∃ i, deg i < t ∧ W l i < 1`.
   - Exact structural obstruction to `maxPrice < 1/2`: `W` must be `{0,1}`-valued,
     `A` must be empty, and on a `cheapBottomMask`-containing face at `β ≤ 14641/10000`,
     `W l l = 1` and `∀ i, deg i < t → W l i = 1`.
3. **Simultaneous joint admissibility & cheap-vertex bottom filling:**
   - Every triangle touching an edge of `cheapBottomMask` has strict slack `< β`
     (whether using 1, 2, or 3 opened edges).
   - Hence `cheapBottomMask` is `Compatible` on its own, `maskUnion A cheapBottomMask`
     is `Compatible` for EVERY `Compatible` face `A`, and `cheapBottomMask ⊆ AdmissibleZero`.
   - On any face containing `cheapBottomMask` (including `AdmissibleZero` and
     `cheapBottomMask` itself), every strictly-cheap vertex `deg i < t` satisfies
     `p l + p i < 1 → W l i = 1`, `1 < p l + p i → W l i = 0`, and
     `W l i < 1 → 1 ≤ p l + p i`.
4. **Four non-vacuous concrete controls** (`K_3` positive & sharpness-negative at `β = 2`,
   `FourCell` at `β = 3/2`, a genuinely non-vacuous `β = 46/31 < 3/2` `EqualRowCostFaceKKT`
   witness with `¬ ExtremalKKT.Calibrated`, and a 4-cell multi-pair `cheapBottomMask`
   simultaneous-compatibility witness at `β = 3/2`).
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace Erdos1033.ExtremalPriceCeilingAndBottomLaws

open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT

local notation "R" => Real1033

/-!
================================================================================
SECTION 0: FINITE SUM, MEAN, TRIPLE-INTEGRAL, AND `realY0` HELPERS
================================================================================
-/

section Helpers

variable {K : Nat}

/-- The butterfly real root `y₀` from `RealRootWitness`. -/
def realY0 : R := Real1033.rootWitness.y₀

theorem realY0_lt_14641_div_10000 : realY0 < 14641 / 10000 := by
  have h := Real1033.decimal_enclosure.2
  change realY0 < 1463877226962 / 1000000000000 at h
  grind only

theorem realY0_lt_three_halves : realY0 < 3 / 2 := by
  have h := realY0_lt_14641_div_10000
  grind only

private theorem fsum_congr_r {f g : Fin K → R} (h : ∀ i, f i = g i) :
    fsum f = fsum g := congrArg fsum (funext h)

private theorem mean_add_r (μ f g : Fin K → R) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  unfold mean
  rw [fsum_congr_r (g := fun i => μ i * f i + μ i * g i) (fun _ => by grind only), fsum_add]

private theorem mean_sub_r (μ f g : Fin K → R) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  unfold mean
  rw [fsum_congr_r (g := fun i => μ i * f i + (-1 : R) * (μ i * g i)) (fun _ => by grind only),
    fsum_add, fsum_scale]
  grind only

private theorem mean_scale_r (μ : Fin K → R) (a : R) (f : Fin K → R) :
    mean μ (fun i => a * f i) = a * mean μ f := by
  unfold mean
  rw [fsum_congr_r (g := fun i => a * (μ i * f i)) (fun _ => by grind only), fsum_scale]

private theorem mean_const_r (μ : Fin K → R) (one : fsum μ = 1) (a : R) :
    mean μ (fun _ => a) = a := by
  unfold mean
  rw [fsum_congr_r (g := fun i => a * μ i) (fun _ => by grind only), fsum_scale, one]
  grind only

private theorem mean_mono_r {μ : Fin K → R} (hp : ∀ i, 0 < μ i) {f g : Fin K → R}
    (h : ∀ i, f i ≤ g i) : mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i))

private theorem mean_nonneg_r {μ : Fin K → R} (hp : ∀ i, 0 < μ i) {f : Fin K → R}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ mean μ f := by
  have hm := mean_mono_r hp h
  have hz : mean μ (fun _ => (0 : R)) = 0 := by
    unfold mean
    rw [fsum_congr_r (g := fun _ => (0 : R)) (fun _ => by grind only), fsum_const]
    grind only
  rw [hz] at hm; exact hm

private theorem mean_lt_of_le_and_lt {μ : Fin K → R} (hp : ∀ i, 0 < μ i) {f g : Fin K → R}
    (hle : ∀ i, f i ≤ g i) {j : Fin K} (hlt : f j < g j) : mean μ f < mean μ g := by
  have hnn : ∀ i, 0 ≤ μ i * (g i - f i) := fun i =>
    OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (by have := hle i; grind only)
  have hpos : 0 < mean μ (fun i => g i - f i) := by
    unfold mean
    refine (fsum_pos_iff hnn).mpr ⟨j, ?_⟩
    exact OrderedRing.mul_pos (hp j) (by grind only)
  rw [mean_sub_r] at hpos
  grind only

private theorem exists_of_mean_lt_r {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (f : Fin K → R) (a : R) (hlt : mean μ f < a) : ∃ i, f i < a := by
  apply byContradiction; intro hno
  have hge : ∀ i, a ≤ f i := fun i => Std.not_lt.mp (fun h => hno ⟨i, h⟩)
  have hm := mean_mono_r hp hge
  rw [mean_const_r μ one a] at hm
  exact Std.not_lt_of_ge hm hlt

private theorem exists_of_fsum_pos {f : Fin K → R} (hnn : ∀ i, 0 ≤ f i) (hpos : 0 < fsum f) :
    ∃ i, 0 < f i := (fsum_pos_iff hnn).mp hpos

private theorem tripleIntegral_congr_r (mass : Triple K → R) {f g : Triple K → R}
    (h : ∀ t, f t = g t) : tripleIntegral mass f = tripleIntegral mass g := by
  unfold tripleIntegral
  exact fsum_congr_r fun i => fsum_congr_r fun j => fsum_congr_r fun k => by rw [h (i, j, k)]

private theorem tripleIntegral_mono_r {mass f g : Triple K → R}
    (hm : ∀ t, 0 ≤ mass t) (hfg : ∀ t, 0 < mass t → f t ≤ g t) :
    tripleIntegral mass f ≤ tripleIntegral mass g := by
  unfold tripleIntegral
  refine fsum_mono fun i => fsum_mono fun j => fsum_mono fun k => ?_
  by_cases hp : 0 < mass (i, j, k)
  · exact OrderedRing.mul_le_mul_of_nonneg_left (hfg (i, j, k) hp) (Std.le_of_lt hp)
  · have hz : mass (i, j, k) = 0 := Std.le_antisymm (Std.not_lt.mp hp) (hm (i, j, k))
    rw [hz]; grind only

private theorem exists_of_tripleIntegral_pos_r {mass f : Triple K → R}
    (hm : ∀ t, 0 ≤ mass t) (hf : ∀ t, 0 ≤ f t) (hpos : 0 < tripleIntegral mass f) :
    ∃ t, 0 < mass t ∧ 0 < f t := by
  unfold tripleIntegral at hpos
  have h1 : ∀ i, 0 ≤ fsum fun j => fsum fun k => mass (i, j, k) * f (i, j, k) := fun i =>
    fsum_nonneg fun j => fsum_nonneg fun k => OrderedRing.mul_nonneg (hm _) (hf _)
  obtain ⟨i, hi⟩ := exists_of_fsum_pos h1 hpos
  have h2 : ∀ j, 0 ≤ fsum fun k => mass (i, j, k) * f (i, j, k) := fun j =>
    fsum_nonneg fun k => OrderedRing.mul_nonneg (hm _) (hf _)
  obtain ⟨j, hj⟩ := exists_of_fsum_pos h2 hi
  have h3 : ∀ k, 0 ≤ mass (i, j, k) * f (i, j, k) := fun k =>
    OrderedRing.mul_nonneg (hm _) (hf _)
  obtain ⟨k, hk⟩ := exists_of_fsum_pos h3 hj
  have hmp : 0 < mass (i, j, k) := by
    apply Std.not_le.mp; intro hle
    have hz : mass (i, j, k) = 0 := Std.le_antisymm hle (hm _)
    rw [hz] at hk; grind only
  have hfp : 0 < f (i, j, k) := by
    apply Std.not_le.mp; intro hle
    have hz : f (i, j, k) = 0 := Std.le_antisymm hle (hf _)
    rw [hz] at hk; grind only
  exact ⟨(i, j, k), hmp, hfp⟩

private theorem mul_self_nonneg_r (a : R) : 0 ≤ a * a := by
  have h := OrderedRing.sq_nonneg (a := a)
  grind only

private theorem mean_swap_r (μ : Fin K → R) (f : Fin K → Fin K → R) :
    mean μ (fun i => mean μ (fun j => f i j)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr_r (g := fun i => fsum fun j => μ i * (μ j * f i j))
        (fun _ => by rw [← fsum_scale]),
      fsum_swap,
      fsum_congr_r (g := fun j => μ j * fsum fun i => μ i * f i j)
        (fun _ => by rw [← fsum_scale]; exact fsum_congr_r fun _ => by grind only)]

private theorem first_slot_nonneg_r (a : Fin K) (t : Triple K) :
    0 ≤ (if a = t.1 then (3 : R) else 0) := by
  by_cases h : a = t.1 <;> simp [h] <;> grind only

private def argMaxList (f : Fin K → R) (d : Fin K) : List (Fin K) → Fin K
  | [] => d
  | i :: l =>
      let j := argMaxList f d l
      if f j ≤ f i then i else j

private theorem le_argMaxList (f : Fin K → R) (d : Fin K) (l : List (Fin K)) :
    f d ≤ f (argMaxList f d l) ∧ ∀ i ∈ l, f i ≤ f (argMaxList f d l) := by
  induction l with
  | nil => exact ⟨Std.le_refl _, by simp⟩
  | cons a l ih =>
    dsimp only [argMaxList]
    split
    · rename_i hle
      refine ⟨Std.le_trans ih.1 hle, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hl
      · exact Std.le_refl _
      · exact Std.le_trans (ih.2 i hl) hle
    · rename_i hlt
      refine ⟨ih.1, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hl
      · exact Std.le_of_lt (Std.not_le.mp hlt)
      · exact ih.2 i hl

/-- Deterministic maximizer of `f : Fin K → R` on nonempty `Fin K`. -/
def argMax (hK : 0 < K) (f : Fin K → R) : Fin K :=
  argMaxList f ⟨0, hK⟩ (List.finRange K)

theorem le_argMax (hK : 0 < K) (f : Fin K → R) (i : Fin K) :
    f i ≤ f (argMax hK f) :=
  (le_argMaxList f ⟨0, hK⟩ (List.finRange K)).2 i (List.mem_finRange i)

/-- Deterministic minimizer of `f : Fin K → R` on nonempty `Fin K`. -/
def argMin (hK : 0 < K) (f : Fin K → R) : Fin K :=
  argMax hK (fun i => -f i)

theorem argMin_le (hK : 0 < K) (f : Fin K → R) (i : Fin K) :
    f (argMin hK f) ≤ f i := by
  unfold argMin
  have h := le_argMax hK (fun j => -f j) i
  grind only

end Helpers

/-!
================================================================================
SECTION 1: CORE DEFINITIONS AND `EqualRowCostFaceKKT`
================================================================================
-/

section Definitions

variable {K : Nat}

/-- Top-degree anchor vertex `h` attaining `maxDeg`. -/
def topAnchor (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : Fin K :=
  argMax hK (degree μ W)

/-- Bottom-degree anchor vertex `l` attaining `minDeg`. -/
def botAnchor (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : Fin K :=
  argMin hK (degree μ W)

/-- Maximum degree `D := max_i deg i`. -/
def maxDeg (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : R :=
  degree μ W (topAnchor hK μ W)

/-- Minimum degree `m := min_i deg i`. -/
def minDeg (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : R :=
  degree μ W (botAnchor hK μ W)

/-- Middle threshold `t := β - D - m`. -/
def midThreshold (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (β : R) : R :=
  β - maxDeg hK μ W - minDeg hK μ W

/-- Vertex attaining the maximum price `q := max_i p_i`. -/
def maxPriceAnchor (hK : 0 < K) (μ : Fin K → R) (w : List (R × Triple K)) : Fin K :=
  argMax hK (price μ w)

/-- Maximum vertex price `q := max_i p_i`. -/
def maxPrice (hK : 0 < K) (μ : Fin K → R) (w : List (R × Triple K)) : R :=
  price μ w (maxPriceAnchor hK μ w)

/-- Bottom-anchor vertex price `p_l := p (botAnchor)`. -/
def botPrice (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (w : List (R × Triple K)) : R :=
  price μ w (botAnchor hK μ W)

theorem deg_le_maxDeg (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (i : Fin K) :
    degree μ W i ≤ maxDeg hK μ W := le_argMax hK (degree μ W) i

theorem minDeg_le_deg (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (i : Fin K) :
    minDeg hK μ W ≤ degree μ W i := argMin_le hK (degree μ W) i

theorem price_le_maxPrice (hK : 0 < K) (μ : Fin K → R) (w : List (R × Triple K)) (i : Fin K) :
    price μ w i ≤ maxPrice hK μ w := le_argMax hK (price μ w) i

/-- Mask inclusion `A ⊆ B`. -/
def maskLe (A B : Mask K) : Prop := ∀ i j, A i j → B i j

/-- Mask union `A ∪ B`. -/
def maskUnion (A B : Mask K) : Mask K := fun i j => A i j ∨ B i j

/-- Empty opening mask. -/
def emptyMask : Mask K := fun _ _ => False

/-- Symmetrized mask of ALL strictly-cheap zero entries incident to `l = botAnchor`:
pairs `(l, i)` and `(i, l)` with `W i j = 0` and `deg i < t`. -/
def cheapBottomMask (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (β : R) : Mask K :=
  fun i j => W i j = 0 ∧
    ((i = botAnchor hK μ W ∧ degree μ W j < midThreshold hK μ W β) ∨
     (j = botAnchor hK μ W ∧ degree μ W i < midThreshold hK μ W β))

/-- Clean, minimal non-vacuous input structure built strictly on 's `FaceKKT`:
positive normalized cell weights `μ`, a symmetric boxed capped kernel `W` at cap `β`
with `density μ W ≥ 1/2`, a genuinely `Compatible` opening face `A`, a positive-mass
 `FaceKKT` witness `w` on `A`, and equal row cost `∀ i, rowCost μ W (price μ w) i = c`.
Contains ZERO all-pair `Complementary` / `Calibrated` assumption! -/
structure EqualRowCostFaceKKT (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (A : Mask K) (w : List (R × Triple K)) (c : R) : Prop where
  nonempty : 0 < K
  pos : ∀ i, 0 < μ i
  symm : Symmetric W
  box : Box W
  cap : Capped μ W β
  density_ge : 1 / 2 ≤ density μ W
  compatible : Compatible μ W β A
  face : FaceKKT μ one W β A w
  mass_pos : 0 < totalMarkedMass w
  equal_row_cost : ∀ i, rowCost μ W (price μ w) i = c

end Definitions

/-!
================================================================================
SECTION 2: UNCONDITIONAL ROW-COST, MASS, AND PRICE CEILING (`< 1`) LAWS
================================================================================
-/

section UnconditionalCore

variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
variable {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)} {c : R}

/-- Exact equal-row-cost identity `c = density μ W - β * totalMarkedMass w`. -/
theorem equalRowCost_value (h : EqualRowCostFaceKKT μ one W β A w c) :
    c = density μ W - β * totalMarkedMass w := by
  have havg := average_row_cost μ h.pos W h.symm β w (fun z hz => (h.face.support z hz).2)
  have hconst : mean μ (rowCost μ W (price μ w)) = c := by
    rw [funext h.equal_row_cost, mean_const_r μ one c]
  rw [hconst] at havg
  exact havg

/-- Unconditional payment bound `2 * β * totalMarkedMass w ≤ density μ W`
directly from `FaceKKT.signs.occupied` and `FaceKKT.paid`. -/
theorem two_beta_mass_le_density (h : EqualRowCostFaceKKT μ one W β A w c) :
    2 * β * totalMarkedMass w ≤ density μ W := by
  let p := price μ w
  have hpair : ∀ i j, (p i + p j) * W i j ≤ W i j := fun i j => by
    by_cases hpos : 0 < W i j
    · have hle := h.face.signs.occupied i j hpos
      have hm := OrderedRing.mul_le_mul_of_nonneg_right hle (Std.le_of_lt hpos)
      grind only
    · have hz : W i j = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (h.box i j).1
      rw [hz]; grind only
  have hmean : mean μ (fun i => mean μ (fun j => (p i + p j) * W i j)) ≤ density μ W := by
    change mean μ (fun i => mean μ (fun j => (p i + p j) * W i j)) ≤
      mean μ (fun i => mean μ (fun j => W i j))
    exact mean_mono_r h.pos fun i => mean_mono_r h.pos (hpair i)
  have hlhs : mean μ (fun i => mean μ (fun j => (p i + p j) * W i j)) =
      2 * mean μ (fun i => p i * degree μ W i) := by
    have hrow : ∀ i, mean μ (fun j => (p i + p j) * W i j) =
        p i * degree μ W i + mean μ (fun j => p j * W i j) := fun i => by
      rw [show (fun j => (p i + p j) * W i j) = (fun j => p i * W i j + p j * W i j)
        from funext fun _ => by grind only, mean_add_r, mean_scale_r]
      rfl
    rw [funext hrow, mean_add_r, mean_swap_r μ (fun i j => p j * W i j)]
    have hrev : ∀ j, mean μ (fun i => p j * W i j) = p j * degree μ W j := fun j => by
      rw [show (fun i => p j * W i j) = (fun i => p j * W j i)
        from funext fun i => by rw [h.symm i j], mean_scale_r]
      rfl
    rw [funext hrev]; grind only
  rw [hlhs, h.face.paid] at hmean
  grind only

/-- Unconditional row-cost and minimum-degree floors:
`1/4 ≤ density μ W / 2 ≤ c ≤ degree μ W i` for every cell `i`
(in particular `1/4 ≤ c ≤ minDeg`, so every cell has strictly positive degree). -/
theorem rowCost_bounds (h : EqualRowCostFaceKKT μ one W β A w c) :
    1 / 4 ≤ density μ W / 2 ∧
    density μ W / 2 ≤ c ∧
    (∀ i, c ≤ degree μ W i) ∧
    1 / 4 ≤ minDeg h.nonempty μ W ∧
    (∀ i, 0 < degree μ W i) := by
  have hc := equalRowCost_value h
  have h2 := two_beta_mass_le_density h
  have hdens := h.density_ge
  have hcle : ∀ i, c ≤ degree μ W i := fun i => by
    rw [← h.equal_row_cost i]
    unfold rowCost degree
    refine mean_mono_r h.pos fun j => ?_
    have hnn := OrderedRing.mul_nonneg (h.box i j).1 (h.face.prices j).1
    grind only
  have hm := hcle (botAnchor h.nonempty μ W)
  refine ⟨by grind only, by grind only, hcle, by change 1 / 4 ≤ degree μ W (botAnchor h.nonempty μ W); grind only,
    fun i => by have := hcle i; grind only⟩

/-- Any triple with positive `weightAt w t` is tight (hence occupied). -/
theorem tight_of_weight_pos (h : EqualRowCostFaceKKT μ one W β A w c) {t : Triple K}
    (ht : 0 < weightAt w t) : Tight μ W β t := by
  apply byContradiction; intro hnt
  have hz := (h.face.table t).2 hnt
  rw [hz] at ht; exact Std.lt_irrefl ht

/-- Unconditional second-moment bound `mean μ (p^2) ≤ (3/2) * totalMarkedMass w`. -/
theorem secondMoment_le_three_halves_mass (h : EqualRowCostFaceKKT μ one W β A w c) :
    mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2) * totalMarkedMass w := by
  let p := price μ w
  have heq : mean μ (fun i => p i * p i) = tripleIntegral (weightAt w) (fun t => slots t p) := by
    rw [marginal_test μ h.pos w p, ← table_test]
  rw [heq, h.face.total]
  have hscale : (3 / 2 : R) * tripleIntegral (weightAt w) (fun _ => 1) =
      tripleIntegral (weightAt w) (fun _ => 3 / 2) := by
    unfold tripleIntegral
    rw [← fsum_scale]
    refine fsum_congr_r fun i => ?_
    rw [← fsum_scale]
    refine fsum_congr_r fun j => ?_
    rw [← fsum_scale]
    exact fsum_congr_r fun k => by grind only
  rw [hscale]
  refine tripleIntegral_mono_r (fun t => (h.face.table t).1) fun t ht => ?_
  have hocc := (tight_of_weight_pos h ht).1
  have h12 := h.face.signs.occupied t.1 t.2.1 hocc.1
  have h23 := h.face.signs.occupied t.2.1 t.2.2 hocc.2.1
  have h31 := h.face.signs.occupied t.2.2 t.1 hocc.2.2
  unfold slots; grind only

/-- Unconditional total-price mass bounds `0 < 3 * s < 1/2` for all `β < 3/2`. -/
theorem price_mass_below_three_halves (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β < 3 / 2) :
    0 < 3 * totalMarkedMass w ∧ 3 * totalMarkedMass w < 1 / 2 := by
  let p := price μ w
  have hs : 0 < totalMarkedMass w := h.mass_pos
  have h3s_pos : 0 < 3 * totalMarkedMass w := by grind only
  have hsm := secondMoment_le_three_halves_mass h
  have hvar : 0 ≤ mean μ (fun i => (p i - 3 * totalMarkedMass w) * (p i - 3 * totalMarkedMass w)) :=
    mean_nonneg_r h.pos fun i => mul_self_nonneg_r (p i - 3 * totalMarkedMass w)
  have hexp : mean μ (fun i => (p i - 3 * totalMarkedMass w) * (p i - 3 * totalMarkedMass w)) =
      mean μ (fun i => p i * p i) - (3 * totalMarkedMass w) * (3 * totalMarkedMass w) := by
    have hpt : (fun i => (p i - 3 * totalMarkedMass w) * (p i - 3 * totalMarkedMass w)) =
        (fun i => (p i * p i + (-(6 * totalMarkedMass w)) * p i) +
          (9 * totalMarkedMass w * totalMarkedMass w)) :=
      funext fun i => by grind only
    rw [hpt, mean_add_r, mean_add_r, mean_scale_r, mean_const_r μ one, h.face.balance]
    grind only
  rw [hexp] at hvar
  have hle6 : totalMarkedMass w ≤ 1 / 6 := by
    apply Std.not_lt.mp; intro hgt
    have hmul := OrderedRing.mul_lt_mul_of_pos_right
      (show (3 / 2 : R) < 9 * totalMarkedMass w by grind only) hs
    grind only
  have hne6 : totalMarkedMass w ≠ 1 / 6 := by
    intro heq
    have hvar2 : mean μ (fun i => (p i - 1 / 2) * (p i - 1 / 2)) ≤ 0 := by
      have hpt : (fun i => (p i - 1 / 2) * (p i - 1 / 2)) =
          (fun i => (p i * p i + (-1 : R) * p i) + (1 / 4 : R)) :=
        funext fun i => by grind only
      rw [hpt, mean_add_r, mean_add_r, mean_scale_r, mean_const_r μ one, h.face.balance]
      change mean μ (fun i => p i * p i) + (-1 : R) * (3 * totalMarkedMass w) + 1 / 4 ≤ 0
      rw [heq] at hsm ⊢; grind only
    have hp_half : ∀ i, p i = 1 / 2 := fun i => by
      apply byContradiction; intro hne
      have hsq_pos : 0 < (p i - 1 / 2) * (p i - 1 / 2) := by
        have hnz : p i - 1 / 2 ≠ 0 := by grind only
        rcases Std.lt_trichotomy (p i - 1 / 2) 0 with hlt | he | hgt
        · have := OrderedRing.mul_pos (show 0 < -(p i - 1 / 2) by grind only)
            (show 0 < -(p i - 1 / 2) by grind only)
          grind only
        · exact (hnz he).elim
        · exact OrderedRing.mul_pos hgt hgt
      have hnn : ∀ j, 0 ≤ μ j * ((p j - 1 / 2) * (p j - 1 / 2)) := fun j =>
        OrderedRing.mul_nonneg (Std.le_of_lt (h.pos j)) (mul_self_nonneg_r _)
      have hpos : 0 < mean μ (fun j => (p j - 1 / 2) * (p j - 1 / 2)) :=
        (fsum_pos_iff hnn).mpr ⟨i, OrderedRing.mul_pos (h.pos i) hsq_pos⟩
      exact Std.not_lt_of_ge hvar2 hpos
    have hpaid := h.face.paid
    have hlhs : mean μ (fun i => p i * degree μ W i) = (1 / 2) * density μ W := by
      rw [show (fun i => p i * degree μ W i) = (fun i => (1 / 2 : R) * degree μ W i)
        from funext fun i => by rw [hp_half i], mean_scale_r]
      rfl
    rw [hlhs, heq] at hpaid
    have hdens := h.density_ge
    grind only
  have hlt6 : totalMarkedMass w < 1 / 6 := Std.lt_of_le_of_ne hle6 hne6
  exact ⟨h3s_pos, by grind only⟩

/-- **Unconditional strict price ceiling `price μ w i < 1` for every cell `i`**:
holds directly from `FaceKKT` with ZERO assumptions on `A` or `β`. -/
theorem price_lt_one (h : EqualRowCostFaceKKT μ one W β A w c) (i : Fin K) :
    price μ w i < 1 := by
  by_cases hp0 : price μ w i = 0
  · rw [hp0]; exact OrderedRing.zero_lt_one
  · have hpi_pos : 0 < price μ w i :=
      Std.lt_of_le_of_ne (h.face.prices i).1 (Ne.symm hp0)
    have hcoeff_pos : 0 < 3 / μ i := by
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr (h.pos i))
    have hpt := (h.face.prices i).2
    have hsum_pos : 0 < fsum (fun j => fsum (fun k => weightAt w (i, j, k))) := by
      apply Std.not_le.mp; intro hle
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hcoeff_pos)
      rw [Semiring.mul_zero, ← hpt] at hmul
      exact Std.not_lt_of_ge hmul hpi_pos
    obtain ⟨b, hb_pos⟩ :=
      (fsum_pos_iff fun j => fsum_nonneg fun k => (h.face.table (i, j, k)).1).mp hsum_pos
    obtain ⟨d, ht_pos⟩ :=
      (fsum_pos_iff fun k => (h.face.table (i, b, k)).1).mp hb_pos
    have hocc := (tight_of_weight_pos h ht_pos).1
    have hrot_pos : 0 < weightAt w (b, d, i) := by
      have hsym := h.face.rotation (i, b, d)
      dsimp [rotate] at hsym
      rw [hsym]; exact ht_pos
    have hti : 0 < fsum (fun j => fsum (fun k => weightAt w (b, j, k))) :=
      (fsum_pos_iff fun j => fsum_nonneg fun k => (h.face.table (b, j, k)).1).mpr
        ⟨d, (fsum_pos_iff fun k => (h.face.table (b, d, k)).1).mpr ⟨i, hrot_pos⟩⟩
    have hcoeff_b : 0 < 3 / μ b := by
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr (h.pos b))
    have hpb_pos : 0 < price μ w b := by
      rw [(h.face.prices b).2]
      exact OrderedRing.mul_pos hcoeff_b hti
    have hsum := h.face.signs.occupied i b hocc.1
    grind only

/-- Unconditional strict upper bound `q := max_i p_i < 1`. -/
theorem maxPrice_lt_one (h : EqualRowCostFaceKKT μ one W β A w c) :
    maxPrice h.nonempty μ w < 1 :=
  price_lt_one h (maxPriceAnchor h.nonempty μ w)

/-- Unconditional strict upper bound `p_l < 1` on the bottom-anchor price. -/
theorem botPrice_lt_one (h : EqualRowCostFaceKKT μ one W β A w c) :
    botPrice h.nonempty μ W w < 1 :=
  price_lt_one h (botAnchor h.nonempty μ W)

/-- Equal-row-cost lower bound on `q := max_i p_i`:
`D * (1 - q) ≤ c ≤ m` (so `D - m ≤ D * q`, hence `0 < q` whenever `m < D`). -/
theorem maxPrice_lower_of_rowCost (h : EqualRowCostFaceKKT μ one W β A w c) :
    maxDeg h.nonempty μ W * (1 - maxPrice h.nonempty μ w) ≤ c ∧
    c ≤ minDeg h.nonempty μ W ∧
    maxDeg h.nonempty μ W - minDeg h.nonempty μ W ≤
      maxDeg h.nonempty μ W * maxPrice h.nonempty μ w := by
  let a := topAnchor h.nonempty μ W
  let q := maxPrice h.nonempty μ w
  have hrow : maxDeg h.nonempty μ W * (1 - q) ≤ rowCost μ W (price μ w) a := by
    have hlhs : maxDeg h.nonempty μ W * (1 - q) = mean μ (fun j => W a j * (1 - q)) := by
      unfold maxDeg degree
      rw [show (fun j => W a j * (1 - q)) = (fun j => (1 - q) * W a j)
        from funext fun _ => by grind only, mean_scale_r]
      grind only
    rw [hlhs]
    unfold rowCost
    refine mean_mono_r h.pos fun j => ?_
    have hle : 1 - q ≤ 1 - price μ w j := by
      have := price_le_maxPrice h.nonempty μ w j; grind only
    exact OrderedRing.mul_le_mul_of_nonneg_left hle (h.box a j).1
  rw [h.equal_row_cost a] at hrow
  have hcm : c ≤ minDeg h.nonempty μ W := (rowCost_bounds h).2.2.1 (botAnchor h.nonempty μ W)
  exact ⟨hrow, hcm, by grind only⟩

end UnconditionalCore

/-!
================================================================================
SECTION 3: PART 1 — STRICT DEGREE SEPARATION (`m < t ≤ D`, `m < 1/2 < D`)
================================================================================
-/

section DegreeSeparation

variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
variable {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)} {c : R}

/-- Any positive-mass `FaceKKT` witness has a tight triple, forcing `3 * m ≤ β`. -/
theorem three_minDeg_le_beta (h : EqualRowCostFaceKKT μ one W β A w c) :
    3 * minDeg h.nonempty μ W ≤ β := by
  have hpos : 0 < tripleIntegral (weightAt w) (fun _ => (1 : R)) := by
    rw [← h.face.total]; exact h.mass_pos
  obtain ⟨t, ht_pos, _⟩ := exists_of_tripleIntegral_pos_r (fun u => (h.face.table u).1)
    (fun _ => Std.le_of_lt OrderedRing.zero_lt_one) hpos
  have htight := (tight_of_weight_pos h ht_pos).2
  have h1 := minDeg_le_deg h.nonempty μ W t.1
  have h2 := minDeg_le_deg h.nonempty μ W t.2.1
  have h3 := minDeg_le_deg h.nonempty μ W t.2.2
  unfold slots at htight; grind only

/-- **Strict degree separation `m < 1/2 < D` (and `m < D`)** unconditionally from
`EqualRowCostFaceKKT` for every `β < 3/2`. -/
theorem minDeg_lt_half_lt_maxDeg (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β < 3 / 2) :
    minDeg h.nonempty μ W < 1 / 2 ∧
    1 / 2 < maxDeg h.nonempty μ W ∧
    minDeg h.nonempty μ W < maxDeg h.nonempty μ W := by
  have h3m := three_minDeg_le_beta h
  have hm : minDeg h.nonempty μ W < 1 / 2 := by grind only
  have hD : 1 / 2 < maxDeg h.nonempty μ W := by
    apply Std.not_le.mp; intro hle
    have hlt : density μ W < 1 / 2 := by
      have hm_lt : mean μ (degree μ W) < mean μ (fun _ => (1 / 2 : R)) :=
        mean_lt_of_le_and_lt h.pos
          (fun i => Std.le_trans (deg_le_maxDeg h.nonempty μ W i) hle)
          (j := botAnchor h.nonempty μ W) hm
      rw [mean_const_r μ one (1 / 2)] at hm_lt
      exact hm_lt
    exact Std.not_lt_of_ge h.density_ge hlt
  exact ⟨hm, hD, by grind only⟩

/-- **Unconditional `1 < D + t` and `highMiss` (`t < deg i → W (topAnchor) i = 0`)**
for every `β < 3/2`. -/
theorem highMiss_and_top_plus_mid_gt_one (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β < 3 / 2) :
    1 < maxDeg h.nonempty μ W + midThreshold h.nonempty μ W β ∧
    (∀ i, midThreshold h.nonempty μ W β < degree μ W i →
      W (topAnchor h.nonempty μ W) i = 0) := by
  let a := topAnchor h.nonempty μ W
  let D := maxDeg h.nonempty μ W
  let m := minDeg h.nonempty μ W
  let t := midThreshold h.nonempty μ W β
  have hD_half : 1 / 2 < D := (minDeg_lt_half_lt_maxDeg h hβ).2.1
  have hsum_le_one : ∀ i, 0 < W a i → t < degree μ W i → D + degree μ W i ≤ 1 := by
    intro i hai hgt
    have hdisj : ∀ j, W a j + W i j ≤ 1 := fun j => by
      by_cases haj : 0 < W a j
      · by_cases hij : 0 < W i j
        · have hcap := h.cap (a, i, j) ⟨hai, hij, by rw [h.symm]; exact haj⟩
          have hmj := minDeg_le_deg h.nonempty μ W j
          unfold slots at hcap
          change D + degree μ W i + degree μ W j ≤ β at hcap
          unfold t midThreshold at hgt
          grind only
        · have hz : W i j = 0 := Std.le_antisymm (Std.not_lt.mp hij) (h.box i j).1
          have hb := (h.box a j).2; rw [hz]; grind only
      · have hz : W a j = 0 := Std.le_antisymm (Std.not_lt.mp haj) (h.box a j).1
        have hb := (h.box i j).2; rw [hz]; grind only
    have hm := mean_mono_r h.pos hdisj
    rw [mean_add_r, mean_const_r μ one 1] at hm
    exact hm
  have hDt : 1 < D + t := by
    apply Std.not_le.mp; intro hle
    have hpt : ∀ i, degree μ W i ≤ D - (2 * D - 1) * W a i := fun i => by
      by_cases hai : 0 < W a i
      · have hdi : degree μ W i ≤ 1 - D := by
          by_cases hgt : t < degree μ W i
          · have := hsum_le_one i hai hgt; grind only
          · grind only
        have hstep := OrderedRing.mul_le_mul_of_nonneg_left (h.box a i).2
          (show 0 ≤ 2 * D - 1 by grind only)
        grind only
      · have hz : W a i = 0 := Std.le_antisymm (Std.not_lt.mp hai) (h.box a i).1
        have hdle := deg_le_maxDeg h.nonempty μ W i
        rw [hz]; grind only
    have hm := mean_mono_r h.pos hpt
    rw [mean_sub_r, mean_const_r μ one D, mean_scale_r] at hm
    change density μ W ≤ D - (2 * D - 1) * D at hm
    have hsq : 0 < (2 * D - 1) * (2 * D - 1) :=
      OrderedRing.mul_pos (by grind only) (by grind only)
    have hdens := h.density_ge
    grind only
  have hmiss : ∀ i, t < degree μ W i → W a i = 0 := fun i hgt => by
    apply Std.le_antisymm _ (h.box a i).1
    apply Std.not_lt.mp; intro hai
    have h1 := hsum_le_one i hai hgt
    grind only
  exact ⟨hDt, hmiss⟩

/-- **Top-neighborhood coverage bound**: when `t ≤ D`,
`1/2 ≤ density μ W ≤ D * (1 - D + t)`. -/
theorem topCoverage_of_mid_le_max (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β < 3 / 2) (htD : midThreshold h.nonempty μ W β ≤ maxDeg h.nonempty μ W) :
    1 / 2 ≤ density μ W ∧
    density μ W ≤ maxDeg h.nonempty μ W *
      (1 - maxDeg h.nonempty μ W + midThreshold h.nonempty μ W β) := by
  let a := topAnchor h.nonempty μ W
  let D := maxDeg h.nonempty μ W
  let t := midThreshold h.nonempty μ W β
  have hmiss := (highMiss_and_top_plus_mid_gt_one h hβ).2
  have hpt : ∀ i, degree μ W i ≤ D - (D - t) * W a i := fun i => by
    by_cases hgt : t < degree μ W i
    · have hz := hmiss i hgt
      have hd := deg_le_maxDeg h.nonempty μ W i
      rw [hz]; grind only
    · have hle : degree μ W i ≤ t := Std.not_lt.mp hgt
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left (h.box a i).2
        (show 0 ≤ D - t by grind only)
      grind only
  have hm := mean_mono_r h.pos hpt
  rw [mean_sub_r, mean_const_r μ one D, mean_scale_r] at hm
  change density μ W ≤ D - (D - t) * D at hm
  exact ⟨h.density_ge, by grind only⟩

/-- **Exact quadratic coverage algebra**:
`12 * D * (2 + β - 3 * D) = (2 + β)^2 - (6 * D - (2 + β))^2 ≤ (2 + β)^2`,
and for `0 < 2 + β` and `β ≤ 14641/10000`, `(2 + β)^2 < 12` (exact gap `1119 / 10^8 > 0`),
ruling out `1 ≤ D * (2 + β - 3 * D)`. -/
theorem quadratic_coverage_obstruction {D β : R}
    (hpos : 0 < 2 + β) (hβ : β ≤ 14641 / 10000)
    (hcov : 1 ≤ D * (2 + β - 3 * D)) : False := by
  have hsq : 0 ≤ (6 * D - (2 + β)) * (6 * D - (2 + β)) := mul_self_nonneg_r _
  have hquad : 12 * (D * (2 + β - 3 * D)) ≤ (2 + β) * (2 + β) := by grind only
  have h12 : 12 ≤ (2 + β) * (2 + β) := by grind only
  have h1 : (2 + β) * (2 + β) ≤ (2 + β) * (34641 / 10000) :=
    OrderedRing.mul_le_mul_of_nonneg_left (by grind only) (Std.le_of_lt hpos)
  have h2 : (2 + β) * (34641 / 10000) ≤ (34641 / 10000) * (34641 / 10000) :=
    OrderedRing.mul_le_mul_of_nonneg_right (by grind only) (by grind only)
  have hbound : (2 + β) * (2 + β) ≤ (34641 / 10000) * (34641 / 10000) := Std.le_trans h1 h2
  grind only

/-- **Unconditional `m < t` (`2 * m + D < β`) for all `β ≤ 14641/10000`**
via the exact quadratic coverage bound `1 ≤ D * (2 + β - 3 * D) ≤ (2 + β)^2 / 12 < 1`. -/
theorem minDeg_lt_midThreshold_at_14641 (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β ≤ 14641 / 10000) :
    minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
    2 * minDeg h.nonempty μ W + maxDeg h.nonempty μ W < β := by
  let D := maxDeg h.nonempty μ W
  let m := minDeg h.nonempty μ W
  let t := midThreshold h.nonempty μ W β
  have hβ32 : β < 3 / 2 := by grind only
  have hsep := minDeg_lt_half_lt_maxDeg h hβ32
  have hD_pos : 0 < D := by grind only
  have hDt := (highMiss_and_top_plus_mid_gt_one h hβ32).1
  have hmt : m < t := by
    by_cases htD : t ≤ D
    · apply Std.not_le.mp; intro htm
      have hcov := (topCoverage_of_mid_le_max h hβ32 htD).2
      have h2t : 2 * t ≤ β - D := by unfold t midThreshold at htm ⊢; grind only
      have h2rhs : 2 * (1 - D + t) ≤ 2 + β - 3 * D := by grind only
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left h2rhs (Std.le_of_lt hD_pos)
      have h1 : 1 ≤ D * (2 + β - 3 * D) := by
        have hdens := h.density_ge; grind only
      have hm_pos : 0 < m := (rowCost_bounds h).2.2.2.2 (botAnchor h.nonempty μ W)
      have hβ_pos : 0 < 2 + β := by unfold t midThreshold at hDt; grind only
      exact quadratic_coverage_obstruction hβ_pos hβ h1
    · have hDlt : D < t := Std.not_le.mp htD
      exact Std.lt_trans hsep.2.2 hDlt
  exact ⟨hmt, by unfold t midThreshold at hmt; grind only⟩

/-- **Unconditional `m < t` (`2 * m + D < β`) for all `β < realY0`**. -/
theorem minDeg_lt_midThreshold_below_realY0 (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β < realY0) :
    minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
    2 * minDeg h.nonempty μ W + maxDeg h.nonempty μ W < β :=
  minDeg_lt_midThreshold_at_14641 h (Std.le_of_lt (Std.lt_trans hβ realY0_lt_14641_div_10000))

/-- **Unconditional `t ≤ D` (`β ≤ m + 2 * D`)** from ANY strictly positive bottom price
`0 < botPrice` (ZERO mask condition needed!). -/
theorem midThreshold_le_maxDeg_of_botPrice_pos (h : EqualRowCostFaceKKT μ one W β A w c)
    (hq : 0 < botPrice h.nonempty μ W w) :
    midThreshold h.nonempty μ W β ≤ maxDeg h.nonempty μ W ∧
    β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W := by
  let l := botAnchor h.nonempty μ W
  have hcoeff : 0 < 3 / μ l := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr (h.pos l))
  have hpt := (h.face.prices l).2
  have hsum_pos : 0 < fsum (fun j => fsum (fun k => weightAt w (l, j, k))) := by
    apply Std.not_le.mp; intro hle
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hcoeff)
    rw [Semiring.mul_zero, ← hpt] at hmul
    exact Std.not_lt_of_ge hmul hq
  obtain ⟨b, hb_pos⟩ :=
    (fsum_pos_iff fun j => fsum_nonneg fun k => (h.face.table (l, j, k)).1).mp hsum_pos
  obtain ⟨d, ht_pos⟩ :=
    (fsum_pos_iff fun k => (h.face.table (l, b, k)).1).mp hb_pos
  have htight := (tight_of_weight_pos h ht_pos).2
  have h2 := deg_le_maxDeg h.nonempty μ W b
  have h3 := deg_le_maxDeg h.nonempty μ W d
  unfold slots at htight
  have hβle : β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W := by
    change minDeg h.nonempty μ W + degree μ W b + degree μ W d = β at htight
    grind only
  exact ⟨by unfold midThreshold; grind only, hβle⟩

/-- **Unconditional `t ≤ D` (`β ≤ m + 2 * D`)** on any face containing `cheapBottomMask`
(in particular `A = AdmissibleZero` or `A = cheapBottomMask`) for all `β < 3/2`. -/
theorem midThreshold_le_maxDeg_of_cheapBottom_subset (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β < 3 / 2) (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A) :
    midThreshold h.nonempty μ W β ≤ maxDeg h.nonempty μ W ∧
    β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W := by
  let l := botAnchor h.nonempty μ W
  have htD : midThreshold h.nonempty μ W β ≤ maxDeg h.nonempty μ W := by
    apply Std.not_lt.mp; intro hDlt
    -- No tight triple can contain `l`, so `price μ w l = 0`.
    have hpl0 : price μ w l = 0 := by
      apply Std.le_antisymm _ (h.face.prices l).1
      apply Std.not_lt.mp; intro hpos
      have hle := (midThreshold_le_maxDeg_of_botPrice_pos h hpos).1
      exact Std.not_lt_of_ge hle hDlt
    -- Every `i` has `deg i ≤ D < t`, so `(l, i)` is `Allowed W A` and `p l + p i < 1`, forcing `W l i = 1`.
    have hfull : ∀ i, W l i = 1 := fun i => by
      have hdi_lt : degree μ W i < midThreshold h.nonempty μ W β :=
        Std.lt_of_le_of_lt (deg_le_maxDeg h.nonempty μ W i) hDlt
      have hall : Allowed W A l i := by
        by_cases hpos : 0 < W l i
        · exact Or.inl hpos
        · have hz : W l i = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (h.box l i).1
          exact Or.inr (hsub l i ⟨hz, Or.inl ⟨rfl, hdi_lt⟩⟩)
      have hpi_lt : price μ w i < 1 := price_lt_one h i
      apply Std.le_antisymm (h.box l i).2
      apply Std.not_lt.mp; intro hlt
      have hge := h.face.signs.nonfull l i hall hlt
      rw [hpl0] at hge; grind only
    have hm1 : minDeg h.nonempty μ W = 1 := by
      unfold minDeg degree
      rw [funext hfull, mean_const_r μ one 1]
    have hm_half := (minDeg_lt_half_lt_maxDeg h hβ).1
    rw [hm1] at hm_half; grind only
  exact ⟨htD, by unfold midThreshold at htD; grind only⟩

/-- **Complete degree separation and `MasterGlue` interior/endpoint dichotomy at `β ≤ 14641/10000`**:
unconditionally proves `m < 1/2 < D`, `m < t ≤ D`, `β ≤ m + 2 * D`, `1 < D + t`,
and `(m < t ∧ t < D) ∨ (m < t ∧ t = D)`. -/
theorem degree_separation_at_14641 (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β ≤ 14641 / 10000) (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A) :
    minDeg h.nonempty μ W < 1 / 2 ∧
    1 / 2 < maxDeg h.nonempty μ W ∧
    minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
    midThreshold h.nonempty μ W β ≤ maxDeg h.nonempty μ W ∧
    β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W ∧
    1 < maxDeg h.nonempty μ W + midThreshold h.nonempty μ W β ∧
    ((minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
      midThreshold h.nonempty μ W β < maxDeg h.nonempty μ W) ∨
     (minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
      midThreshold h.nonempty μ W β = maxDeg h.nonempty μ W)) := by
  have hβ32 : β < 3 / 2 := by grind only
  have hsep := minDeg_lt_half_lt_maxDeg h hβ32
  have hmt := (minDeg_lt_midThreshold_at_14641 h hβ).1
  have htD := midThreshold_le_maxDeg_of_cheapBottom_subset h hβ32 hsub
  have hDt := (highMiss_and_top_plus_mid_gt_one h hβ32).1
  have hdich : (minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
      midThreshold h.nonempty μ W β < maxDeg h.nonempty μ W) ∨
      (minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
      midThreshold h.nonempty μ W β = maxDeg h.nonempty μ W) := by
    by_cases heq : midThreshold h.nonempty μ W β = maxDeg h.nonempty μ W
    · exact Or.inr ⟨hmt, heq⟩
    · exact Or.inl ⟨hmt, Std.lt_of_le_of_ne htD.1 heq⟩
  exact ⟨hsep.1, hsep.2.1, hmt, htD.1, htD.2, hDt, hdich⟩

/-- **Complete degree separation and interior/endpoint dichotomy for all `β < realY0`**. -/
theorem degree_separation_below_realY0 (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β < realY0) (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A) :
    minDeg h.nonempty μ W < 1 / 2 ∧
    1 / 2 < maxDeg h.nonempty μ W ∧
    minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
    midThreshold h.nonempty μ W β ≤ maxDeg h.nonempty μ W ∧
    β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W ∧
    1 < maxDeg h.nonempty μ W + midThreshold h.nonempty μ W β ∧
    ((minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
      midThreshold h.nonempty μ W β < maxDeg h.nonempty μ W) ∨
     (minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
      midThreshold h.nonempty μ W β = maxDeg h.nonempty μ W)) :=
  degree_separation_at_14641 h (Std.le_of_lt (Std.lt_trans hβ realY0_lt_14641_div_10000)) hsub

/-- **Exact strict interior separation `t < D` (`β < m + 2 * D`)**:
holds immediately whenever ANY positive-weight tight triple containing a minimum-degree
vertex also contains a vertex of degree strictly less than `D` (the exact complement of
the `t = D` `MasterGlue.Endpoint` Leaf 1–2 case). -/
theorem strict_midThreshold_lt_maxDeg_of_interior_bottom_triple
    (h : EqualRowCostFaceKKT μ one W β A w c)
    {a b d : Fin K} (hwt : 0 < weightAt w (a, b, d))
    (ha : degree μ W a = minDeg h.nonempty μ W)
    (hstrict : degree μ W b < maxDeg h.nonempty μ W ∨ degree μ W d < maxDeg h.nonempty μ W) :
    midThreshold h.nonempty μ W β < maxDeg h.nonempty μ W ∧
    β < minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W := by
  have htight := (tight_of_weight_pos h hwt).2
  have hb := deg_le_maxDeg h.nonempty μ W b
  have hd := deg_le_maxDeg h.nonempty μ W d
  unfold slots at htight
  rw [ha] at htight
  have hlt : β < minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W := by
    rcases hstrict with hbl | hdl <;> grind only
  exact ⟨by unfold midThreshold; grind only, hlt⟩

/-- **Exact `t = D` endpoint structure**:
when `t = D` (`β = m + 2 * D`), every positive-weight tight triple containing a
minimum-degree vertex has BOTH other vertices at maximum degree `D`, and every
occupied edge `(i, j)` of two `D`-vertices has disjoint neighborhoods on `{deg > m}`
(`W i k + W j k ≤ 1` for all `k` with `m < deg k`). -/
theorem endpoint_structure_of_mid_eq_max (h : EqualRowCostFaceKKT μ one W β A w c)
    (heq : midThreshold h.nonempty μ W β = maxDeg h.nonempty μ W) :
    β = minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W ∧
    (∀ a b d, 0 < weightAt w (a, b, d) → degree μ W a = minDeg h.nonempty μ W →
      degree μ W b = maxDeg h.nonempty μ W ∧ degree μ W d = maxDeg h.nonempty μ W) ∧
    (∀ i j, degree μ W i = maxDeg h.nonempty μ W → degree μ W j = maxDeg h.nonempty μ W →
      0 < W i j → ∀ k, minDeg h.nonempty μ W < degree μ W k → W i k + W j k ≤ 1) := by
  have hβeq : β = minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W := by
    unfold midThreshold at heq; grind only
  refine ⟨hβeq, fun a b d hwt ha => ?_, fun i j hi hj hij k hk => ?_⟩
  · have htight := (tight_of_weight_pos h hwt).2
    have hb := deg_le_maxDeg h.nonempty μ W b
    have hd := deg_le_maxDeg h.nonempty μ W d
    unfold slots at htight; rw [ha] at htight
    exact ⟨by grind only, by grind only⟩
  · by_cases hik : 0 < W i k
    · by_cases hjk : 0 < W j k
      · have hcap := h.cap (i, j, k) ⟨hij, hjk, by rw [h.symm]; exact hik⟩
        unfold slots at hcap; rw [hi, hj] at hcap; grind only
      · have hz : W j k = 0 := Std.le_antisymm (Std.not_lt.mp hjk) (h.box j k).1
        have hb := (h.box i k).2; rw [hz]; grind only
    · have hz : W i k = 0 := Std.le_antisymm (Std.not_lt.mp hik) (h.box i k).1
      have hb := (h.box j k).2; rw [hz]; grind only

end DegreeSeparation

/-!
================================================================================
SECTION 4: PART 2 — EXACT PRICE CEILING `1/2 ≤ q < 1` AND OBSTRUCTION LAWS
================================================================================
-/

section PriceCeiling

variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
variable {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)} {c : R}

/-- **`1/2 ≤ q < 1`** whenever ANY allowed pair is nonfull (`Allowed W A i j ∧ W i j < 1`). -/
theorem maxPrice_ge_half_of_allowed_nonfull (h : EqualRowCostFaceKKT μ one W β A w c)
    {i j : Fin K} (hall : Allowed W A i j) (hnf : W i j < 1) :
    1 / 2 ≤ maxPrice h.nonempty μ w ∧ maxPrice h.nonempty μ w < 1 := by
  have h1 := h.face.signs.nonfull i j hall hnf
  have hi := price_le_maxPrice h.nonempty μ w i
  have hj := price_le_maxPrice h.nonempty μ w j
  exact ⟨by grind only, maxPrice_lt_one h⟩

/-- **`1/2 ≤ q < 1`** whenever the opening face `A` is nonempty. -/
theorem maxPrice_ge_half_of_nonempty_face (h : EqualRowCostFaceKKT μ one W β A w c)
    {i j : Fin K} (ha : A i j) :
    1 / 2 ≤ maxPrice h.nonempty μ w ∧ maxPrice h.nonempty μ w < 1 :=
  maxPrice_ge_half_of_allowed_nonfull h (Or.inr ha)
    (by rw [h.compatible.zeros i j ha]; exact OrderedRing.zero_lt_one)

/-- **`1/2 ≤ q < 1`** whenever `W` has any strictly fractional edge `0 < W i j < 1`. -/
theorem maxPrice_ge_half_of_fractional_edge (h : EqualRowCostFaceKKT μ one W β A w c)
    {i j : Fin K} (hlo : 0 < W i j) (hhi : W i j < 1) :
    1 / 2 ≤ maxPrice h.nonempty μ w ∧ maxPrice h.nonempty μ w < 1 :=
  maxPrice_ge_half_of_allowed_nonfull h (Or.inl hlo) hhi

/-- **Exact structural obstruction to `q < 1/2`**:
if `maxPrice < 1/2`, then EVERY allowed pair has `W i j = 1`, the opening mask `A`
is identically EMPTY, and `W` is `{0, 1}`-valued everywhere! -/
theorem maxPrice_lt_half_forces_binary_and_empty_mask (h : EqualRowCostFaceKKT μ one W β A w c)
    (hlt : maxPrice h.nonempty μ w < 1 / 2) :
    (∀ i j, Allowed W A i j → W i j = 1) ∧
    (∀ i j, ¬ A i j) ∧
    (∀ i j, W i j = 0 ∨ W i j = 1) := by
  have hfull : ∀ i j, Allowed W A i j → W i j = 1 := fun i j hall => by
    apply Std.le_antisymm (h.box i j).2
    apply Std.not_lt.mp; intro hnf
    have hge := (maxPrice_ge_half_of_allowed_nonfull h hall hnf).1
    exact Std.not_lt_of_ge hge hlt
  have hempty : ∀ i j, ¬ A i j := fun i j ha => by
    have h0 := h.compatible.zeros i j ha
    have h1 := hfull i j (Or.inr ha)
    rw [h0] at h1; grind only
  have hbin : ∀ i j, W i j = 0 ∨ W i j = 1 := fun i j => by
    by_cases hp : 0 < W i j
    · exact Or.inr (hfull i j (Or.inl hp))
    · exact Or.inl (Std.le_antisymm (Std.not_lt.mp hp) (h.box i j).1)
  exact ⟨hfull, hempty, hbin⟩

/-- **Unconditional `1/2 ≤ p_l ≤ q < 1` and `β ≤ m + 2 * D`** at `β ≤ 14641/10000`
whenever `cheapBottomMask ⊆ A` and the bottom anchor has a nonfull self-loop `W l l < 1`
(automatic for every loopless kernel / finite simple graph step graphon!). -/
theorem botPrice_ge_half_of_nonfull_bottom_loop_at_14641 (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β ≤ 14641 / 10000) (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A)
    (hloop : W (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W) < 1) :
    1 / 2 ≤ botPrice h.nonempty μ W w ∧
    botPrice h.nonempty μ W w ≤ maxPrice h.nonempty μ w ∧
    maxPrice h.nonempty μ w < 1 ∧
    β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W := by
  let l := botAnchor h.nonempty μ W
  have hmt : degree μ W l < midThreshold h.nonempty μ W β :=
    (minDeg_lt_midThreshold_at_14641 h hβ).1
  have hall : Allowed W A l l := by
    by_cases hpos : 0 < W l l
    · exact Or.inl hpos
    · have hz : W l l = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (h.box l l).1
      exact Or.inr (hsub l l ⟨hz, Or.inl ⟨rfl, hmt⟩⟩)
  have hge := h.face.signs.nonfull l l hall hloop
  have hpl_half : 1 / 2 ≤ botPrice h.nonempty μ W w := by unfold botPrice; grind only
  have hpl_le : botPrice h.nonempty μ W w ≤ maxPrice h.nonempty μ w :=
    price_le_maxPrice h.nonempty μ w l
  have hbotRoot := (midThreshold_le_maxDeg_of_botPrice_pos h (by grind only)).2
  exact ⟨hpl_half, hpl_le, maxPrice_lt_one h, hbotRoot⟩

/-- Specialization of `botPrice_ge_half_of_nonfull_bottom_loop_at_14641` to `β < realY0`. -/
theorem botPrice_ge_half_of_nonfull_bottom_loop_below_realY0
    (h : EqualRowCostFaceKKT μ one W β A w c) (hβ : β < realY0)
    (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A)
    (hloop : W (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W) < 1) :
    1 / 2 ≤ botPrice h.nonempty μ W w ∧
    botPrice h.nonempty μ W w ≤ maxPrice h.nonempty μ w ∧
    maxPrice h.nonempty μ w < 1 ∧
    β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W :=
  botPrice_ge_half_of_nonfull_bottom_loop_at_14641 h
    (Std.le_of_lt (Std.lt_trans hβ realY0_lt_14641_div_10000)) hsub hloop

/-- Exact bottom-loop calibration at `β ≤ 14641/10000`:
a fractional bottom self-loop `0 < W l l < 1` forces `botPrice = 1/2`. -/
theorem botPrice_eq_half_of_fractional_bottom_loop_at_14641
    (h : EqualRowCostFaceKKT μ one W β A w c) (hβ : β ≤ 14641 / 10000)
    (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A)
    (hlo : 0 < W (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W))
    (hhi : W (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W) < 1) :
    botPrice h.nonempty μ W w = 1 / 2 := by
  have hge := (botPrice_ge_half_of_nonfull_bottom_loop_at_14641 h hβ hsub hhi).1
  have hle := h.face.signs.occupied (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W) hlo
  change price μ w (botAnchor h.nonempty μ W) = 1 / 2
  change 1 / 2 ≤ price μ w (botAnchor h.nonempty μ W) at hge
  exact Std.le_antisymm (by grind only) hge

/-- **`1/2 ≤ q < 1`** whenever ANY strictly-cheap vertex `deg i < t` has `W l i < 1`
on a face containing `cheapBottomMask`. -/
theorem maxPrice_ge_half_of_cheap_nonfull (h : EqualRowCostFaceKKT μ one W β A w c)
    (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A)
    {i : Fin K} (hcheap : degree μ W i < midThreshold h.nonempty μ W β)
    (hnf : W (botAnchor h.nonempty μ W) i < 1) :
    1 / 2 ≤ maxPrice h.nonempty μ w ∧ maxPrice h.nonempty μ w < 1 := by
  let l := botAnchor h.nonempty μ W
  have hall : Allowed W A l i := by
    by_cases hpos : 0 < W l i
    · exact Or.inl hpos
    · have hz : W l i = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (h.box l i).1
      exact Or.inr (hsub l i ⟨hz, Or.inl ⟨rfl, hcheap⟩⟩)
  exact maxPrice_ge_half_of_allowed_nonfull h hall hnf

/-- **Sharp price-ceiling dichotomy at `β ≤ 14641/10000` on any `cheapBottomMask`-containing face**:
EITHER `1/2 ≤ maxPrice < 1`, OR `W` is `{0, 1}`-valued, `A` is empty, `l` has a full
self-loop `W l l = 1`, AND `W l i = 1` for every strictly-cheap vertex `deg i < t`. -/
theorem maxPrice_dichotomy_at_14641 (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β ≤ 14641 / 10000) (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A) :
    (1 / 2 ≤ maxPrice h.nonempty μ w ∧ maxPrice h.nonempty μ w < 1) ∨
    ((∀ i j, W i j = 0 ∨ W i j = 1) ∧
     (∀ i j, ¬ A i j) ∧
     W (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W) = 1 ∧
     (∀ i, degree μ W i < midThreshold h.nonempty μ W β →
       W (botAnchor h.nonempty μ W) i = 1)) := by
  by_cases hq : 1 / 2 ≤ maxPrice h.nonempty μ w
  · exact Or.inl ⟨hq, maxPrice_lt_one h⟩
  · have hlt : maxPrice h.nonempty μ w < 1 / 2 := Std.not_le.mp hq
    have hob := maxPrice_lt_half_forces_binary_and_empty_mask h hlt
    have hfill : ∀ i, degree μ W i < midThreshold h.nonempty μ W β →
        W (botAnchor h.nonempty μ W) i = 1 := fun i hi => by
      apply Std.le_antisymm (h.box _ i).2
      apply Std.not_lt.mp; intro hnf
      exact Std.not_lt_of_ge (maxPrice_ge_half_of_cheap_nonfull h hsub hi hnf).1 hlt
    have hmt := (minDeg_lt_midThreshold_at_14641 h hβ).1
    exact Or.inr ⟨hob.2.2, hob.2.1, hfill (botAnchor h.nonempty μ W) hmt, hfill⟩

/-- Specialization of `maxPrice_dichotomy_at_14641` to `β < realY0`. -/
theorem maxPrice_dichotomy_below_realY0 (h : EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β < realY0) (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A) :
    (1 / 2 ≤ maxPrice h.nonempty μ w ∧ maxPrice h.nonempty μ w < 1) ∨
    ((∀ i j, W i j = 0 ∨ W i j = 1) ∧
     (∀ i j, ¬ A i j) ∧
     W (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W) = 1 ∧
     (∀ i, degree μ W i < midThreshold h.nonempty μ W β →
       W (botAnchor h.nonempty μ W) i = 1)) :=
  maxPrice_dichotomy_at_14641 h (Std.le_of_lt (Std.lt_trans hβ realY0_lt_14641_div_10000)) hsub

end PriceCeiling

/-!
================================================================================
SECTION 5: PART 3 — SIMULTANEOUS JOINT ADMISSIBILITY & CHEAP-VERTEX BOTTOM FILLING
================================================================================
-/

section CheapBottomLaws

variable {K : Nat}

theorem cheapBottomMask_mirrored (hK : 0 < K) (μ : Fin K → R) {W : Kernel K R}
    (sw : Symmetric W) (β : R) :
    Mirrored (cheapBottomMask hK μ W β) := by
  rintro i j ⟨hz, hcase⟩
  refine ⟨(sw i j).symm.trans hz, ?_⟩
  rcases hcase with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem cheapBottomMask_zeros (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (β : R) :
    ∀ i j, cheapBottomMask hK μ W β i j → W i j = 0 :=
  fun _ _ h => h.1

/-- **Universal strict-slack engine for strictly-cheap bottom pairs**:
for ANY triple `(a, b, d)` where ANY edge `(a, b)`, `(b, d)`, or `(d, a)` belongs to
`cheapBottomMask`, one endpoint is `l` (degree `m`), the other endpoint has degree `< t`,
and the third vertex has degree `≤ D`, hence `slots (a, b, d) (degree μ W) < m + t + D = β`!
Applies simultaneously whether the triangle uses 1, 2, or all 3 opened edges. -/
theorem cheapBottom_triangle_strict_slack (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R)
    (β : R) {a b d : Fin K}
    (hEdge : cheapBottomMask hK μ W β a b ∨
             cheapBottomMask hK μ W β b d ∨
             cheapBottomMask hK μ W β d a) :
    slots (a, b, d) (degree μ W) < β := by
  have edge_sum : ∀ u v z : Fin K, cheapBottomMask hK μ W β u v →
      degree μ W u + degree μ W v + degree μ W z < β := fun u v z ⟨_, hcase⟩ => by
    have hz := deg_le_maxDeg hK μ W z
    rcases hcase with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · change minDeg hK μ W + degree μ W v + degree μ W z < β
      unfold midThreshold at hv; grind only
    · change degree μ W u + minDeg hK μ W + degree μ W z < β
      unfold midThreshold at hu; grind only
  unfold slots
  rcases hEdge with hab | hbd | hda
  · exact edge_sum a b d hab
  · have := edge_sum b d a hbd; grind only
  · have := edge_sum d a b hda; grind only

/-- **Simultaneous joint admissibility with ANY existing  face `A`**:
for EVERY `Compatible μ W β A` on a symmetric kernel `W`, the union
`A ∪ cheapBottomMask` is STILL `Compatible`! -/
theorem union_cheapBottomMask_compatible (hK : 0 < K) (μ : Fin K → R) {W : Kernel K R}
    (sw : Symmetric W) (β : R) {A : Mask K} (hA : Compatible μ W β A) :
    Compatible μ W β (maskUnion A (cheapBottomMask hK μ W β)) := by
  have hmir : Mirrored (maskUnion A (cheapBottomMask hK μ W β)) := fun i j hij => by
    rcases hij with ha | hc
    · exact Or.inl (hA.symm i j ha)
    · exact Or.inr (cheapBottomMask_mirrored hK μ sw β i j hc)
  have hzero : ∀ i j, maskUnion A (cheapBottomMask hK μ W β) i j → W i j = 0 := fun i j hij => by
    rcases hij with ha | hc
    · exact hA.zeros i j ha
    · exact hc.1
  refine ⟨hmir, hzero, fun ⟨a, b, d⟩ ⟨hab, hbd, hda⟩ => ?_⟩
  by_cases hc : cheapBottomMask hK μ W β a b ∨
      cheapBottomMask hK μ W β b d ∨
      cheapBottomMask hK μ W β d a
  · exact Or.inr (cheapBottom_triangle_strict_slack hK μ W β hc)
  · have hA_edge : ∀ u v, Allowed W (maskUnion A (cheapBottomMask hK μ W β)) u v →
        ¬ cheapBottomMask hK μ W β u v → Allowed W A u v := fun u v hall hnc => by
      rcases hall with hpos | (ha | hc')
      · exact Or.inl hpos
      · exact Or.inr ha
      · exact (hnc hc').elim
    exact hA.slack (a, b, d)
      ⟨hA_edge a b hab (fun h => hc (Or.inl h)),
       hA_edge b d hbd (fun h => hc (Or.inr (Or.inl h))),
       hA_edge d a hda (fun h => hc (Or.inr (Or.inr h)))⟩

/-- **Simultaneous joint admissibility of ALL strictly-cheap bottom pairs in ONE  face**:
`cheapBottomMask` itself is `Compatible μ W β (cheapBottomMask hK μ W β)` unconditionally
for every symmetric kernel `W` and every `β`! -/
theorem cheapBottomMask_compatible (hK : 0 < K) (μ : Fin K → R) {W : Kernel K R}
    (sw : Symmetric W) (β : R) :
    Compatible μ W β (cheapBottomMask hK μ W β) := by
  have hempty : Compatible μ W β (emptyMask (K := K)) :=
    ⟨fun _ _ => False.elim, fun _ _ => False.elim, fun _ h =>
      Or.inl ⟨h.1.elim id False.elim, h.2.1.elim id False.elim, h.2.2.elim id False.elim⟩⟩
  have hunion := union_cheapBottomMask_compatible hK μ sw β hempty
  refine ⟨cheapBottomMask_mirrored hK μ sw β, cheapBottomMask_zeros hK μ W β, fun t ht => ?_⟩
  refine hunion.slack t ⟨?_, ?_, ?_⟩
  · exact ht.1.imp id Or.inr
  · exact ht.2.1.imp id Or.inr
  · exact ht.2.2.imp id Or.inr

/-- **Automatic membership in 's `AdmissibleZero`**:
EVERY strictly-cheap bottom pair `(i, j)` in `cheapBottomMask` is AUTOMATICALLY
in `AdmissibleZero μ W β` (and in `SingleZero μ W β`). -/
theorem cheapBottomMask_subset_admissibleZero (hK : 0 < K) (μ : Fin K → R) {W : Kernel K R}
    (sw : Symmetric W) (β : R) :
    maskLe (cheapBottomMask hK μ W β) (AdmissibleZero μ W β) := by
  intro i j hij
  rw [admissible_iff_local sw i j]
  refine ⟨hij.1, fun k _ _ => ?_⟩
  exact cheapBottom_triangle_strict_slack hK μ W β (Or.inl hij)

/-- Per-vertex form: opening `(l, i)` for any `deg i < t` with `W l i = 0` is
automatically in both `SingleZero` and `AdmissibleZero`. -/
theorem cheapBottom_pair_admissibleZero (hK : 0 < K) (μ : Fin K → R) {W : Kernel K R}
    (sw : Symmetric W) (β : R) {i : Fin K}
    (hcheap : degree μ W i < midThreshold hK μ W β)
    (hz : W (botAnchor hK μ W) i = 0) :
    AdmissibleZero μ W β (botAnchor hK μ W) i ∧
    SingleZero μ W β (botAnchor hK μ W) i := by
  have hmem : cheapBottomMask hK μ W β (botAnchor hK μ W) i := ⟨hz, Or.inl ⟨rfl, hcheap⟩⟩
  refine ⟨cheapBottomMask_subset_admissibleZero hK μ sw β _ _ hmem,
    ⟨hz, fun k _ _ => cheapBottom_triangle_strict_slack hK μ W β (Or.inl hmem)⟩⟩

/-- Every strictly-cheap vertex `deg i < t` gives an `Allowed W A` pair `(l, i)` on
any face containing `cheapBottomMask`. -/
theorem cheapBottom_allowed_of_subset (hK : 0 < K) {μ : Fin K → R} {W : Kernel K R}
    (box : Box W) {β : R} {A : Mask K}
    (hsub : maskLe (cheapBottomMask hK μ W β) A)
    {i : Fin K} (hcheap : degree μ W i < midThreshold hK μ W β) :
    Allowed W A (botAnchor hK μ W) i := by
  let l := botAnchor hK μ W
  by_cases hpos : 0 < W l i
  · exact Or.inl hpos
  · have hz : W l i = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (box l i).1
    exact Or.inr (hsub l i ⟨hz, Or.inl ⟨rfl, hcheap⟩⟩)

/-- **Cheap-Vertex Bottom Filling Law**:
on ANY `EqualRowCostFaceKKT` whose face `A` contains `cheapBottomMask`
(including `A = AdmissibleZero`, `A = cheapBottomMask`, or `A = maskUnion A₀ cheapBottomMask`),
for EVERY strictly-cheap vertex `i` with `deg i < t`:
- `p l + p i < 1 → W l i = 1`,
- `1 < p l + p i → W l i = 0`,
- `W l i < 1 → 1 ≤ p l + p i`. -/
theorem cheapBottom_filling {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)} {c : R}
    (h : EqualRowCostFaceKKT μ one W β A w c)
    (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A)
    {i : Fin K} (hcheap : degree μ W i < midThreshold h.nonempty μ W β) :
    (price μ w (botAnchor h.nonempty μ W) + price μ w i < 1 →
      W (botAnchor h.nonempty μ W) i = 1) ∧
    (1 < price μ w (botAnchor h.nonempty μ W) + price μ w i →
      W (botAnchor h.nonempty μ W) i = 0) ∧
    (W (botAnchor h.nonempty μ W) i < 1 →
      1 ≤ price μ w (botAnchor h.nonempty μ W) + price μ w i) := by
  let l := botAnchor h.nonempty μ W
  have hall := cheapBottom_allowed_of_subset h.nonempty h.box hsub hcheap
  refine ⟨fun hlt => ?_, fun hgt => ?_, fun hnf => h.face.signs.nonfull l i hall hnf⟩
  · apply Std.le_antisymm (h.box l i).2
    apply Std.not_lt.mp; intro hnf
    have hge := h.face.signs.nonfull l i hall hnf
    exact Std.not_lt_of_ge hge hlt
  · apply Std.le_antisymm _ (h.box l i).1
    apply Std.not_lt.mp; intro hpos
    have hle := h.face.signs.occupied l i hpos
    exact Std.not_lt_of_ge hle hgt

/-- Direct specialization of cheap-vertex bottom filling to 's canonical
`AdmissibleZero μ W β` face (zero extra mask hypothesis!). -/
theorem cheapBottom_filling_on_admissibleZero {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {w : List (R × Triple K)} {c : R}
    (h : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w c)
    {i : Fin K} (hcheap : degree μ W i < midThreshold h.nonempty μ W β) :
    (price μ w (botAnchor h.nonempty μ W) + price μ w i < 1 →
      W (botAnchor h.nonempty μ W) i = 1) ∧
    (1 < price μ w (botAnchor h.nonempty μ W) + price μ w i →
      W (botAnchor h.nonempty μ W) i = 0) ∧
    (W (botAnchor h.nonempty μ W) i < 1 →
      1 ≤ price μ w (botAnchor h.nonempty μ W) + price μ w i) :=
  cheapBottom_filling h (cheapBottomMask_subset_admissibleZero h.nonempty μ h.symm β) hcheap

/-- Direct specialization of cheap-vertex bottom filling to the simultaneous
`cheapBottomMask` face itself. -/
theorem cheapBottom_filling_on_cheapBottomMask (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {w : List (R × Triple K)} {c : R}
    (h : EqualRowCostFaceKKT μ one W β (cheapBottomMask hK μ W β) w c)
    {i : Fin K} (hcheap : degree μ W i < midThreshold hK μ W β) :
    (price μ w (botAnchor hK μ W) + price μ w i < 1 →
      W (botAnchor hK μ W) i = 1) ∧
    (1 < price μ w (botAnchor hK μ W) + price μ w i →
      W (botAnchor hK μ W) i = 0) ∧
    (W (botAnchor hK μ W) i < 1 →
      1 ≤ price μ w (botAnchor hK μ W) + price μ w i) :=
  cheapBottom_filling h (fun _ _ x => x) hcheap

/-- **Flagship unified package at `β ≤ 14641/10000`** bundling all unconditional
row-cost, degree-separation, price-ceiling, joint-admissibility, and bottom-filling laws
on any `EqualRowCostFaceKKT` whose face contains `cheapBottomMask` (such as `AdmissibleZero`). -/
theorem extremal_price_ceiling_and_bottom_laws_at_14641 {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)} {c : R}
    (h : EqualRowCostFaceKKT μ one W β A w c) (hβ : β ≤ 14641 / 10000)
    (hsub : maskLe (cheapBottomMask h.nonempty μ W β) A) :
    c = density μ W - β * totalMarkedMass w ∧
    2 * β * totalMarkedMass w ≤ density μ W ∧
    1 / 4 ≤ c ∧ c ≤ minDeg h.nonempty μ W ∧
    0 < 3 * totalMarkedMass w ∧ 3 * totalMarkedMass w < 1 / 2 ∧
    mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2) * totalMarkedMass w ∧
    minDeg h.nonempty μ W < 1 / 2 ∧ 1 / 2 < maxDeg h.nonempty μ W ∧
    minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
    midThreshold h.nonempty μ W β ≤ maxDeg h.nonempty μ W ∧
    β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W ∧
    1 < maxDeg h.nonempty μ W + midThreshold h.nonempty μ W β ∧
    (∀ i, midThreshold h.nonempty μ W β < degree μ W i →
      W (topAnchor h.nonempty μ W) i = 0) ∧
    (∀ i, price μ w i < 1) ∧
    maxPrice h.nonempty μ w < 1 ∧
    Compatible μ W β (cheapBottomMask h.nonempty μ W β) ∧
    Compatible μ W β (maskUnion A (cheapBottomMask h.nonempty μ W β)) ∧
    maskLe (cheapBottomMask h.nonempty μ W β) (AdmissibleZero μ W β) ∧
    (∀ i, degree μ W i < midThreshold h.nonempty μ W β →
      price μ w (botAnchor h.nonempty μ W) + price μ w i < 1 →
      W (botAnchor h.nonempty μ W) i = 1) ∧
    (W (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W) < 1 →
      1 / 2 ≤ botPrice h.nonempty μ W w ∧
      botPrice h.nonempty μ W w ≤ maxPrice h.nonempty μ w ∧
      maxPrice h.nonempty μ w < 1) ∧
    ((∃ i j, Allowed W A i j ∧ W i j < 1) →
      1 / 2 ≤ maxPrice h.nonempty μ w ∧ maxPrice h.nonempty μ w < 1) := by
  have hβ32 : β < 3 / 2 := by grind only
  have hrc := rowCost_bounds h
  have hpm := price_mass_below_three_halves h hβ32
  have hsep := degree_separation_at_14641 h hβ hsub
  have hmiss := (highMiss_and_top_plus_mid_gt_one h hβ32).2
  refine ⟨equalRowCost_value h, two_beta_mass_le_density h,
    Std.le_trans hrc.1 hrc.2.1, hrc.2.2.1 (botAnchor h.nonempty μ W),
    hpm.1, hpm.2, secondMoment_le_three_halves_mass h,
    hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2.1,
    hmiss, price_lt_one h, maxPrice_lt_one h,
    cheapBottomMask_compatible h.nonempty μ h.symm β,
    union_cheapBottomMask_compatible h.nonempty μ h.symm β h.compatible,
    cheapBottomMask_subset_admissibleZero h.nonempty μ h.symm β,
    fun i hi hlt => (cheapBottom_filling h hsub hi).1 hlt,
    fun hloop => by
      have hb := botPrice_ge_half_of_nonfull_bottom_loop_at_14641 h hβ hsub hloop
      exact ⟨hb.1, hb.2.1, hb.2.2.1⟩,
    fun ⟨i, j, hall, hnf⟩ => maxPrice_ge_half_of_allowed_nonfull h hall hnf⟩

/-- **Flagship unified package for all `β < realY0`** on 's canonical
`AdmissibleZero μ W β` face (ZERO extra mask hypothesis, ZERO `Calibrated`!). -/
theorem extremal_price_ceiling_and_bottom_laws_below_realY0 {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {w : List (R × Triple K)} {c : R}
    (h : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w c) (hβ : β < realY0) :
    c = density μ W - β * totalMarkedMass w ∧
    2 * β * totalMarkedMass w ≤ density μ W ∧
    1 / 4 ≤ c ∧ c ≤ minDeg h.nonempty μ W ∧
    0 < 3 * totalMarkedMass w ∧ 3 * totalMarkedMass w < 1 / 2 ∧
    mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2) * totalMarkedMass w ∧
    minDeg h.nonempty μ W < 1 / 2 ∧ 1 / 2 < maxDeg h.nonempty μ W ∧
    minDeg h.nonempty μ W < midThreshold h.nonempty μ W β ∧
    midThreshold h.nonempty μ W β ≤ maxDeg h.nonempty μ W ∧
    β ≤ minDeg h.nonempty μ W + 2 * maxDeg h.nonempty μ W ∧
    1 < maxDeg h.nonempty μ W + midThreshold h.nonempty μ W β ∧
    (∀ i, midThreshold h.nonempty μ W β < degree μ W i →
      W (topAnchor h.nonempty μ W) i = 0) ∧
    (∀ i, price μ w i < 1) ∧
    maxPrice h.nonempty μ w < 1 ∧
    Compatible μ W β (cheapBottomMask h.nonempty μ W β) ∧
    Compatible μ W β (maskUnion (AdmissibleZero μ W β) (cheapBottomMask h.nonempty μ W β)) ∧
    maskLe (cheapBottomMask h.nonempty μ W β) (AdmissibleZero μ W β) ∧
    (∀ i, degree μ W i < midThreshold h.nonempty μ W β →
      price μ w (botAnchor h.nonempty μ W) + price μ w i < 1 →
      W (botAnchor h.nonempty μ W) i = 1) ∧
    (W (botAnchor h.nonempty μ W) (botAnchor h.nonempty μ W) < 1 →
      1 / 2 ≤ botPrice h.nonempty μ W w ∧
      botPrice h.nonempty μ W w ≤ maxPrice h.nonempty μ w ∧
      maxPrice h.nonempty μ w < 1) ∧
    ((∃ i j, Allowed W (AdmissibleZero μ W β) i j ∧ W i j < 1) →
      1 / 2 ≤ maxPrice h.nonempty μ w ∧ maxPrice h.nonempty μ w < 1) :=
  extremal_price_ceiling_and_bottom_laws_at_14641 h
    (Std.le_of_lt (Std.lt_trans hβ realY0_lt_14641_div_10000))
    (cheapBottomMask_subset_admissibleZero h.nonempty μ h.symm β)

end CheapBottomLaws

/-!
================================================================================
SECTION 6: PART 4 — FOUR NON-VACUOUS CONCRETE CONTROLS
================================================================================
-/

section Controls

private theorem cyclic_support_r {K : Nat} {μ : Fin K → R} {W : Kernel K R} {β : R}
    (w : List (R × Triple K)) (supp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) :
    ∀ z ∈ cyclic w, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
  have hrot : ∀ t, Tight μ W β t → Tight μ W β (rotate t) := fun ⟨a, b, d⟩ ⟨⟨h1, h2, h3⟩, hs⟩ =>
    ⟨⟨h2, h3, h1⟩, by unfold slots at hs ⊢; dsimp [rotate]; grind only⟩
  induction w with
  | nil => simp [cyclic]
  | cons z zs ih =>
    obtain ⟨b, t⟩ := z
    have hz := supp (b, t) (by simp)
    have hb3 : 0 ≤ b / 3 := by have hb := hz.1; grind only
    intro u hu
    simp only [cyclic, List.mem_cons] at hu
    rcases hu with rfl | rfl | rfl | hu'
    · exact ⟨hb3, hz.2⟩
    · exact ⟨hb3, hrot t hz.2⟩
    · exact ⟨hb3, hrot (rotate t) (hrot t hz.2)⟩
    · exact ih (fun y hy => supp y (by simp [hy])) u hu'

/-- Local constructor assembling 's `FaceKKT` on `cyclic w` from support and
`PairSigns`, so concrete witnesses can build `EqualRowCostFaceKKT` cleanly. -/
private theorem mkFaceKKT {K : Nat} {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    {W : Kernel K R} {β : R} {A : Mask K} (box : Box W) {w : List (R × Triple K)}
    (supp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) (signs : PairSigns W A (price μ w)) :
    FaceKKT μ one W β A (cyclic w) := by
  let v := cyclic w
  have hv : ∀ z ∈ v, 0 ≤ z.1 ∧ Tight μ W β z.2 := cyclic_support_r w supp
  have hpeq : price μ v = price μ w := funext (cyclic_price μ w)
  have hsg : PairSigns W A (price μ v) := by rw [hpeq]; exact signs
  have htot := mean_price μ hp v
  refine ⟨hv, table_support μ W β v hv, cyclic_weight w, fun i =>
    ⟨price_nonnegative μ hp v (fun z hz => (hv z hz).1) i, cyclic_first_price μ w i⟩,
    hsg, (table_test v (fun _ => 1)).symm, htot,
    paid_degree μ hp W β v (fun z hz => (hv z hz).2), fun a => ?_⟩
  have hinp : FaceStarInputs μ one W A v a :=
    ⟨marginal_test μ hp v, box a, hsg.occupied a, hsg.nonfull a, htot⟩
  exact ⟨hinp, face_star_filling hinp⟩

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

/-- Public evaluator for `price μ w i` on `Fin 3` via `marginal_test` (never touches private `unit`). -/
private theorem price_eval_fin3 {μ : Fin 3 → R} (hp : ∀ i, 0 < μ i)
    (w : List (R × Triple 3)) (i : Fin 3) :
    μ i * price μ w i = atoms w (fun t => slots t (fun j => if j = i then (1 : R) else 0)) := by
  have hm := marginal_test μ hp w (fun j => if j = i then (1 : R) else 0)
  have hlhs : mean μ (fun j => price μ w j * (if j = i then (1 : R) else 0)) = μ i * price μ w i := by
    have expand : mean μ (fun j => price μ w j * (if j = i then (1 : R) else 0)) =
        μ 0 * (price μ w 0 * (if (0 : Fin 3) = i then 1 else 0)) +
        (μ 1 * (price μ w 1 * (if (1 : Fin 3) = i then 1 else 0)) +
         (μ 2 * (price μ w 2 * (if (2 : Fin 3) = i then 1 else 0)) + 0)) := rfl
    rw [expand]
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;> grind only
  rw [← hlhs]; exact hm

private theorem cyclic_atoms_r {K : Nat} (w : List (R × Triple K)) (f : Triple K → R)
    (hrot : ∀ t, f (rotate t) = f t) : atoms (cyclic w) f = atoms w f := by
  induction w with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨b, t⟩ := z
    change (b / 3) * f t + ((b / 3) * f (rotate t) +
      ((b / 3) * f (rotate (rotate t)) + atoms (cyclic zs) f)) = b * f t + atoms zs f
    rw [hrot (rotate t), hrot t, ih]; grind only

/-! ### 6.1 Concrete Control 1: `K_3` at `β = 2` (Positive & Sharpness-Negative Controls) -/

namespace K3Control

def μ3 : Fin 3 → R := fun _ => 1 / 3

def W3 : Kernel 3 R := fun i j => if i = j then 0 else 1

theorem μ3_pos (i : Fin 3) : 0 < μ3 i := by dsimp [μ3]; grind only

theorem μ3_one : fsum μ3 = 1 := by
  change (1 / 3 : R) + ((1 / 3) + ((1 / 3) + 0)) = 1; grind only

theorem W3_symm : Symmetric W3 := fun i j => by
  unfold W3; by_cases h : i = j <;> simp [h, Ne.symm]

theorem W3_box : Box W3 := fun i j => by
  unfold W3; split <;> constructor <;> grind only

theorem W3_deg (i : Fin 3) : degree μ3 W3 i = 2 / 3 := by
  have expand : degree μ3 W3 i =
      (1 / 3) * W3 i 0 + ((1 / 3) * W3 i 1 + ((1 / 3) * W3 i 2 + 0)) := rfl
  rw [expand]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [W3, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;> grind only

theorem W3_density : density μ3 W3 = 2 / 3 := by
  unfold density; rw [funext W3_deg, mean_const_r μ3 μ3_one]

theorem W3_cap : Capped μ3 W3 2 := by
  intro t _; unfold slots; rw [W3_deg, W3_deg, W3_deg]; grind only

theorem W3_admissibleZero_empty (i j : Fin 3) : ¬ AdmissibleZero μ3 W3 2 i j := by
  intro ha
  have hloc := (admissible_iff_local W3_symm i j).mp ha
  by_cases hij : i = j
  · subst hij
    have hlt := hloc.2 i (Or.inr (Or.inl ha)) (Or.inr (Or.inl ha))
    unfold slots at hlt; rw [W3_deg] at hlt; grind only
  · have hz := hloc.1
    simp only [W3, hij, ite_false] at hz; grind only

private theorem k3_scale_witness (s : R) (hs_pos : 0 < s) (hs_le : s ≤ 1 / 6) :
    let w := cyclic [(s, (0, 1, 2))]
    EqualRowCostFaceKKT μ3 μ3_one W3 2 (AdmissibleZero μ3 W3 2) w (2 / 3 - 2 * s) ∧
    totalMarkedMass w = s ∧
    (∀ i : Fin 3, price μ3 w i = 3 * s) ∧
    maxPrice (by omega : 0 < 3) μ3 w = 3 * s := by
  let w0 : List (R × Triple 3) := [(s, (0, 1, 2))]
  let w := cyclic w0
  have hsupp : ∀ z ∈ w0, 0 ≤ z.1 ∧ Tight μ3 W3 2 z.2 := by
    intro z hz
    simp only [w0, List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    refine ⟨Std.le_of_lt hs_pos, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · simp [W3]; exact OrderedRing.zero_lt_one
    · simp [W3]; exact OrderedRing.zero_lt_one
    · simp [W3]; exact OrderedRing.zero_lt_one
    · unfold slots; rw [W3_deg, W3_deg, W3_deg]; grind only
  have hpw0 : ∀ i : Fin 3, price μ3 w0 i = 3 * s := fun i => by
    have hev := price_eval_fin3 μ3_pos w0 i
    change (1 / 3 : R) * price μ3 w0 i =
      s * slots (0, 1, 2) (fun j => if j = i then (1 : R) else 0) + 0 at hev
    unfold slots at hev
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false] at hev <;> grind only
  have hsg : PairSigns W3 (AdmissibleZero μ3 W3 2) (price μ3 w0) := by
    refine ⟨fun i j _ => by rw [hpw0 i, hpw0 j]; grind only, fun i j hall hnf => ?_⟩
    rcases hall with hpos | ha
    · unfold W3 at hpos hnf; split at hpos <;> grind only
    · exact (W3_admissibleZero_empty i j ha).elim
  have hface : FaceKKT μ3 μ3_one W3 2 (AdmissibleZero μ3 W3 2) w :=
    mkFaceKKT μ3_pos μ3_one W3_box hsupp hsg
  have hpw : ∀ i : Fin 3, price μ3 w i = 3 * s := fun i => by
    rw [cyclic_price, hpw0 i]
  have htot : totalMarkedMass w = s := by
    unfold totalMarkedMass w
    rw [cyclic_atoms_r w0 _ (fun _ => rfl)]
    change s * 1 + 0 = s; grind only
  have hrc : ∀ i : Fin 3, rowCost μ3 W3 (price μ3 w) i = 2 / 3 - 2 * s := fun i => by
    unfold rowCost
    rw [show (fun j => W3 i j * (1 - price μ3 w j)) = (fun j => (1 - 3 * s) * W3 i j)
      from funext fun j => by rw [hpw j]; grind only, mean_scale_r]
    change (1 - 3 * s) * degree μ3 W3 i = 2 / 3 - 2 * s
    rw [W3_deg i]; grind only
  have hEq : EqualRowCostFaceKKT μ3 μ3_one W3 2 (AdmissibleZero μ3 W3 2) w (2 / 3 - 2 * s) :=
    ⟨by omega, μ3_pos, W3_symm, W3_box, W3_cap,
     by rw [W3_density]; grind only,
     admissible_compatible μ3 W3 2, hface,
     by rw [htot]; exact hs_pos, hrc⟩
  have hmax : maxPrice (by omega : 0 < 3) μ3 w = 3 * s := hpw _
  exact ⟨hEq, htot, hpw, hmax⟩

/-- **Concrete Control 1A (`K_3` at `β = 2`, positive control)**:
satisfies `EqualRowCostFaceKKT` with `s = 1/6`, `p = 1/2`, `c = 1/3`, `1/2 ≤ maxPrice < 1`. -/
theorem k3_positive_control :
    ∃ w : List (R × Triple 3),
      EqualRowCostFaceKKT μ3 μ3_one W3 2 (AdmissibleZero μ3 W3 2) w (1 / 3) ∧
      totalMarkedMass w = 1 / 6 ∧
      maxPrice (by omega : 0 < 3) μ3 w = 1 / 2 ∧
      1 / 2 ≤ maxPrice (by omega : 0 < 3) μ3 w ∧
      maxPrice (by omega : 0 < 3) μ3 w < 1 := by
  obtain ⟨hEq, htot, _, hmax⟩ := k3_scale_witness (1 / 6) (by grind only) (by grind only)
  have hc : (2 / 3 : R) - 2 * (1 / 6) = 1 / 3 := by grind only
  rw [hc] at hEq
  refine ⟨cyclic [(1 / 6, (0, 1, 2))], hEq, htot, by rw [hmax]; grind only,
    by rw [hmax]; grind only, maxPrice_lt_one hEq⟩

/-- **Concrete Control 1B (`K_3` at `β = 2`, sharpness negative control for `1/2 ≤ q`)**:
with `s = 1/12`, the SAME `K_3` satisfies `EqualRowCostFaceKKT` on `AdmissibleZero = ∅`,
yet `maxPrice = 1/4 < 1/2`! Proves formally that an allowed nonfull pair (such as a
nonfull bottom loop or fractional edge) is genuinely needed for `1/2 ≤ maxPrice`. -/
theorem k3_subhalf_price_sharpness_control :
    ∃ w : List (R × Triple 3),
      EqualRowCostFaceKKT μ3 μ3_one W3 2 (AdmissibleZero μ3 W3 2) w (1 / 2) ∧
      totalMarkedMass w = 1 / 12 ∧
      maxPrice (by omega : 0 < 3) μ3 w = 1 / 4 ∧
      maxPrice (by omega : 0 < 3) μ3 w < 1 / 2 := by
  obtain ⟨hEq, htot, _, hmax⟩ := k3_scale_witness (1 / 12) (by grind only) (by grind only)
  have hc : (2 / 3 : R) - 2 * (1 / 12) = 1 / 2 := by grind only
  rw [hc] at hEq
  refine ⟨cyclic [(1 / 12, (0, 1, 2))], hEq, htot, by rw [hmax]; grind only,
    by rw [hmax]; grind only⟩

end K3Control

/-! ### 6.2 Concrete Control 2: `FourCell` at `β = 3/2` (Directly from ) -/

namespace FourCellControl

open StepGraphonMaximizationToKKT.FourCell

/-- **Concrete Control 2 (`FourCell` at `β = 3/2`)**:
wraps `UnconditionalAdmissibleKKT.FourControl.control` directly into `EqualRowCostFaceKKT`,
verifying `c = 1/4`, `s = 1/6`, `1/2 ≤ maxPrice < 1`, and `1/4 ≤ c ≤ minDeg`. -/
theorem fourCell_equalRowCost_control :
    ∃ w : List (R × Triple 4),
      EqualRowCostFaceKKT mass probability.2 kernel (3 / 2)
        (AdmissibleZero mass kernel (3 / 2)) w (1 / 4) ∧
      totalMarkedMass w = 1 / 6 ∧
      1 / 2 ≤ maxPrice (by omega : 0 < 4) mass w ∧
      maxPrice (by omega : 0 < 4) mass w < 1 ∧
      1 / 4 ≤ minDeg (by omega : 0 < 4) mass kernel := by
  obtain ⟨hmax, hdens, w, face, hpHalf, hsEq, _⟩ := UnconditionalAdmissibleKKT.FourControl.control
  have hdeg_half : ∀ i : Fin 4, degree mass kernel i = 1 / 2 := fun i => by
    have expand : degree mass kernel i =
        (1 / 4) * kernel i 0 + ((1 / 4) * kernel i 1 +
          ((1 / 4) * kernel i 2 + ((1 / 4) * kernel i 3 + 0))) := rfl
    rw [expand]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      dsimp [kernel] <;> grind only
  have hrc : ∀ i : Fin 4, rowCost mass kernel (price mass w) i = 1 / 4 := fun i => by
    unfold rowCost
    rw [show (fun j => kernel i j * (1 - price mass w j)) = (fun j => (1 / 2 : R) * kernel i j)
      from funext fun j => by rw [hpHalf j]; grind only, mean_scale_r]
    change (1 / 2 : R) * degree mass kernel i = 1 / 4
    rw [hdeg_half i]; grind only
  have hEq : EqualRowCostFaceKKT mass probability.2 kernel (3 / 2)
      (AdmissibleZero mass kernel (3 / 2)) w (1 / 4) :=
    ⟨by omega, probability.1, hmax.1.1, hmax.1.2.1, hmax.1.2.2,
     by rw [hdens]; exact Std.le_refl _,
     admissible_compatible mass kernel (3 / 2), face,
     by rw [hsEq]; grind only, hrc⟩
  have hq : maxPrice (by omega : 0 < 4) mass w = 1 / 2 := hpHalf _
  exact ⟨w, hEq, hsEq, by rw [hq]; exact Std.le_refl _, maxPrice_lt_one hEq,
    (rowCost_bounds hEq).2.2.2.1⟩

end FourCellControl

/-! ### 6.3 Concrete Control 3: Genuinely Non-Vacuous `β = 46/31 < 3/2` Witness With `¬ Calibrated`

Three cells `μ = (13/31, 9/31, 9/31)`, `W = [[0, 1, 1], [1, 0, 1/9], [1, 1/9, 0]]`,
`β = 46/31 < 3/2`, `ρ = 486/961 > 1/2`, `w = cyclic [(9/62, (0, 1, 2))]`,
`p = (9/26, 1/2, 1/2)`, equal row cost `c = 9/31`:
- Fires ALL `β < 3/2` theorems (`m < 1/2 < D`, `1 < D + t`, `highMiss`, `0 < 3*s < 1/2`,
  `1/2 ≤ maxPrice < 1`, `t < D`, `β < m + 2*D`, `1/4 ≤ ρ/2 ≤ c ≤ m`),
- **Proves `¬ ExtremalKKT.Calibrated`** (`3 * ρ = 1458/961 > 46/31 = β`), showing
  complete non-vacuity where  collapsed,
- Witnesses sharpness of the `β ≤ 14641/10000` threshold (`m = t = 14/31` at `β = 46/31 > 2√3 - 2`). -/

namespace ThreeCellSubThreeHalvesControl

def μS (i : Fin 3) : R := if i = 0 then 13 / 31 else 9 / 31

def WS (i j : Fin 3) : R :=
  if i = j then 0
  else if i = 0 ∨ j = 0 then 1
  else 1 / 9

def βS : R := 46 / 31

def wSRaw : List (R × Triple 3) := [(9 / 62, (0, 1, 2))]

def wS : List (R × Triple 3) := cyclic wSRaw

theorem μS_pos (i : Fin 3) : 0 < μS i := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    (simp only [μS, Fin.isValue, Fin.reduceEq, ite_true, ite_false]; grind only)

theorem μS_one : fsum μS = 1 := by
  change (if (0 : Fin 3) = 0 then (13 / 31 : R) else 9 / 31) +
    ((if (1 : Fin 3) = 0 then (13 / 31 : R) else 9 / 31) +
     ((if (2 : Fin 3) = 0 then (13 / 31 : R) else 9 / 31) + 0)) = 1
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]; grind only

theorem WS_symm : Symmetric WS := by
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;>
  rcases fin3_cases j with rfl | rfl | rfl <;> simp [WS]

theorem WS_box : Box WS := fun i j => by
  unfold WS; split
  · constructor <;> grind only
  · split <;> constructor <;> grind only

theorem WS_degs :
    degree μS WS 0 = 18 / 31 ∧
    degree μS WS 1 = 14 / 31 ∧
    degree μS WS 2 = 14 / 31 := by
  have expand : ∀ i : Fin 3, degree μS WS i =
      μS 0 * WS i 0 + (μS 1 * WS i 1 + (μS 2 * WS i 2 + 0)) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [expand] <;> (simp [μS, WS]; grind only)

theorem WS_density : density μS WS = 486 / 961 := by
  obtain ⟨d0, d1, d2⟩ := WS_degs
  change μS 0 * degree μS WS 0 + (μS 1 * degree μS WS 1 + (μS 2 * degree μS WS 2 + 0)) = 486 / 961
  rw [d0, d1, d2]; simp [μS]; grind only

theorem WS_cap : Capped μS WS βS := by
  obtain ⟨d0, d1, d2⟩ := WS_degs
  rintro ⟨a, b, d⟩ ⟨hab, hbd, hda⟩
  unfold slots βS
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases d with rfl | rfl | rfl
  all_goals first
    | (simp [WS] at hab; grind only)
    | (simp [WS] at hbd; grind only)
    | (simp [WS] at hda; grind only)
    | (try rw [d0]; try rw [d1]; try rw [d2]; grind only)

theorem WS_admissibleZero_empty (i j : Fin 3) : ¬ AdmissibleZero μS WS βS i j := by
  obtain ⟨d0, d1, d2⟩ := WS_degs
  intro ha
  have hloc := (admissible_iff_local WS_symm i j).mp ha
  rcases fin3_cases i with rfl | rfl | rfl <;>
  rcases fin3_cases j with rfl | rfl | rfl
  · have hlt := hloc.2 0 (Or.inr (Or.inl ha)) (Or.inr (Or.inl ha))
    unfold slots βS at hlt; rw [d0] at hlt; grind only
  · have hz := hloc.1; simp [WS] at hz; grind only
  · have hz := hloc.1; simp [WS] at hz; grind only
  · have hz := hloc.1; simp [WS] at hz; grind only
  · have hlt := hloc.2 0 (Or.inl (by simp [WS]; grind only)) (Or.inl (by simp [WS]; grind only))
    unfold slots βS at hlt; rw [d0, d1] at hlt; grind only
  · have hz := hloc.1; simp [WS] at hz; grind only
  · have hz := hloc.1; simp [WS] at hz; grind only
  · have hz := hloc.1; simp [WS] at hz; grind only
  · have hlt := hloc.2 0 (Or.inl (by simp [WS]; grind only)) (Or.inl (by simp [WS]; grind only))
    unfold slots βS at hlt; rw [d0, d2] at hlt; grind only

private theorem wSRaw_prices :
    price μS wSRaw 0 = 9 / 26 ∧
    price μS wSRaw 1 = 1 / 2 ∧
    price μS wSRaw 2 = 1 / 2 := by
  have hstep : ∀ i : Fin 3, μS i * price μS wSRaw i =
      (9 / 62 : R) * slots (0, 1, 2) (fun j => if j = i then (1 : R) else 0) + 0 := fun i =>
    price_eval_fin3 μS_pos wSRaw i
  refine ⟨?_, ?_, ?_⟩
  · have h := hstep 0; unfold slots at h; simp [μS] at h; grind only
  · have h := hstep 1; unfold slots at h; simp [μS] at h; grind only
  · have h := hstep 2; unfold slots at h; simp [μS] at h; grind only

/-- **Concrete Control 3 (`β = 46/31 < 3/2`, `ρ = 486/961 > 1/2`, `¬ Calibrated`)**:
genuinely non-vacuous sub-`3/2` `EqualRowCostFaceKKT` witness exercising all `β < 3/2`
laws while proving `¬ ExtremalKKT.Calibrated`! -/
theorem subThreeHalves_equalRowCost_nonvacuous_and_not_calibrated :
    let h3 : 0 < 3 := by omega
    βS < 3 / 2 ∧
    1 / 2 < density μS WS ∧
    EqualRowCostFaceKKT μS μS_one WS βS (AdmissibleZero μS WS βS) wS (9 / 31) ∧
    minDeg h3 μS WS = 14 / 31 ∧
    maxDeg h3 μS WS = 18 / 31 ∧
    midThreshold h3 μS WS βS = 14 / 31 ∧
    minDeg h3 μS WS < 1 / 2 ∧
    1 / 2 < maxDeg h3 μS WS ∧
    midThreshold h3 μS WS βS < maxDeg h3 μS WS ∧
    βS < minDeg h3 μS WS + 2 * maxDeg h3 μS WS ∧
    1 < maxDeg h3 μS WS + midThreshold h3 μS WS βS ∧
    1 / 2 ≤ maxPrice h3 μS wS ∧
    maxPrice h3 μS wS < 1 ∧
    (∀ w' : List (R × Triple 3), ¬ Calibrated μS μS_one WS βS w') := by
  let h3 : 0 < 3 := by omega
  obtain ⟨d0, d1, d2⟩ := WS_degs
  obtain ⟨p0, p1, p2⟩ := wSRaw_prices
  have h926 : (9 / 26 : R) ≤ 1 / 2 := by
    apply Std.not_lt.mp; intro hlt
    have hm := OrderedRing.mul_lt_mul_of_pos_left hlt (show (0 : R) < 26 by grind only)
    grind only
  have hple : ∀ i : Fin 3, price μS wSRaw i ≤ 1 / 2 := fun i => by
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [p0]; exact h926
    · rw [p1]; exact Std.le_refl _
    · rw [p2]; exact Std.le_refl _
  have hsupp : ∀ z ∈ wSRaw, 0 ≤ z.1 ∧ Tight μS WS βS z.2 := by
    intro z hz
    simp only [wSRaw, List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    refine ⟨by grind only, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
    · simp [WS]; grind only
    · simp [WS]; grind only
    · simp [WS]; grind only
    · unfold slots βS; rw [d0, d1, d2]; grind only
  have hsg : PairSigns WS (AdmissibleZero μS WS βS) (price μS wSRaw) := by
    refine ⟨fun i j _ => by have hi := hple i; have hj := hple j; grind only,
      fun i j hall hnf => ?_⟩
    rcases hall with hpos | ha
    · rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
        first
        | (simp [WS] at hpos; grind only)
        | (simp [WS] at hnf; grind only)
        | (simp only [p1, p2]; grind only)
    · exact (WS_admissibleZero_empty i j ha).elim
  have hface : FaceKKT μS μS_one WS βS (AdmissibleZero μS WS βS) wS :=
    mkFaceKKT μS_pos μS_one WS_box hsupp hsg
  have hpS0 : price μS wS 0 = 9 / 26 := by rw [wS, cyclic_price, p0]
  have hpS1 : price μS wS 1 = 1 / 2 := by rw [wS, cyclic_price, p1]
  have hpS2 : price μS wS 2 = 1 / 2 := by rw [wS, cyclic_price, p2]
  have htot : totalMarkedMass wS = 9 / 62 := by
    unfold totalMarkedMass wS
    rw [cyclic_atoms_r wSRaw _ (fun _ => rfl)]
    change (9 / 62 : R) * 1 + 0 = 9 / 62; grind only
  have hrc : ∀ i : Fin 3, rowCost μS WS (price μS wS) i = 9 / 31 := fun i => by
    have expand : rowCost μS WS (price μS wS) i =
        μS 0 * (WS i 0 * (1 - price μS wS 0)) +
        (μS 1 * (WS i 1 * (1 - price μS wS 1)) +
         (μS 2 * (WS i 2 * (1 - price μS wS 2)) + 0)) := rfl
    rw [expand, hpS0, hpS1, hpS2]
    rcases fin3_cases i with rfl | rfl | rfl <;> (simp [μS, WS]; grind only)
  have hEq : EqualRowCostFaceKKT μS μS_one WS βS (AdmissibleZero μS WS βS) wS (9 / 31) :=
    ⟨h3, μS_pos, WS_symm, WS_box, WS_cap,
     by rw [WS_density]; grind only,
     admissible_compatible μS WS βS, hface,
     by rw [htot]; grind only, hrc⟩
  have hm_eq : minDeg h3 μS WS = 14 / 31 := by
    apply Std.le_antisymm
    · have hle := minDeg_le_deg h3 μS WS 1; rw [d1] at hle; exact hle
    · unfold minDeg
      rcases fin3_cases (botAnchor h3 μS WS) with he | he | he <;>
        rw [he] <;> first | (rw [d0]; grind only) | (rw [d1]; grind only) | (rw [d2]; grind only)
  have hD_eq : maxDeg h3 μS WS = 18 / 31 := by
    apply Std.le_antisymm
    · unfold maxDeg
      rcases fin3_cases (topAnchor h3 μS WS) with he | he | he <;>
        rw [he] <;> first | (rw [d0]; grind only) | (rw [d1]; grind only) | (rw [d2]; grind only)
    · have hge := deg_le_maxDeg h3 μS WS 0; rw [d0] at hge; exact hge
  have ht_eq : midThreshold h3 μS WS βS = 14 / 31 := by
    unfold midThreshold βS; rw [hD_eq, hm_eq]; grind only
  have hβlt : βS < 3 / 2 := by unfold βS; grind only
  have hsep := minDeg_lt_half_lt_maxDeg hEq hβlt
  have hDt := (highMiss_and_top_plus_mid_gt_one hEq hβlt).1
  have hq := maxPrice_ge_half_of_fractional_edge hEq (i := 1) (j := 2)
    (by simp [WS]; grind only) (by simp [WS]; grind only)
  -- Proof that NO `w'` can satisfy `ExtremalKKT.Calibrated`:
  -- All-pair complementarity on the zero diagonal `(0,0), (1,1), (2,2)` plus the occupied
  -- edges `(0,1), (0,2)` forces `2 * price μS w' i = 1`, hence `price μS w' i = 1/2` for all `i`,
  -- `totalMarkedMass w' = 1/6`, and `(1/2) * density = βS * (1/6)`, contradicting `3 * ρ ≠ βS`!
  have hnoCal : ∀ w' : List (R × Triple 3), ¬ Calibrated μS μS_one WS βS w' := by
    intro w' hcal
    have hcomp := hcal.2.2.2.1
    have hmeanp := hcal.2.2.2.2.2.1
    have hpaid := hcal.2.2.2.2.2.2.1
    have h00 := (hcomp 0 0).1 (by simp [WS]; grind only)
    have h11 := (hcomp 1 1).1 (by simp [WS]; grind only)
    have h22 := (hcomp 2 2).1 (by simp [WS]; grind only)
    have h01 := (hcomp 0 1).2 (by simp [WS]; grind only)
    have h02 := (hcomp 0 2).2 (by simp [WS]; grind only)
    have h2p0 : 2 * price μS w' 0 = 1 :=
      Std.le_antisymm (by grind only) (by grind only)
    have h2p1 : 2 * price μS w' 1 = 1 :=
      Std.le_antisymm (by grind only) (by grind only)
    have h2p2 : 2 * price μS w' 2 = 1 :=
      Std.le_antisymm (by grind only) (by grind only)
    have hp'_eq : ∀ i : Fin 3, price μS w' i = 1 / 2 := fun i => by
      rcases fin3_cases i with rfl | rfl | rfl <;> grind only
    have hs'_eq : totalMarkedMass w' = 1 / 6 := by
      change mean μS (price μS w') = 3 * totalMarkedMass w' at hmeanp
      rw [funext hp'_eq, mean_const_r μS μS_one (1 / 2)] at hmeanp; grind only
    have hpaid_eq : mean μS (fun i => price μS w' i * degree μS WS i) = (1 / 2) * density μS WS := by
      rw [show (fun i => price μS w' i * degree μS WS i) = (fun i => (1 / 2 : R) * degree μS WS i)
        from funext fun i => by rw [hp'_eq i], mean_scale_r]; rfl
    change mean μS (fun i => price μS w' i * degree μS WS i) = βS * totalMarkedMass w' at hpaid
    rw [hpaid_eq, hs'_eq, WS_density] at hpaid
    unfold βS at hpaid; grind only
  refine ⟨hβlt, by rw [WS_density]; grind only, hEq, hm_eq, hD_eq, ht_eq,
    hsep.1, hsep.2.1, by rw [ht_eq, hD_eq]; grind only,
    by rw [hm_eq, hD_eq]; unfold βS; grind only,
    hDt, hq.1, hq.2, hnoCal⟩

end ThreeCellSubThreeHalvesControl

/-! ### 6.4 Concrete Control 4: 4-Cell Multi-Pair Simultaneous `cheapBottomMask` Control

`μ = (1/4, 1/4, 1/4, 1/4)`, `β = 3/2`, `W(0,1) = W(0,2) = W(0,3) = 1`, `W(1,2) = 1/2`,
rest `0`:
- Degrees: `d_0 = 3/4 = D`, `d_1 = d_2 = 3/8`, `d_3 = 1/4 = m`, threshold `t = 1/2`,
- Strict separation `m = 1/4 < 3/8 < t = 1/2 < D = 3/4`,
- `cheapBottomMask` contains MULTIPLE distinct zero pairs `(3, 3)`, `(3, 1)`, `(3, 2)`
  simultaneously, ALL jointly compatible in ONE  face `cheapBottomMask ⊆ AdmissibleZero`,
- The brand-new triangle `(3, 1, 2)` created by simultaneously opening BOTH `(3, 1)` and
  `(3, 2)` has strict slack `1/4 + 3/8 + 3/8 = 1 < 3/2`! -/

namespace MultiCheapBottomControl

def μ4 : Fin 4 → R := fun _ => 1 / 4

def W4 (i j : Fin 4) : R :=
  if i = j then 0
  else if i = 0 ∨ j = 0 then 1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 2
  else 0

theorem W4_symm : Symmetric W4 := by
  intro i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> simp [W4]

theorem W4_degs :
    degree μ4 W4 0 = 3 / 4 ∧
    degree μ4 W4 1 = 3 / 8 ∧
    degree μ4 W4 2 = 3 / 8 ∧
    degree μ4 W4 3 = 1 / 4 := by
  have expand : ∀ i : Fin 4, degree μ4 W4 i =
      (1 / 4) * W4 i 0 + ((1 / 4) * W4 i 1 + ((1 / 4) * W4 i 2 + ((1 / 4) * W4 i 3 + 0))) :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [expand] <;> (simp [W4]; grind only)

theorem multi_cheapBottom_simultaneous_control :
    let h4 : 0 < 4 := by omega
    minDeg h4 μ4 W4 = 1 / 4 ∧
    maxDeg h4 μ4 W4 = 3 / 4 ∧
    midThreshold h4 μ4 W4 (3 / 2) = 1 / 2 ∧
    botAnchor h4 μ4 W4 = 3 ∧
    cheapBottomMask h4 μ4 W4 (3 / 2) 3 3 ∧
    cheapBottomMask h4 μ4 W4 (3 / 2) 3 1 ∧
    cheapBottomMask h4 μ4 W4 (3 / 2) 3 2 ∧
    Compatible μ4 W4 (3 / 2) (cheapBottomMask h4 μ4 W4 (3 / 2)) ∧
    maskLe (cheapBottomMask h4 μ4 W4 (3 / 2)) (AdmissibleZero μ4 W4 (3 / 2)) ∧
    AdmissibleZero μ4 W4 (3 / 2) 3 3 ∧
    AdmissibleZero μ4 W4 (3 / 2) 3 1 ∧
    AdmissibleZero μ4 W4 (3 / 2) 3 2 ∧
    slots (3, 1, 2) (degree μ4 W4) < 3 / 2 := by
  let h4 : 0 < 4 := by omega
  obtain ⟨d0, d1, d2, d3⟩ := W4_degs
  have hbot : botAnchor h4 μ4 W4 = 3 := by
    have hle := minDeg_le_deg h4 μ4 W4 3
    rw [d3] at hle
    unfold minDeg at hle
    rcases fin4_cases (botAnchor h4 μ4 W4) with he | he | he | he
    · rw [he, d0] at hle; grind only
    · rw [he, d1] at hle; grind only
    · rw [he, d2] at hle; grind only
    · exact he
  have hm_eq : minDeg h4 μ4 W4 = 1 / 4 := by unfold minDeg; rw [hbot, d3]
  have hD_eq : maxDeg h4 μ4 W4 = 3 / 4 := by
    apply Std.le_antisymm
    · unfold maxDeg
      rcases fin4_cases (topAnchor h4 μ4 W4) with he | he | he | he <;>
        rw [he] <;> first | (rw [d0]; grind only) | (rw [d1]; grind only) |
          (rw [d2]; grind only) | (rw [d3]; grind only)
    · have hge := deg_le_maxDeg h4 μ4 W4 0; rw [d0] at hge; exact hge
  have ht_eq : midThreshold h4 μ4 W4 (3 / 2) = 1 / 2 := by
    unfold midThreshold; rw [hm_eq, hD_eq]; grind only
  have hc33 : cheapBottomMask h4 μ4 W4 (3 / 2) 3 3 :=
    ⟨by simp [W4], Or.inl ⟨hbot.symm, by rw [d3, ht_eq]; grind only⟩⟩
  have hc31 : cheapBottomMask h4 μ4 W4 (3 / 2) 3 1 :=
    ⟨by simp [W4], Or.inl ⟨hbot.symm, by rw [d1, ht_eq]; grind only⟩⟩
  have hc32 : cheapBottomMask h4 μ4 W4 (3 / 2) 3 2 :=
    ⟨by simp [W4], Or.inl ⟨hbot.symm, by rw [d2, ht_eq]; grind only⟩⟩
  have hcomp := cheapBottomMask_compatible h4 μ4 W4_symm (3 / 2)
  have hsub := cheapBottomMask_subset_admissibleZero h4 μ4 W4_symm (3 / 2)
  have htri : slots (3, 1, 2) (degree μ4 W4) < 3 / 2 :=
    cheapBottom_triangle_strict_slack h4 μ4 W4 (3 / 2) (Or.inl hc31)
  exact ⟨hm_eq, hD_eq, ht_eq, hbot, hc33, hc31, hc32, hcomp, hsub,
    hsub 3 3 hc33, hsub 3 1 hc31, hsub 3 2 hc32, htri⟩

end MultiCheapBottomControl

end Controls

/-!
================================================================================
SECTION 7: COMPLETE AXIOM AUDIT OF EVERY PUBLIC THEOREM
================================================================================
-/


end Erdos1033.ExtremalPriceCeilingAndBottomLaws
