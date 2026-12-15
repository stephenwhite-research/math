import Erdos1033.UnconditionalAdmissibleKKT
import Erdos1033.SimplexMassMaximizerRowCost
import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws
import Erdos1033.StepKKTToMasterSelectedBridge
import Erdos1033.NarrowingSoundnessEndToEnd

/-! # Finite KKT bounds for the Leaf 4 middle-short window

The context retains a single finite kernel, vertex measure and triangle table.
The numerical structure below is a target specification, not a proof of
infeasibility. The support adapter states the extra price assumption explicitly.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

noncomputable section

namespace Erdos1033.StepKKTToLeaf4MiddleShort

open Classical Lean.Grind Erdos1033.FiniteGraphToStarLaws Erdos1033.ExtremalKKT
open Erdos1033.StepGraphonMaximizationToKKT Erdos1033.UnconditionalAdmissibleKKT
open Erdos1033.SimplexMassMaximizerRowCost

abbrev R := Real1033

/-! ## Section 0: Ordered-Field & Finite-Sum Toolkit -/

section Toolkit

def posR (x : R) : R := if 0 ≤ x then x else 0
def absR (x : R) : R := if 0 ≤ x then x else -x
def maxR (x y : R) : R := if x ≤ y then y else x
def minR (x y : R) : R := if x ≤ y then x else y

theorem posR_eq_posPart (x : R) : posR x = MasterGlue.posPart x := rfl

theorem posR_nonneg (x : R) : 0 ≤ posR x := by
  unfold posR; split <;> grind only

theorem posR_ge_self (x : R) : x ≤ posR x := by
  unfold posR; split <;> grind only

theorem posR_of_nonneg {x : R} (h : 0 ≤ x) : posR x = x := by
  unfold posR; simp [h]

theorem posR_of_nonpos {x : R} (h : x ≤ 0) : posR x = 0 := by
  unfold posR; split <;> grind only

theorem posR_sub_posR_neg (x : R) : posR x - posR (-x) = x := by
  unfold posR; split <;> split <;> grind only

theorem posR_mono {x y : R} (h : x ≤ y) : posR x ≤ posR y := by
  unfold posR; split <;> split <;> grind only

theorem absR_nonneg (x : R) : 0 ≤ absR x := by
  unfold absR; split <;> grind only

theorem le_absR (x : R) : x ≤ absR x := by
  unfold absR; split <;> grind only

theorem neg_le_absR (x : R) : -x ≤ absR x := by
  unfold absR; split <;> grind only

theorem absR_symm (x : R) : absR (-x) = absR x := by
  unfold absR; split <;> split <;> grind only

theorem absR_le_of_bounds {x b : R} (h1 : x ≤ b) (h2 : -b ≤ x) : absR x ≤ b := by
  unfold absR; split <;> grind only

theorem maxR_ge_left (x y : R) : x ≤ maxR x y := by
  unfold maxR; split <;> grind only

theorem maxR_ge_right (x y : R) : y ≤ maxR x y := by
  unfold maxR; split <;> grind only

theorem maxR_le {x y z : R} (hx : x ≤ z) (hy : y ≤ z) : maxR x y ≤ z := by
  unfold maxR; split <;> grind only

theorem minR_le_left (x y : R) : minR x y ≤ x := by
  unfold minR; split <;> grind only

theorem minR_le_right (x y : R) : minR x y ≤ y := by
  unfold minR; split <;> grind only

theorem le_minR {x y z : R} (hx : z ≤ x) (hy : z ≤ y) : z ≤ minR x y := by
  unfold minR; split <;> grind only

private theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  rcases Std.le_total (a := (0 : R)) (b := x) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind only
    have := OrderedRing.mul_nonneg h' h'
    grind only

private theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg ha (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb))

private theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)

private theorem div_le_iff {a b c : R} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hb)
    rwa [Field.div_mul_cancel (by grind only)] at hm
  · intro h
    have hi := Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb)
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h hi
    rw [Field.div_eq_mul_inv]
    have hmul : c * b * b⁻¹ = c := by
      rw [Semiring.mul_assoc, Field.mul_inv_cancel (by grind only), Semiring.mul_one]
    rwa [hmul] at hm

private theorem le_div_iff {a b c : R} (hb : 0 < b) : c ≤ a / b ↔ c * b ≤ a := by
  constructor
  · intro h
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hb)
    rwa [Field.div_mul_cancel (by grind only)] at hm
  · intro h
    have hi := Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb)
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h hi
    rw [Field.div_eq_mul_inv]
    have hmul : c * b * b⁻¹ = c := by
      rw [Semiring.mul_assoc, Field.mul_inv_cancel (by grind only), Semiring.mul_one]
    rwa [hmul] at hm

private theorem div_le_div_of_nonneg_right {a b c : R} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  exact OrderedRing.mul_le_mul_of_nonneg_right hab (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hc))

private theorem div_le_div_of_nonneg_left {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind only
  rw [div_le_iff hc, Field.div_eq_mul_inv]
  have h1 : a * b⁻¹ * c = a * (c * b⁻¹) := by grind only
  rw [h1]
  have h2 : 1 ≤ c * b⁻¹ := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hbc (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb))
    rwa [Field.mul_inv_cancel (by grind only)] at this
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h2 ha
  grind only

/-- Key reciprocal identity: for `0 < x, y` with `x + y ≤ 1`, `1/x + 1/y ≥ 4`. -/
theorem inv_add_inv_ge_four {x y : R} (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) :
    4 ≤ 1 / x + 1 / y := by
  have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have h4 : 4 * (x * y) ≤ (x + y) * (x + y) := by grind only
  have hsum : (x + y) * (x + y) ≤ x + y := by
    have hnn : 0 ≤ x + y := by grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left hxy hnn
    grind only
  have h4le : 4 * (x * y) ≤ x + y := Std.le_trans h4 hsum
  have hxy_pos : 0 < x * y := OrderedRing.mul_pos hx hy
  have hmul := OrderedRing.mul_le_mul_of_nonneg_right h4le
    (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hxy_pos))
  have hlhs : 4 * (x * y) * (x * y)⁻¹ = 4 := by
    rw [Semiring.mul_assoc, Field.mul_inv_cancel (by grind only), Semiring.mul_one]
  have hrhs : (x + y) * (x * y)⁻¹ = 1 / x + 1 / y := by
    have hinv : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
      have hne : x * y ≠ 0 := by grind only
      have h1 : (x * y) * (x⁻¹ * y⁻¹) = 1 := by
        calc (x * y) * (x⁻¹ * y⁻¹) = (x * x⁻¹) * (y * y⁻¹) := by grind only
          _ = 1 * 1 := by rw [Field.mul_inv_cancel (by grind only), Field.mul_inv_cancel (by grind only)]
          _ = 1 := Semiring.one_mul 1
      calc (x * y)⁻¹ = (x * y)⁻¹ * 1 := by rw [Semiring.mul_one]
        _ = (x * y)⁻¹ * ((x * y) * (x⁻¹ * y⁻¹)) := by rw [h1]
        _ = ((x * y)⁻¹ * (x * y)) * (x⁻¹ * y⁻¹) := by grind only
        _ = 1 * (x⁻¹ * y⁻¹) := by rw [Field.inv_mul_cancel hne]
        _ = x⁻¹ * y⁻¹ := Semiring.one_mul _
    rw [hinv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    calc (x + y) * (x⁻¹ * y⁻¹)
        = (x * x⁻¹) * y⁻¹ + x⁻¹ * (y * y⁻¹) := by grind only
      _ = 1 * y⁻¹ + x⁻¹ * 1 := by rw [Field.mul_inv_cancel (by grind only), Field.mul_inv_cancel (by grind only)]
      _ = 1 * x⁻¹ + 1 * y⁻¹ := by grind only
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Weighted paired `g(p) = (q - p)/p` lower bound:
for `0 < u, v` with `u + v ≤ 1` and `0 ≤ A₁, A₂`,
`g(u)*A₁ + g(v)*A₂ ≥ T * ((A₁ + A₂) - |A₁ - A₂|)` where `T = 2*q - 1`. -/
theorem paired_g_weighted_ge {q u v A₁ A₂ : R}
    (hq : 1 / 2 ≤ q) (hu : 0 < u) (hv : 0 < v) (huv : u + v ≤ 1)
    (huq : u ≤ q) (hvq : v ≤ q) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (2 * q - 1) * ((A₁ + A₂) - absR (A₁ - A₂)) ≤
      ((q - u) / u) * A₁ + ((q - v) / v) * A₂ := by
  have hinv := inv_add_inv_ge_four hu hv huv
  have hgu : (q - u) / u = q * (1 / u) - 1 := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (a := u) (Ne.symm (Std.ne_of_lt hu))
    grind only
  have hgv : (q - v) / v = q * (1 / v) - 1 := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (a := v) (by grind only)
    grind only
  have hsum_g : 2 * (2 * q - 1) ≤ (q - u) / u + (q - v) / v := by
    rw [hgu, hgv]
    have hq_pos : 0 ≤ q := by grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left hinv hq_pos
    grind only
  have hgu_nn : 0 ≤ (q - u) / u := div_nonneg (by grind only) hu
  have hgv_nn : 0 ≤ (q - v) / v := div_nonneg (by grind only) hv
  have hT_nn : 0 ≤ 2 * q - 1 := by grind only
  rcases Std.le_total (a := A₁) (b := A₂) with hle | hle
  · have habs : (A₁ + A₂) - absR (A₁ - A₂) = 2 * A₁ := by
      unfold absR; split <;> grind only
    rw [habs]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right hsum_g hA₁
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (show A₁ ≤ A₂ from hle) hgv_nn
    grind only
  · have habs : (A₁ + A₂) - absR (A₁ - A₂) = 2 * A₂ := by
      unfold absR; split <;> grind only
    rw [habs]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right hsum_g hA₂
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (show A₂ ≤ A₁ from hle) hgu_nn
    grind only

/-- Clipped excess `G(p) = posR (p - A) / p` satisfies `G(p) ≤ T / q` for `0 < p ≤ q`. -/
theorem G_le_T_div_q {q u : R} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) (hu : 0 < u) (huq : u ≤ q) :
    posR (u - (1 - q)) / u ≤ (2 * q - 1) / q := by
  have hq_pos : 0 < q := by grind only
  have hT_nn : 0 ≤ 2 * q - 1 := by grind only
  by_cases h : 0 ≤ u - (1 - q)
  · rw [posR_of_nonneg h, div_le_iff hu]
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left (show u ≤ q from huq) (show 0 ≤ 1 - q by grind only)
    have hq_ne : q ≠ 0 := by grind only
    have h1 : (2 * q - 1) / q * u * q = (2 * q - 1) * u := by
      calc (2 * q - 1) / q * u * q = ((2 * q - 1) / q * q) * u := by grind only
        _ = (2 * q - 1) * u := by rw [Field.div_mul_cancel hq_ne]
    have h2 : (u - (1 - q)) * q ≤ (2 * q - 1) * u := by grind only
    rw [← h1] at h2
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right h2
      (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hq_pos))
    have hc1 : (u - (1 - q)) * q * q⁻¹ = u - (1 - q) := by
      rw [Semiring.mul_assoc, Field.mul_inv_cancel hq_ne, Semiring.mul_one]
    have hc2 : (2 * q - 1) / q * u * q * q⁻¹ = (2 * q - 1) / q * u := by
      rw [Semiring.mul_assoc, Field.mul_inv_cancel hq_ne, Semiring.mul_one]
    rw [hc1, hc2] at h3
    exact h3
  · rw [posR_of_nonpos (by grind only), Field.div_eq_mul_inv, Semiring.zero_mul]
    exact div_nonneg hT_nn hq_pos

/-- Clipped excess `G(p) = posR (p - A) / p` satisfies `G(u) + G(v) ≤ 2*T` for `0 < u, v ≤ q`, `u + v ≤ 1`. -/
theorem paired_G_sum_le {q u v : R} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1)
    (hu : 0 < u) (hv : 0 < v) (huq : u ≤ q) (hvq : v ≤ q) (huv : u + v ≤ 1) :
    posR (u - (1 - q)) / u + posR (v - (1 - q)) / v ≤ 2 * (2 * q - 1) := by
  have hA_pos : 0 < 1 - q := by grind only
  have hT_nn : 0 ≤ 2 * q - 1 := by grind only
  have hq_pos : 0 < q := by grind only
  have hTdiv : (2 * q - 1) / q ≤ 2 * (2 * q - 1) := by
    rw [div_le_iff hq_pos]
    have h2q : 1 ≤ 2 * q := by grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left h2q hT_nn
    grind only
  by_cases huA : 0 ≤ u - (1 - q)
  · by_cases hvA : 0 ≤ v - (1 - q)
    · have hinv := inv_add_inv_ge_four hu hv huv
      have hu_eq : posR (u - (1 - q)) / u = 1 - (1 - q) * (1 / u) := by
        rw [posR_of_nonneg huA, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
        have := Field.mul_inv_cancel (a := u) (by grind only); grind only
      have hv_eq : posR (v - (1 - q)) / v = 1 - (1 - q) * (1 / v) := by
        rw [posR_of_nonneg hvA, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
        have := Field.mul_inv_cancel (a := v) (by grind only); grind only
      rw [hu_eq, hv_eq]
      have hm := OrderedRing.mul_le_mul_of_nonneg_left hinv (Std.le_of_lt hA_pos)
      grind only
    · rw [posR_of_nonpos (show v - (1-q) ≤ 0 by grind only)]
      have := Std.le_trans (G_le_T_div_q hq0 hq1 hu huq) hTdiv
      grind only
  · rw [posR_of_nonpos (by grind only), Field.div_eq_mul_inv, Semiring.zero_mul]
    have := Std.le_trans (G_le_T_div_q hq0 hq1 hv hvq) hTdiv
    grind only

/-- Clipped reciprocal `1 / maxR A p`: `maxR A u + maxR A v ≤ 1` when `u, v ≤ q`, `u + v ≤ 1`, `1/2 ≤ q`. -/
theorem maxR_A_add_le_one {q u v : R} (hq0 : 1 / 2 ≤ q) (huq : u ≤ q) (hvq : v ≤ q)
    (huv : u + v ≤ 1) : maxR (1 - q) u + maxR (1 - q) v ≤ 1 := by
  unfold maxR; split <;> split <;> grind only

theorem clipped_inv_add_ge_four {q u v : R} (hq0 : 1 / 2 ≤ q) (hq1 : q < 1)
    (huq : u ≤ q) (hvq : v ≤ q) (huv : u + v ≤ 1) :
    4 ≤ 1 / maxR (1 - q) u + 1 / maxR (1 - q) v := by
  have hA : 0 < 1 - q := by grind only
  have hmu : 0 < maxR (1 - q) u := Std.lt_of_lt_of_le hA (maxR_ge_left _ _)
  have hmv : 0 < maxR (1 - q) v := Std.lt_of_lt_of_le hA (maxR_ge_left _ _)
  exact inv_add_inv_ge_four hmu hmv (maxR_A_add_le_one hq0 huq hvq huv)

/-- Exact clipped decomposition of `1`: `posR (A - p)/A + p / maxR A p = 1` for `0 < A`. -/
theorem clipped_one_decomp {A p : R} (hA : 0 < A) :
    posR (A - p) / A + p / maxR A p = 1 := by
  by_cases h : p ≤ A
  · have hm : maxR A p = A := by unfold maxR; split <;> grind only
    rw [hm, posR_of_nonneg (by grind only), Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (a := A) (by grind only); grind only
  · have hp : 0 < p := by grind only
    have hm : maxR A p = p := by unfold maxR; split <;> grind only
    rw [hm, posR_of_nonpos (by grind only), Field.div_eq_mul_inv, Field.div_eq_mul_inv,
      Semiring.zero_mul, Field.mul_inv_cancel (by grind only)]; grind only

/-- Exact clipped decomposition of `λ`: `(q - p) - (q/A)*posR (A - p) = p * (q / maxR A p - 1)`. -/
theorem clipped_lambda_decomp {q p : R} (hq1 : q < 1) :
    (q - p) - (q / (1 - q)) * posR ((1 - q) - p) = p * (q / maxR (1 - q) p - 1) := by
  have hA : 0 < 1 - q := by grind only
  have hAne : 1 - q ≠ 0 := by grind only
  by_cases h : p ≤ 1 - q
  · have hm : maxR (1 - q) p = 1 - q := by unfold maxR; split <;> grind only
    rw [hm, posR_of_nonneg (by grind only), Field.div_eq_mul_inv]
    have hc := Field.mul_inv_cancel hAne
    calc (q - p) - q * (1 - q)⁻¹ * (1 - q - p)
        = q - p - q * ((1 - q)⁻¹ * (1 - q)) + q * (1 - q)⁻¹ * p := by grind only
      _ = q - p - q * 1 + q * (1 - q)⁻¹ * p := by
          have : (1 - q)⁻¹ * (1 - q) = 1 := by grind only
          rw [this]
      _ = p * (q * (1 - q)⁻¹ - 1) := by grind only
  · have hp : 0 < p := by grind only
    have hm : maxR (1 - q) p = p := by unfold maxR; split <;> grind only
    rw [hm, posR_of_nonpos (by grind only), Field.div_eq_mul_inv]
    have hc := Field.mul_inv_cancel (a := p) (by grind only)
    calc (q - p) - q / (1 - q) * 0 = q - p := by grind only
      _ = q * (p * p⁻¹) - p := by rw [hc]; grind only
      _ = p * (q * p⁻¹ - 1) := by grind only

/-- Clipped paired weighted lower bound (works even at `u = 0` or `v = 0`). -/
theorem clipped_paired_weighted_ge {q u v A₁ A₂ : R}
    (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) (huq : u ≤ q) (hvq : v ≤ q) (huv : u + v ≤ 1)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    (2 * q - 1) * ((A₁ + A₂) - absR (A₁ - A₂)) ≤
      (q / maxR (1 - q) u - 1) * A₁ + (q / maxR (1 - q) v - 1) * A₂ := by
  have hA : 0 < 1 - q := by grind only
  have hmu : 0 < maxR (1 - q) u := Std.lt_of_lt_of_le hA (maxR_ge_left _ _)
  have hmv : 0 < maxR (1 - q) v := Std.lt_of_lt_of_le hA (maxR_ge_left _ _)
  have hmu_le : maxR (1 - q) u ≤ q := maxR_le (by grind only) huq
  have hmv_le : maxR (1 - q) v ≤ q := maxR_le (by grind only) hvq
  have hsum := maxR_A_add_le_one hq0 huq hvq huv
  have h := paired_g_weighted_ge hq0 hmu hmv hsum hmu_le hmv_le hA₁ hA₂
  have heq : ∀ x, 0 < x → (q - x) / x = q / x - 1 := fun x hx => by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (a := x) (by grind only); grind only
  rw [heq _ hmu, heq _ hmv] at h
  exact h

/-- `2*A*(g(u)*A₁ + g(v)*A₂) + q*(A₁+A₂)*(G(u)+G(v)) ≥ 2*T*(A₁+A₂) - T*|A₁-A₂|` (for `2*A*L`). -/
theorem paired_twoA_g_plus_q_G_ge {q u v A₁ A₂ : R}
    (hq0 : 1 / 2 ≤ q) (hq1 : q < 1) (hu : 0 < u) (hv : 0 < v)
    (huq : u ≤ q) (hvq : v ≤ q) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    2 * (2 * q - 1) * (A₁ + A₂) - (2 * q - 1) * absR (A₁ - A₂) ≤
      2 * (1 - q) * (((q - u) / u) * A₁ + ((q - v) / v) * A₂) +
        q * (A₁ + A₂) * (posR (u - (1 - q)) / u + posR (v - (1 - q)) / v) := by
  have hpoint : ∀ x, 0 < x → x ≤ q →
      2 * q - 1 ≤ (1 - q) * ((q - x) / x) + q * (posR (x - (1 - q)) / x) := fun x hx hxq => by
    have hq_pos : 0 < q := by grind only
    have hx_ne : x ≠ 0 := by grind only
    have hc := Field.mul_inv_cancel hx_ne
    by_cases h : 0 ≤ x - (1 - q)
    · rw [posR_of_nonneg h, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have : (1 - q) * ((q - x) * x⁻¹) + q * ((x - (1 - q)) * x⁻¹) =
          (2 * q - 1) * (x * x⁻¹) := by grind only
      rw [this, hc]; grind only
    · rw [posR_of_nonpos (by grind only), Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.zero_mul]
      have h1 : (2 * q - 1) * x ≤ (1 - q) * (q - x) := by
        have hlt : x ≤ 1 - q := by grind only
        have : (1 - q) * (q - x) - (2 * q - 1) * x = q * ((1 - q) - x) := by grind only
        have hnn := OrderedRing.mul_nonneg (Std.le_of_lt hq_pos) (show 0 ≤ (1 - q) - x by grind only)
        grind only
      have hm := OrderedRing.mul_le_mul_of_nonneg_right h1
        (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hx))
      calc 2 * q - 1 = (2 * q - 1) * (x * x⁻¹) := by rw [hc]; grind only
        _ = (2 * q - 1) * x * x⁻¹ := by grind only
        _ ≤ (1 - q) * (q - x) * x⁻¹ := hm
        _ = (1 - q) * ((q - x) * x⁻¹) + q * 0 := by grind only
  have hGu_nn : 0 ≤ posR (u - (1 - q)) / u := div_nonneg (posR_nonneg _) hu
  have hGv_nn : 0 ≤ posR (v - (1 - q)) / v := div_nonneg (posR_nonneg _) hv
  have hGu_le : posR (u - (1 - q)) / u ≤ (2 * q - 1) / q := G_le_T_div_q hq0 hq1 hu huq
  have hGv_le : posR (v - (1 - q)) / v ≤ (2 * q - 1) / q := G_le_T_div_q hq0 hq1 hv hvq
  have hq_pos : 0 < q := by grind only
  have hq_ne : q ≠ 0 := by grind only
  have hdiff_G : q * absR (posR (u - (1 - q)) / u - posR (v - (1 - q)) / v) ≤ 2 * q - 1 := by
    have hab : absR (posR (u - (1 - q)) / u - posR (v - (1 - q)) / v) ≤ (2 * q - 1) / q :=
      absR_le_of_bounds (by grind only) (by grind only)
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hab (Std.le_of_lt hq_pos)
    have hmul : q * ((2 * q - 1) / q) = 2 * q - 1 := by
      have := Field.div_mul_cancel (x := 2 * q - 1) hq_ne; grind only
    rwa [hmul] at hm
  have hcross : -(2 * q - 1) * absR (A₁ - A₂) ≤
      q * (A₂ - A₁) * (posR (u - (1 - q)) / u - posR (v - (1 - q)) / v) := by
    have h1 : absR (q * (A₂ - A₁) * (posR (u - (1 - q)) / u - posR (v - (1 - q)) / v)) ≤
        (2 * q - 1) * absR (A₁ - A₂) := by
      have ha_eq : absR (A₂ - A₁) = absR (A₁ - A₂) := by
        rw [show A₂ - A₁ = -(A₁ - A₂) by grind only, absR_symm]
      have hprod := Real1033Compactness.absR_mul (A₂-A₁)
        (q * (posR (u-(1-q))/u - posR (v-(1-q))/v))
      change absR _ = absR _ * absR _ at hprod
      have hqabs : absR q = q := by unfold absR; split <;> grind only
      have hq_abs := Real1033Compactness.absR_mul q (posR (u-(1-q))/u - posR (v-(1-q))/v)
      change absR _ = absR q * absR _ at hq_abs
      rw [hqabs] at hq_abs
      have hre : q * (A₂ - A₁) * (posR (u - (1 - q)) / u - posR (v - (1 - q)) / v) =
          (A₂ - A₁) * (q * (posR (u - (1 - q)) / u - posR (v - (1 - q)) / v)) := by grind only
      rw [hre, hprod, hq_abs, ha_eq]
      have hm := OrderedRing.mul_le_mul_of_nonneg_left hdiff_G (absR_nonneg (A₁ - A₂))
      grind only
    have hneg := neg_le_absR (q * (A₂ - A₁) * (posR (u - (1 - q)) / u - posR (v - (1 - q)) / v))
    grind only
  have hu_pt := OrderedRing.mul_le_mul_of_nonneg_right (hpoint u hu huq) (show 0 ≤ 2 * A₁ by grind only)
  have hv_pt := OrderedRing.mul_le_mul_of_nonneg_right (hpoint v hv hvq) (show 0 ≤ 2 * A₂ by grind only)
  -- Exact identity:
  -- `2*A*(g(u)A₁ + g(v)A₂) + q*(A₁+A₂)*(G(u)+G(v))`
  -- `= 2*A₁*(A*g(u)+q*G(u)) + 2*A₂*(A*g(v)+q*G(v)) + q*(A₂-A₁)*(G(u)-G(v))`
  grind only

/-! Finite-sum helpers over `mean` and `tripleIntegral`. -/

private theorem mean_add_fn {K : Nat} (μ f g : Fin K → R) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => μ i * f i + μ i * g i) (fun _ => by grind only), fsum_add]

private theorem mean_sub_fn {K : Nat} (μ f g : Fin K → R) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => μ i * f i + (-1) * (μ i * g i)) (fun _ => by grind only),
    fsum_add, fsum_scale]; grind only

private theorem mean_scale_fn {K : Nat} (μ : Fin K → R) (c : R) (f : Fin K → R) :
    mean μ (fun i => c * f i) = c * mean μ f := by
  unfold mean; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem mean_const_fn {K : Nat} (μ : Fin K → R) (one : fsum μ = 1) (c : R) :
    mean μ (fun _ => c) = c := by
  unfold mean
  rw [fsum_congr (g := fun i => c * μ i) (fun _ => by grind only), fsum_scale, one, Semiring.mul_one]

private theorem mean_congr_fn {K : Nat} (μ : Fin K → R) {f g : Fin K → R} (h : ∀ i, f i = g i) :
    mean μ f = mean μ g := fsum_congr fun i => by rw [h i]

private theorem mean_mono_fn {K : Nat} {μ : Fin K → R} (hμ : ∀ i, 0 ≤ μ i) {f g : Fin K → R}
    (h : ∀ i, f i ≤ g i) : mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (hμ i)

private theorem mean_nonneg_fn {K : Nat} {μ : Fin K → R} (hμ : ∀ i, 0 ≤ μ i) {f : Fin K → R}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ mean μ f := by
  have hm := mean_mono_fn hμ (f := fun _ => (0 : R)) (g := f) h
  have hz : mean μ (fun _ => (0 : R)) = 0 := by
    unfold mean; rw [fsum_congr (g := fun _ => (0 : R)) (fun _ => by grind only), fsum_const]; grind only
  rwa [hz] at hm

private theorem mean_swap_fn {K : Nat} (μ : Fin K → R) (f : Fin K → Fin K → R) :
    mean μ (fun i => mean μ (f i)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (g := fun i => fsum fun j => μ i * (μ j * f i j)) (fun i => by rw [fsum_scale]),
    fsum_swap]
  exact fsum_congr fun j => by
    rw [fsum_congr (g := fun i => μ j * (μ i * f i j)) (fun _ => by grind only), fsum_scale]

private theorem ti_congr {K : Nat} (m : Triple K → R) {f g : Triple K → R}
    (h : ∀ t, 0 < m t → f t = g t) (hm : ∀ t, 0 ≤ m t) :
    tripleIntegral m f = tripleIntegral m g := by
  unfold tripleIntegral
  refine fsum_congr fun i => fsum_congr fun j => fsum_congr fun k => ?_
  by_cases hp : 0 < m (i, j, k)
  · rw [h (i, j, k) hp]
  · have hz : m (i, j, k) = 0 := by have := hm (i, j, k); grind only
    rw [hz]; grind only

private theorem ti_add {K : Nat} (m f g : Triple K → R) :
    tripleIntegral m (fun t => f t + g t) = tripleIntegral m f + tripleIntegral m g := by
  unfold tripleIntegral
  have h1 : ∀ i, (fsum fun j => fsum fun k => m (i, j, k) * (f (i, j, k) + g (i, j, k))) =
      (fsum fun j => fsum fun k => m (i, j, k) * f (i, j, k)) +
      (fsum fun j => fsum fun k => m (i, j, k) * g (i, j, k)) := fun i => by
    rw [← fsum_add]
    refine fsum_congr fun j => ?_
    rw [← fsum_add]
    exact fsum_congr fun k => by grind only
  rw [fsum_congr h1, fsum_add]

private theorem ti_sub {K : Nat} (m f g : Triple K → R) :
    tripleIntegral m (fun t => f t - g t) = tripleIntegral m f - tripleIntegral m g := by
  have h : tripleIntegral m (fun t => (f t - g t) + g t) =
      tripleIntegral m (fun t => f t - g t) + tripleIntegral m g := ti_add m _ _
  have heq : (fun t => (f t - g t) + g t) = f := funext fun t => by grind only
  rw [heq] at h; grind only

private theorem ti_scale {K : Nat} (m : Triple K → R) (c : R) (f : Triple K → R) :
    tripleIntegral m (fun t => c * f t) = c * tripleIntegral m f := by
  unfold tripleIntegral
  rw [← fsum_scale]
  refine fsum_congr fun i => ?_
  rw [← fsum_scale]
  refine fsum_congr fun j => ?_
  rw [← fsum_scale]
  exact fsum_congr fun k => by grind only

private theorem ti_zero {K : Nat} (m : Triple K → R) :
    tripleIntegral m (fun _ => (0 : R)) = 0 := by
  have h := ti_scale m 0 (fun _ => (1 : R))
  simp only [Semiring.zero_mul] at h; exact h

private theorem ti_mono {K : Nat} {m : Triple K → R} (hm : ∀ t, 0 ≤ m t) {f g : Triple K → R}
    (h : ∀ t, 0 < m t → f t ≤ g t) : tripleIntegral m f ≤ tripleIntegral m g := by
  unfold tripleIntegral
  refine fsum_mono fun i => fsum_mono fun j => fsum_mono fun k => ?_
  by_cases hp : 0 < m (i, j, k)
  · exact OrderedRing.mul_le_mul_of_nonneg_left (h (i, j, k) hp) (hm (i, j, k))
  · have hz : m (i, j, k) = 0 := by have := hm (i, j, k); grind only
    rw [hz]; grind only

private theorem ti_nonneg {K : Nat} {m : Triple K → R} (hm : ∀ t, 0 ≤ m t) {f : Triple K → R}
    (h : ∀ t, 0 < m t → 0 ≤ f t) : 0 ≤ tripleIntegral m f := by
  rw [← ti_zero m]; exact ti_mono hm h

private theorem ti_fsum_swap {K n : Nat} (m : Triple K → R) (f : Fin n → Triple K → R) :
    tripleIntegral m (fun t => fsum fun a => f a t) = fsum fun a => tripleIntegral m (f a) := by
  unfold tripleIntegral
  rw [fsum_congr (g := fun i => fsum fun a => fsum fun j => fsum fun k => m (i, j, k) * f a (i, j, k))
    (fun i => by
      rw [fsum_congr (g := fun j => fsum fun a => fsum fun k => m (i, j, k) * f a (i, j, k))
        (fun j => by
          rw [fsum_congr (g := fun k => fsum fun a => m (i, j, k) * f a (i, j, k))
            (fun k => (fsum_scale (m (i, j, k)) (fun a => f a (i, j, k))).symm),
            fsum_swap]),
        fsum_swap]),
    fsum_swap]

private theorem fsum_pos_exists {n : Nat} {f : Fin n → R} (hnn : ∀ i, 0 ≤ f i)
    (hpos : 0 < fsum f) : ∃ i, 0 < f i := by
  apply Classical.byContradiction
  intro hno
  have hzero : ∀ i, f i = 0 := fun i => by
    have hle : ¬ 0 < f i := fun hp => hno ⟨i, hp⟩
    have := hnn i; grind only
  rw [fsum_congr hzero, fsum_const, Semiring.mul_zero] at hpos
  exact Std.lt_irrefl hpos

private theorem ti_pos_exists {K : Nat} {m f : Triple K → R} (hm : ∀ t, 0 ≤ m t)
    (hf : ∀ t, 0 ≤ f t) (hpos : 0 < tripleIntegral m f) :
    ∃ t, 0 < m t ∧ 0 < f t := by
  have hnn_k : ∀ i j k, 0 ≤ m (i, j, k) * f (i, j, k) := fun i j k =>
    OrderedRing.mul_nonneg (hm _) (hf _)
  have hnn_j : ∀ i j, 0 ≤ fsum fun k => m (i, j, k) * f (i, j, k) := fun i j => by
    have := fsum_mono (f := fun _ : Fin K => (0 : R)) (fun k => hnn_k i j k)
    rwa [fsum_const, Semiring.mul_zero] at this
  have hnn_i : ∀ i, 0 ≤ fsum fun j => fsum fun k => m (i, j, k) * f (i, j, k) := fun i => by
    have := fsum_mono (f := fun _ : Fin K => (0 : R)) (fun j => hnn_j i j)
    rwa [fsum_const, Semiring.mul_zero] at this
  obtain ⟨i, hi⟩ := fsum_pos_exists hnn_i hpos
  obtain ⟨j, hj⟩ := fsum_pos_exists (hnn_j i) hi
  obtain ⟨k, hk⟩ := fsum_pos_exists (hnn_k i j) hj
  refine ⟨(i, j, k), ?_, ?_⟩
  · by_cases h : 0 < m (i, j, k)
    · exact h
    · have hz : m (i, j, k) = 0 := by have := hm (i, j, k); grind only
      rw [hz, Semiring.zero_mul] at hk; exact (Std.lt_irrefl hk).elim
  · by_cases h : 0 < f (i, j, k)
    · exact h
    · have hz : f (i, j, k) = 0 := by have := hf (i, j, k); grind only
      rw [hz, Semiring.mul_zero] at hk; exact (Std.lt_irrefl hk).elim

end Toolkit

/-! ## Section 1: `StepKKTMiddleShortContext`,  Adapters, & Automatic Structure -/

/-- Equal-cost finite KKT data plus the Leaf 4 degree levels, saturated minimum
price, and the supported bottom-triple roles. The global triangle cap is imposed
on every occupied triple, not only on triples with positive marked weight. -/
structure StepKKTMiddleShortContext (K : Nat) where
  hK : 0 < K
  μ : Fin K → R
  hp : ∀ i, 0 < μ i
  one : fsum μ = 1
  W : Kernel K R
  β : R
  feas : FeasibleStep K μ β W
  A_mask : Mask K
  w : List (R × Triple K)
  face : FaceKKT μ one W β A_mask w
  /-- ` SimplexMassMaximizerRowCost`: unrestricted equal `rowCost(i) = ρ - β s`. -/
  rows : ∀ i, rowCost μ W (price μ w) i = density μ W - β * totalMarkedMass w
  half_le : 1 / 2 ≤ density μ W
  β_lt : β < 3 / 2
  hs : 0 < totalMarkedMass w
  /-- Leaf 4 degree and price structure (`m < t < D`, `D + t + m = β`, saturated bottom). -/
  m : R
  D : R
  q : R
  hD_ge : ∀ i, degree μ W i ≤ D
  hm_le : ∀ i, m ≤ degree μ W i
  botAnchor : Fin K
  hbot_deg : degree μ W botAnchor = m
  hbot_price : price μ w botAnchor = q
  hD_attained : ∃ i, degree μ W i = D
  hord : m < β - D - m ∧ β - D - m < D
  hq_bounds : 1 / 2 ≤ q ∧ q < 1
  hp_le : ∀ i, price μ w i ≤ q
  hL_sat : ∀ i, degree μ W i = m → price μ w i = q
  hbot_mixed : ∀ i j k, 0 < weightAt w (i, j, k) → degree μ W i = m →
    (degree μ W j = D ∧ degree μ W k = β - D - m) ∨
    (degree μ W j = β - D - m ∧ degree μ W k = D)

/-- Direct  adapter: build `StepKKTMiddleShortContext` from any joint maximizer
(`SimplexMassMaximizerRowCost.JointMax` + `joint_kkt`). -/
noncomputable def StepKKTMiddleShortContext.ofJointMax {K : Nat} (hK : 0 < K)
    {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    {W : Kernel K R} {β : R} (jm : JointMax β (μ, W))
    (half_le : 1 / 2 ≤ density μ W) (β_lt : β < 3 / 2)
    (m D q : R)
    (hD_ge : ∀ i, degree μ W i ≤ D) (hm_le : ∀ i, m ≤ degree μ W i)
    (botAnchor : Fin K) (hbot_deg : degree μ W botAnchor = m)
    (hD_attained : ∃ i, degree μ W i = D)
    (hord : m < β - D - m ∧ β - D - m < D)
    (hq_bounds : 1 / 2 ≤ q ∧ q < 1)
    (hwith_kkt : ∀ w : List (R × Triple K),
      FaceKKT μ one W β (AdmissibleZero μ W β) w →
      (∀ i, rowCost μ W (price μ w) i = density μ W - β * totalMarkedMass w) →
      0 < totalMarkedMass w ∧
      price μ w botAnchor = q ∧
      (∀ i, price μ w i ≤ q) ∧
      (∀ i, degree μ W i = m → price μ w i = q) ∧
      (∀ i j k, 0 < weightAt w (i, j, k) → degree μ W i = m →
        (degree μ W j = D ∧ degree μ W k = β - D - m) ∨
        (degree μ W j = β - D - m ∧ degree μ W k = D))) :
    StepKKTMiddleShortContext K := by
  classical
  have hex := joint_kkt jm hp
  let w := Classical.choose hex
  have hw := Classical.choose_spec hex
  have hleaf := hwith_kkt w hw.1 hw.2
  exact {
    hK, μ, hp, one, W, β, feas := jm.1.2,
    A_mask := AdmissibleZero μ W β, w, face := hw.1, rows := hw.2,
    half_le, β_lt, hs := hleaf.1, m, D, q, hD_ge, hm_le, botAnchor, hbot_deg,
    hbot_price := hleaf.2.1, hD_attained, hord, hq_bounds,
    hp_le := hleaf.2.2.1, hL_sat := hleaf.2.2.2.1, hbot_mixed := hleaf.2.2.2.2
  }

namespace StepKKTMiddleShortContext

variable {K : Nat} (C : StepKKTMiddleShortContext K)

abbrev d (i : Fin K) : R := degree C.μ C.W i
abbrev p (i : Fin K) : R := price C.μ C.w i
abbrev wt (τ : Triple K) : R := weightAt C.w τ
abbrev ρ : R := density C.μ C.W
abbrev s : R := totalMarkedMass C.w
def c : R := C.ρ - C.β * C.s
def η : R := C.ρ - 1 / 2
def u : R := 3 / 2 - C.β
def uρ : R := 3 * C.ρ - C.β
def t : R := C.β - C.D - C.m
def dx : R := C.D - C.ρ
def dg : R := C.D + C.t - 2 * C.ρ
def A : R := 1 - C.q
def T : R := 2 * C.q - 1
def blk : R := mean C.μ (blockedLow C.W C.A_mask C.p C.botAnchor)
def Γ_phys : R := mean C.μ (fun i => posR (C.A - C.p i))
def E_phys : R := mean C.μ (fun i => posR (C.p i - C.A))
def Z_phys : R := C.c - C.A * C.D
def α_phys : R := C.D - C.c - C.s
def C_phys : R := C.m - C.c
def e_π : R := C.dg - 2 * C.u * C.s
def eLam : R := C.A * C.dg - 2 * C.u * C.s - 2 * C.q * C.η
def V_0 : R := mean C.μ (fun i => (C.q - C.p i) * (C.D - C.d i))
def N_phys : R := C.t - C.m
def F_phys : R := C.q - 3 * C.s

theorem μ_nonneg (i : Fin K) : 0 ≤ C.μ i := Std.le_of_lt (C.hp i)
theorem symW (i j : Fin K) : C.W i j = C.W j i := C.feas.1 i j
theorem W_nonneg (i j : Fin K) : 0 ≤ C.W i j := (C.feas.2.1 i j).1
theorem W_le_one (i j : Fin K) : C.W i j ≤ 1 := (C.feas.2.1 i j).2
theorem capW (τ : Triple K) (h : Occupied C.W τ) : slots τ C.d ≤ C.β := C.feas.2.2 τ h

theorem η_nonneg : 0 ≤ C.η := by unfold η ρ; have := C.half_le; grind only
theorem u_pos : 0 < C.u := by unfold u; have := C.β_lt; grind only
theorem A_pos : 0 < C.A := by unfold A; have := C.hq_bounds.2; grind only
theorem T_nonneg : 0 ≤ C.T := by unfold T; have := C.hq_bounds.1; grind only
theorem q_pos : 0 < C.q := by have := C.hq_bounds.1; grind only
theorem m_lt_t : C.m < C.t := C.hord.1
theorem t_lt_D : C.t < C.D := C.hord.2
theorem Dtm_eq_β : C.D + C.t + C.m = C.β := by unfold t; grind only

theorem wt_nonneg (τ : Triple K) : 0 ≤ C.wt τ :=
  (table_support C.μ C.W C.β C.w C.face.support τ).1

theorem wt_pos_tight {τ : Triple K} (h : 0 < C.wt τ) : Tight C.μ C.W C.β τ := by
  apply Classical.byContradiction
  intro hnt
  have hz := (table_support C.μ C.W C.β C.w C.face.support τ).2 hnt
  change C.wt τ = 0 at hz
  rw [hz] at h; exact Std.lt_irrefl h

theorem wt_pos_occ {τ : Triple K} (h : 0 < C.wt τ) : Occupied C.W τ := (C.wt_pos_tight h).1
theorem wt_pos_sum {τ : Triple K} (h : 0 < C.wt τ) : slots τ C.d = C.β := (C.wt_pos_tight h).2

private theorem first_price_pos {i j k : Fin K} (h : 0 < C.wt (i,j,k)) : 0 < C.p i := by
  have pos : 0 < fsum (fun b => fsum (fun a => C.wt (i,b,a))) :=
    (fsum_pos_iff fun b => fsum_nonneg fun a => C.wt_nonneg (i,b,a)).mpr
      ⟨j,(fsum_pos_iff fun a => C.wt_nonneg (i,j,a)).mpr ⟨k,h⟩⟩
  change 0 < price C.μ C.w i
  rw [(C.face.prices i).2]
  exact OrderedRing.mul_pos (div_pos (by grind only) (C.hp i)) pos

theorem wt_pos_price_pos {i j k : Fin K} (h : 0 < C.wt (i,j,k)) :
    0 < C.p i ∧ 0 < C.p j ∧ 0 < C.p k := by
  have rot (a b c : Fin K) : C.wt (b,c,a) = C.wt (a,b,c) := C.face.rotation (a,b,c)
  have hj : 0 < C.wt (j,k,i) := (rot i j k).symm ▸ h
  exact ⟨C.first_price_pos h,C.first_price_pos hj,C.first_price_pos ((rot j k i).symm ▸ hj)⟩

theorem p_nonneg (i : Fin K) : 0 ≤ C.p i := (C.face.prices i).1

/-- Master marginal bridge: `mean μ (p * f) = tripleIntegral wt (slots f)`. -/
theorem pi_integral (f : Fin K → R) :
    mean C.μ (fun i => C.p i * f i) = tripleIntegral C.wt (fun τ => slots τ f) := by
  change mean C.μ (fun i => price C.μ C.w i * f i) = tripleIntegral (weightAt C.w) (fun τ => slots τ f)
  rw [marginal_test C.μ C.hp C.w f, table_test]

theorem total_wt : tripleIntegral C.wt (fun _ => (1 : R)) = C.s := by
  exact C.face.total.symm

theorem mean_p_eq : mean C.μ C.p = 3 * C.s := mean_price C.μ C.hp C.w

theorem mean_pd_eq : mean C.μ (fun i => C.p i * C.d i) = C.β * C.s :=
  paid_degree C.μ C.hp C.W C.β C.w (fun z hz => (C.face.support z hz).2)

/-- Paid-row identity at every cell `i : Fin K`: `W π(i) = d(i) - c`. -/
theorem paid_row (i : Fin K) :
    mean C.μ (fun j => C.W i j * C.p j) = C.d i - C.c := by
  have h := C.rows i
  unfold rowCost at h
  have hsub : mean C.μ (fun j => C.W i j * (1 - C.p j)) =
      C.d i - mean C.μ (fun j => C.W i j * C.p j) := by
    unfold d degree
    rw [mean_congr_fn C.μ (g := fun j => C.W i j - C.W i j * C.p j) (fun _ => by grind only),
      mean_sub_fn]
  rw [hsub] at h
  change C.d i - mean C.μ (fun j => C.W i j * C.p j) = C.c at h
  grind only

/-- Dual `λ`-row identity at EVERY cell `i : Fin K`: `W λ(i) = c - A * d(i)`. -/
theorem lambda_row (i : Fin K) :
    mean C.μ (fun j => C.W i j * (C.q - C.p j)) = C.c - C.A * C.d i := by
  have hr := C.paid_row i
  have hlin : mean C.μ (fun j => C.W i j * (C.q - C.p j)) =
      C.q * C.d i - mean C.μ (fun j => C.W i j * C.p j) := by
    unfold d degree
    rw [mean_congr_fn C.μ (g := fun j => C.q * C.W i j - C.W i j * C.p j) (fun _ => by grind only),
      mean_sub_fn, mean_scale_fn]
  rw [hlin, hr]; unfold A; grind only

/-- `FaceStarLaws` at `botAnchor`: exact `blk ≥ 0`, `Γ_phys`, `E_phys`. -/
theorem blk_nonneg : 0 ≤ C.blk := by
  apply mean_nonneg_fn C.μ_nonneg
  intro i
  unfold blockedLow MasterGlue.posPart
  split <;> grind only

theorem Γ_phys_eq : C.Γ_phys = C.c - C.q * C.m + C.blk := by
  have hstar := C.face.anchors C.botAnchor
  have hg := hstar.2.gamma
  have hq : C.p C.botAnchor = C.q := C.hbot_price
  have hm : C.d C.botAnchor = C.m := C.hbot_deg
  have hrow : rowCost C.μ C.W C.p C.botAnchor = C.c := C.rows C.botAnchor
  have hA : 1 - C.p C.botAnchor = C.A := by rw [hq]; rfl
  have hcongr : mean C.μ (fun i => posR (C.A - C.p i)) =
      mean C.μ (fun i => MasterGlue.posPart ((1 - C.p C.botAnchor) - C.p i)) :=
    mean_congr_fn C.μ fun i => by rw [hA, posR_eq_posPart]
  unfold Γ_phys blk
  rw [hcongr]
  change mean C.μ (fun i => MasterGlue.posPart (1 - price C.μ C.w C.botAnchor - price C.μ C.w i)) = _
  rw [← hg]
  change rowCost C.μ C.W C.p C.botAnchor - C.p C.botAnchor * C.d C.botAnchor +
      mean C.μ (blockedLow C.W C.A_mask C.p C.botAnchor) = _
  rw [hrow, hq, hm]

theorem E_phys_eq : C.E_phys = C.Γ_phys + 3 * C.s - C.A := by
  have h1 : mean C.μ (fun i => posR (C.p i - C.A) - posR (C.A - C.p i)) =
      mean C.μ (fun i => C.p i - C.A) :=
    mean_congr_fn C.μ fun i => by
      have := posR_sub_posR_neg (C.p i - C.A)
      rw [show -(C.p i - C.A) = C.A - C.p i by grind only] at this; exact this
  rw [mean_sub_fn, mean_sub_fn, C.mean_p_eq, mean_const_fn C.μ C.one] at h1
  unfold E_phys Γ_phys; grind only

theorem Γ_phys_nonneg : 0 ≤ C.Γ_phys := mean_nonneg_fn C.μ_nonneg fun _ => posR_nonneg _
theorem E_phys_nonneg : 0 ≤ C.E_phys := mean_nonneg_fn C.μ_nonneg fun _ => posR_nonneg _

theorem V_0_eq : C.V_0 = (C.q - 3 * C.s) * C.dx - C.uρ * C.s := by
  unfold V_0
  have heq : (fun i => (C.q - C.p i) * (C.D - C.d i)) =
      fun i => (C.q * C.D - C.q * C.d i) - (C.D * C.p i - C.p i * C.d i) :=
    funext fun _ => by grind only
  rw [heq, mean_sub_fn, mean_sub_fn, mean_sub_fn, mean_const_fn C.μ C.one,
    mean_scale_fn, mean_scale_fn, C.mean_p_eq, C.mean_pd_eq]
  change C.q * C.D - C.q * C.ρ - (C.D * (3 * C.s) - C.β * C.s) = _
  unfold dx uρ; grind only

theorem V_0_nonneg : 0 ≤ C.V_0 :=
  mean_nonneg_fn C.μ_nonneg fun i =>
    OrderedRing.mul_nonneg (show 0 ≤ C.q - C.p i by have := C.hp_le i; grind only)
      (show 0 ≤ C.D - C.d i by have := C.hD_ge i; grind only)

theorem F_phys_eq : C.F_phys = mean C.μ (fun i => C.q - C.p i) := by
  rw [mean_sub_fn, mean_const_fn C.μ C.one, C.mean_p_eq]; rfl

theorem F_phys_nonneg : 0 ≤ C.F_phys := by
  rw [C.F_phys_eq]; exact mean_nonneg_fn C.μ_nonneg fun i => by have := C.hp_le i; grind only

theorem Z_phys_nonneg : 0 ≤ C.Z_phys := by
  obtain ⟨h, hh⟩ := C.hD_attained
  change C.d h = C.D at hh
  have hr := C.lambda_row h
  change mean C.μ (fun j => C.W h j * (C.q - C.p j)) = C.c - C.A * C.d h at hr
  rw [hh] at hr
  unfold Z_phys; rw [← hr]
  exact mean_nonneg_fn C.μ_nonneg fun j =>
    OrderedRing.mul_nonneg (C.W_nonneg h j) (by have := C.hp_le j; grind only)

theorem Z_phys_le_F : C.Z_phys ≤ C.F_phys := by
  obtain ⟨h, hh⟩ := C.hD_attained
  change C.d h = C.D at hh
  have hr := C.lambda_row h
  change mean C.μ (fun j => C.W h j * (C.q - C.p j)) = C.c - C.A * C.d h at hr
  rw [hh] at hr
  unfold Z_phys; rw [← hr, C.F_phys_eq]
  exact mean_mono_fn C.μ_nonneg fun j => by
    have := OrderedRing.mul_le_mul_of_nonneg_right (C.W_le_one h j) (show 0 ≤ C.q - C.p j by have := C.hp_le j; grind only)
    grind only

/-- `q * Γ_phys ≤ A * (q - 3*s)` (universal `Γ` cap). -/
theorem q_Γ_le_A_F : C.q * C.Γ_phys ≤ C.A * C.F_phys := by
  rw [C.F_phys_eq]; unfold Γ_phys
  rw [← mean_scale_fn, ← mean_scale_fn]
  refine mean_mono_fn C.μ_nonneg fun i => ?_
  have hpi := C.p_nonneg i
  have hqi := C.hp_le i
  have hA := C.A_pos
  have hq := C.q_pos
  by_cases h : 0 ≤ C.A - C.p i
  · rw [posR_of_nonneg h]
    have hdiff : C.A * (C.q - C.p i) - C.q * (C.A - C.p i) = C.p i * (C.q - C.A) := by grind only
    have hT : 0 ≤ C.q - C.A := by unfold A; have := C.hq_bounds.1; grind only
    have := OrderedRing.mul_nonneg hpi hT; grind only
  · rw [posR_of_nonpos (by grind only), Semiring.mul_zero]
    exact OrderedRing.mul_nonneg (Std.le_of_lt hA) (by grind only)

/-- Exact `HB` probe identities (`e_π` and `eLam`) for ANY occupied `HB` pair `(h, j)`. -/
theorem HB_probe_xi_mean (h j : Fin K) (hh : C.d h = C.D) (hj : C.d j = C.t) :
    mean C.μ (fun i => 1 - C.W h i - C.W j i) = -C.dg - 2 * C.η := by
  have heq : mean C.μ (fun i => 1 - C.W h i - C.W j i) = 1 - C.d h - C.d j := by
    rw [mean_sub_fn, mean_sub_fn, mean_const_fn C.μ C.one]; rfl
  rw [heq, hh, hj]; unfold dg η; grind only

theorem HB_probe_pi_mean (h j : Fin K) (hh : C.d h = C.D) (hj : C.d j = C.t) :
    mean C.μ (fun i => C.p i * (1 - C.W h i - C.W j i)) = -C.e_π := by
  have heq : mean C.μ (fun i => C.p i * (1 - C.W h i - C.W j i)) =
      mean C.μ C.p - mean C.μ (fun i => C.W h i * C.p i) - mean C.μ (fun i => C.W j i * C.p i) := by
    rw [mean_congr_fn C.μ (g := fun i => C.p i - C.W h i * C.p i - C.W j i * C.p i) (fun _ => by grind only),
      mean_sub_fn, mean_sub_fn]
  rw [heq, C.mean_p_eq, C.paid_row h, C.paid_row j, hh, hj]
  unfold e_π dg c u; grind only

theorem HB_probe_lambda_mean (h j : Fin K) (hh : C.d h = C.D) (hj : C.d j = C.t) :
    mean C.μ (fun i => (C.q - C.p i) * (1 - C.W h i - C.W j i)) = C.eLam := by
  have heq : mean C.μ (fun i => (C.q - C.p i) * (1 - C.W h i - C.W j i)) =
      C.q * mean C.μ (fun i => 1 - C.W h i - C.W j i) -
      mean C.μ (fun i => C.p i * (1 - C.W h i - C.W j i)) := by
    rw [mean_congr_fn C.μ (g := fun i => C.q * (1 - C.W h i - C.W j i) - C.p i * (1 - C.W h i - C.W j i))
      (fun _ => by grind only), mean_sub_fn, mean_scale_fn]
  rw [heq, C.HB_probe_xi_mean h j hh hj, C.HB_probe_pi_mean h j hh hj]
  unfold eLam e_π A; grind only

/-- Pointwise nonnegativity of the `HB` probe integrand `(q - p i)*(1 - W h i - W j i)`. -/
theorem HB_probe_term_nonneg {h j : Fin K} (hh : C.d h = C.D) (hj : C.d j = C.t)
    (hocc : 0 < C.W h j) (i : Fin K) :
    0 ≤ (C.q - C.p i) * (1 - C.W h i - C.W j i) := by
  by_cases hm : C.d i = C.m
  · rw [show C.p i = C.q from C.hL_sat i hm]; grind only
  · have hgt : C.m < C.d i := by have := C.hm_le i; grind only
    have hdisj : C.W h i = 0 ∨ C.W j i = 0 := by
      apply Classical.byContradiction
      intro hboth
      have hp1 : 0 < C.W h i := by have := C.W_nonneg h i; grind only
      have hp2 : 0 < C.W j i := by have := C.W_nonneg j i; grind only
      have hcap := C.capW (h, j, i) ⟨hocc, hp2, C.symW h i ▸ hp1⟩
      dsimp only [slots] at hcap; rw [hh, hj] at hcap
      have := C.Dtm_eq_β; grind only
    have h1 : 0 ≤ 1 - C.W h i - C.W j i := by
      rcases hdisj with hz | hz <;> (rw [hz]; have := C.W_le_one h i; have := C.W_le_one j i; grind only)
    exact OrderedRing.mul_nonneg (by have := C.hp_le i; grind only) h1

theorem HB_probe_non_bottom_le_one {h j : Fin K} (hh : C.d h = C.D) (hj : C.d j = C.t)
    (hocc : 0 < C.W h j) {i : Fin K} (hgt : C.m < C.d i) :
    C.W h i + C.W j i ≤ 1 := by
  have hdisj : C.W h i = 0 ∨ C.W j i = 0 := by
    apply Classical.byContradiction
    intro hboth
    have hp1 : 0 < C.W h i := by have := C.W_nonneg h i; grind only
    have hp2 : 0 < C.W j i := by have := C.W_nonneg j i; grind only
    have hcap := C.capW (h, j, i) ⟨hocc, hp2, C.symW h i ▸ hp1⟩
    dsimp only [slots] at hcap; rw [hh, hj] at hcap
    have := C.Dtm_eq_β; grind only
  rcases hdisj with hz | hz <;> (rw [hz]; have := C.W_le_one h i; have := C.W_le_one j i; grind only)

/-- Every bottom-anchor witness `botAnchor` has positive price `q > 0`, hence lies in a positive-weight
mixed triple, guaranteeing an occupied `HB` pair `(h₀, j₀)` AUTOMATICALLY. -/
theorem exists_HB_pair :
    ∃ h j : Fin K, 0 < C.W h j ∧ C.d h = C.D ∧ C.d j = C.t := by
  let l := C.botAnchor
  have pos : 0 < C.p l := (show C.p l = C.q from C.hbot_price).symm ▸ C.q_pos
  have nz : 0 < fsum (fun i => fsum (fun j => C.wt (l,i,j))) := by
    apply Std.not_le.mp; intro no
    have eq := (C.face.prices l).2
    have hn := OrderedRing.mul_le_mul_of_nonneg_left no
      (Std.le_of_lt (div_pos (show (0:R)<3 by grind only) (C.hp l)))
    change C.p l = (3/C.μ l) * fsum (fun i => fsum (fun j => C.wt (l,i,j))) at eq
    grind only
  obtain ⟨i, hi⟩ := (fsum_pos_iff fun i => fsum_nonneg fun j => C.wt_nonneg (l,i,j)).mp nz
  obtain ⟨j, hj⟩ := (fsum_pos_iff fun j => C.wt_nonneg (l,i,j)).mp hi
  have occ := (C.wt_pos_occ hj).2.1
  rcases C.hbot_mixed l i j hj C.hbot_deg with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨i,j,occ,a,b⟩
  · exact ⟨j,i,C.symW i j ▸ occ,b,a⟩

theorem eLam_nonneg : 0 ≤ C.eLam := by
  obtain ⟨h, j, hocc, hh, hj⟩ := C.exists_HB_pair
  rw [← C.HB_probe_lambda_mean h j hh hj]
  exact mean_nonneg_fn C.μ_nonneg fun i => C.HB_probe_term_nonneg hh hj hocc i

theorem dg_pos : 0 < C.dg := by
  have he := C.eLam_nonneg
  have hA := C.A_pos
  have hu := C.u_pos
  have hs := C.hs
  have hq := C.q_pos
  have hη := C.η_nonneg
  have h2us : 0 < 2 * C.u * C.s := OrderedRing.mul_pos (by grind only) hs
  have h2qη : 0 ≤ 2 * C.q * C.η := OrderedRing.mul_nonneg (by grind only) hη
  have hAdg : 0 < C.A * C.dg := by unfold eLam at he; grind only
  apply Classical.byContradiction
  intro hle
  have hdg : C.dg ≤ 0 := by grind only
  have := OrderedRing.mul_le_mul_of_nonneg_left hdg (Std.le_of_lt hA)
  grind only

theorem Dt_gt_one : 1 < C.D + C.t := by
  have hdg := C.dg_pos
  have hη := C.η_nonneg
  unfold dg η at *; grind only

/-- Master 5-line cap lemma: if `0 < W i j` and `β - m < d i + d j`, then `d i + d j ≤ 1`. -/
theorem no_common_neighbor_sum_le_one {i j : Fin K} (hij : 0 < C.W i j)
    (hgt : C.β - C.m < C.d i + C.d j) : C.d i + C.d j ≤ 1 := by
  have hpw : ∀ k, C.W i k + C.W j k ≤ 1 := fun k => by
    have hdisj : C.W i k = 0 ∨ C.W j k = 0 := by
      apply Classical.byContradiction
      intro hboth
      have hp1 : 0 < C.W i k := by have := C.W_nonneg i k; grind only
      have hp2 : 0 < C.W j k := by have := C.W_nonneg j k; grind only
      have hcap := C.capW (i, j, k) ⟨hij, hp2, C.symW i k ▸ hp1⟩
      dsimp only [slots] at hcap
      have hmk := C.hm_le k; grind only
    rcases hdisj with hz | hz <;> (rw [hz]; have := C.W_le_one i k; have := C.W_le_one j k; grind only)
  have hm := mean_mono_fn C.μ_nonneg hpw
  rw [mean_add_fn, mean_const_fn C.μ C.one] at hm
  exact hm

/-- Automatic top-neighborhood cap (zero extra hypotheses): `d h = D → t < d i → W h i = 0`. -/
theorem W_top_vanish {h i : Fin K} (hh : C.d h = C.D) (hi : C.t < C.d i) : C.W h i = 0 := by
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < C.W h i := by have := C.W_nonneg h i; grind only
  have hgt : C.β - C.m < C.d h + C.d i := by rw [hh]; have := C.Dtm_eq_β; grind only
  have hle := C.no_common_neighbor_sum_le_one hpos hgt
  have h1 := C.Dt_gt_one
  rw [hh] at hle; grind only

/-- No two top vertices (`d = D`) are adjacent (`W h₁ h₂ = 0`). -/
theorem W_top_top_zero {h₁ h₂ : Fin K} (h1 : C.d h₁ = C.D) (h2 : C.d h₂ = C.D) :
    C.W h₁ h₂ = 0 :=
  C.W_top_vanish h1 (by rw [h2]; exact C.t_lt_D)

/-- No occupied triple has two vertices of degree `D`. -/
theorem no_two_tops {i j k : Fin K} (hocc : Occupied C.W (i, j, k))
    (hi : C.d i = C.D) (hj : C.d j = C.D) : False := by
  have hz := C.W_top_top_zero hi hj
  have hp := hocc.1
  rw [hz] at hp; exact Std.lt_irrefl hp

/-- Triple classification (`H, L, B_*` vertex sets and `U, Q, W, W_cen, W_unc` triple sets). -/
def isH (i : Fin K) : Prop := C.d i = C.D
def isL (i : Fin K) : Prop := C.d i = C.m
def isB (i : Fin K) : Prop := C.d i = C.t ∧ ∃ h : Fin K, C.d h = C.D ∧ 0 < C.W h i

def isU (τ : Triple K) : Prop := C.isL τ.1 ∨ C.isL τ.2.1 ∨ C.isL τ.2.2
def isQ (τ : Triple K) : Prop := ¬ C.isU τ ∧ (C.isH τ.1 ∨ C.isH τ.2.1 ∨ C.isH τ.2.2)
def isW (τ : Triple K) : Prop := ¬ C.isU τ ∧ ¬ C.isQ τ
def isW_cen (τ : Triple K) : Prop := C.isW τ ∧ (C.isB τ.1 ∨ C.isB τ.2.1 ∨ C.isB τ.2.2)
def isW_unc (τ : Triple K) : Prop := C.isW τ ∧ ¬ C.isW_cen τ

noncomputable def indV (_C : StepKKTMiddleShortContext K) (P : Fin K → Prop) (i : Fin K) : R :=
  @ite _ (P i) (Classical.propDecidable _) 1 0

noncomputable def indT (_C : StepKKTMiddleShortContext K) (P : Triple K → Prop) (τ : Triple K) : R :=
  @ite _ (P τ) (Classical.propDecidable _) 1 0

noncomputable def b : R := tripleIntegral C.wt (C.indT C.isU)
noncomputable def Q : R := tripleIntegral C.wt (C.indT C.isQ)
noncomputable def wM : R := tripleIntegral C.wt (C.indT C.isW)
noncomputable def a : R := C.b + C.Q
noncomputable def w_c : R := tripleIntegral C.wt (C.indT C.isW_cen)
noncomputable def δ : R := tripleIntegral C.wt (C.indT C.isW_unc)

theorem b_nonneg : 0 ≤ C.b := ti_nonneg C.wt_nonneg fun τ _ => by unfold indT; split <;> grind only
theorem Q_nonneg : 0 ≤ C.Q := ti_nonneg C.wt_nonneg fun τ _ => by unfold indT; split <;> grind only
theorem wM_nonneg : 0 ≤ C.wM := ti_nonneg C.wt_nonneg fun τ _ => by unfold indT; split <;> grind only
theorem a_nonneg : 0 ≤ C.a := by unfold a; have := C.b_nonneg; have := C.Q_nonneg; grind only
theorem w_c_nonneg : 0 ≤ C.w_c := ti_nonneg C.wt_nonneg fun τ _ => by unfold indT; split <;> grind only
theorem δ_nonneg : 0 ≤ C.δ := ti_nonneg C.wt_nonneg fun τ _ => by unfold indT; split <;> grind only

theorem mass_partition : C.b + C.Q + C.wM = C.s := by
  unfold b Q wM
  rw [← ti_add, ← ti_add, ← C.total_wt]
  refine ti_congr C.wt (fun τ _ => ?_) C.wt_nonneg
  unfold indT isW isQ
  by_cases hu : C.isU τ
  · simp [hu] <;> grind only
  · by_cases hq : C.isH τ.1 ∨ C.isH τ.2.1 ∨ C.isH τ.2.2
    · simp [hu, hq] <;> grind only
    · simp [hu, hq] <;> grind only

theorem w_partition : C.w_c + C.δ = C.wM := by
  unfold w_c δ wM
  rw [← ti_add]
  refine ti_congr C.wt (fun τ _ => ?_) C.wt_nonneg
  unfold indT isW_unc isW_cen
  by_cases hw : C.isW τ
  · by_cases hc : C.isB τ.1 ∨ C.isB τ.2.1 ∨ C.isB τ.2.2
    · simp [hw, hc] <;> grind only
    · simp [hw, hc] <;> grind only
  · simp [hw] <;> grind only

/-- Every positive-weight `U`-triple has one `H`, one `B_*`, and one `L` slot. -/
theorem isU_slots {i j k : Fin K} (hwt : 0 < C.wt (i, j, k)) (hu : C.isU (i, j, k)) :
    (C.isL i ∧ ((C.isH j ∧ C.isB k) ∨ (C.isB j ∧ C.isH k))) ∨
    (C.isL j ∧ ((C.isH k ∧ C.isB i) ∨ (C.isB k ∧ C.isH i))) ∨
    (C.isL k ∧ ((C.isH i ∧ C.isB j) ∨ (C.isB i ∧ C.isH j))) := by
  have hrot : ∀ x y z, 0 < C.wt (x, y, z) → 0 < C.wt (y, z, x) := fun x y z h => by
    have heq := C.face.rotation (x, y, z); change C.wt (y, z, x) = C.wt (x, y, z) at heq
    rw [heq]; exact h
  have helper : ∀ x y z, 0 < C.wt (x, y, z) → C.isL x →
      (C.isH y ∧ C.isB z) ∨ (C.isB y ∧ C.isH z) := fun x y z h hx => by
    have hocc := C.wt_pos_occ h
    rcases C.hbot_mixed x y z h hx with ⟨hy, hz⟩ | ⟨hy, hz⟩
    · exact .inl ⟨hy, hz, y, hy, hocc.2.1⟩
    · exact .inr ⟨⟨hy, z, hz, C.symW y z ▸ hocc.2.1⟩, hz⟩
  rcases hu with h1 | h2 | h3
  · exact .inl ⟨h1, helper i j k hwt h1⟩
  · exact .inr (.inl ⟨h2, helper j k i (hrot i j k hwt) h2⟩)
  · exact .inr (.inr ⟨h3, helper k i j (hrot j k i (hrot i j k hwt)) h3⟩)

/-- Every positive-weight `Q`-triple has EXACTLY one `H` vertex, and its two wings satisfy
`m < d u < D`, `m < d v < D`, and `d u + d v = t + m`. -/
theorem isQ_slots {i j k : Fin K} (hwt : 0 < C.wt (i, j, k)) (hq : C.isQ (i, j, k)) :
    (C.isH i ∧ ¬ C.isH j ∧ ¬ C.isH k ∧ C.m < C.d j ∧ C.m < C.d k ∧ C.d j + C.d k = C.t + C.m) ∨
    (C.isH j ∧ ¬ C.isH k ∧ ¬ C.isH i ∧ C.m < C.d k ∧ C.m < C.d i ∧ C.d k + C.d i = C.t + C.m) ∨
    (C.isH k ∧ ¬ C.isH i ∧ ¬ C.isH j ∧ C.m < C.d i ∧ C.m < C.d j ∧ C.d i + C.d j = C.t + C.m) := by
  have hocc := C.wt_pos_occ hwt
  have hsum := C.wt_pos_sum hwt; dsimp only [slots] at hsum
  have hnoL : ¬ C.isL i ∧ ¬ C.isL j ∧ ¬ C.isL k := by
    have := hq.1; unfold isU at this; exact ⟨fun h => this (.inl h), fun h => this (.inr (.inl h)), fun h => this (.inr (.inr h))⟩
  have hgt_m : C.m < C.d i ∧ C.m < C.d j ∧ C.m < C.d k :=
    ⟨by have := C.hm_le i; have := hnoL.1; unfold isL at this; grind only,
     by have := C.hm_le j; have := hnoL.2.1; unfold isL at this; grind only,
     by have := C.hm_le k; have := hnoL.2.2; unfold isL at this; grind only⟩
  have hDt := C.Dtm_eq_β
  rcases hq.2 with hi | hj | hk
  · exact .inl ⟨hi, fun hj' => C.no_two_tops hocc hi hj',
      fun hk' => C.no_two_tops ⟨hocc.2.2, hocc.1, hocc.2.1⟩ hk' hi,
      hgt_m.2.1, hgt_m.2.2, by unfold isH at hi; grind only⟩
  · exact .inr (.inl ⟨hj, fun hk' => C.no_two_tops ⟨hocc.2.1, hocc.2.2, hocc.1⟩ hj hk',
      fun hi' => C.no_two_tops hocc hi' hj,
      hgt_m.2.2, hgt_m.1, by unfold isH at hj; grind only⟩)
  · exact .inr (.inr ⟨hk, fun hi' => C.no_two_tops ⟨hocc.2.2, hocc.1, hocc.2.1⟩ hk hi',
      fun hj' => C.no_two_tops ⟨hocc.2.1, hocc.2.2, hocc.1⟩ hj' hk,
      hgt_m.1, hgt_m.2.1, by unfold isH at hk; grind only⟩)

/-- Every positive-weight `W`-triple has all three degrees strictly between `m` and `D`. -/
theorem isW_bounds {i j k : Fin K} (_hwt : 0 < C.wt (i, j, k)) (hw : C.isW (i, j, k)) :
    C.m < C.d i ∧ C.d i < C.D ∧ C.m < C.d j ∧ C.d j < C.D ∧ C.m < C.d k ∧ C.d k < C.D := by
  have hnoU := hw.1
  have hnoH : ¬ (C.isH i ∨ C.isH j ∨ C.isH k) := fun h => hw.2 ⟨hnoU, h⟩
  unfold isU at hnoU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := C.hm_le i; have : C.d i ≠ C.m := fun h => hnoU (.inl h); grind only
  · have := C.hD_ge i; have : C.d i ≠ C.D := fun h => hnoH (.inl h); grind only
  · have := C.hm_le j; have : C.d j ≠ C.m := fun h => hnoU (.inr (.inl h)); grind only
  · have := C.hD_ge j; have : C.d j ≠ C.D := fun h => hnoH (.inr (.inl h)); grind only
  · have := C.hm_le k; have : C.d k ≠ C.m := fun h => hnoU (.inr (.inr h)); grind only
  · have := C.hD_ge k; have : C.d k ≠ C.D := fun h => hnoH (.inr (.inr h)); grind only

/-- Exact π-mass of `H` is `a = b + Q`, and exact π-mass of `L` is `b`. -/
theorem pi_H_eq : mean C.μ (fun i => C.p i * C.indV C.isH i) = C.a := by
  rw [C.pi_integral]; unfold a b Q; rw [← ti_add]
  refine ti_congr C.wt (fun ⟨i, j, k⟩ hwt => ?_) C.wt_nonneg
  by_cases hu : C.isU (i, j, k)
  · have hnoQ : ¬ C.isQ (i, j, k) := fun h => h.1 hu
    unfold indT; simp only [hu, hnoQ, ite_true, ite_false]
    have hDne : C.D ≠ C.m := by have := C.m_lt_t; have := C.t_lt_D; grind only
    have hDnt : C.D ≠ C.t := by have := C.t_lt_D; grind only
    rcases C.isU_slots hwt hu with ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩
    all_goals
      unfold slots indV isH isL isB at *
      skip
      grind only
  · by_cases hq : C.isQ (i, j, k)
    · unfold indT; simp only [hu, hq, ite_true, ite_false]
      rcases C.isQ_slots hwt hq with ⟨h1, h2, h3, _⟩ | ⟨h2, h3, h1, _⟩ | ⟨h3, h1, h2, _⟩
      all_goals unfold slots indV; simp [h1, h2, h3] <;> grind only
    · have hnoH : ¬ C.isH i ∧ ¬ C.isH j ∧ ¬ C.isH k := by
        have h : ¬ (C.isH i ∨ C.isH j ∨ C.isH k) := fun h => hq ⟨hu, h⟩
        exact ⟨fun x => h (.inl x), fun x => h (.inr (.inl x)), fun x => h (.inr (.inr x))⟩
      unfold indT slots indV
      simp [hu, hq, hnoH.1, hnoH.2.1, hnoH.2.2] <;> grind only

theorem pi_L_eq : mean C.μ (fun i => C.p i * C.indV C.isL i) = C.b := by
  rw [C.pi_integral]; unfold b
  refine ti_congr C.wt (fun ⟨i, j, k⟩ hwt => ?_) C.wt_nonneg
  by_cases hu : C.isU (i, j, k)
  · unfold indT; simp only [hu, ite_true]
    have hDne : C.D ≠ C.m := by have := C.m_lt_t; have := C.t_lt_D; grind only
    have htne : C.t ≠ C.m := by have := C.m_lt_t; grind only
    rcases C.isU_slots hwt hu with ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩
    all_goals unfold slots indV isH isL isB at *; grind only
  · have hnoL : ¬ C.isL i ∧ ¬ C.isL j ∧ ¬ C.isL k := by
      unfold isU at hu
      exact ⟨fun x => hu (.inl x), fun x => hu (.inr (.inl x)), fun x => hu (.inr (.inr x))⟩
    unfold indT slots indV
    simp [hu, hnoL.1, hnoL.2.1, hnoL.2.2] <;> grind only

/-- Bottom spoke payment `L_π(i) := ∑_{l ∈ L} μ l * p l * W i l`. -/
noncomputable def L_pi (i : Fin K) : R :=
  mean C.μ (fun l => C.p l * C.indV C.isL l * C.W i l)

theorem L_pi_nonneg (i : Fin K) : 0 ≤ C.L_pi i :=
  mean_nonneg_fn C.μ_nonneg fun l =>
    OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (C.p_nonneg l) (by unfold indV; split <;> grind only))
      (C.W_nonneg i l)

theorem L_pi_le_b (i : Fin K) : C.L_pi i ≤ C.b := by
  rw [← C.pi_L_eq]; unfold L_pi
  refine mean_mono_fn C.μ_nonneg fun l => ?_
  have hnn : 0 ≤ C.p l * C.indV C.isL l :=
    OrderedRing.mul_nonneg (C.p_nonneg l) (by unfold indV; split <;> grind only)
  have := OrderedRing.mul_le_mul_of_nonneg_left (C.W_le_one i l) hnn
  grind only

/-- Total `L_π` budget: `mean μ (p * L_π) = b * C_phys`. -/
theorem mean_pi_L_pi : mean C.μ (fun i => C.p i * C.L_pi i) = C.b * C.C_phys := by
  unfold L_pi
  have h1 : mean C.μ (fun i => C.p i * mean C.μ (fun l => C.p l * C.indV C.isL l * C.W i l)) =
      mean C.μ (fun i => mean C.μ (fun l => C.p i * (C.p l * C.indV C.isL l * C.W i l))) :=
    mean_congr_fn C.μ fun i => (mean_scale_fn C.μ (C.p i) _).symm
  rw [h1, mean_swap_fn]
  have h2 : ∀ l, mean C.μ (fun i => C.p i * (C.p l * C.indV C.isL l * C.W i l)) =
      C.p l * C.indV C.isL l * (C.d l - C.c) := fun l => by
    rw [mean_congr_fn C.μ (g := fun i => (C.p l * C.indV C.isL l) * (C.W l i * C.p i))
      (fun i => by rw [C.symW i l]; grind only), mean_scale_fn, C.paid_row l]
  rw [mean_congr_fn C.μ h2]
  have h3 : mean C.μ (fun l => C.p l * C.indV C.isL l * (C.d l - C.c)) =
      C.C_phys * mean C.μ (fun l => C.p l * C.indV C.isL l) := by
    rw [← mean_scale_fn]
    refine mean_congr_fn C.μ fun l => ?_
    unfold indV isL C_phys
    by_cases hl : C.d l = C.m
    · simp [hl] <;> grind only
    · simp [hl] <;> grind only
  rw [h3, C.pi_L_eq]; grind only

/-- Every occupied `HB` pair `(h, j)` satisfies `L_π(h) + L_π(j) ≥ b + e_π`,
hence `L_π(h) ≥ e_π` and `L_π(j) ≥ e_π`. -/
theorem HB_L_pi_sum_ge {h j : Fin K} (hh : C.d h = C.D) (hj : C.d j = C.t) (hocc : 0 < C.W h j) :
    C.b + C.e_π ≤ C.L_pi h + C.L_pi j := by
  have he := C.HB_probe_pi_mean h j hh hj
  have hle : mean C.μ (fun i => C.p i * (C.W h i + C.W j i - 1)) ≤
      mean C.μ (fun i => C.p i * C.indV C.isL i * (C.W h i + C.W j i - 1)) := by
    refine mean_mono_fn C.μ_nonneg fun i => ?_
    by_cases hl : C.isL i
    · unfold indV; simp [hl] <;> grind only
    · unfold indV; simp only [hl, ite_false, Semiring.mul_zero, Semiring.zero_mul]
      have hgt : C.m < C.d i := by have := C.hm_le i; unfold isL at hl; grind only
      have h1 := C.HB_probe_non_bottom_le_one hh hj hocc hgt
      have := OrderedRing.mul_le_mul_of_nonneg_left (show C.W h i + C.W j i - 1 ≤ 0 by grind only) (C.p_nonneg i)
      grind only
  have hlhs : mean C.μ (fun i => C.p i * (C.W h i + C.W j i - 1)) = C.e_π := by
    rw [mean_congr_fn C.μ (g := fun i => (-1) * (C.p i * (1 - C.W h i - C.W j i))) (fun _ => by grind only),
      mean_scale_fn, he]; grind only
  have hrhs : mean C.μ (fun i => C.p i * C.indV C.isL i * (C.W h i + C.W j i - 1)) =
      C.L_pi h + C.L_pi j - C.b := by
    rw [mean_congr_fn C.μ (g := fun i => (C.p i * C.indV C.isL i * C.W h i +
      C.p i * C.indV C.isL i * C.W j i) - C.p i * C.indV C.isL i) (fun _ => by grind only),
      mean_sub_fn, mean_add_fn, C.pi_L_eq]; rfl
  rw [hlhs, hrhs] at hle; grind only

theorem HB_L_pi_left_ge {h j : Fin K} (hh : C.d h = C.D) (hj : C.d j = C.t) (hocc : 0 < C.W h j) :
    C.e_π ≤ C.L_pi h := by
  have h1 := C.HB_L_pi_sum_ge hh hj hocc
  have h2 := C.L_pi_le_b j; grind only

theorem HB_L_pi_right_ge {h j : Fin K} (hh : C.d h = C.D) (hj : C.d j = C.t) (hocc : 0 < C.W h j) :
    C.e_π ≤ C.L_pi j := by
  have h1 := C.HB_L_pi_sum_ge hh hj hocc
  have h2 := C.L_pi_le_b h; grind only

theorem e_π_le_b : C.e_π ≤ C.b := by
  obtain ⟨h, j, hocc, hh, hj⟩ := C.exists_HB_pair
  exact Std.le_trans (C.HB_L_pi_left_ge hh hj hocc) (C.L_pi_le_b h)

theorem e_π_nonneg : 0 ≤ C.e_π := by
  have h1 := C.eLam_nonneg
  have hdg := C.dg_pos
  have hq := C.q_pos
  have hη := C.η_nonneg
  have hA_le : C.A ≤ 1 := by unfold A; have := C.hq_bounds.1; grind only
  have hAdg : C.A * C.dg ≤ C.dg := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hA_le (Std.le_of_lt hdg); grind only
  have hqη : 0 ≤ 2 * C.q * C.η := OrderedRing.mul_nonneg (by grind only) hη
  unfold e_π eLam at *; grind only

theorem b_pos : 0 < C.b := by
  have hpos_p : 0 < C.p C.botAnchor := (show C.p C.botAnchor = C.q from C.hbot_price).symm ▸ C.q_pos
  have hprod : 0 < C.μ C.botAnchor * C.p C.botAnchor := OrderedRing.mul_pos (C.hp C.botAnchor) hpos_p
  rw [← C.pi_L_eq]
  have hle : C.μ C.botAnchor * C.p C.botAnchor ≤ mean C.μ (fun i => C.p i * C.indV C.isL i) := by
    unfold mean
    rw [← fsum_indicator C.botAnchor (C.μ C.botAnchor * C.p C.botAnchor)]
    refine fsum_mono fun i => ?_
    by_cases h : C.botAnchor = i
    · subst i
      have hb : C.isL C.botAnchor := C.hbot_deg
      simp only [indV, hb, ite_true, Semiring.mul_one]
      exact Std.le_refl _
    · simp only [h, ite_false]
      exact OrderedRing.mul_nonneg (C.μ_nonneg i)
        (OrderedRing.mul_nonneg (C.p_nonneg i) (by unfold indV; split <;> grind only))
  exact Std.lt_of_lt_of_le hprod hle

theorem a_pos : 0 < C.a := by unfold a; have := C.b_pos; have := C.Q_nonneg; grind only

/-- Top-vertex row slot bounds: for any `h ∈ H`, `h` gets `≤ 1 + W h l` on `U`, `≤ 2` on `Q`, `≤ 1` on `W`. -/
theorem top_slot_U_le {h i j k : Fin K} (hh : C.isH h) (hwt : 0 < C.wt (i, j, k)) (hu : C.isU (i, j, k)) :
    slots (i, j, k) (C.W h) ≤ 1 + slots (i, j, k) (fun x => C.indV C.isL x * C.W h x) := by
  have hDne : C.D ≠ C.m := by have := C.m_lt_t; have := C.t_lt_D; grind only
  have htne : C.t ≠ C.m := by have := C.m_lt_t; grind only
  rcases C.isU_slots hwt hu with ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩
  all_goals
    have h0 := C.W_top_top_zero hh hH
    have hle1 : C.W h i ≤ 1 := C.W_le_one h i
    have hle2 : C.W h j ≤ 1 := C.W_le_one h j
    have hle3 : C.W h k ≤ 1 := C.W_le_one h k
    change C.d _ = C.m at hL
    change C.d _ = C.D at hH
    have hb := hB.1
    simp only [slots, indV, isL, hL, hH, hb, hDne, htne, ite_true, ite_false,
      Semiring.zero_mul, Semiring.one_mul, h0] <;> grind only

theorem top_slot_Q_le {h i j k : Fin K} (hh : C.isH h) (hwt : 0 < C.wt (i, j, k)) (hq : C.isQ (i, j, k)) :
    slots (i, j, k) (C.W h) ≤ 2 := by
  rcases C.isQ_slots hwt hq with ⟨hH, _⟩ | ⟨hH, _⟩ | ⟨hH, _⟩
  all_goals
    unfold slots isH at *
    have h0 := C.W_top_top_zero hh hH
    have hle1 := C.W_le_one h i; have hle2 := C.W_le_one h j; have hle3 := C.W_le_one h k
    grind only

theorem top_slot_W_le {h i j k : Fin K} (hh : C.isH h) (hwt : 0 < C.wt (i, j, k)) (hw : C.isW (i, j, k)) :
    slots (i, j, k) (C.W h) ≤ 1 := by
  have hocc := C.wt_pos_occ hwt
  have hsum := C.wt_pos_sum hwt; dsimp only [slots] at hsum
  have hb := C.isW_bounds hwt hw
  have hpair : ∀ x y z, 0 < C.W x y → C.d x + C.d y + C.d z = C.β → C.d z < C.D →
      C.W h x = 0 ∨ C.W h y = 0 := fun x y z hxy hxyz hz => by
    apply Classical.byContradiction
    intro hboth
    have hp1 : 0 < C.W h x := by have := C.W_nonneg h x; grind only
    have hp2 : 0 < C.W h y := by have := C.W_nonneg h y; grind only
    have hcap := C.capW (h, x, y) ⟨hp1, hxy, C.symW h y ▸ hp2⟩
    dsimp only [slots] at hcap; unfold isH at hh; grind only
  have h12 := hpair i j k hocc.1 (by grind only) hb.2.2.2.2.2
  have h23 := hpair j k i hocc.2.1 (by grind only) hb.2.1
  have h31 := hpair k i j hocc.2.2 (by grind only) hb.2.2.2.1
  unfold slots
  rcases h12 with h1 | h2 <;> rcases h23 with h2' | h3 <;> rcases h31 with h3' | h1'
  all_goals
    have := C.W_le_one h i; have := C.W_le_one h j; have := C.W_le_one h k
    try rw [h1]
    try rw [h2]
    try rw [h2']
    try rw [h3]
    try rw [h3']
    try rw [h1']
    grind only

/-- For EVERY top vertex `h ∈ H`: `L_π(h) ≥ α_phys - Q`. -/
theorem top_L_pi_ge_alpha_sub_Q {h : Fin K} (hh : C.isH h) :
    C.α_phys - C.Q ≤ C.L_pi h := by
  have hr : C.D - C.c = tripleIntegral C.wt (fun τ => slots τ (C.W h)) := by
    rw [← C.pi_integral]
    rw [mean_congr_fn C.μ (g := fun i => C.W h i * C.p i) (fun _ => by grind only), C.paid_row h, hh]
  have hL : C.L_pi h = tripleIntegral C.wt (fun τ => C.indT C.isU τ * slots τ (fun x => C.indV C.isL x * C.W h x)) := by
    unfold L_pi
    rw [mean_congr_fn C.μ (g := fun x => C.p x * (C.indV C.isL x * C.W h x)) (fun _ => by grind only),
      C.pi_integral]
    refine ti_congr C.wt (fun ⟨i, j, k⟩ hwt => ?_) C.wt_nonneg
    by_cases hu : C.isU (i, j, k)
    · unfold indT; simp only [hu, ite_true, Semiring.one_mul]
    · unfold indT isU at *; simp only [hu, ite_false, Semiring.zero_mul]
      have h1 : ¬ C.isL i := fun x => hu (.inl x)
      have h2 : ¬ C.isL j := fun x => hu (.inr (.inl x))
      have h3 : ¬ C.isL k := fun x => hu (.inr (.inr x))
      unfold slots indV; simp [h1, h2, h3] <;> grind only
  have hle : tripleIntegral C.wt (fun τ => slots τ (C.W h)) ≤
      tripleIntegral C.wt (fun τ =>
        (C.indT C.isU τ + C.indT C.isU τ * slots τ (fun x => C.indV C.isL x * C.W h x)) +
        (2 * C.indT C.isQ τ + C.indT C.isW τ)) := by
    refine ti_mono C.wt_nonneg fun ⟨i, j, k⟩ hwt => ?_
    by_cases hu : C.isU (i, j, k)
    · have hnoQ : ¬ C.isQ (i, j, k) := fun h => h.1 hu
      have hnoW : ¬ C.isW (i, j, k) := fun h => h.1 hu
      unfold indT; simp only [hu, hnoQ, hnoW, ite_true, ite_false]
      have := C.top_slot_U_le hh hwt hu; grind only
    · by_cases hq : C.isQ (i, j, k)
      · have hnoW : ¬ C.isW (i, j, k) := fun h => h.2 hq
        unfold indT; simp only [hu, hq, hnoW, ite_true, ite_false]
        have := C.top_slot_Q_le hh hwt hq; grind only
      · have hw : C.isW (i, j, k) := ⟨hu, hq⟩
        unfold indT; simp only [hu, hq, hw, ite_true, ite_false]
        have := C.top_slot_W_le hh hwt hw; grind only
  rw [ti_add, ti_add, ti_add, ti_scale, ← hL] at hle
  have hpart := C.mass_partition
  unfold b Q wM α_phys at *
  grind only

/-- If `Q < α_phys`, EVERY `h ∈ H` hits a bottom vertex (so `p h ≤ A`) AND hits a mixed bridge
(so `L_π(h) ≥ e_π`). -/
theorem top_price_le_A_of_Q_lt_alpha (hQa : C.Q < C.α_phys) {h : Fin K} (hh : C.isH h) :
    C.p h ≤ C.A := by
  have hpos : 0 < C.L_pi h := by have := C.top_L_pi_ge_alpha_sub_Q hh; grind only
  unfold L_pi mean at hpos
  obtain ⟨l, hl⟩ := fsum_pos_exists (fun l =>
    OrderedRing.mul_nonneg (C.μ_nonneg l)
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (C.p_nonneg l) (by unfold indV; split <;> grind only))
        (C.W_nonneg h l))) hpos
  have hLl : C.isL l := by
    apply Classical.byContradiction; intro hnl
    unfold indV at hl; simp only [hnl, ite_false, Semiring.mul_zero, Semiring.zero_mul] at hl
    exact Std.lt_irrefl hl
  have hWhl : 0 < C.W h l := by
    apply Classical.byContradiction; intro hle
    have hz : C.W h l = 0 := by have := C.W_nonneg h l; grind only
    rw [hz] at hl; grind only
  have hocc := C.face.signs.occupied h l hWhl
  have hpl : C.p l = C.q := C.hL_sat l hLl
  unfold A; grind only

theorem top_has_HB_partner_of_Q_lt_alpha (hQa : C.Q < C.α_phys) {h : Fin K} (hh : C.isH h) :
    ∃ j : Fin K, C.d j = C.t ∧ 0 < C.W h j := by
  have hslot_U : ∀ i j k, 0 < C.wt (i, j, k) → C.isU (i, j, k) →
      slots (i, j, k) (C.W h) ≤ 1 + slots (i, j, k) (fun x => C.indV C.isB x * C.W h x) := by
    intro i j k hwt hu
    have hDnt : C.D ≠ C.t := by have := C.t_lt_D; grind only
    have hmnt : C.m ≠ C.t := by have := C.m_lt_t; grind only
    rcases C.isU_slots hwt hu with ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩
    all_goals
      have h0 := C.W_top_top_zero hh hH
      have hle1 := C.W_le_one h i; have hle2 := C.W_le_one h j; have hle3 := C.W_le_one h k
      have hnL : ¬ C.isB _ := fun x => hmnt (hL.symm.trans x.1)
      have hnH : ¬ C.isB _ := fun x => hDnt (hH.symm.trans x.1)
      simp only [slots, indV, hB, hnL, hnH, ite_true, ite_false,
        Semiring.zero_mul, Semiring.one_mul, h0] <;> grind only
  have hBpos : 0 < tripleIntegral C.wt (fun τ => C.indT C.isU τ * slots τ (fun x => C.indV C.isB x * C.W h x)) := by
    have hr : C.D - C.c = tripleIntegral C.wt (fun τ => slots τ (C.W h)) := by
      rw [← C.pi_integral]
      rw [mean_congr_fn C.μ (g := fun i => C.W h i * C.p i) (fun _ => by grind only), C.paid_row h, hh]
    have hle : tripleIntegral C.wt (fun τ => slots τ (C.W h)) ≤
        tripleIntegral C.wt (fun τ =>
          (C.indT C.isU τ + C.indT C.isU τ * slots τ (fun x => C.indV C.isB x * C.W h x)) +
          (2 * C.indT C.isQ τ + C.indT C.isW τ)) := by
      refine ti_mono C.wt_nonneg fun ⟨i, j, k⟩ hwt => ?_
      by_cases hu : C.isU (i, j, k)
      · have hnoQ : ¬ C.isQ (i, j, k) := fun h => h.1 hu
        have hnoW : ¬ C.isW (i, j, k) := fun h => h.1 hu
        unfold indT; simp only [hu, hnoQ, hnoW, ite_true, ite_false]
        have := hslot_U i j k hwt hu; grind only
      · by_cases hq : C.isQ (i, j, k)
        · have hnoW : ¬ C.isW (i, j, k) := fun h => h.2 hq
          unfold indT; simp only [hu, hq, hnoW, ite_true, ite_false]
          have := C.top_slot_Q_le hh hwt hq; grind only
        · have hw : C.isW (i, j, k) := ⟨hu, hq⟩
          unfold indT; simp only [hu, hq, hw, ite_true, ite_false]
          have := C.top_slot_W_le hh hwt hw; grind only
    rw [ti_add, ti_add, ti_add, ti_scale] at hle
    have hpart := C.mass_partition
    unfold b Q wM α_phys at *; grind only
  obtain ⟨⟨i, j, k⟩, _, hsl⟩ := ti_pos_exists C.wt_nonneg (fun τ =>
    OrderedRing.mul_nonneg (by unfold indT; split <;> grind only)
      (by unfold slots indV
          have h1 := OrderedRing.mul_nonneg (show 0 ≤ @ite R (C.isB τ.1) (Classical.propDecidable _) 1 0 by split <;> grind only) (C.W_nonneg h τ.1)
          have h2 := OrderedRing.mul_nonneg (show 0 ≤ @ite R (C.isB τ.2.1) (Classical.propDecidable _) 1 0 by split <;> grind only) (C.W_nonneg h τ.2.1)
          have h3 := OrderedRing.mul_nonneg (show 0 ≤ @ite R (C.isB τ.2.2) (Classical.propDecidable _) 1 0 by split <;> grind only) (C.W_nonneg h τ.2.2)
          grind only)) hBpos
  have hterm : 0 < slots (i, j, k) (fun x => C.indV C.isB x * C.W h x) := by
    by_cases hu : C.isU (i, j, k)
    · simpa only [indT, hu, ite_true, Semiring.one_mul] using hsl
    · simp only [indT, hu, ite_false, Semiring.zero_mul] at hsl
      exact (Std.lt_irrefl hsl).elim
  have hex : ∀ v : Fin K, 0 < C.indV C.isB v * C.W h v → ∃ j, C.d j = C.t ∧ 0 < C.W h j := fun v hv => by
    have hBv : C.isB v := by
      apply Classical.byContradiction; intro hnb
      simp only [indV, hnb, ite_false, Semiring.zero_mul] at hv; exact Std.lt_irrefl hv
    have hW : 0 < C.W h v := by
      simpa only [indV, hBv, ite_true, Semiring.one_mul] using hv
    exact ⟨v, hBv.1, hW⟩
  dsimp only [slots] at hterm
  by_cases h1 : 0 < C.indV C.isB i * C.W h i
  · exact hex i h1
  · by_cases h2 : 0 < C.indV C.isB j * C.W h j
    · exact hex j h2
    · exact hex k (by grind only)

theorem top_L_pi_ge_e_pi_of_Q_lt_alpha (hQa : C.Q < C.α_phys) {h : Fin K} (hh : C.isH h) :
    C.e_π ≤ C.L_pi h := by
  obtain ⟨j, hj, hocc⟩ := C.top_has_HB_partner_of_Q_lt_alpha hQa hh
  exact C.HB_L_pi_left_ge hh hj hocc

/-- Bridge-vertex slot bounds (for ANY `j` with `d j = t`). -/
theorem bridge_slot_U_le {j x y z : Fin K} (hj : C.d j = C.t)
    (hwt : 0 < C.wt (x, y, z)) (hu : C.isU (x, y, z)) :
    slots (x, y, z) (C.W j) ≤ 1 + slots (x, y, z) (fun v => C.indV C.isL v * C.W j v) := by
  have hocc := C.wt_pos_occ hwt
  have hDne : C.D ≠ C.m := by have := C.m_lt_t; have := C.t_lt_D; grind only
  have htne : C.t ≠ C.m := by have := C.m_lt_t; grind only
  have hcap_pair : ∀ h' j', C.d h' = C.D → C.d j' = C.t → 0 < C.W h' j' →
      C.W j h' = 0 ∨ C.W j j' = 0 := fun h' j' hh' hj' hhj' => by
    apply Classical.byContradiction; intro hboth
    have hp1 : 0 < C.W j h' := by have := C.W_nonneg j h'; grind only
    have hp2 : 0 < C.W j j' := by have := C.W_nonneg j j'; grind only
    have hcap := C.capW (h', j', j) ⟨hhj', C.symW j j' ▸ hp2, hp1⟩
    dsimp only [slots] at hcap; rw [hh', hj', hj] at hcap
    have := C.Dtm_eq_β; have := C.m_lt_t; grind only
  rcases C.isU_slots hwt hu with ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩ | ⟨hL, ⟨hH, hB⟩ | ⟨hB, hH⟩⟩
  all_goals
    have hle1 := C.W_le_one j x; have hle2 := C.W_le_one j y; have hle3 := C.W_le_one j z
    change C.d _ = C.m at hL
    change C.d _ = C.D at hH
    have hb := hB.1
    have hd := hcap_pair _ _ hH hb (by
      first
      | exact hocc.1
      | exact hocc.2.1
      | exact hocc.2.2
      | exact C.symW x y ▸ hocc.1
      | exact C.symW y z ▸ hocc.2.1
      | exact C.symW z x ▸ hocc.2.2)
    simp only [slots, indV, isL, hL, hH, hb, hDne, htne, ite_true, ite_false,
      Semiring.zero_mul, Semiring.one_mul] <;> grind only

/-- On EVERY `Q`-triple `(h, u, v)`, a bridge `j` (`d j = t`) gets `≤ 1 + (1 - W j h)` (and hence `≤ 2`)! -/
theorem bridge_slot_Q_le_miss {j x y z : Fin K} (hj : C.d j = C.t)
    (hwt : 0 < C.wt (x, y, z)) (hq : C.isQ (x, y, z)) :
    slots (x, y, z) (C.W j) ≤ 1 + slots (x, y, z) (fun v => C.indV C.isH v * (1 - C.W j v)) := by
  have hocc := C.wt_pos_occ hwt
  have hcap_wing : ∀ h' u, C.d h' = C.D → C.m < C.d u → 0 < C.W h' u →
      0 < C.W j h' → C.W j u = 0 := fun h' u hh' hu hhu hjh => by
    apply Classical.byContradiction; intro hne
    have hju : 0 < C.W j u := by have := C.W_nonneg j u; grind only
    have hcap := C.capW (h', j, u) ⟨C.symW j h' ▸ hjh, hju, C.symW h' u ▸ hhu⟩
    dsimp only [slots] at hcap; rw [hh', hj] at hcap
    have := C.Dtm_eq_β; grind only
  rcases C.isQ_slots hwt hq with ⟨hH, h2, h3, hm2, hm3, _⟩ | ⟨hH, h3, h1, hm3, hm1, _⟩ | ⟨hH, h1, h2, hm1, hm2, _⟩
  · unfold slots indV; simp only [hH, h2, h3, ite_true, ite_false, Semiring.zero_mul]
    by_cases hpos : 0 < C.W j x
    · have hy := hcap_wing x y hH hm2 hocc.1 hpos
      have hz := hcap_wing x z hH hm3 (C.symW z x ▸ hocc.2.2) hpos
      rw [hy, hz]; have := C.W_le_one j x; grind only
    · have hx : C.W j x = 0 := by have := C.W_nonneg j x; grind only
      rw [hx]; have := C.W_le_one j y; have := C.W_le_one j z; grind only
  · unfold slots indV; simp only [hH, h3, h1, ite_true, ite_false, Semiring.zero_mul]
    by_cases hpos : 0 < C.W j y
    · have hz := hcap_wing y z hH hm3 hocc.2.1 hpos
      have hx := hcap_wing y x hH hm1 (C.symW x y ▸ hocc.1) hpos
      rw [hz, hx]; have := C.W_le_one j y; grind only
    · have hy : C.W j y = 0 := by have := C.W_nonneg j y; grind only
      rw [hy]; have := C.W_le_one j x; have := C.W_le_one j z; grind only
  · unfold slots indV; simp only [hH, h1, h2, ite_true, ite_false, Semiring.zero_mul]
    by_cases hpos : 0 < C.W j z
    · have hx := hcap_wing z x hH hm1 hocc.2.2 hpos
      have hy := hcap_wing z y hH hm2 (C.symW y z ▸ hocc.2.1) hpos
      rw [hx, hy]; have := C.W_le_one j z; grind only
    · have hz : C.W j z = 0 := by have := C.W_nonneg j z; grind only
      rw [hz]; have := C.W_le_one j x; have := C.W_le_one j y; grind only

theorem bridge_slot_Q_le_two {j x y z : Fin K} (hj : C.d j = C.t)
    (hwt : 0 < C.wt (x, y, z)) (hq : C.isQ (x, y, z)) :
    slots (x, y, z) (C.W j) ≤ 2 := by
  have h1 := C.bridge_slot_Q_le_miss hj hwt hq
  rcases C.isQ_slots hwt hq with ⟨hH, ha, hb, _⟩ | ⟨hH, ha, hb, _⟩ | ⟨hH, ha, hb, _⟩
  all_goals
    dsimp only [slots] at h1 ⊢
    simp only [indV, hH, ha, hb, ite_true, ite_false, Semiring.zero_mul, Semiring.one_mul] at h1
    have := C.W_nonneg j x; have := C.W_nonneg j y; have := C.W_nonneg j z
    grind only

/-- On the high branch (`β < 3*t`), any bridge `j` (`d j = t`) hits AT MOST TWO vertices of any `W`-triple. -/
theorem bridge_slot_W_le_two (hhigh : C.β < 3 * C.t) {j x y z : Fin K} (hj : C.d j = C.t)
    (hwt : 0 < C.wt (x, y, z)) : slots (x, y, z) (C.W j) ≤ 2 := by
  have hocc := C.wt_pos_occ hwt
  have hsum := C.wt_pos_sum hwt; dsimp only [slots] at hsum
  have hnot3 : ¬ (0 < C.W j x ∧ 0 < C.W j y ∧ 0 < C.W j z) := by
    rintro ⟨hx, hy, hz⟩
    have c1 := C.capW (j, x, y) ⟨hx, hocc.1, C.symW j y ▸ hy⟩
    have c2 := C.capW (j, y, z) ⟨hy, hocc.2.1, C.symW j z ▸ hz⟩
    have c3 := C.capW (j, z, x) ⟨hz, hocc.2.2, C.symW j x ▸ hx⟩
    dsimp only [slots] at c1 c2 c3; rw [hj] at c1 c2 c3; grind only
  unfold slots
  by_cases hx : 0 < C.W j x
  · by_cases hy : 0 < C.W j y
    · have hz : C.W j z = 0 := by have := C.W_nonneg j z; grind only
      rw [hz]; have := C.W_le_one j x; have := C.W_le_one j y; grind only
    · have hy0 : C.W j y = 0 := by have := C.W_nonneg j y; grind only
      rw [hy0]; have := C.W_le_one j x; have := C.W_le_one j z; grind only
  · have hx0 : C.W j x = 0 := by have := C.W_nonneg j x; grind only
    rw [hx0]; have := C.W_le_one j y; have := C.W_le_one j z; grind only

/-- High-branch bridge bottom-spoke floor: `gB_phys := dg - dx - (1/2 + u)*s + b ≤ L_π(j)`. -/
noncomputable def gB_phys : R := C.dg - C.dx - (1 / 2 + C.u) * C.s + C.b

theorem gB_phys_eq : C.gB_phys = (C.t - C.c) - 2 * C.s + C.b := by
  unfold gB_phys dg dx c u; grind only

theorem bridge_L_pi_ge_gB (hhigh : C.β < 3 * C.t) {j : Fin K} (hj : C.d j = C.t) :
    C.gB_phys ≤ C.L_pi j := by
  have hr : C.t - C.c = tripleIntegral C.wt (fun τ => slots τ (C.W j)) := by
    rw [← C.pi_integral]
    rw [mean_congr_fn C.μ (g := fun i => C.W j i * C.p i) (fun _ => by grind only), C.paid_row j, hj]
  have hL : C.L_pi j = tripleIntegral C.wt (fun τ => C.indT C.isU τ * slots τ (fun x => C.indV C.isL x * C.W j x)) := by
    unfold L_pi
    rw [mean_congr_fn C.μ (g := fun x => C.p x * (C.indV C.isL x * C.W j x)) (fun _ => by grind only),
      C.pi_integral]
    refine ti_congr C.wt (fun ⟨i, y, k⟩ _ => ?_) C.wt_nonneg
    by_cases hu : C.isU (i, y, k)
    · unfold indT; simp only [hu, ite_true, Semiring.one_mul]
    · unfold indT isU at *; simp only [hu, ite_false, Semiring.zero_mul]
      have h1 : ¬ C.isL i := fun x => hu (.inl x)
      have h2 : ¬ C.isL y := fun x => hu (.inr (.inl x))
      have h3 : ¬ C.isL k := fun x => hu (.inr (.inr x))
      unfold slots indV; simp [h1, h2, h3] <;> grind only
  have hle : tripleIntegral C.wt (fun τ => slots τ (C.W j)) ≤
      tripleIntegral C.wt (fun τ =>
        (C.indT C.isU τ + C.indT C.isU τ * slots τ (fun x => C.indV C.isL x * C.W j x)) +
        (2 * C.indT C.isQ τ + 2 * C.indT C.isW τ)) := by
    refine ti_mono C.wt_nonneg fun ⟨x, y, z⟩ hwt => ?_
    by_cases hu : C.isU (x, y, z)
    · have hnoQ : ¬ C.isQ (x, y, z) := fun h => h.1 hu
      have hnoW : ¬ C.isW (x, y, z) := fun h => h.1 hu
      unfold indT; simp only [hu, hnoQ, hnoW, ite_true, ite_false]
      have := C.bridge_slot_U_le hj hwt hu; grind only
    · by_cases hq : C.isQ (x, y, z)
      · have hnoW : ¬ C.isW (x, y, z) := fun h => h.2 hq
        unfold indT; simp only [hu, hq, hnoW, ite_true, ite_false]
        have := C.bridge_slot_Q_le_two hj hwt hq; grind only
      · have hw : C.isW (x, y, z) := ⟨hu, hq⟩
        unfold indT; simp only [hu, hq, hw, ite_true, ite_false]
        have := C.bridge_slot_W_le_two hhigh hj hwt; grind only
  rw [ti_add, ti_add, ti_add, ti_scale, ti_scale, ← hL] at hle
  have hpart := C.mass_partition
  rw [C.gB_phys_eq]; unfold b Q wM at *; grind only

/-- Every active bridge `j ∈ B_*` misses at most `eLam` of `λ(H)`, and at most `A*eLam/T` of `π(H)`! -/
theorem bridge_miss_lambda_H_le {j : Fin K} (hj : C.isB j) :
    mean C.μ (fun h => C.indV C.isH h * (C.q - C.p h) * (1 - C.W j h)) ≤ C.eLam := by
  obtain ⟨h₀, hh₀, hocc⟩ := hj.2
  rw [← C.HB_probe_lambda_mean h₀ j hh₀ hj.1]
  refine mean_mono_fn C.μ_nonneg fun i => ?_
  by_cases hi : C.isH i
  · unfold indV; simp only [hi, ite_true, Semiring.one_mul]
    rw [C.W_top_top_zero hh₀ hi]; grind only
  · unfold indV; simp only [hi, ite_false, Semiring.zero_mul]
    exact C.HB_probe_term_nonneg hh₀ hj.1 hocc i

theorem bridge_miss_pi_H_le (hQa : C.Q < C.α_phys) {j : Fin K} (hj : C.isB j) :
    C.T * mean C.μ (fun h => C.indV C.isH h * C.p h * (1 - C.W j h)) ≤ C.A * C.eLam := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (C.bridge_miss_lambda_H_le hj) (Std.le_of_lt C.A_pos)
  rw [← mean_scale_fn] at h1
  rw [← mean_scale_fn]
  refine Std.le_trans ?_ h1
  refine mean_mono_fn C.μ_nonneg fun h => ?_
  by_cases hh : C.isH h
  · unfold indV; simp only [hh, ite_true, Semiring.one_mul]
    have hpA := C.top_price_le_A_of_Q_lt_alpha hQa hh
    have hdiff : C.A * (C.q - C.p h) - C.T * C.p h = C.q * (C.A - C.p h) := by
      unfold A T; grind only
    have hge : C.T * C.p h ≤ C.A * (C.q - C.p h) := by
      have := OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) (show 0 ≤ C.A - C.p h by grind only)
      grind only
    have hw : 0 ≤ 1 - C.W j h := by have := C.W_le_one j h; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_right hge hw; grind only
  · unfold indV; simp [hh] <;> grind only

/-- `B_*` independence: when `Q < α_phys` and `2*A*eLam < T*a`, `W j₁ j₂ = 0` for all `j₁, j₂ ∈ B_*`! -/
theorem B_star_indep (hQa : C.Q < C.α_phys) (hsep : 2 * C.A * C.eLam < C.T * C.a)
    {j₁ j₂ : Fin K} (h1 : C.isB j₁) (h2 : C.isB j₂) : C.W j₁ j₂ = 0 := by
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < C.W j₁ j₂ := by have := C.W_nonneg j₁ j₂; grind only
  have hpw : ∀ h, C.indV C.isH h * C.p h ≤
      C.indV C.isH h * C.p h * (1 - C.W j₁ h) + C.indV C.isH h * C.p h * (1 - C.W j₂ h) := fun h => by
    by_cases hh : C.isH h
    · unfold indV; simp only [hh, ite_true, Semiring.one_mul]
      have hdisj : C.W j₁ h = 0 ∨ C.W j₂ h = 0 := by
        apply Classical.byContradiction; intro hboth
        have hp1 : 0 < C.W j₁ h := by have := C.W_nonneg j₁ h; grind only
        have hp2 : 0 < C.W j₂ h := by have := C.W_nonneg j₂ h; grind only
        have hcap := C.capW (h, j₁, j₂) ⟨C.symW j₁ h ▸ hp1, hpos, hp2⟩
        dsimp only [slots] at hcap; rw [hh, h1.1, h2.1] at hcap
        have := C.Dtm_eq_β; have := C.m_lt_t; grind only
      have hsum1 : 1 ≤ (1 - C.W j₁ h) + (1 - C.W j₂ h) := by
        rcases hdisj with hz | hz <;> (rw [hz]; have := C.W_le_one j₁ h; have := C.W_le_one j₂ h; grind only)
      have := OrderedRing.mul_le_mul_of_nonneg_left hsum1 (C.p_nonneg h); grind only
    · unfold indV; simp [hh] <;> grind only
  have hm := mean_mono_fn C.μ_nonneg hpw
  rw [mean_add_fn] at hm
  have ha : mean C.μ (fun h => C.indV C.isH h * C.p h) = C.a := by
    rw [← C.pi_H_eq]; exact mean_congr_fn C.μ fun _ => by grind only
  rw [ha] at hm
  have hT := OrderedRing.mul_le_mul_of_nonneg_left hm C.T_nonneg
  have hb1 := C.bridge_miss_pi_H_le hQa h1
  have hb2 := C.bridge_miss_pi_H_le hQa h2
  grind only

/-- Key 4-line uncentered `W`-triple lemma (zero continuous-graphon limits!):
on the high branch (`β < 3*t`), for ANY occupied `HB` pair `(h₀, j₀)` and ANY uncentered
`W`-triple `τ` (`isW_unc τ`), `slots τ (1 - W h₀ - W j₀) ≥ 1`! -/
theorem uncentered_probe_xi_ge_one (hhigh : C.β < 3 * C.t)
    {h₀ j₀ x y z : Fin K} (hh₀ : C.d h₀ = C.D) (hj₀ : C.d j₀ = C.t) (hocc : 0 < C.W h₀ j₀)
    (hwt : 0 < C.wt (x, y, z)) (hunc : C.isW_unc (x, y, z)) :
    1 ≤ slots (x, y, z) (fun v => 1 - C.W h₀ v - C.W j₀ v) := by
  have hoccT := C.wt_pos_occ hwt
  have hsum := C.wt_pos_sum hwt; dsimp only [slots] at hsum
  have hb := C.isW_bounds hwt hunc.1
  have hnoB : ¬ C.isB x ∧ ¬ C.isB y ∧ ¬ C.isB z := by
    have h : ¬ (C.isB x ∨ C.isB y ∨ C.isB z) := fun hc => hunc.2 ⟨hunc.1, hc⟩
    exact ⟨fun a => h (.inl a), fun a => h (.inr (.inl a)), fun a => h (.inr (.inr a))⟩
  have hsub : ∀ v, C.m < C.d v → C.W h₀ v + C.W j₀ v ≤ 1 := fun v hv =>
    C.HB_probe_non_bottom_le_one hh₀ hj₀ hocc hv
  -- Show `slots (x, y, z) (W h₀ + W j₀) ≤ 2`!
  suffices hle2 : (C.W h₀ x + C.W j₀ x) + (C.W h₀ y + C.W j₀ y) + (C.W h₀ z + C.W j₀ z) ≤ 2 by
    dsimp only [slots]; grind only
  have htop := C.top_slot_W_le hh₀ hwt hunc.1; dsimp only [slots] at htop
  have hbr := C.bridge_slot_W_le_two hhigh hj₀ hwt; dsimp only [slots] at hbr
  have no_full : ∀ u v₁ v₂, 0 < C.W v₁ v₂ → C.d u + C.d v₁ + C.d v₂ = C.β → ¬ C.isB u →
      0 < C.W h₀ u → ¬ (0 < C.W j₀ v₁ ∧ 0 < C.W j₀ v₂) := fun u v₁ v₂ hv hdu hnb hu ⟨h1, h2⟩ => by
    have hcap := C.capW (j₀, v₁, v₂) ⟨h1, hv, C.symW j₀ v₂ ▸ h2⟩
    dsimp only [slots] at hcap; rw [hj₀] at hcap
    have hge_t : C.t ≤ C.d u := by grind only
    have hle_t : C.d u ≤ C.t := by
      apply Classical.byContradiction; intro hgt
      have hz := C.W_top_vanish hh₀ (show C.t < C.d u by grind only)
      rw [hz] at hu; exact Std.lt_irrefl hu
    exact hnb ⟨Std.le_antisymm hle_t hge_t, h₀, hh₀, hu⟩
  by_cases hx : 0 < C.W h₀ x
  · have hy0 : C.W h₀ y = 0 := by
      apply Classical.byContradiction; intro hne
      have hp : 0 < C.W h₀ y := by have := C.W_nonneg h₀ y; grind only
      have hcap := C.capW (h₀, x, y) ⟨hx, hoccT.1, C.symW h₀ y ▸ hp⟩
      dsimp only [slots] at hcap; rw [hh₀] at hcap; grind only
    have hz0 : C.W h₀ z = 0 := by
      apply Classical.byContradiction; intro hne
      have hp : 0 < C.W h₀ z := by have := C.W_nonneg h₀ z; grind only
      have hcap := C.capW (h₀, z, x) ⟨hp, hoccT.2.2, C.symW h₀ x ▸ hx⟩
      dsimp only [slots] at hcap; rw [hh₀] at hcap; grind only
    have hnf := no_full x y z hoccT.2.1 (by grind only) hnoB.1 hx
    have hsubx := hsub x hb.1
    rw [hy0, hz0]
    by_cases hjy : 0 < C.W j₀ y
    · have hjz : C.W j₀ z = 0 := by have := C.W_nonneg j₀ z; grind only
      rw [hjz]; have := C.W_le_one j₀ y; grind only
    · have hjy0 : C.W j₀ y = 0 := by have := C.W_nonneg j₀ y; grind only
      rw [hjy0]; have := C.W_le_one j₀ z; grind only
  · have hx0 : C.W h₀ x = 0 := by have := C.W_nonneg h₀ x; grind only
    by_cases hy : 0 < C.W h₀ y
    · have hz0 : C.W h₀ z = 0 := by
        apply Classical.byContradiction; intro hne
        have hp : 0 < C.W h₀ z := by have := C.W_nonneg h₀ z; grind only
        have hcap := C.capW (h₀, y, z) ⟨hy, hoccT.2.1, C.symW h₀ z ▸ hp⟩
        dsimp only [slots] at hcap; rw [hh₀] at hcap; grind only
      have hnf := no_full y z x hoccT.2.2 (by grind only) hnoB.2.1 hy
      have hsuby := hsub y hb.2.2.1
      rw [hx0, hz0]
      by_cases hjz : 0 < C.W j₀ z
      · have hjx : C.W j₀ x = 0 := by have := C.W_nonneg j₀ x; grind only
        rw [hjx]; have := C.W_le_one j₀ z; grind only
      · have hjz0 : C.W j₀ z = 0 := by have := C.W_nonneg j₀ z; grind only
        rw [hjz0]; have := C.W_le_one j₀ x; grind only
    · have hy0 : C.W h₀ y = 0 := by have := C.W_nonneg h₀ y; grind only
      by_cases hz : 0 < C.W h₀ z
      · have hnf := no_full z x y hoccT.1 (by grind only) hnoB.2.2 hz
        have hsubz := hsub z hb.2.2.2.2.1
        rw [hx0, hy0]
        by_cases hjx : 0 < C.W j₀ x
        · have hjy : C.W j₀ y = 0 := by have := C.W_nonneg j₀ y; grind only
          rw [hjy]; have := C.W_le_one j₀ x; grind only
        · have hjx0 : C.W j₀ x = 0 := by have := C.W_nonneg j₀ x; grind only
          rw [hjx0]; have := C.W_le_one j₀ y; grind only
      · have hz0 : C.W h₀ z = 0 := by have := C.W_nonneg h₀ z; grind only
        rw [hx0, hy0, hz0]; grind only

end StepKKTMiddleShortContext

/-! ## Section 2: Numerical contract and physical bounds -/

/-- Target numerical contract in physical (unnormalized) units. A field in this
structure is a hypothesis unless a separate theorem supplies it. -/
structure MiddleShortData where
  β : R
  ρ : R
  blk : R
  s : R
  q : R
  D : R
  t : R
  m : R
  b : R
  Q : R
  wM : R
  w_c : R
  δ : R
  P_Q : R
  P_W : R
  Γ_phys : R
  E_phys : R
  Bpay : R
  γ_seen : R
  f_hstar : R

namespace MiddleShortData

def spread2998 (x : MiddleShortData) : Prop :=
  let c := x.ρ - x.β * x.s
  let T := 2 * x.q - 1
  let Z := c - (1 - x.q) * x.D
  let V := (x.q - 3 * x.s) * (x.D - x.ρ) - (3 * x.ρ - x.β) * x.s
  let L := V - (x.D - x.t) * Z
  let a := x.b + x.Q
  let α := x.D - c - x.s
  T * a * posR (a + (x.t - x.m) - 2 * x.s + α) ≤ L

def simple3000 (x : MiddleShortData) : Prop :=
  let A := 1 - x.q
  let V := (x.q - 3 * x.s) * (x.D - x.ρ) - (3 * x.ρ - x.β) * x.s
  let l0 := 3 * x.D - x.β
  0 < l0 ∧ x.q * A * l0 * x.E_phys ≤ (2 * x.q - 1) * A * l0 * x.s + 2 * x.q * x.q * V

def refined3000 (x : MiddleShortData) : Prop :=
  x.β < 3 * x.t →
  let A := 1 - x.q
  let T := 2 * x.q - 1
  let V := (x.q - 3 * x.s) * (x.D - x.ρ) - (3 * x.ρ - x.β) * x.s
  let l0 := 3 * x.D - x.β
  let bad := x.δ + (if x.Q < x.D - (x.ρ - x.β * x.s) - x.s then 0 else x.Q)
  x.q * A * l0 * x.E_phys ≤ T * A * l0 * x.s + x.q * x.q * V + x.q * A * l0 * T * bad

def highRlo (x : MiddleShortData) : Prop :=
  x.β < 3 * x.t →
  let c := x.ρ - x.β * x.s
  let A := 1 - x.q
  let T := 2 * x.q - 1
  let α := x.D - c - x.s
  let eLam := A * (x.D + x.t - 2 * x.ρ) - 2 * (3 / 2 - x.β) * x.s - 2 * x.q * (x.ρ - 1 / 2)
  let Z := c - A * x.D
  let F := x.q - 3 * x.s
  let rlo := (T / A) * (x.b + x.Q + x.b + x.w_c)
  x.Q < α → 0 < T → 2 * A * eLam < T * (x.b + x.Q) → 0 < rlo + Z - F →
  T * x.δ * (rlo + Z - F) ≤ rlo * eLam

def reflectedWing (x : MiddleShortData) : Prop :=
  x.β < 3 * x.t →
  let c := x.ρ - x.β * x.s
  let A := 1 - x.q
  let T := 2 * x.q - 1
  let a := x.b + x.Q
  let α := x.D - c - x.s
  let eπ := (x.D + x.t - 2 * x.ρ) - 2 * (3 / 2 - x.β) * x.s
  let eLam := A * (x.D + x.t - 2 * x.ρ) - 2 * (3 / 2 - x.β) * x.s - 2 * x.q * (x.ρ - 1 / 2)
  let gB := (x.t - c) - 2 * x.s + x.b
  let kmiss := minR x.Q (A * eLam / T)
  let gB2 := gB + (x.Q - kmiss)
  let core := x.b + x.w_c
  let spoke := maxR eπ (α - x.Q)
  let JW1 := x.b * (x.m - c) - a * (α - x.Q) - gB * core
  let JW2 := x.b * (x.m - c) - a * spoke - gB2 * core
  x.Q < α → 0 < T → 2 * A * eLam < T * a → 0 < gB →
  0 ≤ JW2 ∧ JW2 ≤ JW1 ∧
  x.P_W ≤ maxR 1 (2 * x.w_c / core) * JW2 + x.w_c * (A * eLam / T + 3 * x.δ + 2 * x.Q) ∧
  T * posR ((x.D - x.m) * x.w_c - x.P_W) + (T / A) * (x.D - x.t) * core ≤
    (x.q - 3 * x.s) * (x.D - x.ρ) - (3 * x.ρ - x.β) * x.s

def reflectedTail (x : MiddleShortData) : Prop :=
  x.β < 3 * x.t →
  let c := x.ρ - x.β * x.s
  let A := 1 - x.q
  let T := 2 * x.q - 1
  let a := x.b + x.Q
  let α := x.D - c - x.s
  let eπ := (x.D + x.t - 2 * x.ρ) - 2 * (3 / 2 - x.β) * x.s
  let eLam := A * (x.D + x.t - 2 * x.ρ) - 2 * (3 / 2 - x.β) * x.s - 2 * x.q * (x.ρ - 1 / 2)
  let gB := (x.t - c) - 2 * x.s + x.b
  let kmiss := minR x.Q (A * eLam / T)
  let gB2 := gB + (x.Q - kmiss)
  let core := x.b + x.w_c
  let spoke := maxR eπ (α - x.Q)
  let JW2 := x.b * (x.m - c) - a * spoke - gB2 * core
  x.Q < α → 0 < T → 2 * A * eLam < T * a → 0 < gB →
  x.P_W ≤ maxR 1 (2 * x.w_c / core) * JW2 + x.w_c * (A * eLam / T + 3 * x.δ + 2 * x.Q) ∧
  T * posR ((x.D - x.m) * x.w_c - x.P_W) + (T / A) * (x.D - x.t) * core ≤
    (x.q - 3 * x.s) * (x.D - x.ρ) - (3 * x.ρ - x.β) * x.s

def twiceAL (x : MiddleShortData) : Prop :=
  let c := x.ρ - x.β * x.s
  let A := 1 - x.q
  let T := 2 * x.q - 1
  let a := x.b + x.Q
  let α := x.D - c - x.s
  let Z := c - A * x.D
  let V := (x.q - 3 * x.s) * (x.D - x.ρ) - (3 * x.ρ - x.β) * x.s
  let L := V - (x.D - x.t) * Z
  (2 * T * a - x.q * x.E_phys) * (x.t - x.m) - T * a * (2 * x.s - α - a) ≤ 2 * A * L

def upperProbe (x : MiddleShortData) : Prop :=
  let c := x.ρ - x.β * x.s
  let A := 1 - x.q
  let T := 2 * x.q - 1
  let a := x.b + x.Q
  let α := x.D - c - x.s
  let eπ := (x.D + x.t - 2 * x.ρ) - 2 * (3 / 2 - x.β) * x.s
  let eLam := A * (x.D + x.t - 2 * x.ρ) - 2 * (3 / 2 - x.β) * x.s - 2 * x.q * (x.ρ - 1 / 2)
  let Z := c - A * x.D
  let V := (x.q - 3 * x.s) * (x.D - x.ρ) - (3 * x.ρ - x.β) * x.s
  let L := V - (x.D - x.t) * Z
  let kmiss := minR x.Q (A * eLam / T)
  x.Q < α → 0 < T →
  -- (1) Clipped volume cap (`x.s * ((4 + 1/A)*a + T²/(x.q*A)*x.b) ≤ 1`)
  a * (4 + 1 / A) + (T * T / (x.q * A)) * x.b ≤ 1 ∧
  -- (2) Minimizing `HB` probe `x.f_hstar ∈ [0, 1]` with `x.Q * x.f_hstar ≤ C - x.b - e_π`
  0 ≤ x.f_hstar ∧ x.f_hstar ≤ 1 ∧
  x.Q * x.f_hstar ≤ (x.m - c) - x.b - eπ ∧
  -- (3) `x.Bpay` bounds (`e_π + (1 - x.f_hstar)*max(0, x.b - miss) ≤ x.Bpay ≤ min(x.b, C)`)
  let miss := posR (x.b * x.f_hstar + x.Q - α)
  eπ + (1 - x.f_hstar) * posR (x.b - miss) ≤ x.Bpay ∧
  (x.t - c) - a - (if x.β < 3 * x.t then 2 else 3) * x.wM - kmiss ≤ x.Bpay ∧
  x.Bpay ≤ x.b ∧ x.Bpay ≤ x.m - c ∧
  -- (4) `j_budget` & `x.P_Q` bounds
  let j_bud := x.b * ((x.m - c) - x.Bpay) - a * (α - x.Q)
  0 ≤ j_bud ∧
  x.P_Q ≤ (1 + x.Q / a) * j_bud + 3 * x.Q * x.wM ∧
  x.P_Q ≤ a * (2 * x.s - α - a) - x.b * (x.t - x.m) ∧
  T * posR ((x.t - x.m) * x.Q - x.P_Q) ≤ L ∧
  -- (5) `holes`, `x.γ_seen`, joint `V_0`, and `S_phys` bills
  let holes := (x.b / x.q) * (1 - x.f_hstar)
  x.D + a / A + 4 * x.wM + holes ≤ 1 ∧
  0 ≤ x.γ_seen ∧
  x.Γ_phys - A * (1 - x.D - holes) + a ≤ x.γ_seen ∧
  (x.D - x.t) * ((x.q / A) * x.γ_seen + T * (x.b / A + 2 * x.Q)) + T * posR ((x.t - x.m) * x.Q - x.P_Q) +
    (if x.β < 3 * x.t ∧ 2 * A * eLam < T * a ∧ 0 < (x.t - c) - 2 * x.s + x.b then
      T * posR ((x.D - x.m) * x.w_c - x.P_W) + (T / A) * (x.D - x.t) * x.w_c else 0) ≤ V ∧
  (x.D - x.t) * x.γ_seen + ((x.t - x.m) / 2) * posR (x.E_phys - (T / x.q) * x.b - 3 * T * x.wM) -
    (T / (2 * x.q)) * x.P_Q ≤ A * (x.D - x.ρ) + (x.D - x.m) * x.E_phys - 3 * x.s * (x.D - x.ρ) - (3 * x.ρ - x.β) * x.s

def allTopsOrJump (x : MiddleShortData) : Prop :=
  let c := x.ρ - x.β * x.s
  let A := 1 - x.q
  let T := 2 * x.q - 1
  let a := x.b + x.Q
  let α := x.D - c - x.s
  let eπ := (x.D + x.t - 2 * x.ρ) - 2 * (3 / 2 - x.β) * x.s
  (x.E_phys ≤ T * (3 * x.s - a) - (T * T / x.q) * x.b ∧ x.D + a / A + 4 * x.wM ≤ 1) ∨
  (0 < eπ → α + 2 * x.b ≤ a)

end MiddleShortData

/-- Only the presently unproved numerical obligations. The two reflected budget comparisons are not hypotheses. -/
structure MiddleShortRemaining (x : MiddleShortData) : Prop where
  h2998_spread : x.spread2998
  hhigh_3000_refined : x.refined3000
  hhigh_rlo : x.highRlo
  reflectedTail : x.reflectedTail
  h2AL_bill : x.twiceAL
  hupper2_probe : x.upperProbe
  halltop_or_jump : x.allTopsOrJump

structure MiddleShort3006Inputs extends MiddleShortData where
  -- Basic structural identities & bounds
  hρ : 1 / 2 ≤ ρ
  hblk : 0 ≤ blk
  hβ_lt : β < 3 / 2
  hs : 0 < s
  hq : 1 / 2 ≤ q ∧ q < 1
  hD_le : D ≤ 1
  hord : m < t ∧ t < D
  hDtm : D + t + m = β
  hb_pos : 0 < b
  hQ_nn : 0 ≤ Q
  hwM_nn : 0 ≤ wM
  hw_c_nn : 0 ≤ w_c
  hδ_nn : 0 ≤ δ
  hP_Q_nn : 0 ≤ P_Q
  hP_W_nn : 0 ≤ P_W
  hmass : b + Q + wM = s
  hw_part : w_c + δ = wM
  -- Star-law identities (`Γ_phys`, `E_phys`)
  hΓ_eq : Γ_phys = (ρ - β * s) - q * m + blk
  hE_eq : E_phys = Γ_phys + 3 * s - (1 - q)
  hΓ_nn : 0 ≤ Γ_phys
  hE_nn : 0 ≤ E_phys
  -- Core positivity & anchor bills
  heLam_nn : 0 ≤ (1 - q) * (D + t - 2 * ρ) - 2 * (3 / 2 - β) * s - 2 * q * (ρ - 1 / 2)
  he_π_le_b : (D + t - 2 * ρ) - 2 * (3 / 2 - β) * s ≤ b
  he_π_le_C : (D + t - 2 * ρ) - 2 * (3 / 2 - β) * s ≤ m - (ρ - β * s)
  hZ_nn : 0 ≤ (ρ - β * s) - (1 - q) * D
  hV_nn : 0 ≤ (q - 3 * s) * (D - ρ) - (3 * ρ - β) * s
  hF_nn : 0 ≤ q - 3 * s
  hqΓ_le_AF : q * Γ_phys ≤ (1 - q) * (q - 3 * s)
  -- Bottom-row quadratic budget: `b*(C - b) ≥ e_π*(... )` and `a ≥ ...`
  hC_ge_b : b ≤ m - (ρ - β * s)
  -- Non-high / high `b`-split on `Q` and `a`:
  -- Always `b*C_phys ≥ a*max(0, α - Q) + b*e_π`
  hL_pi_total :
    let c := ρ - β * s
    let α := D - c - s
    let eπ := (D + t - 2 * ρ) - 2 * (3 / 2 - β) * s
    (b + Q) * posR (α - Q) + b * eπ ≤ b * (m - c)
  -- `Γ` moment bill:
  h2996_gamma :
    let A := 1 - q
    let dg := D + t - 2 * ρ
    let dx := D - ρ
    let uρ := 3 * ρ - β
    A * (uρ + dg) - s * (2 * uρ + 3 * dg) ≤ Γ_phys * (uρ + dg + dx)
  -- `L := V_0 - (D - t)*Z_phys ≥ 0`
  hL_nonneg :
    let c := ρ - β * s
    let Z := c - (1 - q) * D
    let V := (q - 3 * s) * (D - ρ) - (3 * ρ - β) * s
    (D - t) * Z ≤ V
  -- 2998 all-top spread: `T * a * max(0, a + (t - m) - 2*s + α) ≤ L`
  h2998_spread : toMiddleShortData.spread2998
  -- 3000 simple excess bound: `E_phys ≤ (2q-1)/q * s + 2*q*V / (A*(3D - β))`
  h3000_simple : toMiddleShortData.simple3000
  -- High-branch (`β < 3*t`): `fB, fH, cash, bad`, refined 3000 `E`, `rlo`, AND line-238 reflected wing spread `P_W` + `V_0` deficit!
  hhigh_cash :
    β < 3 * t →
    let c := ρ - β * s
    let eπ := (D + t - 2 * ρ) - 2 * (3 / 2 - β) * s
    let α := D - c - s
    let gB := (t - c) - 2 * s + b
    let fB := maxR (maxR 0 gB) eπ
    let fH := maxR 0 (if Q < α then maxR (α - Q) eπ else α - Q)
    b * δ + fB * w_c + Q * fH ≤ b * ((m - c) - b - eπ)
  hhigh_3000_refined : toMiddleShortData.refined3000
  hhigh_rlo : toMiddleShortData.highRlo
  /-- Line 238: reflected-wing spread and deficit. -/
  hhigh_reflected_wing : toMiddleShortData.reflectedWing
  -- `2*A*L` bill (line 244 of `3006-lower-strip-v2.py`)
  h2AL_bill : toMiddleShortData.twiceAL
  -- `upper = 2` minimizing `HB` probe (`root, miss, Bpay, j, pq, wing, holes, γ_seen, joint V_0, S_phys`)
  hupper2_probe : toMiddleShortData.upperProbe
  -- Line-291 all-top-cheap disjunction: either all tops have `p ≤ A` (giving BOTH `E_phys ≤ alltop_max`
  -- AND `D + a/A + 4*wM ≤ 1`), OR some top has `p > A` (forcing `a ≥ α + 2*b` whenever `0 < e_π`).
  halltop_or_jump : toMiddleShortData.allTopsOrJump

namespace StepKKTMiddleShortContext

variable {K : Nat} (C : StepKKTMiddleShortContext K)

/-! ### Finite-sum derivations -/

/-- Exact wing-spread `P_Q` and `P_W`. -/
noncomputable def qWingDiff (τ : Triple K) : R :=
  @ite _ (C.isH τ.1) (Classical.propDecidable _) (absR (C.d τ.2.1 - C.d τ.2.2))
    (@ite _ (C.isH τ.2.1) (Classical.propDecidable _) (absR (C.d τ.2.2 - C.d τ.1))
      (absR (C.d τ.1 - C.d τ.2.1)))

noncomputable def wWingDiff (τ : Triple K) : R :=
  @ite _ (C.isB τ.1) (Classical.propDecidable _) (absR (C.d τ.2.1 - C.d τ.2.2))
    (@ite _ (C.isB τ.2.1) (Classical.propDecidable _) (absR (C.d τ.2.2 - C.d τ.1))
      (absR (C.d τ.1 - C.d τ.2.1)))

noncomputable def P_Q : R := tripleIntegral C.wt (fun τ => C.indT C.isQ τ * C.qWingDiff τ)
noncomputable def P_W : R := tripleIntegral C.wt (fun τ => C.indT C.isW_cen τ * C.wWingDiff τ)

theorem P_Q_nonneg : 0 ≤ C.P_Q :=
  ti_nonneg C.wt_nonneg fun τ _ =>
    OrderedRing.mul_nonneg (by unfold indT; split <;> grind only)
      (by unfold qWingDiff; split
          · exact absR_nonneg _
          · split <;> exact absR_nonneg _)

theorem P_W_nonneg : 0 ≤ C.P_W :=
  ti_nonneg C.wt_nonneg fun τ _ =>
    OrderedRing.mul_nonneg (by unfold indT; split <;> grind only)
      (by unfold wWingDiff; split
          · exact absR_nonneg _
          · split <;> exact absR_nonneg _)

theorem D_le_one : C.D ≤ 1 := by
  obtain ⟨h, hh⟩ := C.hD_attained
  rw [← hh]; unfold degree
  have := mean_mono_fn C.μ_nonneg (f := C.W h) (g := fun _ => (1 : R)) (fun j => C.W_le_one h j)
  rwa [mean_const_fn C.μ C.one] at this

/-- Total `L_π` budget: `(b + Q)*posR(α - Q) + b*e_π ≤ b*C_phys` and `b ≤ C_phys`, `e_π ≤ C_phys`. -/
theorem L_pi_total_bound :
    C.a * posR (C.α_phys - C.Q) + C.b * C.e_π ≤ C.b * C.C_phys := by
  rw [← C.mean_pi_L_pi]
  have h1 : mean C.μ (fun i => C.p i * (C.indV C.isH i * posR (C.α_phys - C.Q) +
      C.indV C.isB i * C.e_π)) ≤ mean C.μ (fun i => C.p i * C.L_pi i) := by
    refine mean_mono_fn C.μ_nonneg fun i => OrderedRing.mul_le_mul_of_nonneg_left ?_ (C.p_nonneg i)
    by_cases hH : C.isH i
    · have hnoB : ¬ C.isB i := fun hB => by
        have := hB.1; unfold isH at hH; have := C.t_lt_D; grind only
      unfold indV; simp only [hH, hnoB, ite_true, ite_false, Semiring.one_mul, Semiring.zero_mul]
      have hge := C.top_L_pi_ge_alpha_sub_Q hH
      have hnn := C.L_pi_nonneg i
      unfold posR; split <;> grind only
    · by_cases hB : C.isB i
      · unfold indV; simp only [hH, hB, ite_true, ite_false, Semiring.one_mul, Semiring.zero_mul]
        obtain ⟨h₀, hh₀, hocc⟩ := hB.2
        have := C.HB_L_pi_right_ge hh₀ hB.1 hocc; grind only
      · unfold indV; simp only [hH, hB, ite_false, Semiring.zero_mul]
        have := C.L_pi_nonneg i; grind only
  have hB_ge : C.b ≤ mean C.μ (fun i => C.p i * C.indV C.isB i) := by
    rw [C.pi_integral]; unfold b
    refine ti_mono C.wt_nonneg fun ⟨i, j, k⟩ hwt => ?_
    by_cases hu : C.isU (i, j, k)
    · unfold indT; simp only [hu, ite_true]
      rcases C.isU_slots hwt hu with ⟨_, ⟨_, hB⟩ | ⟨hB, _⟩⟩ | ⟨_, ⟨_, hB⟩ | ⟨hB, _⟩⟩ | ⟨_, ⟨_, hB⟩ | ⟨hB, _⟩⟩
      all_goals unfold slots indV; simp [hB]; split <;> split <;> grind only
    · unfold indT; simp only [hu, ite_false]
      unfold slots indV; split <;> split <;> split <;> grind only
  have hlhs : C.a * posR (C.α_phys - C.Q) + C.b * C.e_π ≤
      mean C.μ (fun i => C.p i * (C.indV C.isH i * posR (C.α_phys - C.Q) + C.indV C.isB i * C.e_π)) := by
    rw [mean_congr_fn C.μ (g := fun i => posR (C.α_phys - C.Q) * (C.p i * C.indV C.isH i) +
        C.e_π * (C.p i * C.indV C.isB i)) (fun _ => by grind only),
      mean_add_fn, mean_scale_fn, mean_scale_fn, C.pi_H_eq]
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hB_ge C.e_π_nonneg
    grind only
  exact Std.le_trans hlhs h1

theorem e_π_le_C_phys : C.e_π ≤ C.C_phys := by
  have h1 := C.L_pi_total_bound
  have h2 : 0 ≤ C.a * posR (C.α_phys - C.Q) := OrderedRing.mul_nonneg C.a_nonneg (posR_nonneg _)
  have hb : 0 < C.b := C.b_pos
  have hle : C.b * C.e_π ≤ C.b * C.C_phys := by grind only
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb))
  have hc : C.b⁻¹ * (C.b * C.e_π) = C.e_π := by rw [← Semiring.mul_assoc, Field.inv_mul_cancel (by grind only), Semiring.one_mul]
  have hc2 : C.b⁻¹ * (C.b * C.C_phys) = C.C_phys := by rw [← Semiring.mul_assoc, Field.inv_mul_cancel (by grind only), Semiring.one_mul]
  rw [hc, hc2] at hm; exact hm

/-- Integrate a lower bound for each occupied top/bridge pair, a top floor on
`Q`, and an active bridge floor on centered `W`. Unused slots have nonnegative cost. -/
theorem spoke_payments {S H B : R}
    (pair : ∀ h j, C.isH h → C.isB j → 0 < C.W h j → S ≤ C.L_pi h + C.L_pi j)
    (top : ∀ h, C.isH h → H ≤ C.L_pi h) (bridge : ∀ j, C.isB j → B ≤ C.L_pi j) :
    C.b*S + C.Q*H + C.w_c*B ≤ C.b*C.C_phys := by
  have pay : tripleIntegral C.wt (fun τ =>
      S*C.indT C.isU τ + H*C.indT C.isQ τ + B*C.indT C.isW_cen τ) ≤
      tripleIntegral C.wt (fun τ => slots τ C.L_pi) := by
    refine ti_mono C.wt_nonneg fun ⟨x,y,z⟩ hw => ?_
    have px := C.L_pi_nonneg x; have py := C.L_pi_nonneg y; have pz := C.L_pi_nonneg z
    dsimp only [slots]
    by_cases hu : C.isU (x,y,z)
    · have nq : ¬ C.isQ (x,y,z) := fun h => h.1 hu
      have nc : ¬ C.isW_cen (x,y,z) := fun h => h.1.1 hu
      simp only [indT, hu, nq, nc, ite_true, ite_false, Semiring.mul_one, Semiring.mul_zero]
      have occ := C.wt_pos_occ hw
      rcases C.isU_slots hw hu with ⟨_, ⟨hH,hB⟩ | ⟨hB,hH⟩⟩ |
        ⟨_, ⟨hH,hB⟩ | ⟨hB,hH⟩⟩ | ⟨_, ⟨hH,hB⟩ | ⟨hB,hH⟩⟩
      all_goals
        have p := pair _ _ hH hB (by
          first
          | exact occ.1
          | exact occ.2.1
          | exact occ.2.2
          | exact C.symW x y ▸ occ.1
          | exact C.symW y z ▸ occ.2.1
          | exact C.symW z x ▸ occ.2.2)
        grind only
    · by_cases hq : C.isQ (x,y,z)
      · have nc : ¬ C.isW_cen (x,y,z) := fun h => h.1.2 hq
        simp only [indT, hu, hq, nc, ite_true, ite_false, Semiring.mul_one, Semiring.mul_zero]
        rcases hq.2 with hx | hy | hz
        · have := top _ hx; grind only
        · have := top _ hy; grind only
        · have := top _ hz; grind only
      · by_cases hc : C.isW_cen (x,y,z)
        · simp only [indT, hu, hq, hc, ite_true, ite_false, Semiring.mul_one, Semiring.mul_zero]
          rcases hc.2 with hx | hy | hz
          · have := bridge _ hx; grind only
          · have := bridge _ hy; grind only
          · have := bridge _ hz; grind only
        · simp only [indT, hu, hq, hc, ite_false, Semiring.mul_zero]; grind only
  rw [ti_add,ti_add,ti_scale,ti_scale,ti_scale,← C.pi_integral,C.mean_pi_L_pi] at pay
  change S*C.b + H*C.Q + B*C.w_c ≤ C.b*C.C_phys at pay
  grind only

theorem b_add_e_pi_le_C_phys : C.b + C.e_π ≤ C.C_phys := by
  have pay := C.spoke_payments (S := C.b+C.e_π) (H := 0) (B := 0)
    (fun _ _ hh hj edge => C.HB_L_pi_sum_ge hh hj.1 edge)
    (fun i _ => C.L_pi_nonneg i) (fun i _ => C.L_pi_nonneg i)
  apply Std.not_lt.mp; intro opp
  have := OrderedRing.mul_lt_mul_of_pos_left opp C.b_pos; grind only

theorem b_le_C_phys : C.b ≤ C.C_phys := by
  have := C.b_add_e_pi_le_C_phys; have := C.e_π_nonneg; grind only

/-- In the high branch, uncentered triples pay an additional unit of
nonbottom deficit. The bottom part of the same probe is exactly its two spokes. -/
theorem high_HB_spoke_floor (high : C.β < 3*C.t) {h j : Fin K}
    (hh : C.isH h) (hj : C.d j=C.t) (edge : 0<C.W h j) :
    C.b+C.e_π+C.δ ≤ C.L_pi h+C.L_pi j := by
  let xi (v : Fin K) := 1-C.W h v-C.W j v
  let off (v : Fin K) := (1-C.indV C.isL v)*xi v
  have offnn (v) : 0 ≤ off v := by
    by_cases hv : C.isL v
    · simp only [off,indV,hv,ite_true]; grind only
    · have gt : C.m<C.d v := by have := C.hm_le v; change ¬ C.d v=C.m at hv; grind only
      have := C.HB_probe_non_bottom_le_one hh hj edge gt
      simp only [off,indV,hv,ite_false,xi]; grind only
  have pay : C.δ ≤ mean C.μ (fun i => C.p i*off i) := by
    rw [C.pi_integral]; unfold δ
    refine ti_mono C.wt_nonneg fun ⟨x,y,z⟩ hw => ?_
    by_cases unc : C.isW_unc (x,y,z)
    · have nu : ¬C.isU (x,y,z) := unc.1.1
      have lx : ¬ C.isL x := fun a => nu (.inl a)
      have ly : ¬ C.isL y := fun a => nu (.inr (.inl a))
      have lz : ¬ C.isL z := fun a => nu (.inr (.inr a))
      have ones := C.uncentered_probe_xi_ge_one high hh hj edge hw unc
      dsimp only [slots] at ones
      simp only [indT,unc,ite_true,slots,off,indV,lx,ly,lz,ite_false,xi]; grind only
    · simp only [indT,unc,ite_false,slots]
      have := offnn x; have := offnn y; have := offnn z; grind only
  have on : mean C.μ (fun v => C.p v*C.indV C.isL v*xi v)=C.b-C.L_pi h-C.L_pi j := by
    rw [mean_congr_fn C.μ (g := fun v => C.p v*C.indV C.isL v -
        C.p v*C.indV C.isL v*C.W h v - C.p v*C.indV C.isL v*C.W j v)
      (fun _ => by dsimp only [xi]; grind only),mean_sub_fn,mean_sub_fn,C.pi_L_eq]
    rfl
  have whole := C.HB_probe_pi_mean h j hh hj
  have split := mean_add_fn C.μ (fun v => C.p v*C.indV C.isL v*xi v) (fun v => C.p v*off v)
  have he : (fun v => C.p v*C.indV C.isL v*xi v+C.p v*off v) = fun v => C.p v*xi v :=
    funext fun _ => by dsimp only [off]; grind only
  rw [he,on] at split
  change mean C.μ (fun v => C.p v*xi v) = -C.e_π at whole
  grind only

def topFloor : R := maxR 0 (if C.Q < C.α_phys then maxR (C.α_phys-C.Q) C.e_π else C.α_phys-C.Q)
def bridgeFloor : R := maxR (maxR 0 C.gB_phys) C.e_π

theorem high_cash (high : C.β < 3*C.t) :
    C.b*C.δ + C.bridgeFloor*C.w_c+C.Q*C.topFloor ≤ C.b*(C.C_phys-C.b-C.e_π) := by
  have top (v) (hh : C.isH v) : C.topFloor ≤ C.L_pi v := by
    unfold topFloor; apply maxR_le (C.L_pi_nonneg v)
    split
    · next q => exact maxR_le (C.top_L_pi_ge_alpha_sub_Q hh) (C.top_L_pi_ge_e_pi_of_Q_lt_alpha q hh)
    · exact C.top_L_pi_ge_alpha_sub_Q hh
  have bridge (v) (hb : C.isB v) : C.bridgeFloor ≤ C.L_pi v := by
    obtain ⟨h,hh,edge⟩ := hb.2
    exact maxR_le (maxR_le (C.L_pi_nonneg v) (C.bridge_L_pi_ge_gB high hb.1))
      (C.HB_L_pi_right_ge hh hb.1 edge)
  have := C.spoke_payments (fun _ _ hh hj edge => C.high_HB_spoke_floor high hh hj.1 edge) top bridge
  grind only

/-- A top row can see only degrees at most `t`, so its `(q-p)` payment
costs at least `D-t` per unit of mass in the global moment. -/
theorem L_nonneg : (C.D-C.t)*C.Z_phys ≤ C.V_0 := by
  obtain ⟨h,hh⟩ := C.hD_attained
  change C.d h=C.D at hh
  have row := C.lambda_row h
  change mean C.μ (fun i => C.W h i*(C.q-C.p i)) = C.c-C.A*C.d h at row
  rw [hh] at row
  unfold Z_phys V_0
  rw [← row,← mean_scale_fn]
  refine mean_mono_fn C.μ_nonneg fun i => ?_
  have bound : (C.D-C.t)*C.W h i ≤ C.D-C.d i := by
    by_cases high : C.t<C.d i
    · rw [C.W_top_vanish hh high]; have := C.hD_ge i; grind only
    · have ht := C.t_lt_D
      have := OrderedRing.mul_le_mul_of_nonneg_left (C.W_le_one h i) (show 0≤C.D-C.t by grind only)
      grind only
  have := OrderedRing.mul_le_mul_of_nonneg_right bound (show 0≤C.q-C.p i by have := C.hp_le i; grind only)
  grind only


/-- Exact `Γ` moment bill:
`A*(u_ρ + dg) - s*(2*u_ρ + 3*dg) ≤ Γ_phys * (D - m)`. -/
theorem gamma_2996_bill :
    C.A * (C.uρ + C.dg) - C.s * (2 * C.uρ + 3 * C.dg) ≤
      C.Γ_phys * (C.uρ + C.dg + C.dx) := by
  have hDm : C.D - C.m = C.uρ + C.dg + C.dx := by unfold uρ dg dx t; grind only
  have hid : mean C.μ (fun i => (C.A - C.p i) * (C.d i - C.m)) =
      C.A * (C.uρ + C.dg) - C.s * (2 * C.uρ + 3 * C.dg) := by
    have h1 : (fun i => (C.A - C.p i) * (C.d i - C.m)) =
        fun i => (C.A * C.d i - C.A * C.m) - (C.p i * C.d i - C.m * C.p i) := funext fun _ => by grind only
    rw [h1, mean_sub_fn, mean_sub_fn, mean_sub_fn, mean_scale_fn, mean_const_fn C.μ C.one,
      mean_scale_fn, C.mean_p_eq, C.mean_pd_eq]
    change C.A * C.ρ - C.A * C.m - (C.β * C.s - C.m * (3 * C.s)) = _
    unfold uρ dg t; grind only
  have hle : mean C.μ (fun i => (C.A - C.p i) * (C.d i - C.m)) ≤ C.Γ_phys * (C.D - C.m) := by
    unfold Γ_phys
    rw [show mean C.μ (fun i => posR (C.A - C.p i)) * (C.D - C.m) =
      mean C.μ (fun i => (C.D - C.m) * posR (C.A - C.p i)) by rw [mean_scale_fn]; grind only]
    refine mean_mono_fn C.μ_nonneg fun i => ?_
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right (posR_ge_self (C.A - C.p i))
      (show 0 ≤ C.d i - C.m by have := C.hm_le i; grind only)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left
      (show C.d i - C.m ≤ C.D - C.m by have := C.hD_ge i; grind only) (posR_nonneg (C.A - C.p i))
    grind only
  rw [← hDm, ← hid]
  exact hle

/-- For a fixed active bridge, a top-only triple pays at most one slot plus
its missing top edge. The global paid top miss is measured on the same row. -/
theorem bridge_floor_with_missed_top (high : C.β<3*C.t) {j : Fin K} (hj : C.isB j) :
    C.gB_phys+C.Q ≤ C.L_pi j + mean C.μ (fun v => C.indV C.isH v*C.p v*(1-C.W j v)) := by
  let low (v : Fin K) := C.indV C.isL v*C.W j v
  let miss (v : Fin K) := C.indV C.isH v*(1-C.W j v)
  have ln (v) : 0≤low v := OrderedRing.mul_nonneg (by unfold indV; split <;> grind only) (C.W_nonneg j v)
  have mn (v) : 0≤miss v := OrderedRing.mul_nonneg (by unfold indV; split <;> grind only)
    (by have := C.W_le_one j v; grind only)
  have pay : tripleIntegral C.wt (fun τ => slots τ (C.W j)) ≤ tripleIntegral C.wt
      (fun τ => ((C.indT C.isU τ+C.indT C.isQ τ)+2*C.indT C.isW τ)+slots τ low+slots τ miss) := by
    refine ti_mono C.wt_nonneg fun ⟨x,y,z⟩ hw => ?_
    have lnn : 0≤slots (x,y,z) low := by
      dsimp only [slots]; have := ln x; have := ln y; have := ln z; grind only
    have mnn : 0≤slots (x,y,z) miss := by
      dsimp only [slots]; have := mn x; have := mn y; have := mn z; grind only
    by_cases hu : C.isU (x,y,z)
    · have nq : ¬ C.isQ (x,y,z) := fun h => h.1 hu
      have nw : ¬ C.isW (x,y,z) := fun h => h.1 hu
      have step := C.bridge_slot_U_le hj.1 hw hu
      change slots (x,y,z) (C.W j) ≤ 1+slots (x,y,z) low at step
      simp only [indT,hu,nq,nw,ite_true,ite_false]; grind only
    · by_cases hq : C.isQ (x,y,z)
      · have nw : ¬ C.isW (x,y,z) := fun h => h.2 hq
        have step := C.bridge_slot_Q_le_miss hj.1 hw hq
        change slots (x,y,z) (C.W j) ≤ 1+slots (x,y,z) miss at step
        simp only [indT,hu,hq,nw,ite_true,ite_false]; grind only
      · have wh : C.isW (x,y,z) := ⟨hu,hq⟩
        have step := C.bridge_slot_W_le_two high hj.1 hw
        simp only [indT,hu,hq,wh,ite_true,ite_false]; grind only
  rw [ti_add,ti_add,ti_add,ti_add,ti_scale,← C.pi_integral,← C.pi_integral,← C.pi_integral] at pay
  have row : mean C.μ (fun v => C.p v*C.W j v)=C.t-C.c := by
    rw [mean_congr_fn C.μ (g := fun v => C.W j v*C.p v) (fun _ => by grind only),C.paid_row j,hj.1]
  have lp : mean C.μ (fun v => C.p v*low v)=C.L_pi j :=
    mean_congr_fn C.μ (fun _ => by dsimp only [low]; grind only)
  have mp : mean C.μ (fun v => C.p v*miss v)=mean C.μ (fun v => C.indV C.isH v*C.p v*(1-C.W j v)) :=
    mean_congr_fn C.μ (fun _ => by dsimp only [miss]; grind only)
  rw [row,lp,mp] at pay
  change C.t-C.c ≤ C.b+C.Q+2*C.wM+C.L_pi j+_ at pay
  rw [C.gB_phys_eq]; have := C.mass_partition; grind only

def missedCap : R := minR C.Q (C.A*C.eLam/C.T)
def reflectedSpoke : R := maxR C.e_π (C.α_phys-C.Q)
def reflectedBridge : R := C.gB_phys+(C.Q-C.missedCap)

/-- First two reflected-wing inequalities: the strengthened cost is within
the budget and is never smaller than the original cost. -/
theorem reflected_budget (high : C.β<3*C.t) (qa : C.Q<C.α_phys) (Tpos : 0<C.T) :
    C.a*C.reflectedSpoke+C.reflectedBridge*(C.b+C.w_c) ≤ C.b*C.C_phys ∧
    C.a*(C.α_phys-C.Q)+C.gB_phys*(C.b+C.w_c) ≤ C.a*C.reflectedSpoke+C.reflectedBridge*(C.b+C.w_c) := by
  have top (v) (hv : C.isH v) : C.reflectedSpoke ≤ C.L_pi v :=
    maxR_le (C.top_L_pi_ge_e_pi_of_Q_lt_alpha qa hv) (C.top_L_pi_ge_alpha_sub_Q hv)
  have bridge (j) (hj : C.isB j) : C.reflectedBridge ≤ C.L_pi j := by
    have base := C.bridge_L_pi_ge_gB high hj.1
    have add := C.bridge_floor_with_missed_top high hj
    have m := C.bridge_miss_pi_H_le qa hj
    have div : mean C.μ (fun v => C.indV C.isH v*C.p v*(1-C.W j v)) ≤ C.A*C.eLam/C.T :=
      (le_div_iff Tpos).mpr (by grind only)
    unfold reflectedBridge missedCap minR; split <;> grind only
  constructor
  · have pay := C.spoke_payments (S := C.reflectedSpoke+C.reflectedBridge)
      (fun h j hh hj _ => by have := top h hh; have := bridge j hj; grind only) top bridge
    unfold a; grind only
  · have top' := OrderedRing.mul_le_mul_of_nonneg_left (maxR_ge_right C.e_π (C.α_phys-C.Q)) C.a_nonneg
    have cap : C.missedCap ≤ C.Q := minR_le_left _ _
    have floor : C.gB_phys ≤ C.reflectedBridge := by unfold reflectedBridge; grind only
    have base := OrderedRing.mul_le_mul_of_nonneg_right floor (show 0≤C.b+C.w_c by
      have := C.b_nonneg; have := C.w_c_nonneg; grind only)
    change C.a*(C.α_phys-C.Q) ≤ C.a*C.reflectedSpoke at top'
    grind only

/-- No half-density finite KKT witness can have all eight specified scalar
coordinates. The centered/uncentered split is *not* fixed in this statement. -/
theorem excludes_3226 (half : C.ρ=1/2) (score : C.β=73/50) (price₀ : C.q=35/52)
    (mass : C.s=42245/368316) (bottom : C.b=3479/51942) (wing : C.Q=491867/5672066400)
    (top : C.D=20833403/40514760) (bridge : C.t=20818493/40514760)
    (minimum : C.m=152969/354150) : False := by
  have hi : C.β<3*C.t := by rw [score,bridge]; grind only
  have qa : C.Q<C.α_phys := by unfold α_phys c; rw [wing,top,half,score,mass]; grind only
  have tp : 0<C.T := by unfold T; rw [price₀]; grind only
  have cash := C.high_cash hi
  have pay := (C.reflected_budget hi qa tp).1
  have part := C.mass_partition
  have wc := C.w_partition
  unfold bridgeFloor topFloor at cash
  rw [ite_eq_left qa] at cash
  unfold reflectedSpoke reflectedBridge missedCap a at pay
  rw [C.gB_phys_eq] at cash pay
  unfold α_phys C_phys e_π c dg u at cash pay
  unfold eLam A T dg u η at pay
  rw [bottom,wing,score,mass,top,bridge,minimum,half] at cash
  rw [bottom,wing,score,mass,top,bridge,minimum,half,price₀] at pay
  rw [bottom,wing,mass] at part
  unfold maxR at cash
  unfold minR maxR at pay
  repeat' split at cash
  all_goals repeat' split at pay
  all_goals grind only

/-- The two paid slot tests used in the simple excess bound. At zero price
the marginal pays nothing; its omitted degree deficit is nonnegative. -/
private def excessRatio (i : Fin K) := posR (C.p i-C.A)/C.p i
private def gapRatio (i : Fin K) := (C.q-C.p i)/C.p i
private def gapCost (i : Fin K) := C.gapRatio i*(C.D-C.d i)

private theorem price_cancels {y z : R} (p : 0<z) : z*(y/z)=y := by
  calc z*(y/z)=(y/z)*z := by grind only
       _=y := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt p))

private theorem price_gap_nonneg {z : Fin K} (p : 0<C.p z) : 0≤C.gapRatio z :=
  div_nonneg (by have := C.hp_le z; grind only) p

private theorem gap_at_highest {z y : Fin K} (zp : 0<C.p z) (yp : 0<C.p y) (le : C.p y≤C.p z) :
    C.gapRatio z ≤ C.gapRatio y := by
  apply (le_div_iff yp).mpr
  have h := OrderedRing.mul_le_mul_of_nonneg_left le (C.price_gap_nonneg zp)
  have eq : C.p z*C.gapRatio z=C.q-C.p z := price_cancels zp
  grind only

private theorem adjacent_excess {z y : Fin K} (zp : 0<C.p z) (yp : 0<C.p y)
    (sign : C.p z+C.p y≤1) : C.A*C.excessRatio y≤ C.q*C.gapRatio z := by
  have rg := C.price_gap_nonneg zp
  have cash := OrderedRing.mul_le_mul_of_nonneg_right (C.hp_le z) rg
  have stop : C.p z*C.gapRatio z=C.q-C.p z := price_cancels zp
  by_cases small : C.p y≤C.A
  · have zero : C.excessRatio y=0 := by
      unfold excessRatio; rw [posR_of_nonpos (by grind only),Field.div_eq_mul_inv,Semiring.zero_mul]
    rw [zero]; have := OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) rg; grind only
  · have yge : C.A≤C.p y := by grind only
    have gn : 0≤C.excessRatio y := div_nonneg (posR_nonneg _) yp
    have paid : C.p y*C.excessRatio y=C.p y-C.A := by
      unfold excessRatio; rw [price_cancels yp,posR_of_nonneg (by grind only)]
    have h := OrderedRing.mul_le_mul_of_nonneg_right yge gn
    have aa : C.A=1-C.q := rfl
    grind only

private theorem highest_triangle {z y k : Fin K} (zp : 0<C.p z) (yp : 0<C.p y) (kp : 0<C.p k)
    (zy : C.p y≤C.p z) (zk : C.p k≤C.p z)
    (sy : C.p z+C.p y≤1) (sk : C.p z+C.p k≤1) (sum : C.d z+C.d y+C.d k=C.β) :
    let l := 3*C.D-C.β
    C.q*C.A*l*(C.excessRatio z+C.excessRatio y+C.excessRatio k) ≤
      C.T*C.A*l+2*C.q*C.q*(C.gapCost z+C.gapCost y+C.gapCost k) := by
  let l := 3*C.D-C.β
  have ln : 0≤l := by dsimp [l]; have := C.Dtm_eq_β; have := C.m_lt_t; have := C.t_lt_D; grind only
  have ey := C.adjacent_excess zp yp sy
  have ek := C.adjacent_excess zp kp sk
  have ez := (le_div_iff C.q_pos).mp (G_le_T_div_q C.hq_bounds.1 C.hq_bounds.2 zp (C.hp_le z))
  change C.excessRatio z * C.q ≤ C.T at ez
  have dy := OrderedRing.mul_le_mul_of_nonneg_right (C.gap_at_highest zp yp zy)
    (show 0≤C.D-C.d y by have := C.hD_ge y; grind only)
  have dk := OrderedRing.mul_le_mul_of_nonneg_right (C.gap_at_highest zp kp zk)
    (show 0≤C.D-C.d k by have := C.hD_ge k; grind only)
  have eq : C.gapRatio z*l=C.gapRatio z*(C.D-C.d z)+C.gapRatio z*(C.D-C.d y)+C.gapRatio z*(C.D-C.d k) := by
    dsimp only [l]; rw [← sum]; grind only
  have floor : C.gapRatio z*l≤C.gapCost z+C.gapCost y+C.gapCost k := by unfold gapCost; grind only
  have qn := Std.le_of_lt C.q_pos
  have an := Std.le_of_lt C.A_pos
  have top := OrderedRing.mul_le_mul_of_nonneg_right ez (OrderedRing.mul_nonneg an ln)
  have wings := OrderedRing.mul_le_mul_of_nonneg_right (show C.A*(C.excessRatio y+C.excessRatio k) ≤
    2*C.q*C.gapRatio z by grind only) (OrderedRing.mul_nonneg qn ln)
  have q2 := OrderedRing.mul_nonneg qn qn
  have budget := OrderedRing.mul_le_mul_of_nonneg_left floor (show 0≤2*C.q*C.q by grind only)
  change C.q*C.A*l*(C.excessRatio z+C.excessRatio y+C.excessRatio k) ≤
    C.T*C.A*l+2*C.q*C.q*(C.gapCost z+C.gapCost y+C.gapCost k)
  grind only

theorem simple_3000 :
    let l := 3*C.D-C.β
    0<l ∧ C.q*C.A*l*C.E_phys ≤ C.T*C.A*l*C.s+2*C.q*C.q*C.V_0 := by
  let l := 3*C.D-C.β
  refine ⟨by have := C.Dtm_eq_β; have := C.m_lt_t; have := C.t_lt_D; grind only,?_⟩
  have point : ∀ τ, 0<C.wt τ → C.q*C.A*l*slots τ C.excessRatio ≤
      C.T*C.A*l*1+2*C.q*C.q*slots τ C.gapCost := by
    rintro ⟨x,y,z⟩ p
    have ⟨px,py,pz⟩ := C.wt_pos_price_pos p
    have occ := C.wt_pos_occ p
    have xy := C.face.signs.occupied x y occ.1
    have yz := C.face.signs.occupied y z occ.2.1
    have zx := C.face.signs.occupied z x occ.2.2
    have occsum := C.wt_pos_sum p; dsimp only [slots] at occsum ⊢
    dsimp only [l]
    rcases Std.le_total (a:=C.p x) (b:=C.p y) with lxy|lyx
    · rcases Std.le_total (a:=C.p y) (b:=C.p z) with lyz|lzy
      · have := C.highest_triangle pz px py (Std.le_trans lxy lyz) lyz zx (by grind only) (by grind only)
        dsimp only at this; grind only
      · have := C.highest_triangle py px pz lxy lzy (by grind only) yz (by grind only)
        dsimp only at this; grind only
    · rcases Std.le_total (a:=C.p z) (b:=C.p x) with lzx|lxz
      · have := C.highest_triangle px py pz lyx lzx xy (by grind only) occsum
        dsimp only at this; grind only
      · have := C.highest_triangle pz px py lxz (Std.le_trans lyx lxz) zx (by grind only) (by grind only)
        dsimp only at this; grind only
  have pay := ti_mono C.wt_nonneg point
  rw [ti_add,ti_scale,ti_scale,ti_scale,C.total_wt,← C.pi_integral,← C.pi_integral] at pay
  have E : mean C.μ (fun i => C.p i*C.excessRatio i)=C.E_phys := by
    refine mean_congr_fn C.μ fun i => ?_
    by_cases pi : 0<C.p i
    · exact price_cancels pi
    · have zero : C.p i=0 := by have := C.p_nonneg i; grind only
      rw [zero,Semiring.zero_mul,posR_of_nonpos (by have := C.A_pos; grind only)]
  have V : mean C.μ (fun i => C.p i*C.gapCost i) ≤ C.V_0 := by
    refine mean_mono_fn C.μ_nonneg fun i => ?_
    by_cases pi : 0<C.p i
    · have eq : C.p i*C.gapRatio i=C.q-C.p i := price_cancels pi
      unfold gapCost; rw [← Semiring.mul_assoc,eq]; exact Std.le_refl _
    · have zero : C.p i=0 := by have := C.p_nonneg i; grind only
      rw [zero,Semiring.zero_mul]
      exact OrderedRing.mul_nonneg (by have := C.q_pos; grind only) (by have := C.hD_ge i; grind only)
  rw [E] at pay
  have qq := OrderedRing.mul_nonneg (Std.le_of_lt C.q_pos) (Std.le_of_lt C.q_pos)
  have := OrderedRing.mul_le_mul_of_nonneg_left V (show 0≤2*C.q*C.q by grind only)
  dsimp only [l] at pay; grind only

/-- The physical coordinates do not depend on the three yet-to-be-selected auxiliary payments. -/
def physicalData (Bpay seen star : R) : MiddleShortData :=
  { β := C.β, ρ := C.ρ, blk := C.blk, s := C.s, q := C.q, D := C.D, t := C.t, m := C.m,
    b := C.b, Q := C.Q, wM := C.wM, w_c := C.w_c, δ := C.δ, P_Q := C.P_Q, P_W := C.P_W,
    Γ_phys := C.Γ_phys, E_phys := C.E_phys, Bpay, γ_seen := seen, f_hstar := star }

/-- Conditional assembly with the exact residual conditions exposed, not a claim that they follow from KKT. -/
def step_kkt_to_middle_short_3006_inputs (Bpay seen star : R)
    (extra : MiddleShortRemaining (C.physicalData Bpay seen star)) : MiddleShort3006Inputs :=
  { toMiddleShortData := C.physicalData Bpay seen star
    hρ := C.half_le, hblk := C.blk_nonneg, hβ_lt := C.β_lt, hs := C.hs, hq := C.hq_bounds
    hD_le := C.D_le_one, hord := C.hord, hDtm := C.Dtm_eq_β, hb_pos := C.b_pos
    hQ_nn := C.Q_nonneg, hwM_nn := C.wM_nonneg, hw_c_nn := C.w_c_nonneg, hδ_nn := C.δ_nonneg
    hP_Q_nn := C.P_Q_nonneg, hP_W_nn := C.P_W_nonneg, hmass := C.mass_partition, hw_part := C.w_partition
    hΓ_eq := C.Γ_phys_eq, hE_eq := C.E_phys_eq, hΓ_nn := C.Γ_phys_nonneg, hE_nn := C.E_phys_nonneg
    heLam_nn := C.eLam_nonneg, he_π_le_b := C.e_π_le_b, he_π_le_C := C.e_π_le_C_phys
    hZ_nn := C.Z_phys_nonneg, hV_nn := C.V_0_eq ▸ C.V_0_nonneg, hF_nn := C.F_phys_nonneg
    hqΓ_le_AF := C.q_Γ_le_A_F, hC_ge_b := C.b_le_C_phys, hL_pi_total := C.L_pi_total_bound
    h2996_gamma := C.gamma_2996_bill, hL_nonneg := C.V_0_eq ▸ C.L_nonneg
    hhigh_cash := fun high => by
      have h := C.high_cash high; unfold bridgeFloor at h; rw [C.gB_phys_eq] at h; exact h
    h2998_spread := extra.h2998_spread
    h3000_simple := by
      have h := C.simple_3000; dsimp only at h; rw [C.V_0_eq] at h; exact h
    hhigh_3000_refined := extra.hhigh_3000_refined
    hhigh_rlo := extra.hhigh_rlo
    h2AL_bill := extra.h2AL_bill
    hupper2_probe := extra.hupper2_probe
    halltop_or_jump := extra.halltop_or_jump
    hhigh_reflected_wing := by
      dsimp only [MiddleShortData.reflectedWing]
      intro high qa tp sep gpos
      have ⟨le,ge⟩ := C.reflected_budget high qa tp
      have l : 0 ≤ C.b*C.C_phys - C.a*C.reflectedSpoke - C.reflectedBridge*(C.b+C.w_c) := by grind only
      have g : C.b*C.C_phys - C.a*C.reflectedSpoke - C.reflectedBridge*(C.b+C.w_c) ≤
          C.b*C.C_phys - C.a*(C.α_phys-C.Q)-C.gB_phys*(C.b+C.w_c) := by grind only
      unfold reflectedBridge reflectedSpoke missedCap at l g
      rw [C.gB_phys_eq] at l g
      exact ⟨l,g,extra.reflectedTail high qa tp sep gpos⟩ }

end StepKKTMiddleShortContext

/-! ## The canonical half-density support -/

section HalfSupport
open StepKKTToMasterSelectedBridge
open MasterGlue (Leaf4 MasterContext)
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)

variable {N : Nat} {μ : Fin N → R} {one : fsum μ=1} {W : Kernel N R}
  {β y₀ : R} {w : List (R × Triple N)}
local notation "pr" => price μ w
local notation "dg" => degree μ W

/-- In the actual `Leaf4` case the bottom-only mass is zero. Since each atom
is nonnegative, every positive atom that contains a minimum also contains a maximum. -/
private theorem bottom_atom_has_top (hn : 0<N)
    (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    (leaf : Leaf4 (faceBotProfile hn μ one W β w)) {i j k : Fin N}
    (positive : 0 < weightAt w (i,j,k)) (bot : dg i=minDeg hn μ W) :
    hasTop hn μ W (i,j,k) := by
  apply Classical.byContradiction; intro nt
  let f (a b c : Fin N) := weightAt w (a,b,c) *
    (if ¬hasTop hn μ W (a,b,c) ∧ hasBot hn μ W (a,b,c) then (1:R) else 0)
  have nn (a b c) : 0≤f a b c := by
    dsimp only [f]; split
    · simpa only [Semiring.mul_one] using (face.table (a,b,c)).1
    · simp only [Semiring.mul_zero]; exact Std.le_refl _
  have hb : hasBot hn μ W (i,j,k) := .inl bot
  have at₁ : 0<f i j k := by dsimp only [f]; rw [ite_eq_left ⟨nt,hb⟩,Semiring.mul_one]; exact positive
  have pos : 0<fsum (fun a => fsum (fun b => fsum (f a b))) :=
    (fsum_pos_iff fun a => fsum_nonneg (fun b => fsum_nonneg (nn a b))).mpr
      ⟨_,(fsum_pos_iff fun b => fsum_nonneg (nn _ b)).mpr ⟨_,(fsum_pos_iff (nn _ _)).mpr ⟨_,at₁⟩⟩⟩
  change 0<massR hn μ W w at pos
  have zero : massR hn μ W w=0 := leaf.bottomOnly
  rw [zero] at pos; exact Std.lt_irrefl pos

/-- Same-kernel, same-table adapter. In addition to the actual master case,
the only price assumption is constancy on the minimum degree level. -/
theorem context_of_half_face
    (E : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
    (half : density μ W=1/2)
    (master : MasterContext (faceBotProfile E.nonempty μ one W β w) y₀)
    (leaf : Leaf4 (faceBotProfile E.nonempty μ one W β w))
    (sat : ∀ i, dg i=minDeg E.nonempty μ W → pr i=pr (botAnchor E.nonempty μ W)) :
    ∃ C : StepKKTMiddleShortContext N, C.μ=μ ∧ C.W=W ∧ C.w=w ∧ C.β=β ∧
      C.m=minDeg E.nonempty μ W ∧ C.D=maxDeg E.nonempty μ W ∧
      C.botAnchor=botAnchor E.nonempty μ W ∧ C.q=pr (botAnchor E.nonempty μ W) ∧
      C.ρ=1/2 ∧ C.blk=0 := by
  let b := botAnchor E.nonempty μ W
  let m := minDeg E.nonempty μ W
  let D := maxDeg E.nonempty μ W
  have fill (k) : pr k<1-pr b → W b k=1 := (master.star.filling k trivial).1
  have block (k) (na : ¬ Allowed W (AdmissibleZero μ W β) b k) : 1≤pr b+pr k := by
    apply Std.not_lt.mp; intro cheap
    have eq := fill k (by grind only)
    exact na (.inl (by rw [eq]; grind only))
  have ceil (i) : pr i ≤ pr b := by
    apply Std.not_lt.mp; intro gt
    have dom (k) : W i k ≤ W b k := by
      by_cases hit : 0<W i k
      · have sign := E.face.signs.occupied _ _ hit
        rw [fill k (by grind only)]; exact (E.box i k).2
      · exact Std.le_trans (Std.not_lt.mp hit) (E.box b k).1
    have le : dg i ≤ m := mean_mono_fn (fun k => Std.le_of_lt (E.pos k)) dom
    have ge : m ≤ dg i := argMin_le E.nonempty dg i
    exact (Std.ne_of_lt gt) (sat i (Std.le_antisymm le ge)).symm
  have small : β<3/2 := by
    have hi : β≤183/125 := master.masterHi; grind only
  have bounds := faceKKT_q_ge_half_of_botBlockedCheap E.nonempty E.pos one E.box E.face E.mass_pos
    E.density_ge small block ceil
  have order : m<β-D-m ∧ β-D-m<D := by
    have lo : m<β-m-D := leaf.interior.1
    have hi : β-m-D<D := leaf.interior.2
    constructor <;> grind only
  have mixed (i j k) (p : 0<weightAt w (i,j,k)) (bi : dg i=m) :
      (dg j=D ∧ dg k=β-D-m) ∨ (dg j=β-D-m ∧ dg k=D) := by
    have tt := bottom_atom_has_top E.nonempty E.face leaf p bi
    change dg i=D ∨ dg j=D ∨ dg k=D at tt
    have sum := (ExtremalPriceCeilingAndBottomLaws.tight_of_weight_pos E p).2
    change dg i + dg j + dg k = β at sum
    grind only
  let C : StepKKTMiddleShortContext N :=
    { hK := E.nonempty, μ, hp := E.pos, one, W, β, feas := ⟨E.symm,E.box,E.cap⟩,
      A_mask := AdmissibleZero μ W β, w, face := E.face,
      rows := fun i => by rw [half]; exact E.equal_row_cost i,
      half_le := E.density_ge, β_lt := small, hs := E.mass_pos, m, D, q := pr b,
      hD_ge := le_argMax E.nonempty dg, hm_le := argMin_le E.nonempty dg, botAnchor := b,
      hbot_deg := rfl, hbot_price := rfl, hD_attained := ⟨topAnchor E.nonempty μ W,rfl⟩,
      hord := order, hq_bounds := ⟨bounds.1, bounds.2.1⟩, hp_le := ceil, hL_sat := sat,
      hbot_mixed := mixed }
  refine ⟨C,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,half,?_⟩
  have zero (k) : blockedLow W (AdmissibleZero μ W β) pr b k=0 := by
    unfold blockedLow; split
    · rfl
    · next na =>
        change posR (1-pr b-pr k)=0
        apply posR_of_nonpos; have := block k na; grind only
  change mean μ (blockedLow W (AdmissibleZero μ W β) pr b)=0
  rw [funext zero,mean_const_fn μ one]

/-- Extract the support and all equations once. The Leaf 4 test and the
minimum-price assumption concern the same table `w`; no new KKT selection occurs. -/
theorem halfSupport_to_middle_short {n : Nat} {B : R} {Y : Step n}
    (hs : HalfDensityMaximizerBridge.HalfSupport β B Y) :
    ∃ (N : Nat) (e : Fin N → Fin n), Function.Injective e ∧
      (∀ i, 0<Y.1 i ↔ ∃ k, e k=i) ∧
      let μ := fun k => Y.1 (e k)
      let W := fun k l => Y.2 (e k) (e l)
      ∃ (one : fsum μ=1) (w : List (R × Triple N))
        (E : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w)),
        density μ W=1/2 ∧ (∃ i, degree μ W i≤β/3) ∧
        0<(1/2-B/3)/B ∧ (1/2-B/3)/B≤totalMarkedMass w ∧ totalMarkedMass w≤1/6 ∧
        ∀ {y : R}, MasterContext (faceBotProfile E.nonempty μ one W β w) y →
          Leaf4 (faceBotProfile E.nonempty μ one W β w) →
          (∀ i, degree μ W i=minDeg E.nonempty μ W → price μ w i=price μ w (botAnchor E.nonempty μ W)) →
          ∃ C : StepKKTMiddleShortContext N, C.μ=μ ∧ C.W=W ∧ C.w=w ∧ C.β=β ∧
            C.m=minDeg E.nonempty μ W ∧ C.D=maxDeg E.nonempty μ W ∧
            C.botAnchor=botAnchor E.nonempty μ W ∧ C.q=price μ w (botAnchor E.nonempty μ W) ∧
            C.ρ=1/2 ∧ C.blk=0 := by
  obtain ⟨N,e,inj,sur,best,w,hp,half,low,face,rows,pos,lo,hi⟩ := hs
  let μ : Fin N → R := fun k => Y.1 (e k)
  let W : Kernel N R := fun k l => Y.2 (e k) (e l)
  have E : EqualRowCostFaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w) :=
    ⟨pos_of_fsum_one best.1.1.2,hp,best.1.2.1,best.1.2.2.1,best.1.2.2.2,Std.le_of_eq half.symm,
      admissible_compatible μ W β,face,Std.lt_of_lt_of_le pos lo,rows⟩
  exact ⟨N,e,inj,sur,best.1.1.2,w,E,half,low,pos,lo,hi,fun mc leaf sat => context_of_half_face E half mc leaf sat⟩

end HalfSupport

/-! ## An integer interval test for the high-branch cash and reflected budgets

This is a sound exclusion test, not a replay of every branch of 3036. -/
namespace CashInterval
open StepKKTMiddleShortContext
abbrev GridInterval := Narrowing1033.I
attribute [local instance] Ring.intCast Semiring.natCast

abbrev Coord := Fin 9
def Fits (v : Coord → R) (B : Coord → GridInterval) : Prop :=
  ∀ j, Narrowing1033.Within (100000000*v j) (B j)

/-- Real value and integer enclosure are built together, with a proof that
every point in the input box is enclosed. No evaluator is trusted. -/
structure Expr where
  val : (Coord → R) → R
  range : (Coord → GridInterval) → GridInterval
  sound : ∀ {v B}, Fits v B → Narrowing1033.Within (100000000*val v) (range B)

def Expr.var (k : Coord) : Expr :=
  ⟨fun v => v k, fun B => B k, fun fit => fit k⟩
def Expr.grid (k : Int) : Expr :=
  ⟨fun _ => (Int.cast k : R)/100000000, fun _ => (k,k), fun _ => by
    change (Int.cast k : R) ≤ 100000000*(Int.cast k/100000000) ∧
      100000000*(Int.cast k/100000000) ≤ (Int.cast k : R)
    constructor <;> grind only⟩
def Expr.add (x y : Expr) : Expr :=
  ⟨fun v => x.val v+y.val v, fun B => Narrowing1033.addI (x.range B) (y.range B), fun {v B} fit => by
    have h := Narrowing1033.add_sound (x.sound fit) (y.sound fit)
    rwa [show (100000000:R)*(x.val v+y.val v) = 100000000*x.val v+100000000*y.val v by grind only]⟩
def Expr.sub (x y : Expr) : Expr :=
  ⟨fun v => x.val v-y.val v, fun B => Narrowing1033.addI (x.range B) (Narrowing1033.negI (y.range B)),
    fun {v B} fit => by
      have h := Narrowing1033.add_sound (x.sound fit) (Narrowing1033.neg_sound (y.sound fit))
      rwa [show (100000000:R)*(x.val v-y.val v) = 100000000*x.val v + -(100000000*y.val v) by grind only]⟩
def Expr.mul (x y : Expr) : Expr :=
  ⟨fun v => x.val v*y.val v, fun B => Narrowing1033.fixedMul (x.range B) (y.range B), fun fit => by
    apply Narrowing1033.fixedMul_sound (x.sound fit) (y.sound fit)
    change (100000000*(_*_))*(Int.cast (100000000 : Int))=_
    rw [Ring.intCast_ofNat]; grind only⟩
instance : Add Expr := ⟨Expr.add⟩
instance : Sub Expr := ⟨Expr.sub⟩
instance : Mul Expr := ⟨Expr.mul⟩
private theorem value_add (v : Coord → R) (x y : Expr) : (x+y).val v=x.val v+y.val v := rfl
private theorem value_sub (v : Coord → R) (x y : Expr) : (x-y).val v=x.val v-y.val v := rfl
private theorem value_mul (v : Coord → R) (x y : Expr) : (x*y).val v=x.val v*y.val v := rfl
private theorem value_grid (v : Coord → R) (k : Int) : (Expr.grid k).val v=(Int.cast k:R)/100000000 := rfl
private theorem value_var (v : Coord → R) (k : Coord) : (Expr.var k).val v=v k := rfl

theorem range_sound {v : Coord → R} {B : Coord → GridInterval} (fit : Fits v B) (e : Expr) :
    Narrowing1033.Within (100000000*e.val v) (e.range B) := e.sound fit

def physical {K : Nat} (C : StepKKTMiddleShortContext K) (j : Coord) : R := match j.val with
  | 0 => C.β | 1 => C.ρ | 2 => C.s | 3 => C.q | 4 => C.D
  | 5 => C.t | 6 => C.m | 7 => C.b | _ => C.Q

structure Guards where
  high : Expr
  cheap : Expr
  positiveT : Expr
  capMiss : Expr
  positiveBridge : Expr
  largeDelta : Expr
  smallDelta : Expr

/-- Split the uncentered mass at `theta` and bound the clipped top miss by
`miss`. Both are signed grid integers on the same scale as the box. -/
def guards (theta miss : Int) : Guards :=
  let β := Expr.var 0; let ρ := Expr.var 1; let s := Expr.var 2
  let q := Expr.var 3; let D := Expr.var 4; let t := Expr.var 5
  let m := Expr.var 6; let b := Expr.var 7; let Q := Expr.var 8
  let one := Expr.grid 100000000; let two := Expr.grid 200000000
  let three := Expr.grid 300000000; let H := Expr.grid 50000000
  let A := one-q; let T := two*q-one; let c := ρ-β*s; let dg := D+t-two*ρ
  let k := two*(three*H-β)*s; let e := dg-k; let lam := A*dg-k-two*q*(ρ-H)
  let a := b+Q; let w := s-a; let α := D-c-s; let f := t-c-two*s+b+Q-Expr.grid miss
  let θ := Expr.grid theta
  ⟨three*t-β, α-Q, T, T*Expr.grid miss-A*lam, f,
    b*θ+e*(w-θ)+Q*(α-Q)-b*(m-c-b-e),
    a*(α-Q)+f*(b+w-θ)-b*(m-c)⟩

def rejects (B : Coord → GridInterval) (theta miss : Int) : Bool :=
  let g := guards theta miss
  [g.high,g.cheap,g.positiveT,g.capMiss,g.positiveBridge,g.largeDelta,g.smallDelta].all
    (fun e => decide (0 < (e.range B).1))

private theorem delta_split {K : Nat} (C : StepKKTMiddleShortContext K) (θ M : R)
    (hi : C.β<3*C.t) (qa : C.Q<C.α_phys) (tp : 0<C.T)
    (cap : C.A*C.eLam≤C.T*M) (fp : 0≤C.gB_phys+C.Q-M)
    (lo : C.b*(C.C_phys-C.b-C.e_π) < C.b*θ+C.e_π*(C.wM-θ)+C.Q*(C.α_phys-C.Q))
    (up : C.b*C.C_phys < C.a*(C.α_phys-C.Q)+(C.gB_phys+C.Q-M)*(C.b+C.wM-θ)) : False := by
  have part := C.w_partition
  rcases Std.le_total (a:=θ) (b:=C.δ) with big | small
  · have cash := C.high_cash hi
    have bpay := OrderedRing.mul_le_mul_of_nonneg_right
      (maxR_ge_right (maxR 0 C.gB_phys) C.e_π) C.w_c_nonneg
    change C.e_π*C.w_c ≤ C.bridgeFloor*C.w_c at bpay
    have hfloor : C.α_phys-C.Q ≤ C.topFloor := by
      unfold topFloor; rw [ite_eq_left qa]
      exact Std.le_trans (maxR_ge_left _ _) (maxR_ge_right _ _)
    have hpay := OrderedRing.mul_le_mul_of_nonneg_left hfloor C.Q_nonneg
    have diff := OrderedRing.mul_le_mul_of_nonneg_left big
      (show 0≤C.b-C.e_π by have := C.e_π_le_b; grind only)
    have mulpart := congrArg (C.e_π * ·) part
    grind only
  · have pay := (C.reflected_budget hi qa tp).1
    have le : C.A*C.eLam/C.T ≤ M := (div_le_iff tp).mpr (by grind only)
    have km : C.missedCap ≤ M := Std.le_trans (minR_le_right _ _) le
    have f : C.gB_phys+C.Q-M ≤ C.reflectedBridge := by unfold reflectedBridge; grind only
    have core := OrderedRing.mul_le_mul_of_nonneg_right f (show 0≤C.b+C.w_c by
      have := C.b_nonneg; have := C.w_c_nonneg; grind only)
    have size := OrderedRing.mul_le_mul_of_nonneg_left (show C.b+C.wM-θ ≤ C.b+C.w_c by grind only) fp
    have h := OrderedRing.mul_le_mul_of_nonneg_left (maxR_ge_right C.e_π (C.α_phys-C.Q)) C.a_nonneg
    change C.a*(C.α_phys-C.Q) ≤ C.a*C.reflectedSpoke at h
    grind only

theorem rejects_sound {K : Nat} (C : StepKKTMiddleShortContext K) {B : Coord → GridInterval} {θ M : Int}
    (fit : Fits (physical C) B) (h : rejects B θ M=true) : False := by
  have pos (e : Expr) (b : 0<(e.range B).1) : 0<e.val (physical C) := by
    have v := (range_sound fit e).1
    have n := OrderedRing.nonneg_intCast_of_nonneg (R:=R) ((e.range B).1-1) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at n
    grind only
  simp only [rejects,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true] at h
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  have ha := pos _ a; have hb := pos _ b; have hc := pos _ c; have hd := pos _ d
  have he := pos _ e; have hf := pos _ f; have hg := pos _ g
  clear a b c d e f g pos fit
  have p0 : physical C 0=C.β := rfl
  have p1 : physical C 1=C.ρ := rfl
  have p2 : physical C 2=C.s := rfl
  have p3 : physical C 3=C.q := rfl
  have p4 : physical C 4=C.D := rfl
  have p5 : physical C 5=C.t := rfl
  have p6 : physical C 6=C.m := rfl
  have p7 : physical C 7=C.b := rfl
  have p8 : physical C 8=C.Q := rfl
  simp only [guards, value_add, value_sub, value_mul, value_grid, value_var,
    p0,p1,p2,p3,p4,p5,p6,p7,p8] at ha hb hc hd he hf hg
  have wm : C.wM=C.s-(C.b+C.Q) := by have := C.mass_partition; grind only
  apply delta_split C ((Int.cast θ:R)/100000000) ((Int.cast M:R)/100000000)
  all_goals
    try rw [C.gB_phys_eq]
    try rw [wm]
    try dsimp only [α_phys, C_phys, StepKKTMiddleShortContext.a, StepKKTMiddleShortContext.c,
      e_π, eLam, A, T, dg, u, η]
    grind only

/-- Every physical coordinate may vary independently by at least `10⁻⁷` on
each side of the reference point, including density. Endpoints are included. -/
def box3226 (j : Coord) : GridInterval := match j.val with
  | 0 => (145999990,146000010) | 1 => (49999990,50000010)
  | 2 => (11469760,11469781) | 3 => (67307682,67307703)
  | 4 => (51421750,51421771) | 5 => (51384949,51384970)
  | 6 => (43193269,43193290) | 7 => (6697845,6697866)
  | _ => (8661,8682)

theorem rejects_box3226 : rejects box3226 10000 300=true := by decide +kernel

theorem excludes_box3226 {K : Nat} (C : StepKKTMiddleShortContext K)
    (fit : Fits (physical C) box3226) : False := rejects_sound C fit rejects_box3226

end CashInterval

namespace StepKKTMiddleShortContext
open StepKKTToMasterSelectedBridge
variable {K : Nat} (C : StepKKTMiddleShortContext K)

/-- Match the physical paid masses to the actual profile, including the
bottom-only mass `r`. This is separate from the top/top edge prohibition. -/
theorem face_profile_masses :
    let X := faceBotProfile C.hK C.μ C.one C.W C.β C.w
    X.m=C.m ∧ X.D=C.D ∧ X.u=C.b ∧ X.q_m=C.Q ∧ X.r=0 ∧ X.w=C.wM := by
  have mn : minDeg C.hK C.μ C.W=C.m :=
    Std.le_antisymm (C.hbot_deg ▸ argMin_le C.hK C.d C.botAnchor)
      (C.hm_le (StepKKTToMasterSelectedBridge.botAnchor C.hK C.μ C.W))
  obtain ⟨v,hv⟩ := C.hD_attained
  have mx : maxDeg C.hK C.μ C.W=C.D :=
    Std.le_antisymm (C.hD_ge (topAnchor C.hK C.μ C.W)) (hv ▸ le_argMax C.hK C.d v)
  let ht (z : Triple K) := C.isH z.1 ∨ C.isH z.2.1 ∨ C.isH z.2.2
  have top (z) : hasTop C.hK C.μ C.W z ↔ ht z := by
    unfold hasTop; rw [mx]; rfl
  have bot (z) : hasBot C.hK C.μ C.W z ↔ C.isU z := by
    unfold hasBot; rw [mn]; rfl
  have incl (i j k) (p : 0<C.wt (i,j,k)) (u : C.isU (i,j,k)) : ht (i,j,k) := by
    change C.isH i ∨ C.isH j ∨ C.isH k
    rcases C.isU_slots p u with ⟨_,⟨h,_⟩|⟨_,h⟩⟩|⟨_,⟨h,_⟩|⟨_,h⟩⟩|⟨_,⟨h,_⟩|⟨_,h⟩⟩
    all_goals first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
  refine ⟨mn,mx,?_,?_,?_,?_⟩
  · change massU C.hK C.μ C.W C.w = C.b
    apply ti_congr C.wt _ C.wt_nonneg
    rintro ⟨i,j,k⟩ p
    simp only [top,bot,indT]
    by_cases u : C.isU (i,j,k)
    · simp [u,incl i j k p u]
    · simp [u]
  · change massQ C.hK C.μ C.W C.w=C.Q
    apply ti_congr C.wt _ C.wt_nonneg
    intro z _
    simp only [top,bot,indT,isQ,ht,and_comm]
  · change massR C.hK C.μ C.W C.w=0
    rw [← ti_zero C.wt]
    apply ti_congr C.wt _ C.wt_nonneg
    rintro ⟨i,j,k⟩ p
    simp only [top,bot]
    exact ite_eq_right (fun h => h.1 (incl i j k p h.2))
  · change massW C.hK C.μ C.W C.w=C.wM
    apply ti_congr C.wt _ C.wt_nonneg
    intro z _
    simp only [top,bot,indT,isW,isQ,ht]
    by_cases u : C.isU z <;> simp [u]

/-- In the actual profile, `r` is the mass of bottom-only triples. -/
theorem r_eq_zero : massR C.hK C.μ C.W C.w=0 := C.face_profile_masses.2.2.2.2.1

end StepKKTMiddleShortContext

namespace CashInterval
open MasterGlue (Profile MasterContext Leaf4)
open StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)

def profileCoords (X : Profile R) (ρ : R) (j : Coord) : R := match j.val with
  | 0 => X.β | 1 => ρ | 2 => X.s | 3 => X.star.q | 4 => X.D
  | 5 => X.t | 6 => X.m | 7 => X.u | _ => X.q_m

/-- Feed an interval test with the profile returned by this half face, not
with independent scalar coordinates. No uniform cover of the window is assumed. -/
theorem reject_actual_face {N : Nat} {μ : Fin N → R} {one : fsum μ=1} {W : Kernel N R}
    {β y : R} {w : List (R × Triple N)}
    (E : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
    (half : density μ W=1/2)
    (master : MasterContext (faceBotProfile E.nonempty μ one W β w) y)
    (leaf : Leaf4 (faceBotProfile E.nonempty μ one W β w))
    (sat : ∀ i, degree μ W i=minDeg E.nonempty μ W →
      price μ w i=price μ w (botAnchor E.nonempty μ W))
    {B : Coord → GridInterval} {θ M : Int}
    (fits : Fits (profileCoords (faceBotProfile E.nonempty μ one W β w) (1/2)) B)
    (checked : rejects B θ M=true) : False := by
  obtain ⟨C,mu,kernel,table,score,mn,mx,_,q,half',_⟩ := context_of_half_face E half master leaf sat
  have masses := C.face_profile_masses
  have bm : massU C.hK C.μ C.W C.w=C.b := masses.2.2.1
  have qm : massQ C.hK C.μ C.W C.w=C.Q := masses.2.2.2.1
  rw [mu,kernel,table] at bm qm
  apply rejects_sound C _ checked
  intro j
  have eq : physical C j=profileCoords (faceBotProfile E.nonempty μ one W β w) (1/2) j := by
    obtain ⟨n,hn⟩ := j
    have nine : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
    rcases nine with h|h|h|h|h|h|h|h|h <;> subst n
    · exact score
    · exact half'
    · change totalMarkedMass C.w=_; rw [table]; rfl
    · exact q
    · exact mx
    · change C.β-C.D-C.m=β-minDeg E.nonempty μ W-maxDeg E.nonempty μ W
      rw [score,mx,mn]; grind only
    · exact mn
    · exact bm.symm
    · exact qm.symm
  rw [eq]; exact fits j

end CashInterval

end Erdos1033.StepKKTToLeaf4MiddleShort
