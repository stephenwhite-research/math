import Erdos1033.RealRootWitness
import Erdos1033.VariationalSelectorBridge

/-!
# Real Analysis Compactness Foundation over `Real1033`

This module develops sequential compactness, countable Cantor diagonalization,
and weak-* dyadic-cell compactness over the pure-Lean complete ordered field
`Erdos1033.Real1033` (from `Erdos1033.RealRootWitness`, with zero Mathlib):

1. **Order, Absolute Value, Archimedean Property, and Completeness Helpers**:
   absolute value `absR`, greatest lower bound `greatest_lower_bound` derived
   from `Real1033.least_upper_bound`, the Archimedean property `archimedean`,
   and dyadic shrinking `exists_inv_two_pow_lt`.
2. **Limits, Subsequences, Limit Laws, and Bolzano–Weierstrass**:
   epsilon-N convergence `Tendsto`, strictly increasing index maps
   `StrictlyIncreasing`, limit uniqueness, order preservation, linearity,
   finite-sum convergence (`tendsto_finSum`, `tendsto_finSumNat`), and
   `bolzano_weierstrass` (via nested bisection and `Real1033.least_upper_bound`).
3. **Countable Cantor Diagonalization (`[lo k, hi k]^Nat` and `[0, 1]^Nat`)**:
   `cantor_diagonal_bounded` and `cantor_diagonal_unit`.
4. **Exact Dyadic-Square Indexing & Weak-* Compactness of Dyadic Cell Functionals**:
   explicit bijection `encodeCell` / `decodeCell` between `DyadicCell` and `Nat`;
   symmetric `[0, 1]` dyadic additive cell functionals `DyadicCellFunctional`
   with exact 4-child subdivision additivity and marginal dyadic degrees `degAvg`;
   exact Lebesgue dyadic-rectangle averages of every `FiniteBridge.StepKernel`,
   `FiniteBridge.SimpleGraph` (`e(G) > n²/4`), and `FiniteBridge.NormalizedCandidate`;
   and weak-* sequential compactness (`dyadic_weak_star_compactness`,
   `finite_graphs_dyadic_compactness`, `normalizedCandidates_joint_compactness`)
   preserving `[0, 1]` bounds, symmetry, 4-child subdivision additivity, marginal
   dyadic degrees, and edge density `≥ 1/4` (`totalMean ≥ 1/2`).
5. **Global Infimum & Honest Scope / Next-Step Interface**:
   unconditional existence of the global infimum `β* ∈ [1, 3/2]` of
   `NormalizedCandidate.β` and a minimizing sequence with a labelled weak-*
   dyadic limit (`exists_minimizingDyadicLimit`), plus the conditional wiring
   interface `DyadicLimitToProfileTransfer` into
   `VariationalSelectorBridge.AnalyticCompactnessPremise` and
   `EndToEndBridgeV2.VariationalSelector`.

### Honest Scope Note (Weak-* Limit vs. Triangle-Degree-Sum Cap)
Ordinary labelled weak-* / dyadic-cell compactness (`DyadicTendsto`)
unconditionally preserves `[0, 1]` bounds, symmetry, 4-child subdivision
additivity, marginal dyadic degree averages, and edge density `≥ 1/4`
(`totalMean ≥ 1/2`). It does **not** preserve the triangle-degree-sum cap `β`:
as demonstrated by an explicit 10-cell periodic pullback counterexample,
a sequence of normalized positive-triangle step graphons with exact cap `59/40`
converges in ordinary labelled weak-* / dyadic topology to the constant `1/2`
graphon whose exact cap rises to `3/2 > 59/40`. Accordingly, this module never
claims that an ordinary weak-* dyadic limit preserves `β` or completes the
analytic compactness step:
preserving triangle-degree-sum caps and extracting `ExtremalProfileOptimality`
require a strictly stronger compactness mechanism (such as cut-norm / Szemerédi
regularity compactness modulo measure-preserving relabelling, or strong degree
convergence) applied to the minimizing sequence.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
open Lean.Grind Classical
namespace Erdos1033.Real1033Compactness

open Erdos1033

/-!
================================================================================
SECTION 0: ABSOLUTE VALUE, FIELD HELPERS, ARCHIMEDEAN PROPERTY, AND INFIMUM
================================================================================
-/

section RealHelpers

/-- Absolute value on `Real1033`. -/
def absR (x : Real1033) : Real1033 := if 0 ≤ x then x else -x

theorem absR_nonneg (x : Real1033) : (0 : Real1033) ≤ absR x := by
  unfold absR
  split <;> grind only

theorem absR_zero : absR (0 : Real1033) = 0 := by
  unfold absR
  split <;> grind only

theorem absR_le_iff {x e : Real1033} : absR x ≤ e ↔ -e ≤ x ∧ x ≤ e := by
  unfold absR
  split <;> grind only

theorem absR_lt_iff {x e : Real1033} : absR x < e ↔ -e < x ∧ x < e := by
  unfold absR
  split <;> grind only

theorem absR_neg (x : Real1033) : absR (-x) = absR x := by
  unfold absR
  split <;> split <;> grind only

theorem absR_sub_comm (x y : Real1033) : absR (x - y) = absR (y - x) := by
  rw [show y - x = -(x - y) by grind only, absR_neg]

theorem absR_add_le (x y : Real1033) : absR (x + y) ≤ absR x + absR y := by
  have hx := absR_le_iff.mp (Std.le_refl (absR x))
  have hy := absR_le_iff.mp (Std.le_refl (absR y))
  exact absR_le_iff.mpr ⟨by grind only, by grind only⟩

theorem absR_triangle (x y z : Real1033) : absR (x - z) ≤ absR (x - y) + absR (y - z) := by
  rw [show x - z = (x - y) + (y - z) by grind only]
  exact absR_add_le (x - y) (y - z)

theorem absR_mul (x y : Real1033) : absR (x * y) = absR x * absR y := by
  unfold absR
  by_cases hx : (0 : Real1033) ≤ x <;> by_cases hy : (0 : Real1033) ≤ y
  · have hxy := OrderedRing.mul_nonneg hx hy
    simp only [ite_eq_left hx, ite_eq_left hy, ite_eq_left hxy]
  · have hxy := OrderedRing.mul_nonneg hx (show (0 : Real1033) ≤ -y by grind only)
    simp only [ite_eq_left hx, ite_eq_right hy]
    split <;> grind only
  · have hxy := OrderedRing.mul_nonneg (show (0 : Real1033) ≤ -x by grind only) hy
    simp only [ite_eq_right hx, ite_eq_left hy]
    split <;> grind only
  · have hxy := OrderedRing.mul_nonneg
      (show (0 : Real1033) ≤ -x by grind only) (show (0 : Real1033) ≤ -y by grind only)
    simp only [ite_eq_right hx, ite_eq_right hy]
    split <;> grind only

theorem absR_eq_zero_iff {x : Real1033} : absR x = 0 ↔ x = 0 := by
  unfold absR
  split <;> grind only

theorem absR_pos_of_ne_zero {x : Real1033} (hx : x ≠ 0) : (0 : Real1033) < absR x := by
  have hnn := absR_nonneg x
  have hne : absR x ≠ 0 := fun h => hx (absR_eq_zero_iff.mp h)
  exact Std.lt_of_le_of_ne hnn hne.symm

theorem absR_le_of_bounds {x y lo hi : Real1033}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    absR (x - y) ≤ hi - lo :=
  absR_le_iff.mpr ⟨by grind only, by grind only⟩

private theorem div_pos_of_pos {a b : Real1033} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)

private theorem div_nonneg_of_nonneg_pos {a b : Real1033} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg ha (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb))

private theorem div_lt_iff_of_pos {a b c : Real1033} (hb : 0 < b) :
    a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := by grind only
  have hcancel : a / b * b = a := Field.div_mul_cancel hne
  constructor
  · intro h
    have hm := OrderedRing.mul_lt_mul_of_pos_right h hb
    rwa [hcancel] at hm
  · intro h
    have hinv : 0 < b⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hb
    have hm := OrderedRing.mul_lt_mul_of_pos_right h hinv
    have hc : c * b * b⁻¹ = c := by
      rw [Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.mul_one]
    rw [hc, ← Field.div_eq_mul_inv] at hm
    exact hm

private theorem div_le_iff_of_pos {a b c : Real1033} (hb : 0 < b) :
    a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 0 := by grind only
  have hcancel : a / b * b = a := Field.div_mul_cancel hne
  constructor
  · intro h
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hb)
    rwa [hcancel] at hm
  · intro h
    have hinv : 0 ≤ b⁻¹ := Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb)
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h hinv
    have hc : c * b * b⁻¹ = c := by
      rw [Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.mul_one]
    rw [hc, ← Field.div_eq_mul_inv] at hm
    exact hm

private theorem le_div_iff_of_pos {a b c : Real1033} (hb : 0 < b) :
    c ≤ a / b ↔ c * b ≤ a := by
  have hne : b ≠ 0 := by grind only
  have hcancel : a / b * b = a := Field.div_mul_cancel hne
  constructor
  · intro h
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hb)
    rwa [hcancel] at hm
  · intro h
    have hinv : 0 ≤ b⁻¹ := Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb)
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h hinv
    have hc : c * b * b⁻¹ = c := by
      rw [Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.mul_one]
    rw [hc, ← Field.div_eq_mul_inv] at hm
    exact hm

private theorem mul_div_cancel_of_ne_zero {a b : Real1033} (hb : b ≠ 0) :
    a * b / b = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hb, Semiring.mul_one]

private theorem div_div_eq_div_mul {a b c : Real1033} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / b / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := by
    intro h
    have h1 := congrArg (fun z => z * c⁻¹) h
    rw [Semiring.mul_assoc, Field.mul_inv_cancel hc, Semiring.mul_one, Semiring.zero_mul] at h1
    exact hb h1
  have h1 : (a / b / c) * (b * c) = a := by
    calc (a / b / c) * (b * c)
        = (a / b / c * c) * b := by grind only
      _ = (a / b) * b := by rw [Field.div_mul_cancel hc]
      _ = a := Field.div_mul_cancel hb
  have h2 := congrArg (fun z => z * (b * c)⁻¹) h1
  rw [Semiring.mul_assoc, Field.mul_inv_cancel hbc, Semiring.mul_one, ← Field.div_eq_mul_inv] at h2
  exact h2

private theorem natCast_succ_R (n : Nat) :
    ((n + 1 : Nat) : Real1033) = (n : Real1033) + 1 :=
  Semiring.ofNat_succ (α := Real1033) n

private theorem natCast_nonneg_R (n : Nat) : (0 : Real1033) ≤ (n : Real1033) := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    rw [natCast_succ_R]
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one
    grind only

theorem two_pow_pos (k : Nat) : (0 : Real1033) < (2 : Real1033) ^ k := by
  induction k with
  | zero => exact OrderedRing.zero_lt_one
  | succ k ih =>
    change (0 : Real1033) < (2 : Real1033) ^ k * 2
    have h2 : (0 : Real1033) < 2 := by
      have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one
      grind only
    exact OrderedRing.mul_pos ih h2

theorem natCast_lt_two_pow (k : Nat) : (k : Real1033) < (2 : Real1033) ^ k := by
  induction k with
  | zero => exact OrderedRing.zero_lt_one
  | succ k ih =>
    rw [natCast_succ_R]
    change (k : Real1033) + 1 < (2 : Real1033) ^ k * 2
    have hge1 : (1 : Real1033) ≤ (2 : Real1033) ^ k := by
      cases k with
      | zero => exact Std.le_refl _
      | succ m =>
        have hpos := two_pow_pos m
        have hm := natCast_nonneg_R m
        have hlt := ih
        grind only
    grind only

/-- Greatest lower bound in `Real1033`, deduced from `Real1033.least_upper_bound`. -/
theorem greatest_lower_bound (S : Real1033 → Prop) (nonempty : ∃ x, S x)
    (boundedBelow : ∃ l, ∀ x, S x → l ≤ x) :
    ∃ g : Real1033, (∀ x, S x → g ≤ x) ∧ (∀ l, (∀ x, S x → l ≤ x) → l ≤ g) := by
  let T : Real1033 → Prop := fun y => S (-y)
  obtain ⟨x₀, hx₀⟩ := nonempty
  obtain ⟨l₀, hl₀⟩ := boundedBelow
  have hTne : ∃ y, T y := ⟨-x₀, by dsimp [T]; rwa [show -(-x₀) = x₀ by grind only]⟩
  have hTub : ∃ u, ∀ y, T y → y ≤ u :=
    ⟨-l₀, fun y hy => by have := hl₀ (-y) hy; grind only⟩
  obtain ⟨s, hs_up, hs_least⟩ := Real1033.least_upper_bound T hTne hTub
  refine ⟨-s, ?_, ?_⟩
  · intro x hx
    have hmx : T (-x) := by dsimp [T]; rwa [show -(-x) = x by grind only]
    have hle := hs_up (-x) hmx
    grind only
  · intro l hl
    have hml : ∀ y, T y → y ≤ -l := fun y hy => by have := hl (-y) hy; grind only
    have hle := hs_least (-l) hml
    grind only

/-- Archimedean property of `Real1033`, deduced directly from `Real1033.least_upper_bound`. -/
theorem archimedean (x : Real1033) : ∃ n : Nat, x < (n : Real1033) := by
  apply Classical.byContradiction
  intro hno
  have hle : ∀ n : Nat, (n : Real1033) ≤ x := by
    intro n
    apply Classical.byContradiction
    intro hlt
    exact hno ⟨n, hlt⟩
  let S : Real1033 → Prop := fun y => ∃ n : Nat, y = (n : Real1033)
  obtain ⟨s, hs_up, hs_least⟩ := Real1033.least_upper_bound S
    ⟨0, 0, rfl⟩ ⟨x, fun _ ⟨n, hn⟩ => hn ▸ hle n⟩
  have hnot_ub : ¬ (∀ y, S y → y ≤ s - 1) := by
    intro hub
    have := hs_least (s - 1) hub
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one
    grind only
  have hex : ∃ y, S y ∧ s - 1 < y := by
    apply Classical.byContradiction
    intro h
    apply hnot_ub
    intro y hy
    apply Classical.byContradiction
    intro hlt
    exact h ⟨y, hy, hlt⟩
  obtain ⟨y, ⟨n, rfl⟩, hlt⟩ := hex
  have hsucc : s < ((n + 1 : Nat) : Real1033) := by
    rw [natCast_succ_R]
    grind only
  have hup := hs_up ((n + 1 : Nat) : Real1033) ⟨n + 1, rfl⟩
  exact Std.lt_irrefl (Std.lt_of_lt_of_le hsucc hup)

/-- For every `B` and `ε > 0` in `Real1033`, `B / 2^k < ε` for some `k : Nat`. -/
theorem exists_inv_two_pow_lt {B ε : Real1033} (hε : 0 < ε) :
    ∃ k : Nat, B / (2 : Real1033) ^ k < ε := by
  obtain ⟨k, hk⟩ := archimedean (B / ε)
  refine ⟨k, ?_⟩
  have h2k : (k : Real1033) < (2 : Real1033) ^ k := natCast_lt_two_pow k
  have hlt : B / ε < (2 : Real1033) ^ k := Std.lt_trans hk h2k
  have hmul : B < (2 : Real1033) ^ k * ε := (div_lt_iff_of_pos hε).mp hlt
  have hpos := two_pow_pos k
  exact (div_lt_iff_of_pos hpos).mpr (by rw [CommSemiring.mul_comm]; exact hmul)

/-- For every `ε > 0` in `Real1033`, `1 / 2^k < ε` for some `k : Nat`. -/
theorem exists_two_pow_inv_lt {ε : Real1033} (hε : 0 < ε) :
    ∃ k : Nat, (1 : Real1033) / (2 : Real1033) ^ k < ε :=
  exists_inv_two_pow_lt hε

private theorem scalar_two :
    Erdos1033.FiniteBridge.scalar Real1033 2 = (2 : Real1033) := by
  have h1 := Erdos1033.EndToEndBridgeV2.scalar_one (F := Real1033)
  have hadd := Erdos1033.EndToEndBridgeV2.scalar_add (F := Real1033) 1 1
  have h2 : ((1 : Rat) + 1) = 2 := by grind only
  rw [h2, h1] at hadd
  grind only

private theorem scalar_four :
    Erdos1033.FiniteBridge.scalar Real1033 4 = (4 : Real1033) := by
  have h2 := scalar_two
  have hadd := Erdos1033.EndToEndBridgeV2.scalar_add (F := Real1033) 2 2
  have h4 : ((2 : Rat) + 2) = 4 := by grind only
  rw [h4, h2] at hadd
  grind only

private theorem scalar_half :
    Erdos1033.FiniteBridge.scalar Real1033 (1 / 2) = (1 : Real1033) / 2 := by
  have hmul := Erdos1033.EndToEndBridgeV2.scalar_mul (F := Real1033) (1 / 2) 2
  have hq : (1 / 2 : Rat) * 2 = 1 := Rat.div_mul_cancel (by decide)
  rw [hq, Erdos1033.EndToEndBridgeV2.scalar_one, scalar_two] at hmul
  have h2ne : (2 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one
    grind only
  have hstep := congrArg (fun z => z / (2 : Real1033)) hmul.symm
  rw [mul_div_cancel_of_ne_zero h2ne] at hstep
  exact hstep

private theorem scalar_three_halves :
    Erdos1033.FiniteBridge.scalar Real1033 (3 / 2) = (3 : Real1033) / 2 := by
  have hadd := Erdos1033.EndToEndBridgeV2.scalar_add (F := Real1033) 1 (1 / 2)
  have hq : (1 : Rat) + 1 / 2 = 3 / 2 := by
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have hc1 : (1 / 2 : Rat) * 2 = 1 := Rat.div_mul_cancel h2ne
    have hc3 : (3 / 2 : Rat) * 2 = 3 := Rat.div_mul_cancel h2ne
    have hm : ((1 : Rat) + 1 / 2) * 2 = (3 / 2 : Rat) * 2 := by grind only
    have hinv := congrArg (fun z : Rat => z * (2 : Rat)⁻¹) hm
    rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) h2ne,
      Rat.mul_one, Rat.mul_one] at hinv
    exact hinv
  rw [hq, Erdos1033.EndToEndBridgeV2.scalar_one, scalar_half] at hadd
  rw [hadd]
  have h2ne : (2 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one
    grind only
  have hcancel := Field.div_mul_cancel (x := (1 : Real1033)) h2ne
  have hcancel3 := Field.div_mul_cancel (x := (3 : Real1033)) h2ne
  have hmul : (1 + (1 : Real1033) / 2) * 2 = ((3 : Real1033) / 2) * 2 := by
    grind only
  have hdiv := congrArg (fun z => z / (2 : Real1033)) hmul
  rw [mul_div_cancel_of_ne_zero h2ne, mul_div_cancel_of_ne_zero h2ne] at hdiv
  exact hdiv

private theorem scalar_div_four (q : Rat) :
    Erdos1033.FiniteBridge.scalar Real1033 (q / 4) =
    Erdos1033.FiniteBridge.scalar Real1033 q / 4 := by
  have hmul := Erdos1033.EndToEndBridgeV2.scalar_mul (F := Real1033) (q / 4) 4
  have hq : q / 4 * 4 = q := Rat.div_mul_cancel (by decide)
  rw [hq, scalar_four] at hmul
  have h4ne : (4 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one
    grind only
  have hstep := congrArg (fun z => z / (4 : Real1033)) hmul.symm
  rw [mul_div_cancel_of_ne_zero h4ne] at hstep
  exact hstep

end RealHelpers

/-!
================================================================================
SECTION 1: CONVERGENCE, LIMIT LAWS, FINITE SUMS, AND BOLZANO–WEIERSTRASS
================================================================================
-/

section SequencesAndBW

/-- Epsilon-N convergence of a sequence `a : Nat → Real1033` to `L : Real1033`. -/
def Tendsto (a : Nat → Real1033) (L : Real1033) : Prop :=
  ∀ ε : Real1033, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (a n - L) < ε

/-- Strictly increasing subsequence index map `φ : Nat → Nat`. -/
def StrictlyIncreasing (φ : Nat → Nat) : Prop :=
  ∀ m n : Nat, m < n → φ m < φ n

theorem strictlyIncreasing_iff_step {φ : Nat → Nat} :
    StrictlyIncreasing φ ↔ ∀ n : Nat, φ n < φ (n + 1) := by
  constructor
  · intro h n
    exact h n (n + 1) (Nat.lt_succ_self n)
  · intro hstep m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hEq : m = n
      · subst hEq; exact hstep m
      · exact Nat.lt_trans (ih (by omega)) (hstep n)

theorem strictlyIncreasing_id : StrictlyIncreasing id := fun _ _ h => h

theorem strictlyIncreasing_comp {φ ψ : Nat → Nat}
    (hφ : StrictlyIncreasing φ) (hψ : StrictlyIncreasing ψ) :
    StrictlyIncreasing (fun n => φ (ψ n)) :=
  fun m n hmn => hφ (ψ m) (ψ n) (hψ m n hmn)

theorem strictlyIncreasing_ge_id {φ : Nat → Nat}
    (hφ : StrictlyIncreasing φ) (n : Nat) : n ≤ φ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt := hφ n (n + 1) (Nat.lt_succ_self n)
    omega

theorem strictlyIncreasing_mono {φ : Nat → Nat}
    (hφ : StrictlyIncreasing φ) {m n : Nat} (hmn : m ≤ n) : φ m ≤ φ n := by
  by_cases hEq : m = n
  · subst hEq; exact Nat.le_refl _
  · exact Nat.le_of_lt (hφ m n (by omega))

/-- Equivalent `≤ ε` characterization of `Tendsto`. -/
theorem tendsto_iff_le {a : Nat → Real1033} {L : Real1033} :
    Tendsto a L ↔ ∀ ε : Real1033, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (a n - L) ≤ ε := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => Std.le_of_lt (hN n hn)⟩
  · intro h ε hε
    have hhalf : (0 : Real1033) < ε / 2 := by
      have h2 : (0 : Real1033) < 2 := by
        have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
      exact div_pos_of_pos hε h2
    obtain ⟨N, hN⟩ := h (ε / 2) hhalf
    refine ⟨N, fun n hn => ?_⟩
    have hle := hN n hn
    have hlt : ε / 2 < ε := by
      have h2 : (0 : Real1033) < 2 := by
        have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
      exact (div_lt_iff_of_pos h2).mpr (by grind only)
    exact Std.lt_of_le_of_lt hle hlt

theorem tendsto_const (c : Real1033) : Tendsto (fun _ => c) c := by
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  rw [show c - c = (0 : Real1033) by grind only, absR_zero]
  exact hε

theorem tendsto_congr {a b : Nat → Real1033} {L : Real1033}
    (h : ∀ n, a n = b n) (ha : Tendsto a L) : Tendsto b L := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨N, fun n hn => by rw [← h n]; exact hN n hn⟩

theorem tendsto_subseq {a : Nat → Real1033} {L : Real1033} {φ : Nat → Nat}
    (ha : Tendsto a L) (hφ : StrictlyIncreasing φ) :
    Tendsto (fun n => a (φ n)) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨N, fun n hn => hN (φ n) (Nat.le_trans hn (strictlyIncreasing_ge_id hφ n))⟩

/-- Uniqueness of limits in `Real1033`. -/
theorem tendsto_unique {a : Nat → Real1033} {L₁ L₂ : Real1033}
    (h₁ : Tendsto a L₁) (h₂ : Tendsto a L₂) : L₁ = L₂ := by
  apply Classical.byContradiction
  intro hne
  have hgap : (0 : Real1033) < absR (L₁ - L₂) := absR_pos_of_ne_zero (by grind only)
  have h2 : (0 : Real1033) < 2 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have heps : (0 : Real1033) < absR (L₁ - L₂) / 2 := div_pos_of_pos hgap h2
  obtain ⟨N₁, hN₁⟩ := h₁ _ heps
  obtain ⟨N₂, hN₂⟩ := h₂ _ heps
  let n := max N₁ N₂
  have d1 := hN₁ n (Nat.le_max_left N₁ N₂)
  have d2 := hN₂ n (Nat.le_max_right N₁ N₂)
  have htri := absR_triangle L₁ (a n) L₂
  rw [absR_sub_comm L₁ (a n)] at htri
  have hsum : absR (L₁ - L₂) / 2 + absR (L₁ - L₂) / 2 = absR (L₁ - L₂) := by
    have h2ne : (2 : Real1033) ≠ 0 := by grind only
    have hc := Field.div_mul_cancel (x := absR (L₁ - L₂)) h2ne
    grind only
  grind only

/-- Order preservation for convergent sequences: `a n ≤ b n` implies `La ≤ Lb`. -/
theorem tendsto_le {a b : Nat → Real1033} {La Lb : Real1033}
    (ha : Tendsto a La) (hb : Tendsto b Lb) (hle : ∀ n, a n ≤ b n) : La ≤ Lb := by
  apply Classical.byContradiction
  intro hgt
  have hpos : (0 : Real1033) < La - Lb := by grind only
  have h2 : (0 : Real1033) < 2 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have heps : (0 : Real1033) < (La - Lb) / 2 := div_pos_of_pos hpos h2
  obtain ⟨N₁, hN₁⟩ := ha _ heps
  obtain ⟨N₂, hN₂⟩ := hb _ heps
  let n := max N₁ N₂
  have d1 := absR_lt_iff.mp (hN₁ n (Nat.le_max_left N₁ N₂))
  have d2 := absR_lt_iff.mp (hN₂ n (Nat.le_max_right N₁ N₂))
  have hbn := hle n
  have hsum : (La - Lb) / 2 + (La - Lb) / 2 = La - Lb := by
    have h2ne : (2 : Real1033) ≠ 0 := by grind only
    have hc := Field.div_mul_cancel (x := La - Lb) h2ne
    grind only
  grind only

theorem tendsto_const_le {a : Nat → Real1033} {L c : Real1033}
    (ha : Tendsto a L) (hle : ∀ n, c ≤ a n) : c ≤ L :=
  tendsto_le (tendsto_const c) ha hle

theorem tendsto_le_const {a : Nat → Real1033} {L c : Real1033}
    (ha : Tendsto a L) (hle : ∀ n, a n ≤ c) : L ≤ c :=
  tendsto_le ha (tendsto_const c) hle

/-- Linearity (addition) of limits. -/
theorem tendsto_add {a b : Nat → Real1033} {La Lb : Real1033}
    (ha : Tendsto a La) (hb : Tendsto b Lb) :
    Tendsto (fun n => a n + b n) (La + Lb) := by
  intro ε hε
  have h2 : (0 : Real1033) < 2 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have heps : (0 : Real1033) < ε / 2 := div_pos_of_pos hε h2
  obtain ⟨N₁, hN₁⟩ := ha _ heps
  obtain ⟨N₂, hN₂⟩ := hb _ heps
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn)
  have d2 := hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn)
  have htri := absR_add_le (a n - La) (b n - Lb)
  rw [show (a n + b n) - (La + Lb) = (a n - La) + (b n - Lb) by grind only]
  have hsum : ε / 2 + ε / 2 = ε := by
    have h2ne : (2 : Real1033) ≠ 0 := by grind only
    have hc := Field.div_mul_cancel (x := ε) h2ne
    grind only
  grind only

theorem tendsto_neg {a : Nat → Real1033} {L : Real1033}
    (ha : Tendsto a L) : Tendsto (fun n => -a n) (-L) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [show -a n - -L = -(a n - L) by grind only, absR_neg]
  exact hN n hn

theorem tendsto_sub {a b : Nat → Real1033} {La Lb : Real1033}
    (ha : Tendsto a La) (hb : Tendsto b Lb) :
    Tendsto (fun n => a n - b n) (La - Lb) :=
  tendsto_add ha (tendsto_neg hb)

/-- Linearity (scalar multiplication) of limits. -/
theorem tendsto_const_mul (c : Real1033) {a : Nat → Real1033} {L : Real1033}
    (ha : Tendsto a L) : Tendsto (fun n => c * a n) (c * L) := by
  intro ε hε
  have hden : (0 : Real1033) < absR c + 1 := by
    have hc := absR_nonneg c
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one
    grind only
  have hδ : (0 : Real1033) < ε / (absR c + 1) := div_pos_of_pos hε hden
  obtain ⟨N, hN⟩ := ha _ hδ
  refine ⟨N, fun n hn => ?_⟩
  rw [show c * a n - c * L = c * (a n - L) by grind only, absR_mul]
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt (hN n hn)) (absR_nonneg c)
  have h2 := OrderedRing.mul_lt_mul_of_pos_right
    (show absR c < absR c + 1 by have h1' : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only)
    hδ
  have hcancel : (absR c + 1) * (ε / (absR c + 1)) = ε := by
    rw [CommSemiring.mul_comm]
    exact Field.div_mul_cancel (by grind only)
  rw [hcancel] at h2
  exact Std.lt_of_le_of_lt h1 h2

theorem tendsto_div_const {a : Nat → Real1033} {L : Real1033} (c : Real1033)
    (ha : Tendsto a L) : Tendsto (fun n => a n / c) (L / c) := by
  have h := tendsto_const_mul c⁻¹ ha
  exact tendsto_congr (fun n => by rw [Field.div_eq_mul_inv, CommSemiring.mul_comm])
    (by rwa [CommSemiring.mul_comm, ← Field.div_eq_mul_inv] at h)

/-- Finite sum over a list in `Real1033`. -/
def finSumR {α : Type} : List α → (α → Real1033) → Real1033
  | [], _ => 0
  | x :: xs, f => f x + finSumR xs f

theorem finSumR_congr {α : Type} (xs : List α) {f g : α → Real1033}
    (h : ∀ x ∈ xs, f x = g x) : finSumR xs f = finSumR xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [finSumR]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem finSumR_add {α : Type} (xs : List α) (f g : α → Real1033) :
    finSumR xs (fun x => f x + g x) = finSumR xs f + finSumR xs g := by
  induction xs with
  | nil => simp only [finSumR]; grind only
  | cons x xs ih => simp only [finSumR, ih]; grind only

theorem finSumR_scale {α : Type} (xs : List α) (c : Real1033) (f : α → Real1033) :
    finSumR xs (fun x => c * f x) = c * finSumR xs f := by
  induction xs with
  | nil => simp only [finSumR]; grind only
  | cons x xs ih => simp only [finSumR, ih]; grind only

theorem finSumR_mono {α : Type} (xs : List α) {f g : α → Real1033}
    (h : ∀ x ∈ xs, f x ≤ g x) : finSumR xs f ≤ finSumR xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    simp only [finSumR]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    grind only

/-- Finite-sum convergence over any list `xs`. -/
theorem tendsto_finSum {α : Type} (xs : List α) (f : Nat → α → Real1033) (L : α → Real1033)
    (h : ∀ x ∈ xs, Tendsto (fun n => f n x) (L x)) :
    Tendsto (fun n => finSumR xs (f n)) (finSumR xs L) := by
  induction xs with
  | nil => exact tendsto_const 0
  | cons x xs ih =>
    simp only [finSumR]
    exact tendsto_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Indexed finite sum `∑_{j < k} f j` in `Real1033`. -/
def finSumNat : Nat → (Nat → Real1033) → Real1033
  | 0, _ => 0
  | k + 1, f => finSumNat k f + f k

theorem finSumNat_congr {k : Nat} {f g : Nat → Real1033}
    (h : ∀ j, j < k → f j = g j) : finSumNat k f = finSumNat k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSumNat]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem finSumNat_add (k : Nat) (f g : Nat → Real1033) :
    finSumNat k (fun j => f j + g j) = finSumNat k f + finSumNat k g := by
  induction k with
  | zero => simp only [finSumNat]; grind only
  | succ k ih => simp only [finSumNat, ih]; grind only

theorem finSumNat_scale (k : Nat) (c : Real1033) (f : Nat → Real1033) :
    finSumNat k (fun j => c * f j) = c * finSumNat k f := by
  induction k with
  | zero => simp only [finSumNat]; grind only
  | succ k ih => simp only [finSumNat, ih]; grind only

theorem finSumNat_const (k : Nat) (c : Real1033) :
    finSumNat k (fun _ => c) = (k : Real1033) * c := by
  induction k with
  | zero => simp only [finSumNat]; change (0 : Real1033) = 0 * c; grind only
  | succ k ih =>
    simp only [finSumNat, ih, natCast_succ_R]
    grind only

theorem finSumNat_mono {k : Nat} {f g : Nat → Real1033}
    (h : ∀ j, j < k → f j ≤ g j) : finSumNat k f ≤ finSumNat k g := by
  induction k with
  | zero => exact Std.le_refl _
  | succ k ih =>
    simp only [finSumNat]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    grind only

private theorem finSumNat_eq_of_eq {n₁ n₂ : Nat} (h : n₁ = n₂) (f : Nat → Real1033) :
    finSumNat n₁ f = finSumNat n₂ f := h ▸ rfl

theorem finSumNat_double (k : Nat) (f : Nat → Real1033) :
    finSumNat (2 * k) f = finSumNat k (fun j => f (2 * j) + f (2 * j + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    simp only [finSumNat, ih]
    grind only

/-- Indexed finite-sum convergence `∑_{j < k} f n j → ∑_{j < k} L j`. -/
theorem tendsto_finSumNat (k : Nat) (f : Nat → Nat → Real1033) (L : Nat → Real1033)
    (h : ∀ j, j < k → Tendsto (fun n => f n j) (L j)) :
    Tendsto (fun n => finSumNat k (f n)) (finSumNat k L) := by
  induction k with
  | zero => exact tendsto_const 0
  | succ k ih =>
    simp only [finSumNat]
    exact tendsto_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

private def InfOften (a : Nat → Real1033) (u v : Real1033) : Prop :=
  ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ u ≤ a n ∧ a n ≤ v

private theorem infOften_split {a : Nat → Real1033} {u v : Real1033}
    (h : InfOften a u v) :
    InfOften a u ((u + v) / 2) ∨ InfOften a ((u + v) / 2) v := by
  apply Classical.byContradiction
  intro hno
  have h1 : ¬ InfOften a u ((u + v) / 2) := fun hl => hno (Or.inl hl)
  have h2 : ¬ InfOften a ((u + v) / 2) v := fun hr => hno (Or.inr hr)
  have hex1 : ∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n → ¬ (u ≤ a n ∧ a n ≤ (u + v) / 2) := by
    apply Classical.byContradiction
    intro hall
    apply h1
    intro N₁
    apply Classical.byContradiction
    intro hne
    exact hall ⟨N₁, fun n hn hgood => hne ⟨n, hn, hgood⟩⟩
  have hex2 : ∃ N₂ : Nat, ∀ n : Nat, N₂ ≤ n → ¬ ((u + v) / 2 ≤ a n ∧ a n ≤ v) := by
    apply Classical.byContradiction
    intro hall
    apply h2
    intro N₂
    apply Classical.byContradiction
    intro hne
    exact hall ⟨N₂, fun n hn hgood => hne ⟨n, hn, hgood⟩⟩
  obtain ⟨N₁, hN₁⟩ := hex1
  obtain ⟨N₂, hN₂⟩ := hex2
  obtain ⟨n, hn, hlo, hhi⟩ := h (max N₁ N₂)
  rcases Std.le_total (a := a n) (b := (u + v) / 2) with hmid | hmid
  · exact hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn) ⟨hlo, hmid⟩
  · exact hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn) ⟨hmid, hhi⟩

private def bwStep (a : Nat → Real1033) (p : Real1033 × Real1033) : Real1033 × Real1033 :=
  let m := (p.1 + p.2) / 2
  if InfOften a p.1 m then (p.1, m) else (m, p.2)

private def bwInterval (a : Nat → Real1033) (lo hi : Real1033) : Nat → Real1033 × Real1033
  | 0 => (lo, hi)
  | k + 1 => bwStep a (bwInterval a lo hi k)

/-- **Bolzano–Weierstrass Theorem in `Real1033`**:
every bounded sequence `a : Nat → Real1033` in `[lo, hi]` admits a strictly
increasing subsequence `φ` converging to a limit `L ∈ [lo, hi]`. -/
theorem bolzano_weierstrass {a : Nat → Real1033} {lo hi : Real1033}
    (hbound : ∀ n : Nat, lo ≤ a n ∧ a n ≤ hi) :
    ∃ φ : Nat → Nat, ∃ L : Real1033,
      StrictlyIncreasing φ ∧ (lo ≤ L ∧ L ≤ hi) ∧ Tendsto (fun n => a (φ n)) L := by
  have hlo_hi : lo ≤ hi := Std.le_trans (hbound 0).1 (hbound 0).2
  have h2ne : (2 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have h2pos : (0 : Real1033) < 2 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  let I := bwInterval a lo hi
  have hInf : ∀ k : Nat, InfOften a (I k).1 (I k).2 := by
    intro k
    induction k with
    | zero =>
      intro N
      exact ⟨N, Nat.le_refl N, hbound N⟩
    | succ k ih =>
      change InfOften a (bwStep a (I k)).1 (bwStep a (I k)).2
      unfold bwStep
      by_cases hleft : InfOften a (I k).1 (((I k).1 + (I k).2) / 2)
      · simp only [hleft, ↓reduceIte]
      · simp only [hleft, ↓reduceIte]
        rcases infOften_split ih with hl | hr
        · exact False.elim (hleft hl)
        · exact hr
  have hord : ∀ k : Nat, (I k).1 ≤ (I k).2 := by
    intro k
    obtain ⟨n, _, h1, h2⟩ := hInf k 0
    exact Std.le_trans h1 h2
  have hstep : ∀ k : Nat, (I k).1 ≤ (I (k + 1)).1 ∧ (I (k + 1)).2 ≤ (I k).2 := by
    intro k
    have hk := hord k
    have hmid1 : (I k).1 ≤ ((I k).1 + (I k).2) / 2 :=
      (le_div_iff_of_pos h2pos).mpr (by grind only)
    have hmid2 : ((I k).1 + (I k).2) / 2 ≤ (I k).2 :=
      (div_le_iff_of_pos h2pos).mpr (by grind only)
    change (I k).1 ≤ (bwStep a (I k)).1 ∧ (bwStep a (I k)).2 ≤ (I k).2
    unfold bwStep
    by_cases hleft : InfOften a (I k).1 (((I k).1 + (I k).2) / 2)
    · simp only [hleft, ↓reduceIte]; exact ⟨Std.le_refl _, hmid2⟩
    · simp only [hleft, ↓reduceIte]; exact ⟨hmid1, Std.le_refl _⟩
  have hnest : ∀ j k : Nat, j ≤ k → (I j).1 ≤ (I k).1 ∧ (I k).2 ≤ (I j).2 := by
    intro j k hjk
    induction k with
    | zero =>
      have hj : j = 0 := by omega
      subst hj
      exact ⟨Std.le_refl _, Std.le_refl _⟩
    | succ k ih =>
      by_cases hEq : j = k + 1
      · subst hEq; exact ⟨Std.le_refl _, Std.le_refl _⟩
      · obtain ⟨h1, h2⟩ := ih (by omega)
        obtain ⟨s1, s2⟩ := hstep k
        exact ⟨Std.le_trans h1 s1, Std.le_trans s2 h2⟩
  have hcross : ∀ j k : Nat, (I j).1 ≤ (I k).2 := by
    intro j k
    let m := max j k
    have hj := (hnest j m (Nat.le_max_left j k)).1
    have hk := (hnest k m (Nat.le_max_right j k)).2
    exact Std.le_trans hj (Std.le_trans (hord m) hk)
  have hwidth : ∀ k : Nat, (I k).2 - (I k).1 = (hi - lo) / (2 : Real1033) ^ k := by
    intro k
    induction k with
    | zero =>
      change hi - lo = (hi - lo) / 1
      rw [Field.div_eq_mul_inv]
      have h1inv : (1 : Real1033)⁻¹ = 1 := by
        have h1ne : (1 : Real1033) ≠ 0 := by
          have h01 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
        have hc := Field.mul_inv_cancel h1ne
        rwa [Semiring.one_mul] at hc
      rw [h1inv, Semiring.mul_one]
    | succ k ih =>
      have hhalf : (I (k + 1)).2 - (I (k + 1)).1 = ((I k).2 - (I k).1) / 2 := by
        change (bwStep a (I k)).2 - (bwStep a (I k)).1 = ((I k).2 - (I k).1) / 2
        unfold bwStep
        have hcancel1 := Field.div_mul_cancel (x := (I k).1 + (I k).2) h2ne
        have hcancel2 := Field.div_mul_cancel (x := (I k).2 - (I k).1) h2ne
        by_cases hleft : InfOften a (I k).1 (((I k).1 + (I k).2) / 2)
        · simp only [hleft, ↓reduceIte]
          have hm : (((I k).1 + (I k).2) / 2 - (I k).1) * 2 = (((I k).2 - (I k).1) / 2) * 2 := by
            grind only
          have hd := congrArg (fun z => z / (2 : Real1033)) hm
          rw [mul_div_cancel_of_ne_zero h2ne, mul_div_cancel_of_ne_zero h2ne] at hd
          exact hd
        · simp only [hleft, ↓reduceIte]
          have hm : ((I k).2 - ((I k).1 + (I k).2) / 2) * 2 = (((I k).2 - (I k).1) / 2) * 2 := by
            grind only
          have hd := congrArg (fun z => z / (2 : Real1033)) hm
          rw [mul_div_cancel_of_ne_zero h2ne, mul_div_cancel_of_ne_zero h2ne] at hd
          exact hd
      rw [hhalf, ih]
      have hpkne : (2 : Real1033) ^ k ≠ 0 := by have := two_pow_pos k; grind only
      exact div_div_eq_div_mul hpkne h2ne
  let S : Real1033 → Prop := fun x => ∃ k : Nat, x = (I k).1
  obtain ⟨L, hL_up, hL_least⟩ := Real1033.least_upper_bound S
    ⟨lo, 0, rfl⟩ ⟨hi, fun _ ⟨k, hk⟩ => hk ▸ hcross k 0⟩
  have hL_in : ∀ k : Nat, (I k).1 ≤ L ∧ L ≤ (I k).2 := by
    intro k
    exact ⟨hL_up (I k).1 ⟨k, rfl⟩, hL_least (I k).2 (fun _ ⟨j, hj⟩ => hj ▸ hcross j k)⟩
  let nextIdx : (k : Nat) → (start : Nat) → Nat :=
    fun k start => (hInf k start).choose
  have hnextSpec : ∀ k start,
      start ≤ nextIdx k start ∧ (I k).1 ≤ a (nextIdx k start) ∧ a (nextIdx k start) ≤ (I k).2 :=
    fun k start => (hInf k start).choose_spec
  let φ : Nat → Nat := Nat.rec (nextIdx 0 0) (fun k prev => nextIdx (k + 1) (prev + 1))
  have hφ_inc : StrictlyIncreasing φ := by
    apply strictlyIncreasing_iff_step.mpr
    intro k
    have hge := (hnextSpec (k + 1) (φ k + 1)).1
    change φ k < nextIdx (k + 1) (φ k + 1)
    omega
  have hφ_in : ∀ k : Nat, (I k).1 ≤ a (φ k) ∧ a (φ k) ≤ (I k).2 := by
    intro k
    cases k with
    | zero => exact (hnextSpec 0 0).2
    | succ k => exact (hnextSpec (k + 1) (φ k + 1)).2
  refine ⟨φ, L, hφ_inc, hL_in 0, ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := exists_inv_two_pow_lt (B := hi - lo) hε
  refine ⟨K, fun k hk => ?_⟩
  have hnk := hnest K k hk
  have ha_inK : (I K).1 ≤ a (φ k) ∧ a (φ k) ≤ (I K).2 :=
    ⟨Std.le_trans hnk.1 (hφ_in k).1, Std.le_trans (hφ_in k).2 hnk.2⟩
  have habs := absR_le_of_bounds ha_inK (hL_in K)
  rw [hwidth K] at habs
  exact Std.lt_of_le_of_lt habs hK

/-- Bolzano–Weierstrass specialized to the unit interval `[0, 1]`. -/
theorem bolzano_weierstrass_unit {a : Nat → Real1033}
    (hbound : ∀ n : Nat, (0 : Real1033) ≤ a n ∧ a n ≤ 1) :
    ∃ φ : Nat → Nat, ∃ L : Real1033,
      StrictlyIncreasing φ ∧ ((0 : Real1033) ≤ L ∧ L ≤ 1) ∧ Tendsto (fun n => a (φ n)) L :=
  bolzano_weierstrass hbound

end SequencesAndBW

/-!
================================================================================
SECTION 2: COUNTABLE CANTOR DIAGONALIZATION (`∏_k [lo k, hi k]` AND `[0, 1]^Nat`)
================================================================================
-/

section CantorDiagonal

private structure DiagNode (lo hi : Nat → Real1033) (f : Nat → Nat → Real1033) (k : Nat) where
  seq : Nat → Nat
  inc : StrictlyIncreasing seq
  lim : Real1033
  limBounds : lo k ≤ lim ∧ lim ≤ hi k
  conv : Tendsto (fun n => f (seq n) k) lim

private def diagNext {lo hi : Nat → Real1033} {f : Nat → Nat → Real1033}
    (hf : ∀ n k, lo k ≤ f n k ∧ f n k ≤ hi k)
    (k : Nat) (prev : DiagNode lo hi f k) :
    { σ : Nat → Nat // StrictlyIncreasing σ } × DiagNode lo hi f (k + 1) :=
  let hbw := bolzano_weierstrass (a := fun n => f (prev.seq n) (k + 1))
    (lo := lo (k + 1)) (hi := hi (k + 1)) (fun n => hf (prev.seq n) (k + 1))
  let σ := hbw.choose
  let L := hbw.choose_spec.choose
  let hspec := hbw.choose_spec.choose_spec
  (⟨σ, hspec.1⟩,
   ⟨fun n => prev.seq (σ n), strictlyIncreasing_comp prev.inc hspec.1,
    L, hspec.2.1, hspec.2.2⟩)

private def diagChain {lo hi : Nat → Real1033} {f : Nat → Nat → Real1033}
    (hf : ∀ n k, lo k ≤ f n k ∧ f n k ≤ hi k) : (k : Nat) → DiagNode lo hi f k
  | 0 =>
    let hbw := bolzano_weierstrass (a := fun n => f n 0) (lo := lo 0) (hi := hi 0)
      (fun n => hf n 0)
    ⟨hbw.choose, hbw.choose_spec.choose_spec.1,
     hbw.choose_spec.choose, hbw.choose_spec.choose_spec.2.1,
     hbw.choose_spec.choose_spec.2.2⟩
  | k + 1 => (diagNext hf k (diagChain hf k)).2

private def diagFactor {lo hi : Nat → Real1033} {f : Nat → Nat → Real1033}
    (hf : ∀ n k, lo k ≤ f n k ∧ f n k ≤ hi k) (k : Nat) :
    { σ : Nat → Nat // StrictlyIncreasing σ } :=
  (diagNext hf k (diagChain hf k)).1

private theorem diagChain_succ_seq {lo hi : Nat → Real1033} {f : Nat → Nat → Real1033}
    (hf : ∀ n k, lo k ≤ f n k ∧ f n k ≤ hi k) (k n : Nat) :
    (diagChain hf (k + 1)).seq n = (diagChain hf k).seq ((diagFactor hf k).val n) := rfl

private def diagRelFactor {lo hi : Nat → Real1033} {f : Nat → Nat → Real1033}
    (hf : ∀ n k, lo k ≤ f n k ∧ f n k ≤ hi k) (k : Nat) :
    (d : Nat) → { τ : Nat → Nat // StrictlyIncreasing τ }
  | 0 => ⟨id, strictlyIncreasing_id⟩
  | d + 1 =>
    let prev := diagRelFactor hf k d
    let step := diagFactor hf (k + d)
    ⟨fun n => prev.val (step.val n), strictlyIncreasing_comp prev.property step.property⟩

private theorem diagChain_add_seq {lo hi : Nat → Real1033} {f : Nat → Nat → Real1033}
    (hf : ∀ n k, lo k ≤ f n k ∧ f n k ≤ hi k) (k d n : Nat) :
    (diagChain hf (k + d)).seq n = (diagChain hf k).seq ((diagRelFactor hf k d).val n) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [show k + (d + 1) = (k + d) + 1 by omega, diagChain_succ_seq, ih]
    rfl

/-- **Countable Cantor Diagonalization on `∏_{k : Nat} [lo k, hi k]`**:
every coordinatewise-bounded sequence of functions `f : Nat → Nat → Real1033`
admits a single strictly increasing subsequence `φ` converging at EVERY coordinate `k`. -/
theorem cantor_diagonal_bounded {lo hi : Nat → Real1033} {f : Nat → Nat → Real1033}
    (hf : ∀ n k : Nat, lo k ≤ f n k ∧ f n k ≤ hi k) :
    ∃ φ : Nat → Nat, ∃ g : Nat → Real1033,
      StrictlyIncreasing φ ∧
      (∀ k : Nat, lo k ≤ g k ∧ g k ≤ hi k) ∧
      (∀ k : Nat, Tendsto (fun n => f (φ n) k) (g k)) := by
  let φ : Nat → Nat := fun n => (diagChain hf n).seq n
  let g : Nat → Real1033 := fun k => (diagChain hf k).lim
  have hφ : StrictlyIncreasing φ := by
    apply strictlyIncreasing_iff_step.mpr
    intro n
    change (diagChain hf n).seq n < (diagChain hf (n + 1)).seq (n + 1)
    rw [diagChain_succ_seq]
    have hstep := strictlyIncreasing_ge_id (diagFactor hf n).property (n + 1)
    exact (diagChain hf n).inc n ((diagFactor hf n).val (n + 1)) (by omega)
  refine ⟨φ, g, hφ, fun k => (diagChain hf k).limBounds, ?_⟩
  intro k ε hε
  obtain ⟨N, hN⟩ := (diagChain hf k).conv ε hε
  refine ⟨max N k, fun n hn => ?_⟩
  have hkn : k ≤ n := Nat.le_trans (Nat.le_max_right N k) hn
  have hNn : N ≤ n := Nat.le_trans (Nat.le_max_left N k) hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  change absR (f ((diagChain hf (k + d)).seq (k + d)) k - (diagChain hf k).lim) < ε
  rw [diagChain_add_seq]
  have hge := strictlyIncreasing_ge_id (diagRelFactor hf k d).property (k + d)
  exact hN ((diagRelFactor hf k d).val (k + d)) (Nat.le_trans hNn hge)

/-- **Countable Cantor Diagonalization on `[0, 1]^Nat`**:
every sequence of functions `f : Nat → Nat → Real1033` with `0 ≤ f n k ≤ 1`
has a single strictly increasing subsequence `φ` converging at EVERY `k : Nat`
to a limit `g k ∈ [0, 1]`. -/
theorem cantor_diagonal_unit {f : Nat → Nat → Real1033}
    (hf : ∀ n k : Nat, (0 : Real1033) ≤ f n k ∧ f n k ≤ 1) :
    ∃ φ : Nat → Nat, ∃ g : Nat → Real1033,
      StrictlyIncreasing φ ∧
      (∀ k : Nat, (0 : Real1033) ≤ g k ∧ g k ≤ 1) ∧
      (∀ k : Nat, Tendsto (fun n => f (φ n) k) (g k)) :=
  cantor_diagonal_bounded (lo := fun _ => 0) (hi := fun _ => 1) hf

end CantorDiagonal

/-!
================================================================================
SECTION 3: DYADIC-CELL INDEXING, STEP-GRAPHON DYADIC AVERAGES, AND WEAK-* LIMIT
================================================================================
-/

section DyadicGraphonCompactness

/-- A dyadic square `D_{m, i, j} = [i/2^m, (i+1)/2^m) × [j/2^m, (j+1)/2^m) ⊆ [0, 1)²`. -/
structure DyadicCell where
  level : Nat
  row : Nat
  col : Nat
  row_lt : row < 2 ^ level
  col_lt : col < 2 ^ level

theorem child0_lt {m i : Nat} (hi : i < 2 ^ m) : 2 * i < 2 ^ (m + 1) := by
  rw [Nat.pow_succ]; omega

theorem child1_lt {m i : Nat} (hi : i < 2 ^ m) : 2 * i + 1 < 2 ^ (m + 1) := by
  rw [Nat.pow_succ]; omega

private theorem four_pow_eq (m : Nat) : 4 ^ m = 2 ^ m * 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ih]
    have hmul : (2 ^ m * 2) * (2 ^ m * 2) = (2 ^ m * 2 ^ m) * 4 := by
      calc (2 ^ m * 2) * (2 ^ m * 2)
          = 2 ^ m * (2 * (2 ^ m * 2)) := Nat.mul_assoc ..
        _ = 2 ^ m * ((2 ^ m * 2) * 2) := by rw [Nat.mul_comm 2 (2 ^ m * 2)]
        _ = 2 ^ m * (2 ^ m * (2 * 2)) := by rw [Nat.mul_assoc (2 ^ m) 2 2]
        _ = (2 ^ m * 2 ^ m) * 4 := by rw [← Nat.mul_assoc]
    exact hmul.symm

private theorem four_pow_pos (m : Nat) : 0 < 4 ^ m := by
  rw [four_pow_eq]
  exact Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos m)

/-- Cumulative number of dyadic squares at levels strictly below `m`. -/
def levelOffset : Nat → Nat
  | 0 => 0
  | m + 1 => levelOffset m + 4 ^ m

/-- Explicit bijection `DyadicCell → Nat`. -/
def encodeCell (c : DyadicCell) : Nat :=
  levelOffset c.level + (c.row * 2 ^ c.level + c.col)

private def decodeAux (m k : Nat) : DyadicCell :=
  if h : k < 4 ^ m then
    ⟨m, k / 2 ^ m, k % 2 ^ m,
      Nat.div_lt_of_lt_mul (four_pow_eq m ▸ h),
      Nat.mod_lt k (Nat.two_pow_pos m)⟩
  else
    decodeAux (m + 1) (k - 4 ^ m)
termination_by k
decreasing_by
  have hpos := four_pow_pos m
  omega

/-- Explicit inverse bijection `Nat → DyadicCell`. -/
def decodeCell (k : Nat) : DyadicCell := decodeAux 0 k

private def sum4 (j : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 4 ^ j + sum4 (j + 1) d

private theorem sum4_succ_right (j d : Nat) :
    sum4 j (d + 1) = sum4 j d + 4 ^ (j + d) := by
  induction d generalizing j with
  | zero => simp [sum4]
  | succ d ih =>
    change 4 ^ j + sum4 (j + 1) (d + 1) = 4 ^ j + sum4 (j + 1) d + 4 ^ (j + (d + 1))
    rw [ih (j + 1)]
    have hidx : j + 1 + d = j + (d + 1) := by omega
    rw [hidx, Nat.add_assoc]

private theorem sum4_zero_eq_levelOffset (m : Nat) : sum4 0 m = levelOffset m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum4_succ_right, ih, Nat.zero_add]
    rfl

private theorem dyadicCell_eq {m₁ m₂ i₁ i₂ j₁ j₂ : Nat}
    {hi₁ : i₁ < 2 ^ m₁} {hj₁ : j₁ < 2 ^ m₁} {hi₂ : i₂ < 2 ^ m₂} {hj₂ : j₂ < 2 ^ m₂}
    (hm : m₁ = m₂) (hi : i₁ = i₂) (hj : j₁ = j₂) :
    DyadicCell.mk m₁ i₁ j₁ hi₁ hj₁ = DyadicCell.mk m₂ i₂ j₂ hi₂ hj₂ := by
  subst hm; subst hi; subst hj; rfl

private theorem decodeAux_sum4 (d j r : Nat) (hr : r < 4 ^ (j + d)) :
    decodeAux j (sum4 j d + r) =
      ⟨j + d, r / 2 ^ (j + d), r % 2 ^ (j + d),
        Nat.div_lt_of_lt_mul (four_pow_eq (j + d) ▸ hr),
        Nat.mod_lt r (Nat.two_pow_pos (j + d))⟩ := by
  induction d generalizing j r with
  | zero =>
    rw [Nat.add_zero] at hr
    simp only [sum4, Nat.zero_add, Nat.add_zero]
    unfold decodeAux
    simp only [hr, ↓reduceDIte]
  | succ d ih =>
    simp only [sum4]
    unfold decodeAux
    have hnot : ¬ (4 ^ j + sum4 (j + 1) d + r < 4 ^ j) := by omega
    simp only [hnot, ↓reduceDIte]
    have hsub : 4 ^ j + sum4 (j + 1) d + r - 4 ^ j = sum4 (j + 1) d + r := by omega
    rw [hsub]
    have hidx : j + 1 + d = j + (d + 1) := by omega
    have hstep := ih (j + 1) r (hidx.symm ▸ hr)
    rw [hstep]
    exact dyadicCell_eq hidx (by rw [hidx]) (by rw [hidx])

theorem decodeCell_encodeCell (c : DyadicCell) : decodeCell (encodeCell c) = c := by
  cases c with
  | mk m i j hi hj =>
    unfold decodeCell encodeCell
    rw [← sum4_zero_eq_levelOffset m]
    let r := i * 2 ^ m + j
    have hr : r < 4 ^ (0 + m) := by
      rw [Nat.zero_add, four_pow_eq]
      have hi1 : i + 1 ≤ 2 ^ m := hi
      have hmul : (i + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hi1
      have hexp : (i + 1) * 2 ^ m = i * 2 ^ m + 2 ^ m := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hdec := decodeAux_sum4 m 0 r hr
    have hdiv : r / 2 ^ m = i := by
      dsimp [r]
      rw [Nat.mul_comm i (2 ^ m), Nat.mul_add_div (Nat.two_pow_pos m),
        Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : r % 2 ^ m = j := by
      dsimp [r]
      rw [Nat.mul_comm i (2 ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rw [hdec]
    simp only [Nat.zero_add, hdiv, hmod]

private theorem encodeCell_decodeAux (k m : Nat) :
    encodeCell (decodeAux m k) = levelOffset m + k := by
  induction k using Nat.strongRecOn generalizing m with
  | ind k ih =>
    unfold decodeAux
    split
    · case isTrue h =>
      unfold encodeCell
      dsimp only
      rw [Nat.mul_comm (k / 2 ^ m) (2 ^ m), Nat.div_add_mod]
    · case isFalse h =>
      have hpos := four_pow_pos m
      have hlt : k - 4 ^ m < k := by omega
      rw [ih (k - 4 ^ m) hlt (m + 1)]
      simp only [levelOffset]
      omega

theorem encodeCell_decodeCell (k : Nat) : encodeCell (decodeCell k) = k := by
  unfold decodeCell
  rw [encodeCell_decodeAux k 0]
  simp only [levelOffset, Nat.zero_add]

/-- A symmetric `[0, 1]`-valued dyadic additive cell functional on `[0, 1)²`.
`eval m i j hi hj` is the exact average `(2^m)² ∫_{D_{m,i,j}} W(x, y) dx dy`
over the dyadic square `D_{m,i,j}`. -/
structure DyadicCellFunctional where
  eval : (m i j : Nat) → i < 2 ^ m → j < 2 ^ m → Real1033
  bounds : ∀ m i j (hi : i < 2 ^ m) (hj : j < 2 ^ m),
    (0 : Real1033) ≤ eval m i j hi hj ∧ eval m i j hi hj ≤ 1
  symm : ∀ m i j (hi : i < 2 ^ m) (hj : j < 2 ^ m),
    eval m i j hi hj = eval m j i hj hi
  subdiv : ∀ m i j (hi : i < 2 ^ m) (hj : j < 2 ^ m),
    eval m i j hi hj =
      (eval (m + 1) (2 * i) (2 * j) (child0_lt hi) (child0_lt hj) +
       eval (m + 1) (2 * i) (2 * j + 1) (child0_lt hi) (child1_lt hj) +
       eval (m + 1) (2 * i + 1) (2 * j) (child1_lt hi) (child0_lt hj) +
       eval (m + 1) (2 * i + 1) (2 * j + 1) (child1_lt hi) (child1_lt hj)) / 4

namespace DyadicCellFunctional

/-- Evaluate a dyadic cell functional at a bundled `DyadicCell`. -/
def evalCell (A : DyadicCellFunctional) (c : DyadicCell) : Real1033 :=
  A.eval c.level c.row c.col c.row_lt c.col_lt

/-- Total kernel integral `∬ W = A(0, 0, 0)` (equals `2 * e(G) / n²` for a graph). -/
def totalMean (A : DyadicCellFunctional) : Real1033 :=
  A.eval 0 0 0 (by decide) (by decide)

/-- Unordered edge density `e(W) = (1/2) ∬ W = A(0, 0, 0) / 2`. -/
def edgeDensity (A : DyadicCellFunctional) : Real1033 :=
  A.totalMean / 2

theorem totalMean_bounds (A : DyadicCellFunctional) :
    (0 : Real1033) ≤ A.totalMean ∧ A.totalMean ≤ 1 :=
  A.bounds 0 0 0 (by decide) (by decide)

theorem edgeDensity_ge_quarter_iff (A : DyadicCellFunctional) :
    (1 : Real1033) / 4 ≤ A.edgeDensity ↔ (1 : Real1033) / 2 ≤ A.totalMean := by
  unfold edgeDensity
  have h2 : (0 : Real1033) < 2 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have h4 : (0 : Real1033) < 4 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have h4ne : (4 : Real1033) ≠ 0 := by grind only
  have h2ne : (2 : Real1033) ≠ 0 := by grind only
  have hq : ((1 : Real1033) / 4) * 2 = (1 : Real1033) / 2 := by
    have hc4 := Field.div_mul_cancel (x := (1 : Real1033)) h4ne
    have hc2 := Field.div_mul_cancel (x := (1 : Real1033)) h2ne
    have hm : (((1 : Real1033) / 4) * 2) * 2 = ((1 : Real1033) / 2) * 2 := by grind only
    have hd := congrArg (fun z => z / (2 : Real1033)) hm
    rw [mul_div_cancel_of_ne_zero h2ne, mul_div_cancel_of_ne_zero h2ne] at hd
    exact hd
  rw [le_div_iff_of_pos h2, hq]

/-- Marginal dyadic degree average `2^m ∫_{I_{m,i}} d_W(x) dx = (1/2^m) ∑_{j < 2^m} A(m, i, j)`. -/
def degAvg (A : DyadicCellFunctional) (m i : Nat) (hi : i < 2 ^ m) : Real1033 :=
  finSumNat (2 ^ m) (fun j => if hj : j < 2 ^ m then A.eval m i j hi hj else 0) /
    (2 : Real1033) ^ m

private theorem natCast_two_pow_R (m : Nat) :
    ((2 ^ m : Nat) : Real1033) = (2 : Real1033) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmul : ∀ a : Nat, ((a * 2 : Nat) : Real1033) = (a : Real1033) * 2 := by
      intro a
      induction a with
      | zero => change (0 : Real1033) = 0 * 2; grind only
      | succ a iha =>
        rw [show (a + 1) * 2 = a * 2 + 1 + 1 by omega, natCast_succ_R, natCast_succ_R, iha,
          natCast_succ_R]
        grind only
    rw [Nat.pow_succ, hmul (2 ^ m), ih]
    rfl

theorem degAvg_bounds (A : DyadicCellFunctional) (m i : Nat) (hi : i < 2 ^ m) :
    (0 : Real1033) ≤ A.degAvg m i hi ∧ A.degAvg m i hi ≤ 1 := by
  unfold degAvg
  have hp := two_pow_pos m
  have hlo : (0 : Real1033) ≤
      finSumNat (2 ^ m) (fun j => if hj : j < 2 ^ m then A.eval m i j hi hj else 0) := by
    have h0 := finSumNat_mono (k := 2 ^ m) (f := fun _ => (0 : Real1033))
      (g := fun j => if hj : j < 2 ^ m then A.eval m i j hi hj else 0)
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact (A.bounds m i j hi hj).1)
    rw [finSumNat_const] at h0
    grind only
  have hhi : finSumNat (2 ^ m) (fun j => if hj : j < 2 ^ m then A.eval m i j hi hj else 0) ≤
      (2 : Real1033) ^ m := by
    have h1 := finSumNat_mono (k := 2 ^ m)
      (f := fun j => if hj : j < 2 ^ m then A.eval m i j hi hj else 0)
      (g := fun _ => (1 : Real1033))
      (fun j hj => by simp only [hj, ↓reduceDIte]; exact (A.bounds m i j hi hj).2)
    rw [finSumNat_const, natCast_two_pow_R, Semiring.mul_one] at h1
    exact h1
  exact ⟨div_nonneg_of_nonneg_pos hlo hp,
    (div_le_iff_of_pos hp).mpr (by rw [Semiring.one_mul]; exact hhi)⟩

theorem degAvg_subdiv (A : DyadicCellFunctional) (m i : Nat) (hi : i < 2 ^ m) :
    A.degAvg m i hi =
      (A.degAvg (m + 1) (2 * i) (child0_lt hi) +
       A.degAvg (m + 1) (2 * i + 1) (child1_lt hi)) / 2 := by
  unfold degAvg
  have hp := two_pow_pos m
  have hpne : (2 : Real1033) ^ m ≠ 0 := by grind only
  have h2ne : (2 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have h4ne : (4 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  let S0 := finSumNat (2 ^ (m + 1))
    (fun j => if hj : j < 2 ^ (m + 1) then A.eval (m + 1) (2 * i) j (child0_lt hi) hj else 0)
  let S1 := finSumNat (2 ^ (m + 1))
    (fun j => if hj : j < 2 ^ (m + 1) then A.eval (m + 1) (2 * i + 1) j (child1_lt hi) hj else 0)
  let S := finSumNat (2 ^ m) (fun j => if hj : j < 2 ^ m then A.eval m i j hi hj else 0)
  have hsum : S0 + S1 = 4 * S := by
    have hS0 : S0 = finSumNat (2 ^ m) (fun j =>
        if hj : j < 2 ^ m then
          A.eval (m + 1) (2 * i) (2 * j) (child0_lt hi) (child0_lt hj) +
          A.eval (m + 1) (2 * i) (2 * j + 1) (child0_lt hi) (child1_lt hj)
        else 0) := by
      dsimp only [S0]
      rw [finSumNat_eq_of_eq hpow, finSumNat_double]
      apply finSumNat_congr
      intro j hj
      simp only [hj, child0_lt hj, child1_lt hj, ↓reduceDIte]
    have hS1 : S1 = finSumNat (2 ^ m) (fun j =>
        if hj : j < 2 ^ m then
          A.eval (m + 1) (2 * i + 1) (2 * j) (child1_lt hi) (child0_lt hj) +
          A.eval (m + 1) (2 * i + 1) (2 * j + 1) (child1_lt hi) (child1_lt hj)
        else 0) := by
      dsimp only [S1]
      rw [finSumNat_eq_of_eq hpow, finSumNat_double]
      apply finSumNat_congr
      intro j hj
      simp only [hj, child0_lt hj, child1_lt hj, ↓reduceDIte]
    rw [hS0, hS1, ← finSumNat_add, ← finSumNat_scale]
    apply finSumNat_congr
    intro j hj
    simp only [hj, ↓reduceDIte]
    have hsub := A.subdiv m i j hi hj
    have hmul4 := congrArg (fun z => z * (4 : Real1033)) hsub
    rw [Field.div_mul_cancel h4ne] at hmul4
    grind only
  have hpowR : (2 : Real1033) ^ (m + 1) = (2 : Real1033) ^ m * 2 := rfl
  change S / (2 : Real1033) ^ m = (S0 / (2 : Real1033) ^ (m + 1) + S1 / (2 : Real1033) ^ (m + 1)) / 2
  rw [hpowR]
  have hp2ne : (2 : Real1033) ^ m * 2 ≠ 0 := by
    have h2pos : (0 : Real1033) < 2 := by
      have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
    have := OrderedRing.mul_pos hp h2pos
    grind only
  have hp4ne : (2 : Real1033) ^ m * 4 ≠ 0 := by
    have h4pos : (0 : Real1033) < 4 := by
      have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
    have := OrderedRing.mul_pos hp h4pos
    grind only
  have hcS := Field.div_mul_cancel (x := S) hpne
  have hcS0 := Field.div_mul_cancel (x := S0) hp2ne
  have hcS1 := Field.div_mul_cancel (x := S1) hp2ne
  have hcRHS := Field.div_mul_cancel (x := S0 / ((2 : Real1033) ^ m * 2) + S1 / ((2 : Real1033) ^ m * 2)) h2ne
  have heq : (S / (2 : Real1033) ^ m) * ((2 : Real1033) ^ m * 4) =
      ((S0 / ((2 : Real1033) ^ m * 2) + S1 / ((2 : Real1033) ^ m * 2)) / 2) * ((2 : Real1033) ^ m * 4) := by
    calc (S / (2 : Real1033) ^ m) * ((2 : Real1033) ^ m * 4)
        = (S / (2 : Real1033) ^ m * (2 : Real1033) ^ m) * 4 := by grind only
      _ = 4 * S := by rw [hcS]; grind only
      _ = S0 + S1 := hsum.symm
      _ = (S0 / ((2 : Real1033) ^ m * 2)) * ((2 : Real1033) ^ m * 2) +
          (S1 / ((2 : Real1033) ^ m * 2)) * ((2 : Real1033) ^ m * 2) := by rw [hcS0, hcS1]
      _ = (S0 / ((2 : Real1033) ^ m * 2) + S1 / ((2 : Real1033) ^ m * 2)) * ((2 : Real1033) ^ m * 2) := by
          grind only
      _ = (((S0 / ((2 : Real1033) ^ m * 2) + S1 / ((2 : Real1033) ^ m * 2)) / 2) * 2) *
          ((2 : Real1033) ^ m * 2) := by rw [hcRHS]
      _ = ((S0 / ((2 : Real1033) ^ m * 2) + S1 / ((2 : Real1033) ^ m * 2)) / 2) *
          ((2 : Real1033) ^ m * 4) := by grind only
  have hdiv := congrArg (fun z => z / ((2 : Real1033) ^ m * 4)) heq
  rw [mul_div_cancel_of_ne_zero hp4ne, mul_div_cancel_of_ne_zero hp4ne] at hdiv
  exact hdiv

/-- Averaging the level-`m` dyadic degrees always recovers `A.totalMean`. -/
theorem degAvg_mean_eq_totalMean (A : DyadicCellFunctional) (m : Nat) :
    finSumNat (2 ^ m) (fun i => if hi : i < 2 ^ m then A.degAvg m i hi else 0) /
      (2 : Real1033) ^ m = A.totalMean := by
  induction m with
  | zero =>
    have h1ne : (1 : Real1033) ≠ 0 := by
      have h01 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
    have h1inv : (1 : Real1033)⁻¹ = 1 := by
      have hc := Field.mul_inv_cancel h1ne; rwa [Semiring.one_mul] at hc
    simp only [Nat.pow_zero, finSumNat, degAvg, totalMean]
    change (0 + (0 + A.eval 0 0 0 _ _) / 1) / 1 = A.eval 0 0 0 _ _
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, h1inv]
    grind only
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2ne : (2 : Real1033) ≠ 0 := by
      have h01 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
    have hpne : (2 : Real1033) ^ m ≠ 0 := by have := two_pow_pos m; grind only
    have hsum :
        finSumNat (2 ^ (m + 1)) (fun i => if hi : i < 2 ^ (m + 1) then A.degAvg (m + 1) i hi else 0) =
        2 * finSumNat (2 ^ m) (fun i => if hi : i < 2 ^ m then A.degAvg m i hi else 0) := by
      rw [finSumNat_eq_of_eq hpow, finSumNat_double, ← finSumNat_scale]
      apply finSumNat_congr
      intro i hi
      simp only [hi, child0_lt hi, child1_lt hi, ↓reduceDIte]
      have hsub := A.degAvg_subdiv m i hi
      have hm := congrArg (fun z => z * (2 : Real1033)) hsub
      rw [Field.div_mul_cancel h2ne] at hm
      grind only
    rw [hsum]
    change (2 * finSumNat (2 ^ m) (fun i => if hi : i < 2 ^ m then A.degAvg m i hi else 0)) /
      ((2 : Real1033) ^ m * 2) = A.totalMean
    rw [← div_div_eq_div_mul hpne h2ne]
    rw [CommSemiring.mul_comm (2 : Real1033), ← ih]
    have hcomm :
        finSumNat (2 ^ m) (fun i => if hi : i < 2 ^ m then A.degAvg m i hi else 0) * 2 /
          (2 : Real1033) ^ m / 2 =
        finSumNat (2 ^ m) (fun i => if hi : i < 2 ^ m then A.degAvg m i hi else 0) /
          (2 : Real1033) ^ m := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hinv2 := Field.mul_inv_cancel h2ne
      calc _ = finSumNat (2 ^ m) (fun i => if hi : i < 2 ^ m then A.degAvg m i hi else 0) *
               ((2 : Real1033) ^ m)⁻¹ * (2 * 2⁻¹) := by grind only
        _ = _ := by rw [hinv2, Semiring.mul_one]
    exact hcomm

end DyadicCellFunctional

/-- Cellwise convergence of a sequence of dyadic cell functionals. -/
def DyadicTendsto (A : Nat → DyadicCellFunctional) (Ainf : DyadicCellFunctional) : Prop :=
  ∀ m i j (hi : i < 2 ^ m) (hj : j < 2 ^ m),
    Tendsto (fun n => (A n).eval m i j hi hj) (Ainf.eval m i j hi hj)

theorem dyadicTendsto_totalMean {A : Nat → DyadicCellFunctional} {Ainf : DyadicCellFunctional}
    (h : DyadicTendsto A Ainf) :
    Tendsto (fun n => (A n).totalMean) Ainf.totalMean :=
  h 0 0 0 (by decide) (by decide)

theorem dyadicTendsto_edgeDensity {A : Nat → DyadicCellFunctional} {Ainf : DyadicCellFunctional}
    (h : DyadicTendsto A Ainf) :
    Tendsto (fun n => (A n).edgeDensity) Ainf.edgeDensity :=
  tendsto_div_const 2 (dyadicTendsto_totalMean h)

/-- Cellwise convergence implies convergence of every marginal dyadic degree average. -/
theorem dyadicTendsto_degAvg {A : Nat → DyadicCellFunctional} {Ainf : DyadicCellFunctional}
    (h : DyadicTendsto A Ainf) (m i : Nat) (hi : i < 2 ^ m) :
    Tendsto (fun n => (A n).degAvg m i hi) (Ainf.degAvg m i hi) := by
  unfold DyadicCellFunctional.degAvg
  apply tendsto_div_const ((2 : Real1033) ^ m)
  apply tendsto_finSumNat
  intro j hj
  simp only [hj, ↓reduceDIte]
  exact h m i j hi hj

/-- **Weak-* Dyadic Cell Compactness over `Real1033`**:
every sequence of symmetric `[0, 1]` dyadic additive cell functionals admits a
strictly increasing subsequence converging cellwise to a symmetric `[0, 1]`
dyadic additive cell functional (preserving bounds, symmetry, and exact 4-child
subdivision additivity). -/
theorem dyadic_weak_star_compactness (A : Nat → DyadicCellFunctional) :
    ∃ φ : Nat → Nat, ∃ Ainf : DyadicCellFunctional,
      StrictlyIncreasing φ ∧
      DyadicTendsto (fun n => A (φ n)) Ainf := by
  let f : Nat → Nat → Real1033 := fun n k => (A n).evalCell (decodeCell k)
  have hf : ∀ n k : Nat, (0 : Real1033) ≤ f n k ∧ f n k ≤ 1 := by
    intro n k
    exact (A n).bounds (decodeCell k).level (decodeCell k).row (decodeCell k).col
      (decodeCell k).row_lt (decodeCell k).col_lt
  obtain ⟨φ, g, hφ, hg, hconv⟩ := cantor_diagonal_unit hf
  have hcell : ∀ m i j (hi : i < 2 ^ m) (hj : j < 2 ^ m),
      Tendsto (fun n => (A (φ n)).eval m i j hi hj)
        (g (encodeCell ⟨m, i, j, hi, hj⟩)) := by
    intro m i j hi hj
    have h := hconv (encodeCell ⟨m, i, j, hi, hj⟩)
    apply tendsto_congr _ h
    intro n
    dsimp only [f]
    rw [decodeCell_encodeCell]
    rfl
  let Ainf : DyadicCellFunctional :=
    { eval := fun m i j hi hj => g (encodeCell ⟨m, i, j, hi, hj⟩)
      bounds := fun m i j hi hj => hg (encodeCell ⟨m, i, j, hi, hj⟩)
      symm := fun m i j hi hj => by
        have h1 := hcell m i j hi hj
        have h2 := hcell m j i hj hi
        have h1' : Tendsto (fun n => (A (φ n)).eval m j i hj hi)
            (g (encodeCell ⟨m, i, j, hi, hj⟩)) :=
          tendsto_congr (fun n => (A (φ n)).symm m i j hi hj) h1
        exact tendsto_unique h1' h2
      subdiv := fun m i j hi hj => by
        have hpar := hcell m i j hi hj
        have h00 := hcell (m + 1) (2 * i) (2 * j) (child0_lt hi) (child0_lt hj)
        have h01 := hcell (m + 1) (2 * i) (2 * j + 1) (child0_lt hi) (child1_lt hj)
        have h10 := hcell (m + 1) (2 * i + 1) (2 * j) (child1_lt hi) (child0_lt hj)
        have h11 := hcell (m + 1) (2 * i + 1) (2 * j + 1) (child1_lt hi) (child1_lt hj)
        have havg := tendsto_div_const 4 (tendsto_add (tendsto_add (tendsto_add h00 h01) h10) h11)
        have hpar' := tendsto_congr (fun n => (A (φ n)).subdiv m i j hi hj) hpar
        exact tendsto_unique hpar' havg }
  exact ⟨φ, Ainf, hφ, hcell⟩

/-- Density lower bound preservation under dyadic weak-* convergence. -/
theorem dyadic_weak_star_compactness_with_density (A : Nat → DyadicCellFunctional)
    {ρ : Real1033} (hdens : ∀ n : Nat, ρ ≤ (A n).totalMean) :
    ∃ φ : Nat → Nat, ∃ Ainf : DyadicCellFunctional,
      StrictlyIncreasing φ ∧
      DyadicTendsto (fun n => A (φ n)) Ainf ∧
      ρ ≤ Ainf.totalMean ∧
      ρ / 2 ≤ Ainf.edgeDensity := by
  obtain ⟨φ, Ainf, hφ, hconv⟩ := dyadic_weak_star_compactness A
  have hmean : ρ ≤ Ainf.totalMean :=
    tendsto_const_le (dyadicTendsto_totalMean hconv) (fun n => hdens (φ n))
  have h2 : (0 : Real1033) < 2 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have hedge : ρ / 2 ≤ Ainf.edgeDensity := by
    unfold DyadicCellFunctional.edgeDensity
    have hinv : (0 : Real1033) ≤ (2 : Real1033)⁻¹ :=
      Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr h2)
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    exact OrderedRing.mul_le_mul_of_nonneg_right hmean hinv
  exact ⟨φ, Ainf, hφ, hconv, hmean, hedge⟩

/-!
### Exact Dyadic-Square Averages of Finite-Graph Step Graphons (`StepKernel`, `SimpleGraph`, `NormalizedCandidate`)
-/

/-- Exact integer length of `[a, b) ∩ [c, d)` in `Nat`. -/
def intervalOverlap (a b c d : Nat) : Nat := min b d - max a c

theorem intervalOverlap_split_left {a mid b c d : Nat} (h1 : a ≤ mid) (h2 : mid ≤ b) :
    intervalOverlap a b c d = intervalOverlap a mid c d + intervalOverlap mid b c d := by
  unfold intervalOverlap; omega

theorem intervalOverlap_split_right {a b c mid d : Nat} (h1 : c ≤ mid) (h2 : mid ≤ d) :
    intervalOverlap a b c d = intervalOverlap a b c mid + intervalOverlap a b mid d := by
  unfold intervalOverlap; omega

theorem intervalOverlap_double (a b c d : Nat) :
    intervalOverlap (2 * a) (2 * b) (2 * c) (2 * d) = 2 * intervalOverlap a b c d := by
  unfold intervalOverlap; omega

theorem intervalOverlap_full {a b M : Nat} (hab : a ≤ b) (hbM : b ≤ M) :
    intervalOverlap a b 0 M = b - a := by
  unfold intervalOverlap; omega

/-- Rescaled overlap `n · 2^m · λ([i/2^m, (i+1)/2^m) ∩ [r/n, (r+1)/n))` in `Nat`. -/
def dyadicCellWeight (m i n r : Nat) : Nat :=
  intervalOverlap (i * n) ((i + 1) * n) (r * 2 ^ m) ((r + 1) * 2 ^ m)

theorem dyadicCellWeight_root {n r : Nat} (hr : r < n) :
    dyadicCellWeight 0 0 n r = 1 := by
  unfold dyadicCellWeight intervalOverlap
  simp only [Nat.zero_mul, Nat.pow_zero, Nat.mul_one]
  omega

theorem dyadicCellWeight_subdiv (m i n r : Nat) :
    dyadicCellWeight (m + 1) (2 * i) n r + dyadicCellWeight (m + 1) (2 * i + 1) n r =
    2 * dyadicCellWeight m i n r := by
  unfold dyadicCellWeight
  have h1 : (2 * i) * n ≤ (2 * i + 1) * n := Nat.mul_le_mul_right n (by omega)
  have h2 : (2 * i + 1) * n ≤ (2 * i + 1 + 1) * n := Nat.mul_le_mul_right n (by omega)
  rw [← intervalOverlap_split_left h1 h2]
  have ha : (2 * i) * n = 2 * (i * n) := Nat.mul_assoc 2 i n
  have hb : (2 * i + 1 + 1) * n = 2 * ((i + 1) * n) := by
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, Nat.mul_assoc]
  have hc : r * 2 ^ (m + 1) = 2 * (r * 2 ^ m) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (r * 2 ^ m) 2]
  have hd : (r + 1) * 2 ^ (m + 1) = 2 * ((r + 1) * 2 ^ m) := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm ((r + 1) * 2 ^ m) 2]
  rw [ha, hb, hc, hd, intervalOverlap_double]

private theorem rsum_append {α : Type} (xs ys : List α) (f : α → Rat) :
    Erdos1033.VariationalSelectorBridge.rsum (xs ++ ys) f =
    Erdos1033.VariationalSelectorBridge.rsum xs f +
    Erdos1033.VariationalSelectorBridge.rsum ys f := by
  induction xs with
  | nil => simp only [List.nil_append, Erdos1033.VariationalSelectorBridge.rsum]; grind only
  | cons x xs ih =>
    simp only [List.cons_append, Erdos1033.VariationalSelectorBridge.rsum, ih]
    grind only

private theorem rsum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Rat) :
    Erdos1033.VariationalSelectorBridge.rsum (xs.map g) f =
    Erdos1033.VariationalSelectorBridge.rsum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Erdos1033.VariationalSelectorBridge.rsum, ih]

private theorem rsum_natCast {α : Type} (xs : List α) (f : α → Nat) :
    Erdos1033.VariationalSelectorBridge.rsum xs (fun x => (f x : Rat)) =
    ((xs.map f).sum : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Erdos1033.VariationalSelectorBridge.rsum, List.map_cons, List.sum_cons,
      Rat.natCast_add, ih]

private theorem rsum_intervalOverlap_partition (a b S : Nat) (k : Nat) :
    Erdos1033.VariationalSelectorBridge.rsum (List.finRange k)
      (fun r => (intervalOverlap a b (r.val * S) ((r.val + 1) * S) : Rat)) =
    (intervalOverlap a b 0 (k * S) : Rat) := by
  induction k with
  | zero =>
    simp [Erdos1033.VariationalSelectorBridge.rsum, intervalOverlap]
  | succ k ih =>
    rw [List.finRange_succ_last, rsum_append, rsum_map]
    simp only [Fin.val_castSucc, Erdos1033.VariationalSelectorBridge.rsum, Fin.val_last,
      Rat.add_zero]
    rw [ih, ← Rat.natCast_add]
    congr 1
    have h1 : 0 ≤ k * S := Nat.zero_le _
    have h2 : k * S ≤ (k + 1) * S := Nat.mul_le_mul_right S (Nat.le_succ k)
    exact (intervalOverlap_split_right h1 h2).symm

/-- For every `i < 2^m`, the rescaled dyadic weights over `Fin n` sum to exactly `n`. -/
theorem rsum_dyadicCellWeight {m i n : Nat} (hi : i < 2 ^ m) :
    Erdos1033.VariationalSelectorBridge.rsum (List.finRange n)
      (fun r => (dyadicCellWeight m i n r.val : Rat)) = (n : Rat) := by
  unfold dyadicCellWeight
  rw [rsum_intervalOverlap_partition]
  have hab : i * n ≤ (i + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ i)
  have hbM : (i + 1) * n ≤ n * 2 ^ m := by
    have h1 : (i + 1) * n ≤ 2 ^ m * n := Nat.mul_le_mul_right n hi
    rwa [Nat.mul_comm (2 ^ m) n] at h1
  rw [intervalOverlap_full hab hbM]
  have hdiff : (i + 1) * n - i * n = n := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hdiff]

/-- Exact rational average of a finite step graphon `K : StepKernel n` on `D_{m, i, j}`. -/
def stepKernelDyadicAvgRat {n : Nat} (K : Erdos1033.FiniteBridge.StepKernel n)
    (m i j : Nat) : Rat :=
  (Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun r =>
    Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun s =>
      (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat) * K.W r s) /
  ((n : Rat) * (n : Rat))

private theorem rat_le_div_iff_of_pos {a b c : Rat} (hc : (0 : Rat) < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind only
  have hcancel : b / c * c = b := Rat.div_mul_cancel hne
  constructor
  · intro h
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc)
    rwa [hcancel] at hm
  · intro h
    have hinv : (0 : Rat) < c⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hc
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hinv)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at hm
    exact hm

private theorem rat_div_le_iff_of_pos {a b c : Rat} (hc : (0 : Rat) < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := by grind only
  have hcancel : a / c * c = a := Rat.div_mul_cancel hne
  constructor
  · intro h
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc)
    rwa [hcancel] at hm
  · intro h
    have hinv : (0 : Rat) < c⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hc
    have hm := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hinv)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one, ← Rat.div_def] at hm
    exact hm

theorem stepKernelDyadicAvgRat_bounds {n : Nat} (hn : 0 < n)
    (K : Erdos1033.FiniteBridge.StepKernel n) {m i j : Nat}
    (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    (0 : Rat) ≤ stepKernelDyadicAvgRat K m i j ∧ stepKernelDyadicAvgRat K m i j ≤ 1 := by
  unfold stepKernelDyadicAvgRat
  have np : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have n2p : (0 : Rat) < (n : Rat) * (n : Rat) := OrderedRing.mul_pos np np
  have hnn : (0 : Rat) ≤
      Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun r =>
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun s =>
          (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat) * K.W r s) := by
    apply Erdos1033.VariationalSelectorBridge.rsum_nonneg
    intro r _
    apply Erdos1033.VariationalSelectorBridge.rsum_nonneg
    intro s _
    exact OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (K.box r s).1
  have hle :
      Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun r =>
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun s =>
          (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat) * K.W r s) ≤
      (n : Rat) * (n : Rat) := by
    have hstep :
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun r =>
          Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun s =>
            (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat) * K.W r s) ≤
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun r =>
          Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun s =>
            (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat) * 1) := by
      apply Erdos1033.VariationalSelectorBridge.rsum_mono
      intro r _
      apply Erdos1033.VariationalSelectorBridge.rsum_mono
      intro s _
      exact OrderedRing.mul_le_mul_of_nonneg_left (K.box r s).2
        (OrderedRing.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    have hrhs :
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun r =>
          Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun s =>
            (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat) * 1) =
        (n : Rat) * (n : Rat) := by
      have h1 : ∀ r ∈ List.finRange n,
          Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun s =>
            (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat) * 1) =
          (dyadicCellWeight m i n r.val : Rat) * (n : Rat) := by
        intro r _
        have hcongr :
            Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun s =>
              (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat) * 1) =
            Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun s =>
              (dyadicCellWeight m i n r.val : Rat) * (dyadicCellWeight m j n s.val : Rat)) :=
          Erdos1033.VariationalSelectorBridge.rsum_congr _ (fun s _ => Rat.mul_one _)
        rw [hcongr, Erdos1033.VariationalSelectorBridge.rsum_scale, rsum_dyadicCellWeight hj]
      rw [Erdos1033.VariationalSelectorBridge.rsum_congr _ h1,
        Erdos1033.VariationalSelectorBridge.rsum_scale_right, rsum_dyadicCellWeight hi]
    rwa [hrhs] at hstep
  constructor
  · exact (rat_le_div_iff_of_pos n2p).mpr (by grind only)
  · exact (rat_div_le_iff_of_pos n2p).mpr (by grind only)

theorem stepKernelDyadicAvgRat_symm {n : Nat} (K : Erdos1033.FiniteBridge.StepKernel n)
    (m i j : Nat) :
    stepKernelDyadicAvgRat K m i j = stepKernelDyadicAvgRat K m j i := by
  unfold stepKernelDyadicAvgRat
  congr 1
  rw [Erdos1033.VariationalSelectorBridge.rsum_swap]
  apply Erdos1033.VariationalSelectorBridge.rsum_congr
  intro s _
  apply Erdos1033.VariationalSelectorBridge.rsum_congr
  intro r _
  rw [K.symm r s]
  grind only

theorem stepKernelDyadicAvgRat_subdiv {n : Nat} (K : Erdos1033.FiniteBridge.StepKernel n)
    (m i j : Nat) :
    stepKernelDyadicAvgRat K m i j =
      (stepKernelDyadicAvgRat K (m + 1) (2 * i) (2 * j) +
       stepKernelDyadicAvgRat K (m + 1) (2 * i) (2 * j + 1) +
       stepKernelDyadicAvgRat K (m + 1) (2 * i + 1) (2 * j) +
       stepKernelDyadicAvgRat K (m + 1) (2 * i + 1) (2 * j + 1)) / 4 := by
  unfold stepKernelDyadicAvgRat
  let S (m' i' j' : Nat) : Rat :=
    Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun r =>
      Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun s =>
        (dyadicCellWeight m' i' n r.val : Rat) * (dyadicCellWeight m' j' n s.val : Rat) * K.W r s
  have hsum :
      S (m + 1) (2 * i) (2 * j) + S (m + 1) (2 * i) (2 * j + 1) +
      S (m + 1) (2 * i + 1) (2 * j) + S (m + 1) (2 * i + 1) (2 * j + 1) =
      4 * S m i j := by
    dsimp only [S]
    rw [← Erdos1033.VariationalSelectorBridge.rsum_add,
        ← Erdos1033.VariationalSelectorBridge.rsum_add,
        ← Erdos1033.VariationalSelectorBridge.rsum_add,
        ← Erdos1033.VariationalSelectorBridge.rsum_scale]
    apply Erdos1033.VariationalSelectorBridge.rsum_congr
    intro r _
    rw [← Erdos1033.VariationalSelectorBridge.rsum_add,
        ← Erdos1033.VariationalSelectorBridge.rsum_add,
        ← Erdos1033.VariationalSelectorBridge.rsum_add,
        ← Erdos1033.VariationalSelectorBridge.rsum_scale]
    apply Erdos1033.VariationalSelectorBridge.rsum_congr
    intro s _
    have hwi : ((dyadicCellWeight (m + 1) (2 * i) n r.val : Rat) +
        (dyadicCellWeight (m + 1) (2 * i + 1) n r.val : Rat)) =
        2 * (dyadicCellWeight m i n r.val : Rat) := by
      rw [← Rat.natCast_add, dyadicCellWeight_subdiv, Rat.natCast_mul]
      rfl
    have hwj : ((dyadicCellWeight (m + 1) (2 * j) n s.val : Rat) +
        (dyadicCellWeight (m + 1) (2 * j + 1) n s.val : Rat)) =
        2 * (dyadicCellWeight m j n s.val : Rat) := by
      rw [← Rat.natCast_add, dyadicCellWeight_subdiv, Rat.natCast_mul]
      rfl
    grind +distrib only
  change S m i j / ((n : Rat) * (n : Rat)) =
    (S (m + 1) (2 * i) (2 * j) / ((n : Rat) * (n : Rat)) +
     S (m + 1) (2 * i) (2 * j + 1) / ((n : Rat) * (n : Rat)) +
     S (m + 1) (2 * i + 1) (2 * j) / ((n : Rat) * (n : Rat)) +
     S (m + 1) (2 * i + 1) (2 * j + 1) / ((n : Rat) * (n : Rat))) / 4
  have hadd4 :
      S (m + 1) (2 * i) (2 * j) / ((n : Rat) * (n : Rat)) +
      S (m + 1) (2 * i) (2 * j + 1) / ((n : Rat) * (n : Rat)) +
      S (m + 1) (2 * i + 1) (2 * j) / ((n : Rat) * (n : Rat)) +
      S (m + 1) (2 * i + 1) (2 * j + 1) / ((n : Rat) * (n : Rat)) =
      (S (m + 1) (2 * i) (2 * j) + S (m + 1) (2 * i) (2 * j + 1) +
       S (m + 1) (2 * i + 1) (2 * j) + S (m + 1) (2 * i + 1) (2 * j + 1)) /
      ((n : Rat) * (n : Rat)) := by
    simp only [Rat.div_def]; grind only
  rw [hadd4, hsum]
  simp only [Rat.div_def]
  grind only

theorem stepKernelDyadicAvgRat_root {n : Nat} (hn : 0 < n)
    (K : Erdos1033.FiniteBridge.StepKernel n) :
    stepKernelDyadicAvgRat K 0 0 0 = K.mean := by
  unfold stepKernelDyadicAvgRat
  have np : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have hne : (n : Rat) ≠ 0 := by grind only
  have hinv := Rat.mul_inv_cancel (n : Rat) hne
  have hsum :
      Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun r =>
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) fun s =>
          (dyadicCellWeight 0 0 n r.val : Rat) * (dyadicCellWeight 0 0 n s.val : Rat) * K.W r s) =
      (n : Rat) * (n : Rat) * K.mean := by
    have hinner : ∀ r ∈ List.finRange n,
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun s =>
          (dyadicCellWeight 0 0 n r.val : Rat) * (dyadicCellWeight 0 0 n s.val : Rat) * K.W r s) =
        (n : Rat) * K.degree r := by
      intro r _
      have hcongr :
          Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (fun s =>
            (dyadicCellWeight 0 0 n r.val : Rat) * (dyadicCellWeight 0 0 n s.val : Rat) * K.W r s) =
          Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (K.W r) := by
        apply Erdos1033.VariationalSelectorBridge.rsum_congr
        intro s _
        rw [dyadicCellWeight_root r.isLt, dyadicCellWeight_root s.isLt]
        grind only
      rw [hcongr, Erdos1033.VariationalSelectorBridge.stepKernel_row_sum_eq hn K r]
    rw [Erdos1033.VariationalSelectorBridge.rsum_congr _ hinner,
      Erdos1033.VariationalSelectorBridge.rsum_scale,
      Erdos1033.VariationalSelectorBridge.stepKernel_degree_sum_eq hn K]
    grind only
  rw [hsum, Rat.div_def]
  have hinv2 := Rat.mul_inv_cancel ((n : Rat) * (n : Rat)) (by
    have := OrderedRing.mul_pos np np; grind only)
  grind only

/-- Exact dyadic additive cell functional associated to any `FiniteBridge.StepKernel n` (`0 < n`). -/
def stepKernelToDyadic {n : Nat} (hn : 0 < n) (K : Erdos1033.FiniteBridge.StepKernel n) :
    DyadicCellFunctional where
  eval m i j _ _ := Erdos1033.FiniteBridge.scalar Real1033 (stepKernelDyadicAvgRat K m i j)
  bounds m i j hi hj := by
    obtain ⟨h0, h1⟩ := stepKernelDyadicAvgRat_bounds hn K hi hj
    refine ⟨?_, ?_⟩
    · rw [← Erdos1033.EndToEndBridgeV2.scalar_zero (F := Real1033)]
      exact Erdos1033.EndToEndBridgeV2.scalar_le h0
    · rw [← Erdos1033.EndToEndBridgeV2.scalar_one (F := Real1033)]
      exact Erdos1033.EndToEndBridgeV2.scalar_le h1
  symm m i j _ _ := congrArg (Erdos1033.FiniteBridge.scalar Real1033)
    (stepKernelDyadicAvgRat_symm K m i j)
  subdiv m i j _ _ := by
    rw [stepKernelDyadicAvgRat_subdiv K m i j, scalar_div_four,
      Erdos1033.EndToEndBridgeV2.scalar_add,
      Erdos1033.EndToEndBridgeV2.scalar_add,
      Erdos1033.EndToEndBridgeV2.scalar_add]

theorem stepKernelToDyadic_totalMean {n : Nat} (hn : 0 < n)
    (K : Erdos1033.FiniteBridge.StepKernel n) :
    (stepKernelToDyadic hn K).totalMean =
    Erdos1033.FiniteBridge.scalar Real1033 K.mean := by
  change Erdos1033.FiniteBridge.scalar Real1033 (stepKernelDyadicAvgRat K 0 0 0) = _
  rw [stepKernelDyadicAvgRat_root hn K]

/-- Unthinned `{0, 1}` step graphon of an arbitrary finite `SimpleGraph n`. -/
def simpleGraphRawKernel {n : Nat} (G : Erdos1033.FiniteBridge.SimpleGraph n) :
    Erdos1033.FiniteBridge.StepKernel n where
  W i j := if G.adj i j then 1 else 0
  symm i j := by rw [G.symm i j]
  box i j := by cases G.adj i j <;> simp <;> decide

theorem simpleGraphRawKernel_mean {n : Nat} (hn : 0 < n)
    (G : Erdos1033.FiniteBridge.SimpleGraph n) :
    (simpleGraphRawKernel G).mean = 2 * (G.edgeCount : Rat) / ((n : Rat) * (n : Rat)) := by
  have np : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have hne : (n : Rat) ≠ 0 := by grind only
  have hdeg : ∀ i : Fin n, (simpleGraphRawKernel G).degree i = (G.degree i : Rat) / (n : Rat) := by
    intro i
    rw [Erdos1033.VariationalSelectorBridge.stepKernel_degree_eq_rsum]
    congr 1
    have hcongr :
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) ((simpleGraphRawKernel G).W i) =
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n)
          (fun j => ((if G.adj i j then 1 else 0 : Nat) : Rat)) := by
      apply Erdos1033.VariationalSelectorBridge.rsum_congr
      intro j _
      dsimp only [simpleGraphRawKernel]
      cases G.adj i j <;> rfl
    rw [hcongr, rsum_natCast (f := fun j => if G.adj i j then 1 else 0), ← G.degree_eq_sum i]
  rw [Erdos1033.VariationalSelectorBridge.stepKernel_mean_eq_rsum]
  have hsum :
      Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (simpleGraphRawKernel G).degree =
      2 * (G.edgeCount : Rat) / (n : Rat) := by
    have hcongr :
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n) (simpleGraphRawKernel G).degree =
        Erdos1033.VariationalSelectorBridge.rsum (List.finRange n)
          (fun i => (G.degree i : Rat) * (n : Rat)⁻¹) := by
      apply Erdos1033.VariationalSelectorBridge.rsum_congr
      intro i _
      rw [hdeg i, Rat.div_def]
    rw [hcongr, Erdos1033.VariationalSelectorBridge.rsum_scale_right, rsum_natCast,
      ← G.degreeSum_eq_sum, G.degree_sum, Rat.natCast_mul, ← Rat.div_def]
    rfl
  rw [hsum, Rat.div_def, Rat.div_def, Rat.div_def]
  have hinv_mul : ((n : Rat) * (n : Rat))⁻¹ = (n : Rat)⁻¹ * (n : Rat)⁻¹ := by
    have h1 := Rat.mul_inv_cancel (n : Rat) hne
    have h2 := Rat.mul_inv_cancel ((n : Rat) * (n : Rat))
      (by have := OrderedRing.mul_pos np np; grind only)
    have hprod : ((n : Rat) * (n : Rat)) * ((n : Rat)⁻¹ * (n : Rat)⁻¹) = 1 := by
      calc ((n : Rat) * (n : Rat)) * ((n : Rat)⁻¹ * (n : Rat)⁻¹)
          = ((n : Rat) * (n : Rat)⁻¹) * ((n : Rat) * (n : Rat)⁻¹) := by grind only
        _ = 1 * 1 := by rw [h1]
        _ = 1 := by grind only
    have hmul := congrArg (fun z => ((n : Rat) * (n : Rat))⁻¹ * z) hprod
    rw [← Rat.mul_assoc, Rat.mul_comm ((n : Rat) * (n : Rat))⁻¹, h2, Rat.one_mul, Rat.mul_one] at hmul
    exact hmul.symm
  rw [hinv_mul]
  grind only

theorem simpleGraphRawKernel_mean_gt_half {n : Nat}
    (G : Erdos1033.FiniteBridge.SimpleGraph n) (he : n ^ 2 / 4 < G.edgeCount) :
    (1 / 2 : Rat) < (simpleGraphRawKernel G).mean := by
  obtain ⟨i₀, _, _, _⟩ := G.mantel he
  have hn : 0 < n := Nat.zero_lt_of_lt i₀.isLt
  rw [simpleGraphRawKernel_mean hn G]
  have np : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have n2p : (0 : Rat) < (n : Rat) * (n : Rat) := OrderedRing.mul_pos np np
  have hgt := Rat.natCast_lt_natCast.mpr (G.above_iff.mp he)
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at hgt
  exact (Rat.lt_div_iff n2p).mpr (by grind only)

/-- Exact dyadic cell functional of an unthinned finite graph `G` with `e(G) > n²/4`. -/
def simpleGraphToDyadic {n : Nat} (G : Erdos1033.FiniteBridge.SimpleGraph n)
    (he : n ^ 2 / 4 < G.edgeCount) : DyadicCellFunctional :=
  stepKernelToDyadic (Nat.zero_lt_of_lt (G.mantel he).choose.isLt) (simpleGraphRawKernel G)

theorem simpleGraphToDyadic_totalMean_gt_half {n : Nat}
    (G : Erdos1033.FiniteBridge.SimpleGraph n) (he : n ^ 2 / 4 < G.edgeCount) :
    (1 : Real1033) / 2 < (simpleGraphToDyadic G he).totalMean := by
  unfold simpleGraphToDyadic
  rw [stepKernelToDyadic_totalMean, ← scalar_half]
  exact Erdos1033.FiniteBridge.scalar_lt (simpleGraphRawKernel_mean_gt_half G he)

theorem simpleGraphToDyadic_edgeDensity_gt_quarter {n : Nat}
    (G : Erdos1033.FiniteBridge.SimpleGraph n) (he : n ^ 2 / 4 < G.edgeCount) :
    (1 : Real1033) / 4 < (simpleGraphToDyadic G he).edgeDensity := by
  have h := simpleGraphToDyadic_totalMean_gt_half G he
  have h2 : (0 : Real1033) < 2 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have h2ne : (2 : Real1033) ≠ 0 := by grind only
  have h4ne : (4 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have hq : ((1 : Real1033) / 4) * 2 = (1 : Real1033) / 2 := by
    have hc4 := Field.div_mul_cancel (x := (1 : Real1033)) h4ne
    have hc2 := Field.div_mul_cancel (x := (1 : Real1033)) h2ne
    have hm : (((1 : Real1033) / 4) * 2) * 2 = ((1 : Real1033) / 2) * 2 := by grind only
    have hd := congrArg (fun z => z / (2 : Real1033)) hm
    rw [mul_div_cancel_of_ne_zero h2ne, mul_div_cancel_of_ne_zero h2ne] at hd
    exact hd
  unfold DyadicCellFunctional.edgeDensity
  have hinv : (0 : Real1033) < (2 : Real1033)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr h2
  have hmul := OrderedRing.mul_lt_mul_of_pos_right h hinv
  rw [← Field.div_eq_mul_inv, ← Field.div_eq_mul_inv] at hmul
  have hdiv : ((1 : Real1033) / 2) / 2 = (1 : Real1033) / 4 := by
    rw [← hq, mul_div_cancel_of_ne_zero h2ne]
  rwa [hdiv] at hmul

/-- **Weak-* Dyadic Limit of Dense Finite Graphs**:
every sequence of finite graphs `G_k` with `e(G_k) > n_k² / 4` has a strictly
increasing subsequence whose exact dyadic cell averages converge to a symmetric
`[0, 1]` dyadic additive cell functional `Ainf` with `Ainf.totalMean ≥ 1/2`
(equivalently unordered edge density `Ainf.edgeDensity ≥ 1/4`). -/
theorem finite_graphs_dyadic_compactness
    (n : Nat → Nat)
    (G : (k : Nat) → Erdos1033.FiniteBridge.SimpleGraph (n k))
    (he : ∀ k : Nat, (n k) ^ 2 / 4 < (G k).edgeCount) :
    ∃ φ : Nat → Nat, ∃ Ainf : DyadicCellFunctional,
      StrictlyIncreasing φ ∧
      DyadicTendsto (fun k => simpleGraphToDyadic (G (φ k)) (he (φ k))) Ainf ∧
      (1 : Real1033) / 2 ≤ Ainf.totalMean ∧
      (1 : Real1033) / 4 ≤ Ainf.edgeDensity := by
  obtain ⟨φ, Ainf, hφ, hconv, hmean, _⟩ :=
    dyadic_weak_star_compactness_with_density
      (fun k => simpleGraphToDyadic (G k) (he k))
      (ρ := (1 : Real1033) / 2)
      (fun k => Std.le_of_lt (simpleGraphToDyadic_totalMean_gt_half (G k) (he k)))
  exact ⟨φ, Ainf, hφ, hconv, hmean, (Ainf.edgeDensity_ge_quarter_iff).mpr hmean⟩

/-- Exact dyadic cell functional of a normalized rational step-graphon candidate. -/
def normalizedCandidateToDyadic (a : Erdos1033.FiniteBridge.NormalizedCandidate) :
    DyadicCellFunctional :=
  stepKernelToDyadic a.pos a.K

theorem normalizedCandidateToDyadic_totalMean (a : Erdos1033.FiniteBridge.NormalizedCandidate) :
    (normalizedCandidateToDyadic a).totalMean = (1 : Real1033) / 2 := by
  unfold normalizedCandidateToDyadic
  rw [stepKernelToDyadic_totalMean, a.normalized, scalar_half]

theorem normalizedCandidateToDyadic_edgeDensity (a : Erdos1033.FiniteBridge.NormalizedCandidate) :
    (normalizedCandidateToDyadic a).edgeDensity = (1 : Real1033) / 4 := by
  unfold DyadicCellFunctional.edgeDensity
  rw [normalizedCandidateToDyadic_totalMean]
  have h2ne : (2 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have h4ne : (4 : Real1033) ≠ 0 := by
    have h1 : (0 : Real1033) < 1 := OrderedRing.zero_lt_one; grind only
  have hc4 := Field.div_mul_cancel (x := (1 : Real1033)) h4ne
  have hc2 := Field.div_mul_cancel (x := (1 : Real1033)) h2ne
  have hq : ((1 : Real1033) / 4) * 2 = (1 : Real1033) / 2 := by
    have hm : (((1 : Real1033) / 4) * 2) * 2 = ((1 : Real1033) / 2) * 2 := by grind only
    have hd := congrArg (fun z => z / (2 : Real1033)) hm
    rw [mul_div_cancel_of_ne_zero h2ne, mul_div_cancel_of_ne_zero h2ne] at hd
    exact hd
  rw [← hq, mul_div_cancel_of_ne_zero h2ne]

/-- **Joint Weak-* Dyadic + `β` Compactness for `NormalizedCandidate` Sequences**:
any sequence `a_k : NormalizedCandidate` with uniformly bounded caps `β_k ≤ B`
has a single subsequence whose dyadic cell averages converge to a symmetric `[0, 1]`
dyadic additive cell functional `Ainf` with `Ainf.totalMean = 1/2` (`edgeDensity = 1/4`)
AND whose caps `scalar Real1033 (a (φ k)).β` converge to a limit `βinf ∈ [1, B]`. -/
theorem normalizedCandidates_joint_compactness
    (a : Nat → Erdos1033.FiniteBridge.NormalizedCandidate) {B : Real1033}
    (hB : ∀ k : Nat, Erdos1033.FiniteBridge.scalar Real1033 (a k).β ≤ B) :
    ∃ φ : Nat → Nat, ∃ Ainf : DyadicCellFunctional, ∃ βinf : Real1033,
      StrictlyIncreasing φ ∧
      DyadicTendsto (fun k => normalizedCandidateToDyadic (a (φ k))) Ainf ∧
      Ainf.totalMean = (1 : Real1033) / 2 ∧
      Ainf.edgeDensity = (1 : Real1033) / 4 ∧
      ((1 : Real1033) ≤ βinf ∧ βinf ≤ B) ∧
      Tendsto (fun k => Erdos1033.FiniteBridge.scalar Real1033 (a (φ k)).β) βinf := by
  obtain ⟨φ₁, Ainf, hφ₁, hconv₁⟩ :=
    dyadic_weak_star_compactness (fun k => normalizedCandidateToDyadic (a k))
  have hβ_bounds : ∀ k : Nat,
      (1 : Real1033) ≤ Erdos1033.FiniteBridge.scalar Real1033 (a (φ₁ k)).β ∧
      Erdos1033.FiniteBridge.scalar Real1033 (a (φ₁ k)).β ≤ B := by
    intro k
    refine ⟨?_, hB (φ₁ k)⟩
    have hgt : (1 : Rat) < (a (φ₁ k)).β :=
      Erdos1033.VariationalSelectorBridge.normalizedCandidate_one_lt_beta (a (φ₁ k))
    have hlt := Erdos1033.FiniteBridge.scalar_lt (F := Real1033) hgt
    rw [Erdos1033.EndToEndBridgeV2.scalar_one] at hlt
    exact Std.le_of_lt hlt
  obtain ⟨φ₂, βinf, hφ₂, hβinf, hβconv⟩ := bolzano_weierstrass hβ_bounds
  let φ : Nat → Nat := fun k => φ₁ (φ₂ k)
  have hφ : StrictlyIncreasing φ := strictlyIncreasing_comp hφ₁ hφ₂
  have hconv : DyadicTendsto (fun k => normalizedCandidateToDyadic (a (φ k))) Ainf :=
    fun m i j hi hj => tendsto_subseq (hconv₁ m i j hi hj) hφ₂
  have hmean : Ainf.totalMean = (1 : Real1033) / 2 := by
    have h1 := dyadicTendsto_totalMean hconv
    have h2 : Tendsto (fun k => (normalizedCandidateToDyadic (a (φ k))).totalMean)
        ((1 : Real1033) / 2) :=
      tendsto_congr (fun k => (normalizedCandidateToDyadic_totalMean (a (φ k))).symm)
        (tendsto_const ((1 : Real1033) / 2))
    exact tendsto_unique h1 h2
  have hedge : Ainf.edgeDensity = (1 : Real1033) / 4 := by
    have h1 := dyadicTendsto_edgeDensity hconv
    have h2 : Tendsto (fun k => (normalizedCandidateToDyadic (a (φ k))).edgeDensity)
        ((1 : Real1033) / 4) :=
      tendsto_congr (fun k => (normalizedCandidateToDyadic_edgeDensity (a (φ k))).symm)
        (tendsto_const ((1 : Real1033) / 4))
    exact tendsto_unique h1 h2
  exact ⟨φ, Ainf, βinf, hφ, hconv, hmean, hedge, hβinf, hβconv⟩

end DyadicGraphonCompactness

/-!
================================================================================
SECTION 4: GLOBAL INFIMUM ATTAINMENT & NEXT-STEP INTERFACE TO
`VariationalSelectorBridge.AnalyticCompactnessPremise`
================================================================================
-/

section MinimizingLimitAndInterface

private def triangleGraph : Erdos1033.FiniteBridge.SimpleGraph 3 where
  adj i j := decide (i ≠ j)
  symm i j := by
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  loopless i := by simp

private theorem triangleGraph_above : 3 ^ 2 / 4 < triangleGraph.edgeCount := by decide

/-- Explicit baseline normalized candidate coming from `K₃` (with `β = 3/2`). -/
def k3NormalizedCandidate : Erdos1033.FiniteBridge.NormalizedCandidate :=
  triangleGraph.normalized triangleGraph_above

theorem k3NormalizedCandidate_beta : k3NormalizedCandidate.β = 3 / 2 := by
  unfold k3NormalizedCandidate
  rw [triangleGraph.normalized_cap triangleGraph_above]
  have he : triangleGraph.edgeCount = 3 := by decide
  have hd : triangleGraph.maxTriangleDegreeSum = 6 := by decide
  rw [he, hd]
  have h12ne : (4 : Rat) * (3 : Nat) ≠ 0 := by
    have h1 : (4 : Rat) * (3 : Nat) = 12 := by grind only
    rw [h1]; decide
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have hc1 := Rat.div_mul_cancel (a := ((3 : Nat) : Rat) * ((6 : Nat) : Rat)) h12ne
  have hc2 := Rat.div_mul_cancel (a := (3 : Rat)) h2ne
  have hmul : (((3 : Nat) : Rat) * ((6 : Nat) : Rat) / (4 * ((3 : Nat) : Rat))) * (4 * ((3 : Nat) : Rat)) =
      ((3 : Rat) / 2) * (4 * ((3 : Nat) : Rat)) := by
    rw [hc1]
    have h43 : (4 : Rat) * ((3 : Nat) : Rat) = 2 * 6 := by grind only
    rw [h43, ← Rat.mul_assoc, hc2]
    grind only
  have hinv := congrArg (fun z : Rat => z * (4 * ((3 : Nat) : Rat))⁻¹) hmul
  rw [Rat.mul_assoc (((3 : Nat) : Rat) * ((6 : Nat) : Rat) / (4 * ((3 : Nat) : Rat))),
    Rat.mul_assoc ((3 : Rat) / 2), Rat.mul_inv_cancel (4 * ((3 : Nat) : Rat)) h12ne,
    Rat.mul_one, Rat.mul_one] at hinv
  exact hinv

/-- A weak-* dyadic minimizing limit over all `NormalizedCandidate`s in `Real1033`:
the exact global infimum `betaStar ∈ [1, 3/2]`, a minimizing sequence `seq`, and
a symmetric `[0, 1]` dyadic additive cell functional `limit` with exact total mean
`1/2` (`edgeDensity = 1/4`) to which `seq` converges on every dyadic square. -/
structure MinimizingDyadicLimit where
  betaStar : Real1033
  betaStar_bounds : (1 : Real1033) ≤ betaStar ∧ betaStar ≤ (3 : Real1033) / 2
  betaStar_le : ∀ a : Erdos1033.FiniteBridge.NormalizedCandidate,
    betaStar ≤ Erdos1033.FiniteBridge.scalar Real1033 a.β
  seq : Nat → Erdos1033.FiniteBridge.NormalizedCandidate
  limit : DyadicCellFunctional
  limit_totalMean : limit.totalMean = (1 : Real1033) / 2
  limit_edgeDensity : limit.edgeDensity = (1 : Real1033) / 4
  dyadic_conv : DyadicTendsto (fun k => normalizedCandidateToDyadic (seq k)) limit
  beta_conv : Tendsto (fun k => Erdos1033.FiniteBridge.scalar Real1033 (seq k).β) betaStar

/-- **Unconditional Existence of a Weak-* Dyadic Minimizing Limit in `Real1033`**:
the infimum `β*` of `NormalizedCandidate.β` exists in `[1, 3/2]`, and there is a
minimizing sequence whose exact dyadic cell averages converge to a symmetric `[0, 1]`
dyadic additive cell functional with `totalMean = 1/2` (`edgeDensity = 1/4`). -/
theorem exists_minimizingDyadicLimit : Nonempty MinimizingDyadicLimit := by
  let S : Real1033 → Prop :=
    fun x => ∃ a : Erdos1033.FiniteBridge.NormalizedCandidate,
      x = Erdos1033.FiniteBridge.scalar Real1033 a.β
  have hne : ∃ x, S x := ⟨_, k3NormalizedCandidate, rfl⟩
  have hlb1 : ∀ x, S x → (1 : Real1033) ≤ x := by
    rintro _ ⟨a, rfl⟩
    have hgt := Erdos1033.VariationalSelectorBridge.normalizedCandidate_one_lt_beta a
    have hlt := Erdos1033.FiniteBridge.scalar_lt (F := Real1033) hgt
    rw [Erdos1033.EndToEndBridgeV2.scalar_one] at hlt
    exact Std.le_of_lt hlt
  have hlb : ∃ l : Real1033, ∀ x, S x → l ≤ x := ⟨1, hlb1⟩
  obtain ⟨βstar, hβ_lb, hβ_glb⟩ := greatest_lower_bound S hne hlb
  have hβ_ge1 : (1 : Real1033) ≤ βstar := hβ_glb 1 hlb1
  have hβ_le32 : βstar ≤ (3 : Real1033) / 2 := by
    have hk3 := hβ_lb _ ⟨k3NormalizedCandidate, rfl⟩
    rw [k3NormalizedCandidate_beta, scalar_three_halves] at hk3
    exact hk3
  have hex_near : ∀ k : Nat,
      ∃ a : Erdos1033.FiniteBridge.NormalizedCandidate,
        Erdos1033.FiniteBridge.scalar Real1033 a.β < βstar + (1 : Real1033) / (2 : Real1033) ^ k := by
    intro k
    apply Classical.byContradiction
    intro hno
    have hub : ∀ x, S x → βstar + (1 : Real1033) / (2 : Real1033) ^ k ≤ x := by
      rintro _ ⟨a, rfl⟩
      apply Classical.byContradiction
      intro hlt
      exact hno ⟨a, hlt⟩
    have hle := hβ_glb _ hub
    have hpos := div_pos_of_pos OrderedRing.zero_lt_one (two_pow_pos k)
    grind only
  let rawSeq : Nat → Erdos1033.FiniteBridge.NormalizedCandidate :=
    fun k => (hex_near k).choose
  have hraw_lt : ∀ k : Nat,
      Erdos1033.FiniteBridge.scalar Real1033 (rawSeq k).β <
        βstar + (1 : Real1033) / (2 : Real1033) ^ k :=
    fun k => (hex_near k).choose_spec
  have hraw_conv : Tendsto (fun k => Erdos1033.FiniteBridge.scalar Real1033 (rawSeq k).β) βstar := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_two_pow_inv_lt hε
    refine ⟨N, fun k hk => ?_⟩
    have hlo : βstar ≤ Erdos1033.FiniteBridge.scalar Real1033 (rawSeq k).β :=
      hβ_lb _ ⟨rawSeq k, rfl⟩
    have hhi := hraw_lt k
    have hmono : (1 : Real1033) / (2 : Real1033) ^ k ≤ (1 : Real1033) / (2 : Real1033) ^ N := by
      have hpow_le : (2 : Real1033) ^ N ≤ (2 : Real1033) ^ k := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => exact Std.le_refl _
        | succ d ih =>
          rw [show N + (d + 1) = (N + d) + 1 by omega]
          change (2 : Real1033) ^ N ≤ (2 : Real1033) ^ (N + d) * 2
          have hp := two_pow_pos (N + d)
          grind only
      have hpN := two_pow_pos N
      have hpk := two_pow_pos k
      apply (div_le_iff_of_pos hpk).mpr
      have hc := Field.div_mul_cancel (x := (1 : Real1033)) (by grind only : (2 : Real1033) ^ N ≠ 0)
      have hm := OrderedRing.mul_le_mul_of_nonneg_left hpow_le
        (Std.le_of_lt (div_pos_of_pos OrderedRing.zero_lt_one hpN))
      rwa [hc] at hm
    apply absR_lt_iff.mpr
    constructor <;> grind only
  have hraw_ub : ∀ k : Nat, Erdos1033.FiniteBridge.scalar Real1033 (rawSeq k).β ≤ βstar + 1 := by
    intro k
    have hlt := hraw_lt k
    have hle1 : (1 : Real1033) / (2 : Real1033) ^ k ≤ 1 := by
      have h1le : (1 : Real1033) ≤ (2 : Real1033) ^ k := by
        cases k with
        | zero => exact Std.le_refl _
        | succ m =>
          have := natCast_lt_two_pow (m + 1)
          have hm := natCast_nonneg_R m
          rw [natCast_succ_R] at this
          grind only
      exact (div_le_iff_of_pos (two_pow_pos k)).mpr (by rw [Semiring.one_mul]; exact h1le)
    grind only
  obtain ⟨φ, Astar, βlim, hφ, hdyad, hmean, hedge, _, hβlim⟩ :=
    normalizedCandidates_joint_compactness rawSeq hraw_ub
  have hβeq : βlim = βstar :=
    tendsto_unique hβlim (tendsto_subseq hraw_conv hφ)
  rw [hβeq] at hβlim
  exact ⟨{
    betaStar := βstar
    betaStar_bounds := ⟨hβ_ge1, hβ_le32⟩
    betaStar_le := fun a => hβ_lb _ ⟨a, rfl⟩
    seq := fun k => rawSeq (φ k)
    limit := Astar
    limit_totalMean := hmean
    limit_edgeDensity := hedge
    dyadic_conv := hdyad
    beta_conv := hβlim }⟩

/-- Canonical choice of a weak-* dyadic minimizing limit in `Real1033`. -/
def canonicalMinimizingDyadicLimit : MinimizingDyadicLimit :=
  Classical.choice exists_minimizingDyadicLimit

/-- **Conditional interface, not an analytic compactness closure**, from the
unconditionally constructed `MinimizingDyadicLimit` over `Real1033` into
`VariationalSelectorBridge.AnalyticCompactnessPremise`.

**Important mathematical caveat:** ordinary labelled weak-* /
dyadic-cell convergence (`M.dyadic_conv`) preserves `[0, 1]` bounds, symmetry,
4-child subdivision additivity, marginal dyadic degree averages, and
`totalMean = 1/2` (`edgeDensity = 1/4`), but does **not** preserve the
triangle-degree-sum cap `β` (a 10-cell periodic pullback sequence with exact
cap `59/40` converges weak-* to constant `1/2`, whose exact cap rises to `3/2`).
Populating `extract`, `extract_beta_le`, and `extract_optimality` with a
genuine extremal graphon family therefore requires a strictly stronger
compactness topology (such as cut-norm / Szemerédi regularity compactness modulo
relabelling, or strong degree convergence) applied to the minimizing sequence
`M.seq`, together with full `ExtremalProfileOptimality` derivation. -/
structure DyadicLimitToProfileTransfer (y₀ : Real1033) where
  extract : MinimizingDyadicLimit → Erdos1033.MasterGlue.Profile Real1033
  extract_beta_le : ∀ M : MinimizingDyadicLimit, (extract M).β ≤ M.betaStar
  extract_optimality : ∀ M : MinimizingDyadicLimit,
    Erdos1033.MasterGlue.Active (extract M) y₀ →
    Erdos1033.VariationalSelectorBridge.ExtremalProfileOptimality (extract M)

/-- Build `VariationalSelectorBridge.AnalyticCompactnessPremise Real1033 y₀`
from `DyadicLimitToProfileTransfer y₀` using `canonicalMinimizingDyadicLimit`. -/
def analyticCompactnessPremise_of_dyadicTransfer {y₀ : Real1033}
    (T : DyadicLimitToProfileTransfer y₀) :
    Erdos1033.VariationalSelectorBridge.AnalyticCompactnessPremise Real1033 y₀ where
  C := MinimizingDyadicLimit
  data := T.extract
  attains a :=
    ⟨canonicalMinimizingDyadicLimit,
     Std.le_trans (T.extract_beta_le canonicalMinimizingDyadicLimit)
       (canonicalMinimizingDyadicLimit.betaStar_le a)⟩
  extremalOptimality := T.extract_optimality

/-- Build `EndToEndBridgeV2.VariationalSelector Real1033 y₀` directly from
`DyadicLimitToProfileTransfer y₀`. -/
def variationalSelector_of_dyadicTransfer {y₀ : Real1033}
    (T : DyadicLimitToProfileTransfer y₀) :
    Erdos1033.EndToEndBridgeV2.VariationalSelector Real1033 y₀ :=
  Erdos1033.VariationalSelectorBridge.variationalSelector_of_compactness
    (analyticCompactnessPremise_of_dyadicTransfer T)

/-- Specialization at the concrete butterfly root `Real1033.rootWitness.y₀`. -/
def butterflyVariationalSelector_of_dyadicTransfer
    (T : DyadicLimitToProfileTransfer Real1033.rootWitness.y₀) :
    Erdos1033.EndToEndBridgeV2.VariationalSelector Real1033 Real1033.rootWitness.y₀ :=
  variationalSelector_of_dyadicTransfer T

/-- End-to-end wiring from `DyadicLimitToProfileTransfer Real1033.rootWitness.y₀`
and the leaf/strip refutations directly to `EndToEndBridgeV2.Erdos1033Main`. -/
theorem erdos1033Main_of_dyadicTransfer
    (T : DyadicLimitToProfileTransfer Real1033.rootWitness.y₀)
    (hNonStrip : Erdos1033.EndToEndBridgeV2.NonStripLeafRefutations
      T.extract Real1033.rootWitness.y₀)
    (hStrip : Erdos1033.EndToEndBridgeV2.FullLeaf4StripEmpty
      T.extract Real1033.rootWitness.y₀) :
    Erdos1033.EndToEndBridgeV2.Erdos1033Main :=
  Erdos1033.VariationalSelectorBridge.erdos1033Main_of_compactness
    Real1033.rootWitness (analyticCompactnessPremise_of_dyadicTransfer T) hNonStrip hStrip

end MinimizingLimitAndInterface

/-!
================================================================================
SECTION 5: AXIOM AUDIT FOR EVERY PUBLIC THEOREM
================================================================================
-/


end Erdos1033.Real1033Compactness
