import band0_low.Kernel
import band0_low.Noncheap
import band0_low.Noforkcheap
import band0_low.SmallH
import band0_low.Empty
import band0_low.Once
import band0_low.Center

/-! # Leaf 4, Band 0 `low` Order Complete Exclusion

Complete Lean 4.36.0 formalization of all 6 structural roles of Band 0 `low` order
from the certificate generator (`DEFAULT_BANDS[0]`):

- Mass box: `w ∈ [0.00013, 0.00167]` (`13/100000 ≤ w ≤ 167/100000`)
- Ratio wedge: `0.006 * s ≤ w ≤ (1/100) * s` (`r ∈ [3/500, 1/100]`, closed endpoints!)
- Middle order: `low` (`3 * t ≤ β`)
- All 6 roles: `noncheap`, `noforkcheap`, `smallH`, `empty`, `once`, `center`

Zero Mathlib, zero `sorry`/`admit`, zero `native_decide`, zero custom axioms.
Every role is verified directly from its un-narrowed primitive root box (`rootBox`)
via `liftScaled`/`liftPhysical` with zero derived-column box hypotheses.
-/

set_option autoImplicit false

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band0Low

open Erdos1033.Band0Low.Kernel

/-- The 6 exhaustive Leaf 4 structural roles for Band 0 `low` order. -/
inductive Role where
  | noncheap
  | noforkcheap
  | smallH
  | empty
  | once
  | center
  deriving Repr, DecidableEq

def model : Role → Model
  | .noncheap => Noncheap.model
  | .noforkcheap => Noforkcheap.model
  | .smallH => SmallH.model
  | .empty => Empty.model
  | .once => Once.model
  | .center => Center.model

def nCols : Role → Nat
  | .noncheap => Noncheap.nCols
  | .noforkcheap => Noforkcheap.nCols
  | .smallH => SmallH.nCols
  | .empty => Empty.nCols
  | .once => Once.nCols
  | .center => Center.nCols

def rootBox : Role → Box
  | .noncheap => Noncheap.rootBox
  | .noforkcheap => Noforkcheap.rootBox
  | .smallH => SmallH.rootBox
  | .empty => Empty.rootBox
  | .once => Once.rootBox
  | .center => Center.rootBox

def startBox : Role → Box
  | .noncheap => Noncheap.startBox
  | .noforkcheap => Noforkcheap.startBox
  | .smallH => SmallH.startBox
  | .empty => Empty.startBox
  | .once => Once.startBox
  | .center => Center.startBox

noncomputable def roleCount : Role → Nat × Nat
  | .noncheap => Noncheap.tree.count
  | .noforkcheap => Noforkcheap.tree.count
  | .smallH => SmallH.tree.count
  | .empty => Empty.stitch.totalCount Empty.chunkCounts
  | .once => Once.stitch.totalCount Once.chunkCounts
  | .center => Center.stitch.totalCount Center.chunkCounts

def allRoles : List Role := [.noncheap, .noforkcheap, .smallH, .empty, .once, .center]

theorem inventory :
    (allRoles.length,
     (allRoles.map (fun r => (roleCount r).1)).sum,
     (allRoles.map (fun r => (roleCount r).2)).sum) = (6, 4774, 2390) := by
  simp only [allRoles, roleCount, Noncheap.counts, Noforkcheap.counts, SmallH.counts,
    Empty.counts, Once.counts, Center.counts]
  decide

theorem allLayoutOK (r : Role) : layoutOK (model r) (nCols r) = true := by
  cases r
  · exact Noncheap.layout_ok
  · exact Noforkcheap.layout_ok
  · exact SmallH.layout_ok
  · exact Empty.layout_ok
  · exact Once.layout_ok
  · exact Center.layout_ok

theorem allRootPrimOnly (r : Role) : rootPrimOnly (model r) (rootBox r) = true := by
  cases r
  · exact Noncheap.root_prim_ok
  · exact Noforkcheap.root_prim_ok
  · exact SmallH.root_prim_ok
  · exact Empty.root_prim_ok
  · exact Once.root_prim_ok
  · exact Center.root_prim_ok

theorem allRootEnvOK (r : Role) : rootEnvRun (model r) (rootBox r) (nCols r) = some (startBox r) := by
  cases r
  · exact Noncheap.root_env_ok
  · exact Noforkcheap.root_env_ok
  · exact SmallH.root_env_ok
  · exact Empty.root_env_ok
  · exact Once.root_env_ok
  · exact Center.root_env_ok

theorem allRefutes (r : Role) : Refutes (model r) (startBox r) := by
  cases r
  · exact Noncheap.refutes
  · exact Noforkcheap.refutes
  · exact SmallH.refutes
  · exact Empty.refutes
  · exact Once.refutes
  · exact Center.refutes

/-- Exact closed Band 0 mass box `w ∈ [0.00013, 0.00167]` at primitive column `6` across all 6 roles. -/
theorem massInterval (r : Role) : OctTree.get (rootBox r) 6 = some ⟨13000, 167000⟩ := by
  cases r <;> decide +kernel

/-- Exact closed `s` box `s ∈ [0.023, 0.1666667]` at primitive column `1` across all 6 roles. -/
theorem sInterval (r : Role) : OctTree.get (rootBox r) 1 = some ⟨2300000, 16666670⟩ := by
  cases r <;> decide +kernel

/-- Exact closed lower ratio seam row `20`: `0.006 * s ≤ w` (`600000 * s - 100000000 * w ≤ 0`),
matching the lower regime `w ≤ 0.006 * s` with zero gap. -/
theorem ratioLowerRow (r : Role) :
    OctTree.get (model r).rows 20 = some ⟨[(6, -100000000), (1, 600000)], 0⟩ := by
  cases r <;> decide +kernel

/-- Exact closed upper ratio seam row `21`: `w ≤ (1/100) * s` (`100000000 * w - 1000000 * s ≤ 0`),
matching Band 1 (`r ≥ 1/100`) with zero gap. -/
theorem ratioUpperRow (r : Role) :
    OctTree.get (model r).rows 21 = some ⟨[(1, -1000000), (6, 100000000)], 0⟩ := by
  cases r <;> decide +kernel

/-- Primitive columns `1` (`s`) and `6` (`w`) are marked `.prim` in every role. -/
theorem primColsSW (r : Role) :
    OctTree.get (model r).ops 1 = some .prim ∧ OctTree.get (model r).ops 6 = some .prim := by
  cases r <;> decide +kernel

section PhysicalTheorems

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Un-narrowed primitive exclusion: no unscaled point `u : Nat → F` satisfying ONLY
the original primitive root intervals (`rootBox r`) and the lifted static inequalities
(`AllPhysicalRowsSatisfied`) exists for any Band 0 `low` role. -/
theorem primitiveBand0LowExcluded (r : Role) (u : Nat → F)
    (hBox : PhysicalInBox (rootBox r) u)
    (hRows : AllPhysicalRowsSatisfied (model r) (liftPhysical (model r) u)) : False :=
  refutes_primitive_physical_from_env (allLayoutOK r) (allRootPrimOnly r) (allRootEnvOK r)
    (allRefutes r) hBox hRows

/-- All primitive inputs (including `s = u 1` and `w = u 6`) are in unscaled physical units.
Only 3051's original un-narrowed primitive intervals and static physical rows are required. -/
def Band0LowFeasible (r : Role) (u : Nat → F) : Prop :=
  ((13 : F) / 100000 ≤ u 6 ∧ u 6 ≤ (167 : F) / 100000) ∧
  ((6 : F) / 1000 * u 1 ≤ u 6 ∧ u 6 ≤ (1 : F) / 100 * u 1) ∧
  (∀ j, j ≠ 6 → ∀ iv, OctTree.get (rootBox r) j = some iv →
    (Int.cast iv.lo : F) / (Int.cast scale : F) ≤ u j ∧
    u j ≤ (Int.cast iv.hi : F) / (Int.cast scale : F)) ∧
  AllPhysicalRowsSatisfied (model r) (liftPhysical (model r) u)

/-- **Main Band 0 `low` Theorem**: No Band 0 `low` Leaf 4 solution exists in any linearly
ordered field `F` (including `ℝ` and `ℚ`). -/
theorem band0_low_no_feasible_leaf4 :
    ¬ ∃ (r : Role) (u : Nat → F), Band0LowFeasible r u := by
  rintro ⟨r, u, ⟨hwLo, hwHi⟩, _, hOther, hRows⟩
  apply primitiveBand0LowExcluded r u ?_ hRows
  intro j iv hj
  by_cases hj6 : j = 6
  · subst hj6
    rw [massInterval] at hj
    cases hj
    have h1 : (Int.cast (13000 : Int) : F) / (Int.cast scale : F) = (13 : F) / 100000 := by
      have hne1 : (Int.cast scale : F) ≠ 0 := by
        have hpos : (0 : F) < (Int.cast scale : F) :=
          OrderedRing.pos_intCast_of_pos (R := F) scale (by decide)
        grind only
      have hne2 : (100000 : F) ≠ 0 := by
        have hpos : (0 : F) < (Int.cast (100000 : Int) : F) :=
          OrderedRing.pos_intCast_of_pos (R := F) 100000 (by decide)
        rw [Ring.intCast_ofNat] at hpos; grind only
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hc : (Int.cast (13000 : Int) : F) * (100000 : F) = (13 : F) * (Int.cast scale : F) := by
        unfold scale
        rw [Ring.intCast_ofNat, Ring.intCast_ofNat]; grind only
      have hinv1 := Field.mul_inv_cancel hne1
      have hinv2 := Field.mul_inv_cancel hne2
      grind only
    have h2 : (Int.cast (167000 : Int) : F) / (Int.cast scale : F) = (167 : F) / 100000 := by
      have hne1 : (Int.cast scale : F) ≠ 0 := by
        have hpos : (0 : F) < (Int.cast scale : F) :=
          OrderedRing.pos_intCast_of_pos (R := F) scale (by decide)
        grind only
      have hne2 : (100000 : F) ≠ 0 := by
        have hpos : (0 : F) < (Int.cast (100000 : Int) : F) :=
          OrderedRing.pos_intCast_of_pos (R := F) 100000 (by decide)
        rw [Ring.intCast_ofNat] at hpos; grind only
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hc : (Int.cast (167000 : Int) : F) * (100000 : F) = (167 : F) * (Int.cast scale : F) := by
        unfold scale
        rw [Ring.intCast_ofNat, Ring.intCast_ofNat]; grind only
      have hinv1 := Field.mul_inv_cancel hne1
      have hinv2 := Field.mul_inv_cancel hne2
      grind only
    rw [h1, h2]
    exact ⟨hwLo, hwHi⟩
  · exact hOther j hj6 iv hj

/-- Pure ratio-wedge feasibility without assuming the redundant `w ∈ [0.00013, 0.00167]` box
as an extra hypothesis: `s ∈ [0.023, 0.1666667]` and `0.006 * s ≤ w ≤ (1/100) * s`
already imply `w ∈ [0.00013, 0.00167]`, proving zero gap against `w ≤ 0.006 * s` and Band 1. -/
def Band0LowRatioWedgeFeasible (r : Role) (u : Nat → F) : Prop :=
  ((23 : F) / 1000 ≤ u 1 ∧ u 1 ≤ (1666667 : F) / 10000000) ∧
  ((6 : F) / 1000 * u 1 ≤ u 6 ∧ u 6 ≤ (1 : F) / 100 * u 1) ∧
  (∀ j, j ≠ 6 → ∀ iv, OctTree.get (rootBox r) j = some iv →
    (Int.cast iv.lo : F) / (Int.cast scale : F) ≤ u j ∧
    u j ≤ (Int.cast iv.hi : F) / (Int.cast scale : F)) ∧
  AllPhysicalRowsSatisfied (model r) (liftPhysical (model r) u)

private theorem div_pos_F {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    (0 : F) < (Int.cast a : F) / (Int.cast b : F) := by
  have h1 : (0 : F) < (Int.cast a : F) := OrderedRing.pos_intCast_of_pos (R := F) a ha
  have h2 : (0 : F) < (Int.cast b : F) := OrderedRing.pos_intCast_of_pos (R := F) b hb
  have hne : (Int.cast b : F) ≠ 0 := by grind only
  have hinv : (0 : F) < (Int.cast b : F)⁻¹ := by
    have hmul : (Int.cast b : F) * (Int.cast b : F)⁻¹ = 1 := Field.mul_inv_cancel hne
    have h01 : (0 : F) < (1 : F) := by
      have := OrderedRing.pos_intCast_of_pos (R := F) 1 (by decide)
      rwa [Ring.intCast_ofNat] at this
    rcases Std.le_total (a := (0 : F)) (b := (Int.cast b : F)⁻¹) with hge | hle
    · have hnot : ¬ (Int.cast b : F)⁻¹ ≤ 0 := fun hle => by
        have hnp : (Int.cast b : F) * (Int.cast b : F)⁻¹ ≤ 0 := by
          have hle' := OrderedRing.mul_le_mul_of_nonneg_left hle (show (0 : F) ≤ Int.cast b by grind only)
          grind only
        grind only
      exact (Std.LawfulOrderLT.lt_iff _ _).2 ⟨hge, hnot⟩
    · have hnp : (Int.cast b : F) * (Int.cast b : F)⁻¹ ≤ 0 := by
        have hle' := OrderedRing.mul_le_mul_of_nonneg_left hle (show (0 : F) ≤ Int.cast b by grind only)
        grind only
      grind only
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos h1 hinv

/-- Arithmetic derivation that the closed ratio wedge `0.006 * s ≤ w ≤ (1/100) * s`
over `s ∈ [0.023, 0.1666667]` sits strictly inside the root mass box `w ∈ [0.00013, 0.00167]`. -/
theorem band0_low_w_bounds_of_ratio {s w : F}
    (hsLo : (23 : F) / 1000 ≤ s) (hsHi : s ≤ (1666667 : F) / 10000000)
    (hrLo : (6 : F) / 1000 * s ≤ w) (hrHi : w ≤ (1 : F) / 100 * s) :
    (13 : F) / 100000 ≤ w ∧ w ≤ (167 : F) / 100000 := by
  have h1000pos : (0 : F) < (1000 : F) := by
    have := OrderedRing.pos_intCast_of_pos (R := F) 1000 (by decide)
    rwa [Ring.intCast_ofNat] at this
  have h100pos : (0 : F) < (100 : F) := by
    have := OrderedRing.pos_intCast_of_pos (R := F) 100 (by decide)
    rwa [Ring.intCast_ofNat] at this
  have h100000pos : (0 : F) < (100000 : F) := by
    have := OrderedRing.pos_intCast_of_pos (R := F) 100000 (by decide)
    rwa [Ring.intCast_ofNat] at this
  have h10000000pos : (0 : F) < (10000000 : F) := by
    have := OrderedRing.pos_intCast_of_pos (R := F) 10000000 (by decide)
    rwa [Ring.intCast_ofNat] at this
  have h6_1000_nn : (0 : F) ≤ (6 : F) / 1000 := by
    have h := div_pos_F (F := F) (a := 6) (b := 1000) (by decide) (by decide)
    rw [Ring.intCast_ofNat, Ring.intCast_ofNat] at h; grind only
  have h1_100_nn : (0 : F) ≤ (1 : F) / 100 := by
    have h := div_pos_F (F := F) (a := 1) (b := 100) (by decide) (by decide)
    rw [Ring.intCast_ofNat, Ring.intCast_ofNat] at h; grind only
  constructor
  · have hm := OrderedRing.mul_le_mul_of_nonneg_left hsLo h6_1000_nn
    have hlo : (13 : F) / 100000 ≤ (6 : F) / 1000 * ((23 : F) / 1000) := by
      have h1000ne : (1000 : F) ≠ 0 := by grind only
      have h100000ne : (100000 : F) ≠ 0 := by grind only
      have hinv1 := Field.mul_inv_cancel h1000ne
      have hinv2 := Field.mul_inv_cancel h100000ne
      have hdiff : (0 : F) ≤ (8 : F) / 1000000 := by
        have h := div_pos_F (F := F) (a := 8) (b := 1000000) (by decide) (by decide)
        rw [Ring.intCast_ofNat, Ring.intCast_ofNat] at h; grind only
      have h1000000ne : (1000000 : F) ≠ 0 := by
        have := OrderedRing.pos_intCast_of_pos (R := F) 1000000 (by decide)
        rw [Ring.intCast_ofNat] at this; grind only
      have hinv3 := Field.mul_inv_cancel h1000000ne
      rw [Field.div_eq_mul_inv] at hdiff
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      grind only
    exact Std.le_trans hlo (Std.le_trans hm hrLo)
  · have hm := OrderedRing.mul_le_mul_of_nonneg_left hsHi h1_100_nn
    have hhi : (1 : F) / 100 * ((1666667 : F) / 10000000) ≤ (167 : F) / 100000 := by
      have h100ne : (100 : F) ≠ 0 := by grind only
      have h100000ne : (100000 : F) ≠ 0 := by grind only
      have h10000000ne : (10000000 : F) ≠ 0 := by grind only
      have hinv1 := Field.mul_inv_cancel h100ne
      have hinv2 := Field.mul_inv_cancel h100000ne
      have hinv3 := Field.mul_inv_cancel h10000000ne
      have hdiff : (0 : F) ≤ (3333 : F) / 1000000000 := by
        have h := div_pos_F (F := F) (a := 3333) (b := 1000000000) (by decide) (by decide)
        rw [Ring.intCast_ofNat, Ring.intCast_ofNat] at h; grind only
      have h1e9ne : (1000000000 : F) ≠ 0 := by
        have := OrderedRing.pos_intCast_of_pos (R := F) 1000000000 (by decide)
        rw [Ring.intCast_ofNat] at this; grind only
      have hinv4 := Field.mul_inv_cancel h1e9ne
      rw [Field.div_eq_mul_inv] at hdiff
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      grind only
    exact Std.le_trans hrHi (Std.le_trans hm hhi)

/-- **Zero-Gap Ratio-Wedge Exclusion**: Over `s ∈ [0.023, 0.1666667]` and the closed wedge
`0.006 * s ≤ w ≤ (1/100) * s`, no Band 0 `low` Leaf 4 solution exists (no extra `w` box hypothesis). -/
theorem band0_low_ratio_wedge_no_feasible_leaf4 :
    ¬ ∃ (r : Role) (u : Nat → F), Band0LowRatioWedgeFeasible r u := by
  rintro ⟨r, u, ⟨hsLo, hsHi⟩, ⟨hrLo, hrHi⟩, hOther, hRows⟩
  have ⟨hwLo, hwHi⟩ := band0_low_w_bounds_of_ratio hsLo hsHi hrLo hrHi
  exact band0_low_no_feasible_leaf4 ⟨r, u, ⟨hwLo, hwHi⟩, ⟨hrLo, hrHi⟩, hOther, hRows⟩

omit [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Exact closed-endpoint seam partition: every pair `(s, w)` lies in `w ≤ 0.006 * s`,
Band 0's closed wedge `0.006 * s ≤ w ≤ (1/100) * s`, or Band 1's regime `(1/100) * s ≤ w`. -/
theorem adjacentRatioSeamsCover (s w : F) :
    w ≤ (6 : F) / 1000 * s ∨
    ((6 : F) / 1000 * s ≤ w ∧ w ≤ (1 : F) / 100 * s) ∨
    (1 : F) / 100 * s ≤ w := by
  rcases Std.le_total (a := w) (b := (6 : F) / 1000 * s) with h1 | h1
  · exact Or.inl h1
  · rcases Std.le_total (a := w) (b := (1 : F) / 100 * s) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h2)

end PhysicalTheorems

end Erdos1033.Band0Low
