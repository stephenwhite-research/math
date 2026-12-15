import Leaf4Band0HighCompleteV2
import Leaf4Band0LowComplete
import Leaf4Band1HighComplete
import Leaf4Band1LowCompleteV2
import Leaf4Band2Complete
import Leaf4Band3CompleteV2
import Leaf4Band4CompleteV3
import Leaf4Band5Complete
import Leaf4Band6Isolated
import Leaf4Band7Complete
import Leaf4Band8Isolated
import Erdos1033.QHalfExclusion
import Leaf4QHalfStripShared3200

/-! Simultaneous exclusion for the nine numerical bands and the half-price slice.
The root type uses the source modules' own role types, so no conversion can lose a role. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.AllNineBands

inductive Root where
  | band0High (role : Band0High.Role)
  | band0Low (role : Band0Low.Role)
  | band1High (role : Band1High.Role)
  | band1Low (role : Band1Low.Role)
  | band2 (high : Bool) (role : Band2Replay.Role)
  | band3 (high : Bool) (role : Band3Replay.Role)
  | band4 (high : Bool) (role : Band4V3.Role)
  | band5 (high : Bool) (role : Band5Replay.Role)
  | band6 (high : Bool) (role : Band6Replay.Role)
  | band7 (high : Bool) (role : Band7Replay.Role)
  | band8 (high : Bool) (role : Band8Replay.Role)

private def roster : Array Root := #[
  .band0High .noncheap, .band0High .noforkcheap, .band0High .smallH, .band0High .empty, .band0High .once, .band0High .center,
  .band0Low .noncheap, .band0Low .noforkcheap, .band0Low .smallH, .band0Low .empty, .band0Low .once, .band0Low .center,
  .band1High .noncheap, .band1High .noforkcheap, .band1High .smallH, .band1High .empty, .band1High .once, .band1High .center,
  .band1Low .noncheap, .band1Low .noforkcheap, .band1Low .smallH, .band1Low .empty, .band1Low .once, .band1Low .center,
  .band2 true .noncheap, .band2 true .noforkcheap, .band2 true .smallH, .band2 true .empty, .band2 true .once, .band2 true .center,
  .band2 false .noncheap, .band2 false .noforkcheap, .band2 false .smallH, .band2 false .empty, .band2 false .once, .band2 false .center,
  .band3 true .noncheap, .band3 true .noforkcheap, .band3 true .smallH, .band3 true .empty, .band3 true .once, .band3 true .center,
  .band3 false .noncheap, .band3 false .noforkcheap, .band3 false .smallH, .band3 false .empty, .band3 false .once, .band3 false .center,
  .band4 true .noncheap, .band4 true .noforkcheap, .band4 true .smallH, .band4 true .empty, .band4 true .once, .band4 true .center,
  .band4 false .noncheap, .band4 false .noforkcheap, .band4 false .smallH, .band4 false .empty, .band4 false .once, .band4 false .center,
  .band5 true .noncheap, .band5 true .noforkcheap, .band5 true .smallH, .band5 true .empty, .band5 true .once, .band5 true .center,
  .band5 false .noncheap, .band5 false .noforkcheap, .band5 false .smallH, .band5 false .empty, .band5 false .once, .band5 false .center,
  .band6 true .noncheap, .band6 true .noforkcheap, .band6 true .smallH, .band6 true .empty, .band6 true .once, .band6 true .center,
  .band6 false .noncheap, .band6 false .noforkcheap, .band6 false .smallH, .band6 false .empty, .band6 false .once, .band6 false .center,
  .band7 true .noncheap, .band7 true .noforkcheap, .band7 true .smallH, .band7 true .empty, .band7 true .once, .band7 true .center,
  .band7 false .noncheap, .band7 false .noforkcheap, .band7 false .smallH, .band7 false .empty, .band7 false .once, .band7 false .center,
  .band8 true .noncheap, .band8 true .noforkcheap, .band8 true .smallH, .band8 true .empty, .band8 true .once, .band8 true .center,
  .band8 false .noncheap, .band8 false .noforkcheap, .band8 false .smallH, .band8 false .empty, .band8 false .once, .band8 false .center]

def rootAt (i : Fin 108) : Root := roster[i.val]'(show i.val < 108 from i.isLt)

def rootNumber : Root → Fin 108
  | .band0High r => match r with
    | .noncheap => 0 | .noforkcheap => 1 | .smallH => 2 | .empty => 3 | .once => 4 | .center => 5
  | .band0Low r => match r with
    | .noncheap => 6 | .noforkcheap => 7 | .smallH => 8 | .empty => 9 | .once => 10 | .center => 11
  | .band1High r => match r with
    | .noncheap => 12 | .noforkcheap => 13 | .smallH => 14 | .empty => 15 | .once => 16 | .center => 17
  | .band1Low r => match r with
    | .noncheap => 18 | .noforkcheap => 19 | .smallH => 20 | .empty => 21 | .once => 22 | .center => 23
  | .band2 true r => match r with
    | .noncheap => 24 | .noforkcheap => 25 | .smallH => 26 | .empty => 27 | .once => 28 | .center => 29
  | .band2 false r => match r with
    | .noncheap => 30 | .noforkcheap => 31 | .smallH => 32 | .empty => 33 | .once => 34 | .center => 35
  | .band3 true r => match r with
    | .noncheap => 36 | .noforkcheap => 37 | .smallH => 38 | .empty => 39 | .once => 40 | .center => 41
  | .band3 false r => match r with
    | .noncheap => 42 | .noforkcheap => 43 | .smallH => 44 | .empty => 45 | .once => 46 | .center => 47
  | .band4 true r => match r with
    | .noncheap => 48 | .noforkcheap => 49 | .smallH => 50 | .empty => 51 | .once => 52 | .center => 53
  | .band4 false r => match r with
    | .noncheap => 54 | .noforkcheap => 55 | .smallH => 56 | .empty => 57 | .once => 58 | .center => 59
  | .band5 true r => match r with
    | .noncheap => 60 | .noforkcheap => 61 | .smallH => 62 | .empty => 63 | .once => 64 | .center => 65
  | .band5 false r => match r with
    | .noncheap => 66 | .noforkcheap => 67 | .smallH => 68 | .empty => 69 | .once => 70 | .center => 71
  | .band6 true r => match r with
    | .noncheap => 72 | .noforkcheap => 73 | .smallH => 74 | .empty => 75 | .once => 76 | .center => 77
  | .band6 false r => match r with
    | .noncheap => 78 | .noforkcheap => 79 | .smallH => 80 | .empty => 81 | .once => 82 | .center => 83
  | .band7 true r => match r with
    | .noncheap => 84 | .noforkcheap => 85 | .smallH => 86 | .empty => 87 | .once => 88 | .center => 89
  | .band7 false r => match r with
    | .noncheap => 90 | .noforkcheap => 91 | .smallH => 92 | .empty => 93 | .once => 94 | .center => 95
  | .band8 true r => match r with
    | .noncheap => 96 | .noforkcheap => 97 | .smallH => 98 | .empty => 99 | .once => 100 | .center => 101
  | .band8 false r => match r with
    | .noncheap => 102 | .noforkcheap => 103 | .smallH => 104 | .empty => 105 | .once => 106 | .center => 107

/-- The mutually inverse maps check that the roster has no repeated or missing root. -/
theorem exact108Roots : (∀ i : Fin 108, rootNumber (rootAt i) = i) ∧
    (∀ root : Root, rootAt (rootNumber root) = root) := by
  constructor
  · decide +kernel
  · intro root
    cases root with
    | band0High r => cases r <;> rfl
    | band0Low r => cases r <;> rfl
    | band1High r => cases r <;> rfl
    | band1Low r => cases r <;> rfl
    | band2 o r => cases o <;> cases r <;> rfl
    | band3 o r => cases o <;> cases r <;> rfl
    | band4 o r => cases o <;> cases r <;> rfl
    | band5 o r => cases o <;> cases r <;> rfl
    | band6 o r => cases o <;> cases r <;> rfl
    | band7 o r => cases o <;> cases r <;> rfl
    | band8 o r => cases o <;> cases r <;> rfl

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

open Band6Replay in
private def band6Feasible (o : Bool) (r : Band6Replay.Role) (u : Nat → F) : Prop :=
  27/1000 ≤ u 6 ∧ u 6 ≤ 34/1000 ∧
  (∀ j, j ≠ 6 → ∀ i, (branch o r).root.read j = some i → Within (100000000 * u j) i) ∧
  C.Feasible S (branch o r).rows.at? (lift (branch o r) (fun j => 100000000 * u j))

open Band8Replay in
private def band8Feasible (o : Bool) (r : Band8Replay.Role) (u : Nat → F) : Prop :=
  40/1000 ≤ u 6 ∧ u 6 ≤ 495/10000 ∧
  (∀ j, j ≠ 6 → ∀ i, (branch o r).root.read j = some i → Within (100000000 * u j) i) ∧
  C.Feasible S (branch o r).rows.at? (lift (branch o r) (fun j => 100000000 * u j))

/-- Use the full root interval, not just the narrower `requestedPhysicalBand` corollary. -/
private theorem band8Excluded (o : Bool) (r : Band8Replay.Role) (u : Nat → F)
    (h : band8Feasible o r u) : False := by
  obtain ⟨lo, hi, other, bills⟩ := h
  apply Band8Replay.primitiveBandExcluded o r (fun j => 100000000 * u j) ?_ bills
  intro j i h
  by_cases hj : j = 6
  · subst j
    rw [Band8Replay.massInterval] at h
    cases h
    change Int.cast (4000000 : Int) ≤ 100000000 * u 6 ∧
      100000000 * u 6 ≤ Int.cast (4950000 : Int)
    constructor <;> grind only
  · exact other j hj i h

/-- Original numerical branch conditions in physical units (`u 6` is the mass `w`). -/
def Root.Feasible (root : Root) (u : Nat → F) : Prop :=
  match root with
  | .band0High r => Band0High.Band0HighFeasible r u
  | .band0Low r => Band0Low.Band0LowFeasible r u
  | .band1High r => Band1High.Band1HighFeasible r u
  | .band1Low r => Band1Low.Band1LowFeasible r u
  | .band2 o r => Band2Replay.Band2Feasible o r u
  | .band3 o r => Band3Replay.Band3Feasible o r u
  | .band4 o r => Band4V3.Band4Feasible o r u
  | .band5 o r => Band5Replay.Band5Feasible o r u
  | .band6 o r => band6Feasible o r u
  | .band7 o r => Band7Replay.Band7Feasible o r u
  | .band8 o r => band8Feasible o r u

theorem rootExcluded (root : Root) (u : Nat → F) (h : root.Feasible u) : False := by
  cases root with
  | band0High r => exact Band0High.band0_high_no_feasible_leaf4 r u h
  | band0Low r => exact Band0Low.band0_low_no_feasible_leaf4 (F := F) ⟨r, u, h⟩
  | band1High r => exact Band1High.band1_high_no_feasible_leaf4 (F := F) ⟨r, u, h⟩
  | band1Low r => exact Band1Low.band1_low_no_feasible_leaf4 r u h
  | band2 o r => exact Band2Replay.band2_no_feasible_leaf4 (F := F) ⟨o, r, u, h⟩
  | band3 o r => exact Band3Replay.band3_no_feasible_leaf4 (F := F) ⟨o, r, u, h⟩
  | band4 o r => exact Band4V3.band4_no_feasible_leaf4 (F := F) ⟨o, r, u, h⟩
  | band5 o r => exact Band5Replay.band5_no_feasible_leaf4 (F := F) ⟨o, r, u, h⟩
  | band6 o r => exact Band6Replay.noFeasibleLeaf4Band6 (F := F) ⟨o, r, u, h⟩
  | band7 o r => exact Band7Replay.band7_no_feasible_leaf4 (F := F) ⟨o, r, u, h⟩
  | band8 o r => exact band8Excluded o r u h

/-- The two-sided 108-root census, exclusion for every native root, and the original
    half-price continuous-strip exclusion, all over the same linearly ordered field. -/
theorem all_nine_bands_and_qhalf_excluded :
    ((∀ i : Fin 108, rootNumber (rootAt i) = i) ∧
      (∀ root : Root, rootAt (rootNumber root) = root)) ∧
    (¬ ∃ (root : Root) (u : Nat → F), root.Feasible u) ∧
    (¬ ∃ p : Nat → F, Leaf4QHalf.Fits Leaf4QHalf.caps p ∧ (3/500) * p 1 ≤ p 6 ∧
      p 6 ≤ 495/10000 ∧ Leaf4QHalf.RowsHold Leaf4QHalf.essentials p) := by
  refine ⟨exact108Roots, ?_, Leaf4QHalf.unNarrowedQHalfStripExcluded⟩
  rintro ⟨root, u, h⟩
  exact rootExcluded root u h

theorem all_nine_bands_no_feasible_leaf4 : ¬ ∃ (root : Root) (u : Nat → F), root.Feasible u :=
  (all_nine_bands_and_qhalf_excluded (F := F)).2.1

end Erdos1033.AllNineBands
