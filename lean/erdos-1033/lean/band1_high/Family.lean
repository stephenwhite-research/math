import band1_high.Complete
import band1_high.H_noncheapModel
import band1_high.H_noforkcheapModel
import band1_high.H_smallHModel
import band1_high.H_emptyModel
import band1_high.H_onceModel
import band1_high.H_centerModel

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1High
inductive Role where | noncheap | noforkcheap | smallH | empty | once | center

def branch : Role → Model
  | .noncheap => H_noncheap.model
  | .noforkcheap => H_noforkcheap.model
  | .smallH => H_smallH.model
  | .empty => H_empty.model
  | .once => H_once.model
  | .center => H_center.model

def tree : Role → Shape
  | .noncheap => H_noncheap.sourceTree
  | .noforkcheap => H_noforkcheap.sourceTree
  | .smallH => H_smallH.sourceTree
  | .empty => H_empty.sourceTree
  | .once => H_once.sourceTree
  | .center => H_center.sourceTree

theorem allPhysicalData (r : Role) : ∃ e, envelopeOK (branch r) (branch r).root e = true ∧ layout (branch r) e = true := by
  cases r
  · exact H_noncheap.physicalData
  · exact H_noforkcheap.physicalData
  · exact H_smallH.physicalData
  · exact H_empty.physicalData
  · exact H_once.physicalData
  · exact H_center.physicalData

def forest : List Shape := [tree .noncheap, tree .noforkcheap, tree .smallH, tree .empty, tree .once, tree .center]

theorem inventory : (forest.length, (forest.map (fun t => t.count.1)).sum,
    (forest.map (fun t => t.count.2)).sum) = (6,2586,1296) := by decide +kernel

theorem massInterval (r : Role) : (branch r).root.read 6 = some (23000,300000) := by
  cases r <;> decide +kernel

theorem scaleInterval (r : Role) : (branch r).root.read 1 = some (2300000,16666670) := by
  cases r <;> decide +kernel

/-- In physical units this row is `3*t ≥ y`, i.e. `d + 3*g - 3*x ≥ 0`. -/
theorem highOrderRow (r : Role) : ((List.range 512).any fun j =>
    match (branch r).rows.at? j with
    | none => false
    | some row => row.terms == [(3,-300000000),(4,300000000),(0,-100000000)] &&
        row.rhs == 0) = true := by
  cases r <;> decide +kernel

def ratioRow : C.Row Nat := ⟨[(6,-100000000),(1,1000000)],0⟩

theorem closedRatioBill (r : Role) : ∃ j, (branch r).rows.at? j = some ratioRow := by
  cases r
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩

section Physical
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Every input is primitive. There is no premise about a derived coordinate
or about a box returned by numerical search. -/
theorem primitiveBandExcludedOfChecked (cert : ∀ r : Role, Complete (branch r) (tree r) (branch r).root) (r : Role) (u : Nat → F)
    (hb : C.InBox (branch r).root.read u)
    (bills : C.Feasible S (branch r).rows.at? (lift (branch r) u)) : False := by
  obtain ⟨_,he,hl⟩ := allPhysicalData r
  obtain ⟨ops,root⟩ := lift_sound he hl hb
  exact (cert r).excludes ⟨ops,bills⟩ root

/-- `s = u 1`, `w = u 6`. All inputs are in physical units. Positivity
of `s` makes `s/100 ≤ w` the closed condition `w/s ≥ 1/100`. -/
def Band1HighFeasible (r : Role) (u : Nat → F) : Prop :=
  23/100000 ≤ u 6 ∧ u 6 ≤ 3/1000 ∧ 1/100 ≤ u 6/u 1 ∧
  (∀ j, j ≠ 6 → ∀ i, (branch r).root.read j = some i → Within (100000000*u j) i) ∧
  C.Feasible S (branch r).rows.at? (lift (branch r) (fun j => 100000000*u j))

theorem noFeasibleOfChecked (cert : ∀ r : Role, Complete (branch r) (tree r) (branch r).root) : ¬ ∃ (r : Role) (u : Nat → F), Band1HighFeasible r u := by
  rintro ⟨r,u,lo,hi,_,other,bills⟩
  apply primitiveBandExcludedOfChecked cert r (fun j => 100000000*u j) ?_ bills
  intro j i h
  by_cases hj : j = 6
  · subst j; rw [massInterval] at h; cases h
    change Int.cast (23000:Int) ≤ 100000000*u 6 ∧ 100000000*u 6 ≤ Int.cast (300000:Int)
    constructor <;> grind only
  · exact other j hj i h

/-- The two neighboring closed bands meet this one at the ratio face and
the mass face. This is coverage, not an exclusion claim for either neighbor. -/
theorem adjacentBandsCover (s w : F) (slo : 23/1000 ≤ s) (shi : s ≤ 1666667/10000000)
    (lo : 3*s/500 ≤ w) (hi : w ≤ 6/1000) :
    (13/100000 ≤ w ∧ w ≤ 167/100000 ∧ 3*s/500 ≤ w ∧ w ≤ s/100) ∨
    (23/100000 ≤ w ∧ w ≤ 3/1000 ∧ s/100 ≤ w) ∨
    (3/1000 ≤ w ∧ w ≤ 6/1000 ∧ s/100 ≤ w) := by
  rcases Std.le_total (a := w) (b := s/100) with h|h
  · left; refine ⟨?_,?_,lo,h⟩ <;> grind only
  · rcases Std.le_total (a := w) (b := 3/1000) with h'|h'
    · right; left; exact ⟨by grind only,h',h⟩
    · right; right; exact ⟨h',hi,h⟩
end Physical
end Erdos1033.Band1High
