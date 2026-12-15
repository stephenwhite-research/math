import band2.H_noncheapProof
import band2.H_noforkcheapProof
import band2.H_smallHProof
import band2.H_emptyProof
import band2.H_onceProof
import band2.H_centerProof
import band2.L_noncheapProof
import band2.L_noforkcheapProof
import band2.L_smallHProof
import band2.L_emptyProof
import band2.L_onceProof
import band2.L_centerProof

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band2Replay
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
inductive Role where | noncheap | noforkcheap | smallH | empty | once | center
def branch : Bool → Role → Model
  | true, .noncheap => H_noncheap.model
  | true, .noforkcheap => H_noforkcheap.model
  | true, .smallH => H_smallH.model
  | true, .empty => H_empty.model
  | true, .once => H_once.model
  | true, .center => H_center.model
  | false, .noncheap => L_noncheap.model
  | false, .noforkcheap => L_noforkcheap.model
  | false, .smallH => L_smallH.model
  | false, .empty => L_empty.model
  | false, .once => L_once.model
  | false, .center => L_center.model
def tree : Bool → Role → Shape
  | true, .noncheap => H_noncheap.proofTree
  | true, .noforkcheap => H_noforkcheap.proofTree
  | true, .smallH => H_smallH.proofTree
  | true, .empty => H_empty.proofTree
  | true, .once => H_once.proofTree
  | true, .center => H_center.proofTree
  | false, .noncheap => L_noncheap.proofTree
  | false, .noforkcheap => L_noforkcheap.proofTree
  | false, .smallH => L_smallH.proofTree
  | false, .empty => L_empty.proofTree
  | false, .once => L_once.proofTree
  | false, .center => L_center.proofTree
theorem everyTree (o : Bool) (r : Role) : Quad.Cover (branch o r) (tree o r) (branch o r).root := by
  cases o <;> cases r
  · exact L_noncheap.checked
  · exact L_noforkcheap.checked
  · exact L_smallH.checked
  · exact L_empty.checked
  · exact L_once.checked
  · exact L_center.checked
  · exact H_noncheap.checked
  · exact H_noforkcheap.checked
  · exact H_smallH.checked
  · exact H_empty.checked
  · exact H_once.checked
  · exact H_center.checked
theorem allPhysicalData (o : Bool) (r : Role) : ∃ e, envelopeOK (branch o r) (branch o r).root e = true ∧ layout (branch o r) e = true := by
  cases o <;> cases r
  · exact L_noncheap.physicalData
  · exact L_noforkcheap.physicalData
  · exact L_smallH.physicalData
  · exact L_empty.physicalData
  · exact L_once.physicalData
  · exact L_center.physicalData
  · exact H_noncheap.physicalData
  · exact H_noforkcheap.physicalData
  · exact H_smallH.physicalData
  · exact H_empty.physicalData
  · exact H_once.physicalData
  · exact H_center.physicalData
def replayForest : List Shape := [H_noncheap.proofTree,H_noforkcheap.proofTree,H_smallH.proofTree,H_empty.proofTree,H_once.proofTree,H_center.proofTree,L_noncheap.proofTree,L_noforkcheap.proofTree,L_smallH.proofTree,L_empty.proofTree,L_once.proofTree,L_center.proofTree]


def forest : List Shape := [H_noncheap.sourceTree,H_noforkcheap.sourceTree,H_smallH.sourceTree,H_empty.sourceTree,H_once.sourceTree,H_center.sourceTree,L_noncheap.sourceTree,L_noforkcheap.sourceTree,L_smallH.sourceTree,L_empty.sourceTree,L_once.sourceTree,L_center.sourceTree]

theorem inventory : (forest.length,(forest.map (fun t => t.count.1)).sum,
    (forest.map (fun t => t.count.2)).sum) = (12,6110,3061) := by decide +kernel

theorem replayInventory :
    (replayForest.length,(replayForest.map (fun t => t.count.1)).sum,
    (replayForest.map (fun t => t.count.2)).sum) = (12,6238,3125) := by decide +kernel

theorem fullBandExcluded : ¬ ∃ (o : Bool) (r : Role) (z : Nat → R),
    Algebra (branch o r) z ∧ C.InBox (branch o r).root.read z := by
  rintro ⟨o,r,z,h,b⟩; exact (everyTree o r).excludes h b

theorem massInterval (o : Bool) (r : Role) : (branch o r).root.read 6 = some (300000,600000) := by
  cases o <;> cases r <;> decide +kernel

section
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- No boxes for derived columns or intermediate narrowing appear as hypotheses. -/
theorem primitiveBandExcluded (o : Bool) (r : Role) (u : Nat → F)
    (box : C.InBox (branch o r).root.read u)
    (bills : C.Feasible S (branch o r).rows.at? (lift (branch o r) u)) : False := by
  obtain ⟨_,he,hl⟩ := allPhysicalData o r
  obtain ⟨ops,hb⟩ := lift_sound he hl box
  exact (everyTree o r).excludes ⟨ops,bills⟩ hb

/-- All primitive inputs, including `w = u 6`, are in physical units. Only
3051's original primitive intervals and static bills are required. -/
def Band2Feasible (o : Bool) (r : Role) (u : Nat → F) : Prop :=
  3/1000 ≤ u 6 ∧ u 6 ≤ 6/1000 ∧
  (∀ j, j ≠ 6 → ∀ i, (branch o r).root.read j = some i → Within (100000000*u j) i) ∧
  C.Feasible S (branch o r).rows.at? (lift (branch o r) (fun j => 100000000*u j))

theorem band2_no_feasible_leaf4 : ¬ ∃ (o : Bool) (r : Role) (u : Nat → F), Band2Feasible o r u := by
  rintro ⟨o,r,u,lo,hi,other,bills⟩
  apply primitiveBandExcluded o r (fun j => 100000000*u j) ?_ bills
  intro j i h
  by_cases hj : j = 6
  · subst j; rw [massInterval] at h; cases h
    change Int.cast (300000:Int) ≤ 100000000*u 6 ∧ 100000000*u 6 ≤ Int.cast (600000:Int)
    constructor <;> grind only
  · exact other j hj i h
end

/-- The two neighboring closed intervals share Band 2's exact endpoints.
This statement does not assume either neighboring band's exclusion. -/
theorem adjacentBandsCover {F : Type} [Field F] [LE F] [Std.IsLinearOrder F]
    (w : F) (lo : 23/100000 ≤ w) (hi : w ≤ 10/1000) :
    (23/100000 ≤ w ∧ w ≤ 3/1000) ∨ (3/1000 ≤ w ∧ w ≤ 6/1000) ∨
    (6/1000 ≤ w ∧ w ≤ 10/1000) := by
  rcases Std.le_total (a := w) (b := 3/1000) with h|h
  · exact .inl ⟨lo,h⟩
  · rcases Std.le_total (a := w) (b := 6/1000) with k|k
    · exact .inr (.inl ⟨h,k⟩)
    · exact .inr (.inr ⟨k,hi⟩)

theorem ratioAutomatic {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] (s w : F)
    (hs : s ≤ 16666670/100000000) (hw : 3/1000 ≤ w) : s/100 ≤ w := by grind only

end Erdos1033.Band2Replay
