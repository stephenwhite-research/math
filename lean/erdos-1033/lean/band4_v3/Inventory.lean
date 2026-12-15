import band4_v3.Full
import band4_v3.H_noncheapData
import band4_v3.H_noforkcheapData
import band4_v3.H_smallHData
import band4_v3.H_emptyData
import band4_v3.H_onceData
import band4_v3.H_centerData
import band4_v3.L_noncheapData
import band4_v3.L_noforkcheapData
import band4_v3.L_smallHData
import band4_v3.L_emptyData
import band4_v3.L_onceData
import band4_v3.L_centerData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open Lean.Grind Erdos1033.Band4Replay
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band4V3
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
  | true, .noncheap => H_noncheap.t0
  | true, .noforkcheap => H_noforkcheap.t0
  | true, .smallH => H_smallH.t0
  | true, .empty => H_empty.t0
  | true, .once => H_once.t0
  | true, .center => H_center.t0
  | false, .noncheap => L_noncheap.t0
  | false, .noforkcheap => L_noforkcheap.t0
  | false, .smallH => L_smallH.t0
  | false, .empty => L_empty.t0
  | false, .once => L_once.t0
  | false, .center => L_center.t0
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
def forest : List Shape := [H_noncheap.t0,H_noforkcheap.t0,H_smallH.t0,H_empty.t0,H_once.t0,H_center.t0,L_noncheap.t0,L_noforkcheap.t0,L_smallH.t0,L_empty.t0,L_once.t0,L_center.t0]


theorem inventory : (forest.length,(forest.map (fun t => t.count.1)).sum,
    (forest.map (fun t => t.count.2)).sum) = (12,3288,1650) := by decide +kernel

theorem massInterval (o : Bool) (r : Role) : (branch o r).root.read 6 = some (1000000,1800000) := by
  cases o <;> cases r <;> decide +kernel

section
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- No boxes for derived columns or intermediate narrowing appear as hypotheses. -/
theorem primitiveOfOctCover (o : Bool) (r : Role) (u : Nat → F)
    (hc : ∀ z : Nat → F, Algebra (branch o r) z → AllLeaves z (tree o r) (branch o r).root)
    (box : C.InBox (branch o r).root.read u)
    (bills : C.Feasible S (branch o r).rows.at? (lift (branch o r) u)) : False := by
  obtain ⟨_,he,hl⟩ := allPhysicalData o r
  obtain ⟨ops,hb⟩ := lift_sound he hl box
  exact (hc _ ⟨ops,bills⟩).excludes hb

/-- All primitive inputs, including `w = u 6`, are in physical units. Only
3051's original primitive intervals and static bills are required. -/
def Band4Feasible (o : Bool) (r : Role) (u : Nat → F) : Prop :=
  10/1000 ≤ u 6 ∧ u 6 ≤ 18/1000 ∧
  (∀ j, j ≠ 6 → ∀ i, (branch o r).root.read j = some i → Within (100000000*u j) i) ∧
  C.Feasible S (branch o r).rows.at? (lift (branch o r) (fun j => 100000000*u j))

theorem excludedOfOctCover (o : Bool) (r : Role) (hc : ∀ z : Nat → F, Algebra (branch o r) z → AllLeaves z (tree o r) (branch o r).root) : ¬ ∃ (u : Nat → F), Band4Feasible o r u := by
  rintro ⟨u,lo,hi,other,bills⟩
  apply primitiveOfOctCover o r (fun j => 100000000*u j) hc ?_ bills
  intro j i h
  by_cases hj : j = 6
  · subst j; rw [massInterval] at h; cases h
    change Int.cast (1000000:Int) ≤ 100000000*u 6 ∧ 100000000*u 6 ≤ Int.cast (1800000:Int)
    constructor <;> grind only
  · exact other j hj i h

omit [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem noGapBetweenNeighboringBands (w : F) (lo : 6/1000 ≤ w) (hi : w ≤ 27/1000) :
    (6/1000 ≤ w ∧ w ≤ 10/1000) ∨ (10/1000 ≤ w ∧ w ≤ 18/1000) ∨
      (18/1000 ≤ w ∧ w ≤ 27/1000) := by
  rcases Std.le_total (a := w) (b := 10/1000) with h|h
  · exact .inl ⟨lo,h⟩
  · rcases Std.le_total (a := w) (b := 18/1000) with k|k
    · exact .inr (.inl ⟨h,k⟩)
    · exact .inr (.inr ⟨k,hi⟩)
end
end Erdos1033.Band4V3
