import band5.LowCenter
import band5.HighCenterRest

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band5Replay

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
theorem everyTree (o : Bool) (r : Role) : Checked (branch o r) (tree o r) (branch o r).root := by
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
def forest : List Shape := [H_noncheap.t0,H_noforkcheap.t0,H_smallH.t0,H_empty.t0,H_once.t0,H_center.t0,L_noncheap.t0,L_noforkcheap.t0,L_smallH.t0,L_empty.t0,L_once.t0,L_center.t0]


theorem inventory : (forest.length,(forest.map (fun t => t.count.1)).sum,
    (forest.map (fun t => t.count.2)).sum) = (12,1220,616) := by decide +kernel

theorem fullBandExcluded : ¬ ∃ (o : Bool) (r : Role) (z : Nat → R),
    Algebra (branch o r) z ∧ C.InBox (branch o r).root.read z := by
  rintro ⟨o,r,z,h,b⟩; exact (everyTree o r).excludes h b

theorem massInterval (o : Bool) (r : Role) : (branch o r).root.read 6 = some (1800000,2700000) := by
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
def Band5Feasible (o : Bool) (r : Role) (u : Nat → F) : Prop :=
  18/1000 ≤ u 6 ∧ u 6 ≤ 27/1000 ∧
  (∀ j, j ≠ 6 → ∀ i, (branch o r).root.read j = some i → Within (100000000*u j) i) ∧
  C.Feasible S (branch o r).rows.at? (lift (branch o r) (fun j => 100000000*u j))

theorem band5_no_feasible_leaf4 : ¬ ∃ (o : Bool) (r : Role) (u : Nat → F), Band5Feasible o r u := by
  rintro ⟨o,r,u,lo,hi,other,bills⟩
  apply primitiveBandExcluded o r (fun j => 100000000*u j) ?_ bills
  intro j i h
  by_cases hj : j = 6
  · subst j; rw [massInterval] at h; cases h
    change Int.cast (1800000:Int) ≤ 100000000*u 6 ∧ 100000000*u 6 ≤ Int.cast (2700000:Int)
    constructor <;> grind only
  · exact other j hj i h
end

/-- The neighboring closed mass intervals and Band 5 leave no gap. This is
an interval-cover statement; it does not assume either neighboring exclusion. -/
theorem adjacentBandsCover {F : Type} [Field F] [LE F] [Std.IsLinearOrder F]
    (w : F) (lo : 10/1000 ≤ w) (hi : w ≤ 34/1000) :
    (10/1000 ≤ w ∧ w ≤ 18/1000) ∨ (18/1000 ≤ w ∧ w ≤ 27/1000) ∨
    (27/1000 ≤ w ∧ w ≤ 34/1000) := by
  rcases Std.le_total (a := w) (b := 18/1000) with h18|h18
  · exact .inl ⟨lo,h18⟩
  · rcases Std.le_total (a := w) (b := 27/1000) with h27|h27
    · exact .inr (.inl ⟨h18,h27⟩)
    · exact .inr (.inr ⟨h27,hi⟩)
end Erdos1033.Band5Replay
