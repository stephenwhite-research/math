import band3.CheckedFrontier
import band3_v2.Physical
import band3_v2.L_emptyPart07
import band3_v2.L_oncePart001
import band3_v2.L_centerPart12

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band3Replay.OctV2

private theorem old (b : Verified.Branch) : Excludes (Verified.model b) (Verified.model b).root := by
  intro R _ _ _ _ _ _ x h hb
  obtain ⟨_,hc⟩ := Verified.exclusions b
  exact hc.excludes h hb

theorem outsideHighCenter (o : Bool) (r : Role) (covered : ¬ (o = true ∧ r = .center)) :
    Excludes (branch o r) (branch o r).root := by
  cases o <;> cases r
  · exact old .L_noncheap
  · exact old .L_noforkcheap
  · exact old .L_smallH
  · exact L_empty.rootExcluded
  · exact L_once.rootExcluded
  · exact L_center.rootExcluded
  · exact old .H_noncheap
  · exact old .H_noforkcheap
  · exact old .H_smallH
  · exact old .H_empty
  · exact old .H_once
  · exact False.elim (covered ⟨rfl,rfl⟩)

theorem physicalOutsideHighCenter {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] (o : Bool) (r : Role) (u : Nat → F)
    (covered : ¬ (o = true ∧ r = .center)) (h : Band3Feasible o r u) : False :=
  Band3Feasible.excludedByRoot o r u (outsideHighCenter o r covered) h

end Erdos1033.Band3Replay.OctV2
