import band3_v2.CompleteRoots
import band3_v2.Physical

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band3Replay

private theorem oldRoot (b : Verified.Branch) :
    OctV2.Excludes (Verified.model b) (Verified.model b).root := by
  intro R _ _ _ _ _ _ x h hb
  obtain ⟨_,hc⟩ := Verified.exclusions b
  exact hc.excludes h hb

theorem allBand3Roots (o : Bool) (r : Role) :
    OctV2.Excludes (branch o r) (branch o r).root := by
  cases o <;> cases r
  · exact oldRoot .L_noncheap
  · exact oldRoot .L_noforkcheap
  · exact oldRoot .L_smallH
  · exact OctV2.L_empty.rootExcluded
  · exact OctV2.L_once.rootExcluded
  · exact OctV2.L_center.rootExcluded
  · exact oldRoot .H_noncheap
  · exact oldRoot .H_noforkcheap
  · exact oldRoot .H_smallH
  · exact oldRoot .H_empty
  · exact oldRoot .H_once
  · exact OctV2.H_center.rootExcluded

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

theorem band3_point_excluded (o : Bool) (r : Role) (u : Nat → F)
    (h : Band3Feasible o r u) : False := by
  exact Band3Feasible.excludedByRoot o r u (allBand3Roots o r) h

theorem band3_no_feasible_leaf4 : ¬ ∃ (o : Bool) (r : Role) (u : Nat → F), Band3Feasible o r u := by
  rintro ⟨o,r,u,h⟩
  exact band3_point_excluded o r u h

end Erdos1033.Band3Replay
