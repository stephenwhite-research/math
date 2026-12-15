import band4_v3.Inventory
import band4_v3.FullGroup
import band4_v3.H_noncheapPart000
import band4_v3.H_noforkcheapPart008
import band4_v3.H_smallHPart000
import band4_v3.H_emptyPart007
import band4_v3.H_oncePart001
import band4_v3.H_centerGroup08
import band4_v3.L_noncheapPart000
import band4_v3.L_noforkcheapPart000
import band4_v3.L_smallHPart000
import band4_v3.L_emptyPart010
import band4_v3.L_oncePart001
import band4_v3.L_centerGroup05

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open Lean.Grind Erdos1033.Band4Replay
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band4V3

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem everyTree (o : Bool) (r : Role) (z : Nat → R) (ha : Algebra (branch o r) z) :
    AllLeaves z (tree o r) (branch o r).root := by
  cases o <;> cases r
  · exact L_noncheap.checked.allLeaves ha
  · exact L_noforkcheap.checked.allLeaves ha
  · exact L_smallH.checked.allLeaves ha
  · exact L_empty.checked.allLeaves ha
  · exact L_once.checked.allLeaves ha
  · exact L_center.checked.allLeaves ha
  · exact H_noncheap.checked.allLeaves ha
  · exact H_noforkcheap.checked.allLeaves ha
  · exact H_smallH.checked.allLeaves ha
  · exact H_empty.checked.allLeaves ha
  · exact H_once.checked.allLeaves ha
  · exact H_center.checked.allLeaves ha

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

theorem band4_false (o : Bool) (r : Role) (u : Nat → F) (h : Band4Feasible o r u) : False :=
  excludedOfOctCover o r (everyTree o r) ⟨u,h⟩

theorem band4_no_feasible_leaf4 : ¬ ∃ (o : Bool) (r : Role) (u : Nat → F), Band4Feasible o r u := by
  rintro ⟨o,r,u,h⟩
  exact band4_false o r u h

theorem band4_v3_no_feasible_leaf4 : ¬ ∃ (o : Bool) (r : Role) (u : Nat → F), Band4Feasible o r u :=
  band4_no_feasible_leaf4
end Erdos1033.Band4V3
