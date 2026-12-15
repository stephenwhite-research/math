import band1_high.Family
import band1_high.H_noncheapProof00
import band1_high.H_noforkcheapProof02
import band1_high.H_smallHProof00
import band1_high.H_emptyProof25
import band1_high.H_onceQuick01
import band1_high.H_centerQuick03

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1High
theorem everyTree (r : Role) : Complete (branch r) (tree r) (branch r).root := by
  cases r
  · exact .original H_noncheap.checked
  · exact .original H_noforkcheap.checked
  · exact .original H_smallH.checked
  · exact .original H_empty.checked
  · exact H_once.checked
  · exact H_center.checked

section Physical
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

theorem primitiveBandExcluded (r : Role) (u : Nat → F)
    (hb : C.InBox (branch r).root.read u)
    (bills : C.Feasible S (branch r).rows.at? (lift (branch r) u)) : False :=
  primitiveBandExcludedOfChecked everyTree r u hb bills

theorem band1_high_no_feasible_leaf4 : ¬ ∃ (r : Role) (u : Nat → F), Band1HighFeasible r u :=
  noFeasibleOfChecked everyTree
end Physical
end Erdos1033.Band1High
