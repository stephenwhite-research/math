import band0_high.Inputs
import band0_high.Link
import band0_high.H_noncheapPart00
import band0_high.H_noforkcheapPart00
import band0_high.H_smallHPart00
import band0_high.H_emptyPart00
import band0_high_v2.H_oncePart03
import band0_high_v2.H_centerPart00

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band0High
def replay : Role → Shape
  | .noncheap => H_noncheap.t0
  | .noforkcheap => H_noforkcheap.t0
  | .smallH => H_smallH.t0
  | .empty => H_empty.t0
  | .once => H_once.t0
  | .center => H_center.t0
theorem allChecked (r : Role) : Cover (branch r) (replay r) (branch r).root := by
  cases r
  · exact H_noncheap.checked
  · exact H_noforkcheap.checked
  · exact H_smallH.checked
  · exact H_empty.checked
  · exact H_once.checked
  · exact H_center.checked
theorem allCutsAgree (r : Role) : agrees (original r) (replay r) = true := by
  cases r <;> decide +kernel
theorem allSourcesCovered (r : Role) : SourceCover (branch r) (original r) (branch r).root :=
  link (allChecked r) (allCutsAgree r)
theorem replayInventory : inventory replay = (6,2266,1136) := by decide +kernel
end Erdos1033.Band0High
