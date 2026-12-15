import band3.H_noncheapModel
import band3.H_noforkcheapModel
import band3.H_smallHModel
import band3.H_emptyModel
import band3.H_onceModel
import band3.H_centerModel
import band3.L_noncheapModel
import band3.L_noforkcheapModel
import band3.L_smallHModel
import band3.L_emptyModel
import band3.L_onceModel
import band3.L_centerModel

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band3Replay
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

def sourceForest : List Shape := [H_noncheap.sourceTree,H_noforkcheap.sourceTree,H_smallH.sourceTree,H_empty.sourceTree,H_once.sourceTree,H_center.sourceTree,L_noncheap.sourceTree,L_noforkcheap.sourceTree,L_smallH.sourceTree,L_empty.sourceTree,L_once.sourceTree,L_center.sourceTree]
theorem sourceInventory : (sourceForest.length,(sourceForest.map (fun t => t.count.1)).sum,
    (sourceForest.map (fun t => t.count.2)).sum) = (12,4268,2140) := by decide +kernel

theorem sourceMassInterval (o : Bool) (r : Role) :
    (branch o r).root.read 6 = some (600000,1000000) := by
  cases o <;> cases r <;> decide +kernel
end Erdos1033.Band3Replay
