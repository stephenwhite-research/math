import band2.L_smallHPart001

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band2Replay

namespace L_smallH
def proofTree : Shape := p0
theorem checked : Quad.Cover model proofTree model.root := v0
theorem proofCounts : proofTree.count = (9,5) := by decide +kernel
end L_smallH
end Erdos1033.Band2Replay
