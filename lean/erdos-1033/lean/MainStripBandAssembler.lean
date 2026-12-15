/-!
# Main-Strip Leaf 4 Role and Order Types

Canonical six structural roles and two middle-order branches shared across
Leaf 4 main-strip band closures.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.MainStripBandAssembler

/-- Canonical six Leaf 4 structural roles shared across every main-strip band. -/
inductive MainRole where
  | noncheap
  | noforkcheap
  | smallH
  | empty
  | once
  | center
  deriving DecidableEq, Repr

/-- Middle-order branch: `high` (`3*t > y`, relaxed to `3*t ≥ y` with `flat_phi = 0`)
or `low` (`3*t ≤ y`, including equality `3*t = y` with `flat_phi ∈ [0, w]`). -/
inductive MiddleOrder where
  | high
  | low
  deriving DecidableEq, Repr

def MiddleOrder.toBool : MiddleOrder → Bool
  | .high => true
  | .low => false

def MiddleOrder.ofBool : Bool → MiddleOrder
  | true => .high
  | false => .low

end Erdos1033.MainStripBandAssembler
