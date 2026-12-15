import band4_v3.Full
import band4_v3.GroupedCover

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open Lean.Grind Erdos1033.Band4Replay
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band4V3
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
theorem GroupedCover.allLeaves {m : Model} {z : Nat → R} {t : Shape} {b : Packed}
    (c : GroupedCover m t b) (a : Algebra m z) : AllLeaves z t b := by
  induction c with
  | dual he hf =>
    exact inheritLeaves _ fun hb => Band4V3.close_sound a (envelope_sound a hb he) hf
  | empty hj hi => exact inheritLeaves _ fun hb => empty_sound hb hj hi
  | tighten he hr _ ih =>
    exact .narrow (fun hb => Regroup.reaches_sound a hb (envelope_sound a hb he) hr) ih
  | split hl hr _ _ il ir => exact .split hl hr il ir

end Erdos1033.Band4V3
