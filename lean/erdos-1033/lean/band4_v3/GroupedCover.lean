import band4_v3.Regroup

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open Lean.Grind Erdos1033.Band4Replay
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band4V3
/-- A strict contradiction on an entire box also excludes every descendant
of its original source subtree, without taking narrower cuts on that box. -/
inductive GroupedCover (m : Model) : Shape → Packed → Prop where
  | dual {t b e y} : envelopeOK m b e = true → Band4V3.close m e y = true → GroupedCover m t b
  | empty {t b j i} : b.read j = some i → i.2 < i.1 → GroupedCover m t b
  | tighten {t b e out w} : envelopeOK m b e = true → Regroup.reaches m b e out w = true →
      GroupedCover m t out → GroupedCover m t b
  | split {k cut l r b bl br} : covers (splitBox b k cut false) bl = true →
      covers (splitBox b k cut true) br = true →
      GroupedCover m l bl → GroupedCover m r br → GroupedCover m (.fork k cut l r) b

theorem GroupedCover.excludes {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {m : Model} {t : Shape} {b : Packed}
    (hc : GroupedCover m t b) {z : Nat → R} (ha : Algebra m z) (hb : C.InBox b.read z) : False := by
  induction hc with
  | dual he hf => exact Band4V3.close_sound ha (envelope_sound ha hb he) hf
  | empty hj hi => exact empty_sound hb hj hi
  | tighten he hr _ ih => exact ih (Regroup.reaches_sound ha hb (envelope_sound ha hb he) hr)
  | split hl hu _ _ li ri =>
    rcases split_sound hb _ _ with h|h
    · exact li (covers_sound h hl)
    · exact ri (covers_sound h hu)

end Erdos1033.Band4V3
