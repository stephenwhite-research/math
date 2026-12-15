import band4_v3.Cover

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band4V3
open Band4Replay

variable {R : Type} [CommRing R] [LE R]

/-- Every fork in the source is present. A contradiction proved on a whole
    subtree may be inherited by both of its children, never by its parent. -/
inductive AllLeaves (z : Nat → R) : Shape → Packed → Prop where
  | leaf {id b} : (C.InBox b.read z → False) → AllLeaves z (.leaf id) b
  | narrow {t b out} : (C.InBox b.read z → C.InBox out.read z) →
      AllLeaves z t out → AllLeaves z t b
  | split {k v l r b bl br} : covers (splitBox b k v false) bl = true →
      covers (splitBox b k v true) br = true →
      AllLeaves z l bl → AllLeaves z r br → AllLeaves z (.fork k v l r) b
  | inherited {k v l r b} : AllLeaves z l b → AllLeaves z r b → AllLeaves z (.fork k v l r) b

theorem inheritLeaves {z : Nat → R} {b : Packed} (t : Shape) (f : C.InBox b.read z → False) :
    AllLeaves z t b := by
  induction t with
  | leaf => exact .leaf f
  | fork _ _ _ _ il ir => exact .inherited il ir

variable [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem AllLeaves.excludes {z : Nat → R} {t : Shape} {b : Packed}
    (c : AllLeaves z t b) (hb : C.InBox b.read z) : False := by
  induction c with
  | leaf f => exact f hb
  | narrow hn _ ih => exact ih (hn hb)
  | split hl hr _ _ il ir =>
    rcases split_sound hb _ _ with h|h
    · exact il (covers_sound h hl)
    · exact ir (covers_sound h hr)
  | @inherited k v _ _ _ _ _ il ir =>
    rcases Std.le_total (a := z k) (b := Int.cast v) with _|_
    · exact il hb
    · exact ir hb

theorem OctCover.allLeaves {m : Model} {z : Nat → R} {t : Shape} {b : Packed}
    (c : OctCover m t b) (a : Algebra m z) : AllLeaves z t b := by
  induction c with
  | dual he hf =>
    exact inheritLeaves _ fun hb => Band4V3.close_sound a (envelope_sound a hb he) hf
  | empty hj hi => exact inheritLeaves _ fun hb => empty_sound hb hj hi
  | tighten he hr _ ih =>
    exact .narrow (fun hb => Band4V3.reaches_sound a hb (envelope_sound a hb he) hr) ih
  | split hl hr _ _ il ir => exact .split hl hr il ir

end Erdos1033.Band4V3
