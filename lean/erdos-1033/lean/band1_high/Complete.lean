import band1_high.Replay

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1High

/-- A source-guided replay, or a finer numerical cover on each side of an
original cut. Shared proofs also check every original descendant's bounds. -/
inductive Complete (m : Model) : Shape → Packed → Prop where
  | original {t b} : Replay m t b → Complete m t b
  | shared {t b} : Replay m (.leaf 0) b → walk b t b.read = true → Complete m t b
  | sourceFork {b k cut l r bl br} : covers (splitBox b k cut false) bl = true →
      covers (splitBox b k cut true) br = true →
      Complete m l bl → Complete m r br → Complete m (.fork k cut l r) b
  | tighten {t b e out w} : envelopeOK m b e = true → Fast.octReaches m b e out w = true →
      Complete m t out → Complete m t b

theorem Complete.excludes {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {m : Model} {t : Shape} {b : Packed}
    (p : Complete m t b) {z : Nat → R} (ha : Algebra m z) (hb : C.InBox b.read z) : False := by
  induction p with
  | original c => exact c.excludes ha hb
  | shared c h => exact c.excludes ha (walk_sound _ hb h)
  | sourceFork hl hr _ _ left right =>
    rcases split_sound hb _ _ with h|h
    · exact left (covers_sound h hl)
    · exact right (covers_sound h hr)
  | tighten he hc _ ih => exact ih (Fast.octReaches_sound ha hb (envelope_sound ha hb he) hc)

end Erdos1033.Band1High
