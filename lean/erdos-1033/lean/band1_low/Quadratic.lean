import band1_low.Sparse
import band1_low.Polynomial

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1Low.Quad

def keepLinear (a : C.Terms Nat) : Poly :=
  a.map fun (j,w) => ((0,j+1),w)

private theorem keepLinear_dot {R : Type} [CommRing R] (z : Nat → R) (a : C.Terms Nat) :
    C.dot (mon z) (keepLinear a) = Int.cast S * C.dot z a := by
  induction a with
  | nil => simp only [keepLinear,List.map_nil,Leaf4Cert.dot]; grind only
  | cons p ps ih =>
    obtain ⟨j,w⟩ := p
    change Int.cast w * (Int.cast S * z j) + C.dot (mon z) (keepLinear ps) =
      Int.cast S * (Int.cast w*z j + C.dot z ps)
    rw [ih]; grind only

/-- Every polynomial supplied by `collect` is nonnegative. Bound the remainder
after keeping the chosen primitive terms. No interval from a child is presumed. -/
def linearBound (m : Model) (e : Packed) (ys : Jobs) (a : C.Terms Nat) : Option Int := do
  let p ← collect m e ys
  let n ← Leaf4Cert.boxMin (moments e) (scaled (-1) (grouped (p ++ keepLinear a)))
  return ceilDiv (-n) S

theorem linearBound_sound {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {z : Nat → R} {m : Model} {e : Packed}
    {ys : Jobs} {a : C.Terms Nat} {v : Int} (hm : Algebra m z) (he : C.InBox e.read z)
    (h : linearBound m e ys a = some v) : C.dot z a ≤ Int.cast v := by
  cases hp : collect m e ys with
  | none => simp [linearBound,hp] at h
  | some p =>
    cases hl : Leaf4Cert.boxMin (moments e) (scaled (-1) (grouped (p ++ keepLinear a))) with
    | none => simp [linearBound,hp,hl] at h
    | some lo =>
      simp [linearBound,hp,hl] at h; subst v
      have h₁ := collect_sound hm he ys hp
      have h₂ := Leaf4Cert.boxMin_sound (moments_sound he) _ hl
      rw [scaled_dot,grouped_dot,dot_append,keepLinear_dot,Ring.intCast_neg,Ring.intCast_one] at h₂
      apply ceil_upper (by decide : 0 < S)
      rw [Ring.intCast_neg]; grind only

end Erdos1033.Band1Low.Quad

namespace Erdos1033.Band1Low

theorem Cover.quadratic {m : Model} {b e : Packed} {t : Shape} {ys : Quad.Jobs}
    {a : C.Terms Nat} {v : Int} (he : envelopeOK m b e = true)
    (hq : Quad.linearBound m e ys a = some v)
    (hw : Sparse.walk a v t (Sparse.load b (List.range b.size)) = true) : Cover m t b := by
  apply Cover.law (a := a) (v := v) (b := b) ?_ hw
  intro R _ _ _ _ _ _ z hm hb
  exact Quad.linearBound_sound hm (envelope_sound hm hb he) hq

end Erdos1033.Band1Low
