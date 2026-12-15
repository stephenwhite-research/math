import band0_high.Fast

/-! Relate the exact 3051 split trees to replays. A proof may close an entire
source subtree at once, or split a source leaf further. Every common fork
must use the same coordinate, cut and ordering of the two children. -/

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
namespace Erdos1033.Band0High

def agrees : Shape → Shape → Bool
  | .fork i c l r, .fork j d ll rr => (i == j && c == d) && (agrees l ll && agrees r rr)
  | _, _ => true

inductive SourceCover (m : Model) : Shape → Packed → Prop where
  | early {s id b} : Cover m (.leaf id) b → SourceCover m s b
  | refined {id p b} : Cover m p b → SourceCover m (.leaf id) b
  | tighten {s b e out w} : envelopeOK m b e = true → Fast.reaches m b e out w = true →
      SourceCover m s out → SourceCover m s b
  | split {i c l r b bl br} : covers (splitBox b i c false) bl = true →
      covers (splitBox b i c true) br = true →
      SourceCover m l bl → SourceCover m r br → SourceCover m (.fork i c l r) b

theorem link {m : Model} {p s : Shape} {b : Packed}
    (h : Cover m p b) (matchCuts : agrees s p = true) : SourceCover m s b := by
  induction h generalizing s with
  | direct he hy => exact .early (id := 0) (.direct he hy)
  | quadratic he hy => exact .early (id := 0) (.quadratic he hy)
  | empty hi he => exact .early (id := 0) (.empty hi he)
  | tighten he hr _ ih => exact .tighten he hr (ih matchCuts)
  | split hl hr cl cr il ir =>
    cases s with
    | leaf id => exact .refined (.split hl hr cl cr)
    | fork i c l r =>
      simp only [agrees,Bool.and_eq_true,beq_iff_eq] at matchCuts
      obtain ⟨⟨rfl,rfl⟩,ll,rr⟩ := matchCuts
      exact .split hl hr (il ll) (ir rr)

theorem SourceCover.excludes {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {m : Model} {b : Packed} {s : Shape}
    (h : SourceCover m s b) {z : Nat → R} (ha : Algebra m z) (hb : C.InBox b.read z) : False := by
  suffices hasProof : ∃ p, Cover m p b by
    obtain ⟨_,hp⟩ := hasProof
    exact hp.excludes ha hb
  clear ha hb
  induction h with
  | early hc => exact ⟨_,hc⟩
  | refined hc => exact ⟨_,hc⟩
  | tighten he hr _ ih => obtain ⟨_,hc⟩ := ih; exact ⟨_,.tighten he hr hc⟩
  | split hl hr _ _ il ir =>
    obtain ⟨_,cl⟩ := il; obtain ⟨_,cr⟩ := ir
    exact ⟨_,.split hl hr cl cr⟩

end Erdos1033.Band0High
