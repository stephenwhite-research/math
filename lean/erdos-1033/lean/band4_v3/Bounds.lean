import band4_v3.Bridge

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band4V3
open Band4Replay

def bound (m : Model) (e : Packed) (j : Nat) (up : Bool) (y : Weights) : Option Int := do
  let b ← Leaf4OctTreeKernel.applyStep (octModel m) (octBox e)
    (.dualTighten j up D (dual y))
  let v ← b.get j
  return if up then v.hi else v.lo

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem bound_sound {m : Model} {e : Packed} {z : Nat → R} (he : C.InBox e.read z)
    (ha : Algebra m z) {j : Nat} {up : Bool} {y : Weights} {v : Int}
    (h : bound m e j up y = some v) :
    if up then z j ≤ Int.cast v else Int.cast v ≤ z j := by
  cases hs : Leaf4OctTreeKernel.applyStep (octModel m) (octBox e) (.dualTighten j up D (dual y)) with
  | none => simp [bound,hs] at h
  | some b =>
    cases hg : b.get j with
    | none => simp [bound,hs,hg] at h
    | some i =>
      have hb := step_keeps_point (octBox_sound he) (octModel_sound ha) hs
      have hi := hb j i hg
      cases up <;> simp [bound,hs,hg] at h ⊢ <;> subst v
      · exact hi.1
      · exact hi.2

def side (m : Model) (e : Packed) (jobs : Jobs) (j : Nat) (up : Bool) (a b : Int) : Bool :=
  (if up then decide (a ≤ b) else decide (b ≤ a)) ||
    match (jobs.lookup (2*j + if up then 1 else 0)).bind (bound m e j up) with
    | none => false
    | some v => if up then decide (v ≤ b) else decide (b ≤ v)

private theorem mono_cast {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at h'; grind only

private theorem side_sound {m : Model} {e : Packed} {z : Nat → R} (he : C.InBox e.read z)
    (hr : Algebra m z) {j : Nat} {up : Bool} {jobs : Jobs} {a b : Int}
    (ha : if up then z j ≤ Int.cast a else Int.cast a ≤ z j)
    (hc : side m e jobs j up a b = true) :
    if up then z j ≤ Int.cast b else Int.cast b ≤ z j := by
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · cases up <;> simp at h ha ⊢
    · exact Std.le_trans (mono_cast h) ha
    · exact Std.le_trans ha (mono_cast h)
  · cases hw : jobs.lookup (2*j + if up then 1 else 0) with
    | none => simp [hw] at h
    | some w =>
      cases hv : bound m e j up w with
      | none => simp [hw,hv] at h
      | some v =>
        have hh := bound_sound he hr hv
        simp only [hw,Option.bind_some,hv] at h
        cases up <;> simp at h hh ⊢
        · exact Std.le_trans (mono_cast h) hh
        · exact Std.le_trans hh (mono_cast h)

def reaches (m : Model) (b e out : Packed) (jobs : Jobs) : Bool :=
  (List.range out.size).all fun j =>
    match out.read j with
    | none => true
    | some (l,u) =>
      match b.read j with
      | none => false
      | some (a,c) => side m e jobs j false a l && side m e jobs j true c u

theorem reaches_sound {m : Model} {z : Nat → R} (hr : Algebra m z) {b e out : Packed}
    (hb : C.InBox b.read z) (he : C.InBox e.read z) {jobs : Jobs}
    (hc : reaches m b e out jobs = true) : C.InBox out.read z := by
  intro j I hj
  have hj' : j < out.size := by
    by_cases h : j < out.size
    · exact h
    · simp [Packed.read,h] at hj
  have hh := List.all_eq_true.mp hc j (List.mem_range.mpr hj')
  obtain ⟨l,u⟩ := I
  cases ho : b.read j with
  | none => simp [hj,ho] at hh
  | some a =>
    obtain ⟨v,w⟩ := a
    simp only [hj,ho,Bool.and_eq_true] at hh
    have h := hb _ _ ho
    exact ⟨side_sound (up := false) he hr h.1 hh.1, side_sound (up := true) he hr h.2 hh.2⟩

end Erdos1033.Band4V3
