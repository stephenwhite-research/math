import band1_high.OctLinear

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1High
namespace Fast
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
private theorem cast_mono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at h'; grind only

def octObjective (m : Model) (e : Packed) (j : Nat) (upper : Bool) (y : Weights) : Option Int := do
  let n ← margin m e y [(j,if upper then -D else D)]
  return if upper then -(n/D) else n/D

theorem octObjective_sound {m : Model} {e : Packed} {z : Nat → R} (hb : C.InBox e.read z)
    (hr : Algebra m z) {j : Nat} {upper : Bool} {y : Weights} {v : Int}
    (h : octObjective m e j upper y = some v) :
    if upper then z j ≤ Int.cast v else Int.cast v ≤ z j := by
  cases hn : margin m e y [(j,if upper then -D else D)] with
  | none => simp [octObjective,hn] at h
  | some n =>
    have h₁ := margin_sound hr hb y _ hn
    simp [octObjective,hn] at h
    subst v
    cases upper
    · apply floor_lower (by decide : 0 < D)
      simp only [Bool.false_eq_true,ite_false,C.dot] at h₁
      grind only
    · simp only [ite_true,C.dot,Ring.intCast_neg] at h₁
      have h₂ := floor_lower (v := -z j) (a := n) (d := D) (by decide) (by grind only)
      simp only [ite_true,Ring.intCast_neg]; grind only

def octSide (m : Model) (e : Packed) (jobs : Jobs) (j : Nat) (up : Bool)
    (old new : Int) : Bool :=
  (if up then decide (old ≤ new) else decide (new ≤ old)) ||
    match (jobs.lookup (2*j + if up then 1 else 0)).bind (octObjective m e j up) with
    | none => false
    | some v => if up then decide (v ≤ new) else decide (new ≤ v)

theorem octSide_sound {m : Model} {e : Packed} {z : Nat → R} (he : C.InBox e.read z)
    (hr : Algebra m z) {j : Nat} {up : Bool} {jobs : Jobs} {a b : Int}
    (ha : if up then z j ≤ Int.cast a else Int.cast a ≤ z j)
    (hc : octSide m e jobs j up a b = true) :
    if up then z j ≤ Int.cast b else Int.cast b ≤ z j := by
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · cases up <;> simp at h ha ⊢
    · exact Std.le_trans (cast_mono h) ha
    · exact Std.le_trans ha (cast_mono h)
  · cases hw : jobs.lookup (2*j + if up then 1 else 0) with
    | none => simp [hw] at h
    | some w =>
      cases hv : octObjective m e j up w with
      | none => simp [hw,hv] at h
      | some v =>
        have hh := octObjective_sound he hr hv
        simp only [hw,Option.bind_some,hv] at h
        cases up <;> simp at h hh ⊢
        · exact Std.le_trans (cast_mono h) hh
        · exact Std.le_trans hh (cast_mono h)

def octReaches (m : Model) (b e out : Packed) (jobs : Jobs) : Bool :=
  (List.range out.size).all fun j =>
    match out.read j with
    | none => true
    | some (l,u) =>
      match b.read j with
      | none => false
      | some (a,c) => octSide m e jobs j false a l && octSide m e jobs j true c u

theorem octReaches_sound {m : Model} {z : Nat → R} (hr : Algebra m z) {b e out : Packed}
    (hb : C.InBox b.read z) (he : C.InBox e.read z) {jobs : Jobs}
    (hc : octReaches m b e out jobs = true) : C.InBox out.read z := by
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
    exact ⟨octSide_sound (up := false) he hr h.1 hh.1, octSide_sound (up := true) he hr h.2 hh.2⟩


end Fast
end Erdos1033.Band1High
