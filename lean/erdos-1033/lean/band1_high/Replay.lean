import band1_high.OctQuadratic
import band1_high.FastBounds

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1High

def cutCell (B : C.Box Nat) (k : Nat) (v : Int) (right : Bool) (j : Nat) : Option I := do
  let (l,u) ← B j
  return if j ≠ k then (l,u) else if right then (max l v,u) else (l,min u v)

def contained (B : C.Box Nat) (p : Packed) : Bool :=
  (List.range p.size).all fun j =>
    match p.read j with
    | none => true
    | some (l,u) => match B j with
      | none => false
      | some (a,c) => decide (l ≤ a ∧ c ≤ u)

/-- Follow every original cut and check its actual terminal cell against
the box of a shared witness. No terminal may be skipped. -/
def walk (wide : Packed) : Shape → C.Box Nat → Bool
  | .leaf _, B => contained B wide
  | .fork k v l r, B => walk wide l (cutCell B k v false) && walk wide r (cutCell B k v true)

section Soundness
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem monoCast {i j : Int} (h : i ≤ j) : (Int.cast i : R) ≤ Int.cast j := by
  have hh := OrderedRing.nonneg_intCast_of_nonneg (R := R) (j-i) (by omega)
  rw [Ring.intCast_sub] at hh
  grind only

private theorem contained_sound {B : C.Box Nat} {p : Packed} {z : Nat → R}
    (hb : C.InBox B z) (hc : contained B p = true) : C.InBox p.read z := by
  intro j i hi
  have hj : j < p.size := by
    by_cases h : j < p.size
    · exact h
    · simp [Packed.read,h] at hi
  obtain ⟨l,u⟩ := i
  have hh := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
  cases hv : B j with
  | none => simp [hi,hv] at hh
  | some v =>
    obtain ⟨a,c⟩ := v
    have bounds := hb j _ hv
    simp [hi,hv] at hh
    exact ⟨Std.le_trans (monoCast hh.1) bounds.1, Std.le_trans bounds.2 (monoCast hh.2)⟩

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem cut_complete {z : Nat → R} {B : C.Box Nat} (hb : C.InBox B z) (k : Nat) (v : Int) :
    C.InBox (cutCell B k v false) z ∨ C.InBox (cutCell B k v true) z := by
  rcases Std.le_total (a := z k) (b := Int.cast v) with h|h
  · left; intro j i hi
    cases ho : B j with
    | none => simp [cutCell,ho] at hi
    | some a =>
      have hh := hb j a ho
      by_cases hj : j = k
      · subst j; simp [cutCell,ho] at hi; subst i
        exact ⟨hh.1, by change z k ≤ Int.cast (min a.2 v); rw [Int.min_def]; split <;> first | exact hh.2 | exact h⟩
      · simp [cutCell,ho,hj] at hi; subst i; exact hh
  · right; intro j i hi
    cases ho : B j with
    | none => simp [cutCell,ho] at hi
    | some a =>
      have hh := hb j a ho
      by_cases hj : j = k
      · subst j; simp [cutCell,ho] at hi; subst i
        exact ⟨by change Int.cast (max a.1 v) ≤ z k; rw [Int.max_def]; split <;> first | exact hh.1 | exact h,hh.2⟩
      · simp [cutCell,ho,hj] at hi; subst i; exact hh

theorem walk_sound {z : Nat → R} {wide : Packed} (t : Shape) {B : C.Box Nat}
    (hb : C.InBox B z) (h : walk wide t B = true) : C.InBox wide.read z := by
  induction t generalizing B with
  | leaf _ => exact contained_sound hb h
  | fork k cut _ _ left right =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases cut_complete hb k cut with l|r
    · exact left l hl
    · exact right r hr
end Soundness

/-- Regions can share a witness only after reflecting all their terminal
cells. `slice` further subdivides a difficult source region without changing
which part of the original tree is being proved. -/
inductive Replay (m : Model) : Shape → Packed → Prop where
  | region {b t} : Quad.Cover m (.leaf 0) b → walk b t b.read = true → Replay m t b
  | split {b k cut l r bl br} : covers (splitBox b k cut false) bl = true →
      covers (splitBox b k cut true) br = true →
      Replay m l bl → Replay m r br → Replay m (.fork k cut l r) b
  | slice {t b k cut bl br} : covers (splitBox b k cut false) bl = true →
      covers (splitBox b k cut true) br = true →
      Replay m t bl → Replay m t br → Replay m t b
  | tighten {t b e out w} : envelopeOK m b e = true → Fast.octReaches m b e out w = true →
      Replay m t out → Replay m t b

/-- Reuse one checked contradiction after checking every descendant cell. -/
theorem checkDescendants {m : Model} {b : Packed} (c : Quad.Cover m (.leaf 0) b)
    (t : Shape) (h : walk b t b.read = true) : Replay m t b := .region c h

theorem Replay.excludes {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {m : Model} {t : Shape} {b : Packed}
    (p : Replay m t b) {z : Nat → R} (ha : Algebra m z) (hb : C.InBox b.read z) : False := by
  induction p with
  | region c ht => exact c.excludes ha (walk_sound _ hb ht)
  | split hl hu _ _ left right | slice hl hu _ _ left right =>
    rcases split_sound hb _ _ with h|h
    · exact left (covers_sound h hl)
    · exact right (covers_sound h hu)
  | tighten he hr _ ih => exact ih (Fast.octReaches_sound ha hb (envelope_sound ha hb he) hr)

end Erdos1033.Band1High
