import band1_high.Source
import band1_high.Oct

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1High.Fast

private def eight {α : Type} (f : Nat → α) (a s : Nat) : Sparse.OctNode α :=
  .node (f a) (f (a+s)) (f (a+2*s)) (f (a+3*s))
    (f (a+4*s)) (f (a+5*s)) (f (a+6*s)) (f (a+7*s))

private theorem get_eight {α : Type} (f : Nat → α) (a s : Nat) (d : α) {k : Nat}
    (hk : k < 8) : Sparse.OctNode.get8 d (eight f a s) k = f (a+k*s) := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [eight,Sparse.OctNode.get8]

private def tabulate {α : Type} (f : Nat → Option α) : Sparse.OctTree α :=
  eight (fun a => eight (fun b => eight f b 1) a 8) 0 64

private theorem tabulate_get {α : Type} (f : Nat → Option α) (k : Nat) :
    Sparse.OctTree.get (tabulate f) k = if k < 512 then f k else none := by
  unfold Sparse.OctTree.get tabulate
  split
  · rename_i h
    dsimp only
    rw [get_eight _ _ _ _ (by omega : k / 64 < 8),
        get_eight _ _ _ _ (by omega : k / 8 % 8 < 8),
        get_eight _ _ _ _ (by omega : k % 8 < 8)]
    congr 1; omega
  · rfl

private def box (e : Packed) : Sparse.Box :=
  tabulate fun j => (e.read j).map fun i => ⟨i.1,i.2⟩

private def combine (A : Nat → Option (C.Row Nat)) :
    Sparse.OctTree Int → Int → Weights → Option (Sparse.OctTree Int × Int)
  | a,r,[] => some (a,r)
  | a,r,(j,w)::ys => do
    let v ← A j
    let t ← Sparse.addScaledTerms w a v.terms
    combine A t (r + (w : Int) * v.rhs) ys

def margin (m : Model) (e : Packed) (y : Weights) (cost : C.Terms Nat := []) : Option Int := do
  let a ← Sparse.addScaledTerms 1 Sparse.OctTree.empty cost
  let (t,r) ← combine (C.matrix S e.read (source m)) a 0 y
  let lo ← Sparse.boxMinOct (box e) t
  return lo-r*S

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotEq (z : Nat → R) (ts : C.Terms Nat) : Sparse.dotList z ts = C.dot z ts := by
  induction ts with
  | nil => rfl
  | cons x xs ih => simp only [Sparse.dotList,C.dot,ih]

private theorem combine_sound {z : Nat → R} {A : Nat → Option (C.Row Nat)}
    (ha : C.Feasible S A z) (ys : Weights) {a t : Sparse.OctTree Int} {r b : Int}
    {target : R} (h : combine A a r ys = some (t,b))
    (start : Sparse.dotOct z a ≤ target + Int.cast (r*S)) :
    Sparse.dotOct z t ≤ target + Int.cast (b*S) := by
  induction ys generalizing a r with
  | nil =>
    simp only [combine,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h; exact start
  | cons x xs ih =>
    obtain ⟨j,w⟩ := x
    cases hv : A j with
    | none => simp [combine,hv] at h
    | some row =>
      cases ht : Sparse.addScaledTerms w a row.terms with
      | none => simp [combine,hv,ht] at h
      | some mid =>
        have next : combine A mid (r + (w : Int) * row.rhs) xs = some (t,b) := by
          simpa [combine,hv,ht] using h
        apply ih next
        rw [Sparse.dotOct_addScaledTerms z _ ht,dotEq]
        have hh := ha j row hv
        change C.dot z row.terms ≤ Int.cast (row.rhs*S) at hh
        have hnn := OrderedRing.nonneg_intCast_of_nonneg (R := R) (w : Int) (by omega)
        have hw := OrderedRing.mul_le_mul_of_nonneg_left hh hnn
        simp only [Ring.intCast_mul,Ring.intCast_add] at start hw ⊢
        grind only

theorem margin_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) (y : Weights) (cost : C.Terms Nat) {v : Int}
    (h : margin m e y cost = some v) : Int.cast v ≤ C.dot z cost := by
  cases hi : Sparse.addScaledTerms 1 Sparse.OctTree.empty cost with
  | none => simp [margin,hi] at h
  | some a =>
    have start := Sparse.dotOct_addScaledTerms z _ hi
    change Sparse.dotOct z a = 0 + Int.cast (1:Int) * Sparse.dotList z cost at start
    rw [dotEq,Ring.intCast_one,Semiring.one_mul,AddCommMonoid.zero_add] at start
    cases ht : combine (C.matrix S e.read (source m)) a 0 y with
    | none => simp [margin,hi,ht] at h
    | some p =>
      obtain ⟨t,r⟩ := p
      have hf := C.sourceFeasible_relaxes (by decide : 0 < S) he (source_sound ha)
      have base : Sparse.dotOct z a ≤ C.dot z cost + Int.cast ((0:Int)*S) := by
        simp [start,Ring.intCast_zero,Semiring.add_zero]
      have hu := combine_sound hf y ht base
      cases hl : Sparse.boxMinOct (box e) t with
      | none => simp [margin,hi,ht,hl] at h
      | some lo =>
        simp [margin,hi,ht,hl] at h
        subst v
        have hb : Sparse.InBox (box e) z := by
          intro j iv hj
          rw [box,tabulate_get] at hj
          split at hj
          · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hj
            exact he j v hv
          · contradiction
        have H := Sparse.boxMinOct_sound hb hl
        rw [Ring.intCast_sub]; grind only

def reject (m : Model) (e : Packed) (y : Weights) : Bool :=
  match margin m e y with | some v => 0 < v | none => false

theorem reject_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) {y : Weights} (hc : reject m e y = true) : False := by
  cases h : margin m e y with
  | none => simp [reject,h] at hc
  | some v =>
    have hpos : 0 < v := by simpa [reject,h] using hc
    have hh := margin_sound ha he y [] h
    have := OrderedRing.pos_intCast_of_pos (R := R) v hpos
    change Int.cast v ≤ (0 : R) at hh
    grind only

end Erdos1033.Band1High.Fast
