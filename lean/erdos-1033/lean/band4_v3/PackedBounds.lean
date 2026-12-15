import band4_v3.Collect
import band4_v3.Bridge

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band4V3.PackedBounds
open Band4Replay

structure Sum where
  c : Int
  w : Nat
  rhs : Int

def tally (A : Leaf4Cert.Matrix Nat Nat) : Weights → Option Sum
  | [] => some ⟨0,0,0⟩
  | (i,k)::ys => do
    let r ← A i
    let s ← tally A ys
    return ⟨(k:Int)*code r.terms + s.c, k*weight r.terms + s.w, (k:Int)*r.rhs + s.rhs⟩

private def prepend (k : Nat) (ys : Terms) : Terms → Terms
  | [] => ys
  | (j,a)::xs => (j,(k:Int)*a)::prepend k ys xs

private theorem prepend_spec {R : Type} [CommRing R] (z : Nat → R) (k : Nat) (ys xs : Terms) :
    code (prepend k ys xs) = (k:Int)*code xs + code ys ∧
    weight (prepend k ys xs) = k*weight xs + weight ys ∧
    K.dotList z (prepend k ys xs) = (Int.cast (k:Int):R)*K.dotList z xs + K.dotList z ys := by
  induction xs with
  | nil => simp only [prepend,code,weight,K.dotList]; grind only
  | cons p xs ih =>
    obtain ⟨j,a⟩ := p
    obtain ⟨h₁,h₂,h₃⟩ := ih
    simp only [prepend,code,weight,K.dotList,h₁,h₂,h₃,Int.natAbs_mul,Int.natAbs_natCast,
      Ring.intCast_mul,Nat.mul_add]
    constructor <;> first | constructor <;> grind only | grind only

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem tally_sound {A : Leaf4Cert.Matrix Nat Nat} {z : Nat → R} (ha : C.Feasible S A z)
    {ys : Weights} {s : Sum} (h : tally A ys = some s) :
    ∃ xs : Terms, code xs = s.c ∧ weight xs = s.w ∧ K.dotList z xs ≤ Int.cast (s.rhs*S) := by
  induction ys generalizing s with
  | nil =>
    simp [tally] at h; subst s
    refine ⟨[],rfl,rfl,?_⟩
    simp only [K.dotList,Int.zero_mul,Ring.intCast_zero,Std.le_refl]
  | cons item ys ih =>
    obtain ⟨i,k⟩ := item
    cases hr : A i with
    | none => simp [tally,hr] at h
    | some r =>
      cases ht : tally A ys with
      | none => simp [tally,hr,ht] at h
      | some t =>
        simp [tally,hr,ht] at h; subst s
        obtain ⟨xs,hc,hw,hd⟩ := ih ht
        obtain ⟨hc',hw',hd'⟩ := prepend_spec z k xs r.terms
        refine ⟨prepend k xs r.terms,by simpa only [hc] using hc',by simpa only [hw] using hw',?_⟩
        have hrow := ha i r hr
        change C.dot z r.terms ≤ Int.cast (r.rhs*S) at hrow
        rw [← dot_same] at hrow
        have hmul := OrderedRing.mul_le_mul_of_nonneg_left hrow
          (OrderedRing.nonneg_intCast_of_nonneg (R := R) (k:Int) (Int.natCast_nonneg _))
        rw [hd']; simp only [Ring.intCast_mul,Ring.intCast_add] at *; grind only

structure Cert where
  y : Weights
  v : Terms

def unpack : Nat → Nat → Terms
  | 0, _ => []
  | n+1, x => ((x &&& 511), (Int.ofNat ((x >>> 9) &&& 0xffffffffffffffffffff) -
        604462909807314587353088)) :: unpack n (x >>> 89)

def diff (m : Model) (e : Packed) (j : Nat) (up : Bool) (cert : Cert) : Option Int := do
  let t ← tally (C.matrix S e.read (source m)) cert.y
  let d := if up then -D else D
  if key j * d + t.c == code cert.v && (↑(d.natAbs+t.w+weight cert.v):Int) < radix then
    let v ← Leaf4Cert.boxMin e.read cert.v
    return v - t.rhs*S
  else none

private theorem diff_sound {m : Model} {e : Packed} {z : Nat → R} (he : C.InBox e.read z)
    (ha : Algebra m z) {j : Nat} {up : Bool} {c : Cert} {v : Int}
    (h : diff m e j up c = some v) : Int.cast v ≤ (Int.cast (if up then -D else D):R)*z j := by
  let A := C.matrix S e.read (source m)
  let d := if up then -D else D
  change (do let s ← tally A c.y; if key j*d+s.c == code c.v &&
    (↑(d.natAbs+s.w+weight c.v):Int) < radix then
    return (← Leaf4Cert.boxMin e.read c.v) - s.rhs*S else none) = some v at h
  cases ht : tally A c.y with
  | none => rw [ht] at h; contradiction
  | some t =>
    rw [ht] at h
    change (if key j*d+t.c == code c.v && (↑(d.natAbs+t.w+weight c.v):Int) < radix then
      (do return (← Leaf4Cert.boxMin e.read c.v)-t.rhs*S) else none) = some v at h
    split at h
    · rename_i cond
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cond
      obtain ⟨heq,hsmall⟩ := cond
      cases hh : Leaf4Cert.boxMin e.read c.v with
      | none => simp [hh] at h
      | some n =>
        simp [hh] at h; subst v
        have hf := C.sourceFeasible_relaxes (by decide : 0 < S) he (source_sound ha)
        obtain ⟨xs,hc,hw,hrow⟩ := tally_sound hf ht
        have equal := collect_exact (ts := (j,d)::xs) (us := c.v)
          (by simpa only [code,hc] using heq) (by simpa only [weight,hw] using hsmall) z
        have lo := Leaf4Cert.boxMin_sound he _ hh
        rw [← dot_same,← equal] at lo
        simp only [K.dotList] at lo
        change Int.cast (n-t.rhs*S) ≤ (Int.cast d:R)*z j
        rw [Ring.intCast_sub]; grind only
    · contradiction

def bound (m : Model) (e : Packed) (j : Nat) (up : Bool) (c : Cert) : Option Int := do
  let n ← diff m e j up c
  return if up then -(n/D) else n/D

theorem bound_sound {m : Model} {e : Packed} {z : Nat → R} (he : C.InBox e.read z)
    (ha : Algebra m z) {j : Nat} {up : Bool} {c : Cert} {v : Int}
    (h : bound m e j up c = some v) :
    if up then z j ≤ Int.cast v else Int.cast v ≤ z j := by
  cases hn : diff m e j up c with
  | none => simp [bound,hn] at h
  | some n =>
    have hh := diff_sound he ha hn
    simp [bound,hn] at h; subst v
    cases up
    · apply floor_lower (by decide : 0 < D)
      simp only [Bool.false_eq_true,ite_false] at hh
      grind only
    · simp only [ite_true,Ring.intCast_neg] at hh ⊢
      have h₂ := floor_lower (v := -z j) (a := n) (d := D) (by decide) (by grind only)
      grind only

end Erdos1033.Band4V3.PackedBounds
