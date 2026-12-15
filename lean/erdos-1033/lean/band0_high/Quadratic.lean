import band0_high.QuadFacts

/-! Optional leaf check: collect a weighted sum of nonnegative products and
defining equations, group equal monomials, and bound the exact residual. -/

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band0High.Quad

def unpack (bits : Nat) : Nat → Nat → Jobs
  | 0, _ => []
  | n+1, data =>
    let c := data % (2^bits)
    let a := (c >>> 2) &&& 4095
    let b := (c >>> 14) &&& 4095
    let mag := Int.ofNat (c >>> 27)
    let w := if (c >>> 26) % 2 = 0 then mag else -mag
    let f := match c % 4 with
      | 0 => Fact.product a b
      | 1 => Fact.relation a
      | _ => Fact.linear a b
    (w,f) :: unpack bits n (data >>> bits)

private def oneBound (e : Packed) (k : Key) (c : Int) : Option Int :=
  Leaf4Cert.boxMin (moments e) [(k,c)]

private def groupMin (e : Packed) (k : Key) (c : Int) : Poly → Option Int
  | [] => oneBound e k c
  | (j,a)::ts =>
    if k = j then groupMin e k (c+a) ts
    else do return (← oneBound e k c) + (← groupMin e j a ts)

private def sorted (p : Poly) : Poly :=
  p.mergeSort fun a b => 512*a.1.1 + a.1.2 ≤ 512*b.1.1 + b.1.2

def reject (m : Model) (e : Packed) (y : Jobs) : Bool :=
  match (collect m e y).bind (fun p => groupMin e (0,0) 0 (sorted (scaled (-1) p))) with
  | some v => 0 < v
  | none => false

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem one_sound {z : Nat → R} {e : Packed} (he : C.InBox e.read z)
    (k : Key) (c : Int) {v : Int} (h : oneBound e k c = some v) : Int.cast v ≤ Int.cast c * mon z k := by
  simpa only [C.dot,Semiring.add_zero] using Leaf4Cert.boxMin_sound (moments_sound he) [(k,c)] h

private theorem group_sound {z : Nat → R} {e : Packed} (he : C.InBox e.read z) (p : Poly)
    (k : Key) (c : Int) {v : Int} (h : groupMin e k c p = some v) :
    Int.cast v ≤ Int.cast c * mon z k + C.dot (mon z) p := by
  induction p generalizing k c v with
  | nil => simpa only [C.dot,Semiring.add_zero] using one_sound he k c h
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    by_cases hj : k = j
    · subst j
      simp [groupMin] at h
      have hh := ih k (c+a) h
      rw [Ring.intCast_add] at hh
      simp only [C.dot]; grind only
    · cases hv : oneBound e k c with
      | none => simp [groupMin,hj,hv] at h
      | some x =>
        cases hw : groupMin e j a ts with
        | none => simp [groupMin,hj,hv,hw] at h
        | some y =>
          simp [groupMin,hj,hv,hw] at h; subst v
          have hl := one_sound he k c hv
          have hr := ih j a hw
          simp only [Ring.intCast_add,C.dot]; grind only

theorem reject_sound {m : Model} {e : Packed} {z : Nat → R} {y : Jobs}
    (ha : Algebra m z) (he : C.InBox e.read z) (hc : reject m e y = true) : False := by
  cases hp : collect m e y with
  | none => simp [reject,hp] at hc
  | some p =>
    have hn := collect_sound ha he y hp
    cases hv : groupMin e (0,0) 0 (sorted (scaled (-1) p)) with
    | none => simp [reject,hp,hv] at hc
    | some v =>
      have hpos : 0 < v := by simpa [reject,hp,hv] using hc
      have hl := group_sound he _ _ _ hv
      unfold sorted at hl
      rw [perm_dot (mon z) (List.mergeSort_perm _ _),scaled_dot,Ring.intCast_neg,Ring.intCast_one,
          Ring.intCast_zero] at hl
      have := OrderedRing.pos_intCast_of_pos (R := R) v hpos
      grind only

end Erdos1033.Band0High.Quad
