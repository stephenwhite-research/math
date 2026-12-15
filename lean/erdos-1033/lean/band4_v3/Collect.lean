import Leaf4OctTreeKernel

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind Leaf4OctTreeKernel
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band4V3

abbrev Terms := List (Nat × Int)

-- Balanced radix digits allow a single exact integer equality to check a
-- proposed regrouping of sparse terms. This is not a modular fingerprint.
def radix : Int := 79228162514264337593543950336
def key (j : Nat) : Int := Int.ofNat (1 <<< (96*j))
def code : Terms → Int
  | [] => 0
  | (j,a)::ts => key j * a + code ts
def weight : Terms → Nat
  | [] => 0
  | (_,a)::ts => a.natAbs + weight ts
private def constant : Terms → Int
  | [] => 0
  | (0,a)::ts => a + constant ts
  | (_+1,_)::ts => constant ts
private def tail : Terms → Terms
  | [] => []
  | (0,_)::ts => tail ts
  | (j+1,a)::ts => (j,a)::tail ts

private theorem key_succ (j : Nat) : key (j+1) = radix * key j := by
  simp only [key,Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.pow_add]
  change (((2^(96*j) * 2^96 : Nat) : Int)) = _
  rw [Int.natCast_mul]
  change _ * radix = radix * _
  exact Int.mul_comm _ _

private theorem code_eq (ts : Terms) :
    code ts = constant ts + radix * code (tail ts) := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨j,a⟩ := p
    cases j <;> simp only [code,constant,tail,key_succ, ih, show key 0 = 1 by rfl,
      Int.one_mul] <;> grind only

private theorem const_bound (ts : Terms) :
    -(weight ts : Int) ≤ constant ts ∧ constant ts ≤ (weight ts : Int) := by
  induction ts with
  | nil => decide
  | cons p ts ih =>
    obtain ⟨j,a⟩ := p
    cases j <;> simp only [weight,constant,Int.natCast_add] <;>
      cases a <;> simp_all <;> omega

private theorem tail_weight (ts : Terms) : weight (tail ts) ≤ weight ts := by
  induction ts with
  | nil => decide
  | cons p ts ih =>
    obtain ⟨j,a⟩ := p
    cases j <;> simp only [tail,weight] <;> omega

private theorem tail_mem {p : Nat × Int} {ts : Terms} (h : p ∈ tail ts) :
    (p.1+1,p.2) ∈ ts := by
  induction ts with
  | nil => simp [tail] at h
  | cons q ts ih =>
    obtain ⟨j,a⟩ := q
    cases j with
    | zero => exact List.mem_cons_of_mem _ (ih h)
    | succ k =>
      simp only [tail,List.mem_cons] at h
      rcases h with rfl|h
      · exact .head _
      · exact .tail _ (ih h)

private theorem dot_eq {R : Type} [CommRing R] (x : Nat → R) (ts : Terms) :
    dotList x ts = Int.cast (constant ts) * x 0 + dotList (fun j => x (j+1)) (tail ts) := by
  induction ts with
  | nil => simp only [dotList,constant,tail,Ring.intCast_zero]; grind only
  | cons p ts ih =>
    obtain ⟨j,a⟩ := p
    cases j <;> simp only [dotList,constant,tail,ih,Ring.intCast_add] <;> grind only

private theorem unique_bounded {R : Type} [CommRing R] (n : Nat) (ts us : Terms)
    (ht : ∀ p ∈ ts, p.1 < n) (hu : ∀ p ∈ us, p.1 < n)
    (h : code ts = code us) (hw : (↑(weight ts + weight us) : Int) < radix)
    (x : Nat → R) : dotList x ts = dotList x us := by
  induction n generalizing ts us x with
  | zero =>
    have empty (xs : Terms) (hh : ∀ p ∈ xs, p.1 < 0) : xs = [] := by
      cases xs with
      | nil => rfl
      | cons p xs => have := hh p (.head _); omega
    rw [empty ts ht,empty us hu]
  | succ n ih =>
    rw [code_eq ts,code_eq us] at h
    have bt := const_bound ts
    have bu := const_bound us
    simp only [Int.natCast_add] at hw
    have he : constant ts = constant us := by unfold radix at h hw; omega
    have ht' : code (tail ts) = code (tail us) := by unfold radix at h; omega
    have small : (↑(weight (tail ts) + weight (tail us)) : Int) < radix := by
      have := tail_weight ts; have := tail_weight us; omega
    rw [dot_eq x ts,dot_eq x us,he]
    exact congrArg (_ + ·) (ih (tail ts) (tail us)
      (fun p hp => by have := ht _ (tail_mem hp); omega)
      (fun p hp => by have := hu _ (tail_mem hp); omega) ht' small _)

theorem collect_exact {R : Type} [CommRing R] {ts us : Terms}
    (he : code ts = code us) (hw : (↑(weight ts + weight us) : Int) < radix)
    (x : Nat → R) : dotList x ts = dotList x us := by
  let indices := (ts ++ us).map Prod.fst
  let n := indices.sum + 1
  have bound (p : Nat × Int) (hp : p ∈ ts ++ us) : p.1 < n := by
    have mem : p.1 ∈ indices := List.mem_map.mpr ⟨p,hp,rfl⟩
    have : ∀ (l : List Nat), p.1 ∈ l → p.1 ≤ l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.mem_cons,List.sum_cons]
        rintro (eq|hh)
        · omega
        · have := ih hh; omega
    have := this indices mem; omega
  exact unique_bounded n ts us (fun p hp => bound p (List.mem_append_left _ hp))
    (fun p hp => bound p (List.mem_append_right _ hp)) he hw x

end Erdos1033.Band4V3
