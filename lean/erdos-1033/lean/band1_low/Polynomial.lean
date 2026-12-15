import band1_low.Source

/-! A degree-two row checker. A row is a product of two nonnegative linear
forms, a defining product/quotient equality, or a defining linear equality
multiplied by any coordinate. The last two kinds may have signed weights. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band1Low.Quad
variable {R : Type} [CommRing R]

abbrev Key := Nat × Nat
abbrev Form := C.Terms Nat
abbrev Poly := C.Terms Key

def coord (z : Nat → R) : Nat → R
  | 0 => Int.cast S
  | j+1 => z j

def key (i j : Nat) : Key := if i ≤ j then (i,j) else (j,i)
def mon (z : Nat → R) (ij : Key) : R := coord z ij.1 * coord z ij.2

private theorem mon_key (z : Nat → R) (i j : Nat) :
    mon z (key i j) = coord z i * coord z j := by
  unfold key; split <;> simp only [mon] <;> grind only

def shifted (a : Int) (ts : C.Terms Nat) : Form := ts.map fun (j,v) => (j+1,a*v)
def scaled {ι : Type} (a : Int) (ts : C.Terms ι) : C.Terms ι := ts.map fun (j,v) => (j,a*v)

private theorem shifted_dot (z : Nat → R) (a : Int) (ts : C.Terms Nat) :
    C.dot (coord z) (shifted a ts) = Int.cast a * C.dot z ts := by
  induction ts with
  | nil => simp only [shifted,List.map_nil,C.dot]; grind only
  | cons t ts ih =>
    obtain ⟨j,v⟩ := t
    change Int.cast (a*v) * z j + C.dot (coord z) (shifted a ts) = _
    rw [ih,Ring.intCast_mul]; simp only [C.dot]; grind only

theorem scaled_dot {ι : Type} (z : ι → R) (a : Int) (ts : C.Terms ι) :
    C.dot z (scaled a ts) = Int.cast a * C.dot z ts := by
  induction ts with
  | nil => simp only [scaled,List.map_nil,C.dot]; grind only
  | cons t ts ih =>
    obtain ⟨j,v⟩ := t
    change Int.cast (a*v) * z j + C.dot z (scaled a ts) = _
    rw [ih,Ring.intCast_mul]; simp only [C.dot]; grind only

theorem dot_append {ι : Type} (z : ι → R) (a b : C.Terms ι) :
    C.dot z (a ++ b) = C.dot z a + C.dot z b := by
  induction a with
  | nil => simp only [List.nil_append,C.dot]; grind only
  | cons p a ih =>
    obtain ⟨j,v⟩ := p
    simp only [List.cons_append,C.dot,ih]; grind only

def timesOne (i : Nat) (w : Int) (v : Form) : Poly :=
  v.map fun (j,c) => (key i j,w*c)

private theorem timesOne_dot (z : Nat → R) (i : Nat) (w : Int) (v : Form) :
    C.dot (mon z) (timesOne i w v) = Int.cast w * coord z i * C.dot (coord z) v := by
  induction v with
  | nil => simp only [timesOne,List.map_nil,C.dot]; grind only
  | cons p v ih =>
    obtain ⟨j,c⟩ := p
    change Int.cast (w*c) * mon z (key i j) + C.dot (mon z) (timesOne i w v) = _
    rw [ih,mon_key,Ring.intCast_mul]; simp only [C.dot]; grind only

def times : Form → Form → Poly
  | [], _ => []
  | (i,w)::ts, v => timesOne i w v ++ times ts v

private theorem times_dot (z : Nat → R) (u v : Form) :
    C.dot (mon z) (times u v) = C.dot (coord z) u * C.dot (coord z) v := by
  induction u with
  | nil => simp only [times,C.dot]; grind only
  | cons p u ih =>
    obtain ⟨j,c⟩ := p
    rw [times,dot_append,timesOne_dot,ih]; simp only [C.dot]; grind only

def form (m : Model) (e : Packed) : Nat → Option Form
  | 0 => some [(0,S)]
  | n+1 =>
    let k := n/3
    match n%3 with
    | 0 => (m.rows.at? k).map (fun r => (0,r.rhs) :: shifted (-1) r.terms)
    | 1 => (e.read k).map (fun t => [(k+1,S),(0,-t.1)])
    | _ => (e.read k).map (fun t => [(k+1,-S),(0,t.2)])

section OrderedForms
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

private theorem s_pos : (0 : R) < Int.cast S :=
  OrderedRing.pos_intCast_of_pos S (by decide)

private theorem form_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) (idx : Nat) {v : Form} (h : form m e idx = some v) :
    0 ≤ C.dot (coord z) v := by
  cases idx with
  | zero =>
    simp only [form,Option.some.injEq] at h; subst v
    simp only [C.dot,coord]
    have := OrderedRing.mul_nonneg (Std.le_of_lt (s_pos (R := R))) (Std.le_of_lt (s_pos (R := R)))
    grind only
  | succ n =>
    simp only [form] at h
    split at h
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      have hh := ha.row _ r hr
      change C.dot z r.terms ≤ Int.cast (r.rhs*S) at hh
      simp only [C.dot,coord,shifted_dot,Ring.intCast_neg,Ring.intCast_one,Ring.intCast_mul] at *
      grind only
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have hh := OrderedRing.mul_le_mul_of_nonneg_left (he _ t ht).1 (Std.le_of_lt (s_pos (R := R)))
      simp only [C.dot,coord,Ring.intCast_neg]; grind only
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have hh := OrderedRing.mul_le_mul_of_nonneg_left (he _ t ht).2 (Std.le_of_lt (s_pos (R := R)))
      simp only [C.dot,coord,Ring.intCast_neg]; grind only
end OrderedForms

def equation (p q t : Nat) : Poly :=
  [(key 0 (t+1),S*S),(key (p+1) (q+1),-(S*S))]

private theorem equation_zero {z : Nat → R} {p q t : Nat}
    (h : z t * Int.cast S = z p * z q) : C.dot (mon z) (equation p q t) = 0 := by
  simp only [equation,C.dot,mon_key,coord,Ring.intCast_neg]
  grind only

def affine (k : Nat) (c d : Int) (ts : C.Terms Nat) : Form :=
  (k+1,S*d) :: (0,-c) :: shifted (-S) ts

private theorem affine_zero {z : Nat → R} {k : Nat} {c d : Int} {ts : C.Terms Nat}
    (h : z k * Int.cast d = Int.cast c + C.dot z ts) : C.dot (coord z) (affine k c d ts) = 0 := by
  simp only [affine,C.dot,coord,shifted_dot,Ring.intCast_neg,Ring.intCast_mul]
  grind only

inductive Fact
  | product (a b : Nat)
  | relation (k : Nat)
  | linear (k j : Nat)

def term (m : Model) (e : Packed) (a : Int) : Fact → Option Poly
  | .product i j => do
    if a < 0 then none else return scaled a (times (← form m e i) (← form m e j))
  | .relation k => do
    match ← m.ops.at? k with
    | .mul i j => return scaled a (equation i j k)
    | .div i j => return scaled a (equation k j i)
    | _ => none
  | .linear k j => do
    match ← m.ops.at? k with
    | .lin c d ts => return scaled a (timesOne j S (affine k c d ts))
    | _ => none

section OrderedTerms
variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

private theorem term_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) (w : Int) (f : Fact) {p : Poly} (h : term m e w f = some p) :
    0 ≤ C.dot (mon z) p := by
  cases f with
  | product i j =>
    by_cases hw : w < 0
    · simp [term,hw] at h
    cases hi : form m e i with
    | none => simp [term,hw,hi] at h
    | some a =>
      cases hj : form m e j with
      | none => simp [term,hw,hi,hj] at h
      | some b =>
        simp [term,hw,hi,hj] at h; subst p
        rw [scaled_dot,times_dot]
        exact OrderedRing.mul_nonneg (OrderedRing.nonneg_intCast_of_nonneg w (by omega))
          (OrderedRing.mul_nonneg (form_sound ha he i hi) (form_sound ha he j hj))
  | relation k =>
    cases hk : m.ops.at? k with
    | none => simp [term,hk] at h
    | some o =>
      have eqn := ha.op k o hk
      cases o with
      | prim | pos | lin => simp [term,hk] at h
      | mul i j =>
        simp [term,hk] at h; subst p
        rw [scaled_dot,equation_zero (z := z) eqn]; grind only
      | div i j =>
        simp [term,hk] at h; subst p
        have hprod : z i * Int.cast S = z k * z j := Eq.symm eqn
        rw [scaled_dot,equation_zero hprod]; grind only
  | linear k j =>
    cases hk : m.ops.at? k with
    | none => simp [term,hk] at h
    | some o =>
      have eqn := ha.op k o hk
      cases o with
      | prim | pos | mul | div => simp [term,hk] at h
      | lin c d ts =>
        simp [term,hk] at h; subst p
        rw [scaled_dot,timesOne_dot,affine_zero (z := z) eqn]; grind only

abbrev Jobs := List (Int × Fact)

def jobs : Nat → Nat → Nat → Jobs
  | 0, _, _ => []
  | n+1, bits, x =>
    let a := (x >>> 3) &&& 8191
    let b := (x >>> 16) &&& 8191
    let mag : Int := Int.ofNat ((x &&& ((1 <<< bits)-1)) >>> 29)
    let w := if x &&& 4 = 0 then mag else -mag
    let f := match x &&& 3 with
      | 0 => Fact.product a b
      | 1 => .relation a
      | _ => .linear a b
    (w,f) :: jobs n bits (x >>> bits)

def collect (m : Model) (e : Packed) : Jobs → Option Poly
  | [] => some []
  | (w,f)::js => do return (← term m e w f) ++ (← collect m e js)

theorem collect_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) (js : Jobs) {p : Poly} (h : collect m e js = some p) :
    0 ≤ C.dot (mon z) p := by
  induction js generalizing p with
  | nil =>
    simp only [collect,Option.some.injEq] at h; subst p; exact Std.le_refl _
  | cons t ts ih =>
    obtain ⟨w,f⟩ := t
    cases hf : term m e w f with
    | none => simp [collect,hf] at h
    | some a =>
      cases ht : collect m e ts with
      | none => simp [collect,hf,ht] at h
      | some b =>
        simp [collect,hf,ht] at h; subst p
        rw [dot_append]
        have := term_sound ha he w f hf
        have := ih ht
        grind only
end OrderedTerms

inductive Bins where
  | nil
  | bin (terms : Poly) (l r : Bins)

def insert (k : Key) (w : Int) : Poly → Poly
  | [] => [(k,w)]
  | (j,c)::p => if j = k then (k,c+w)::p else (j,c)::insert k w p

private theorem insert_dot (z : Key → R) (k : Key) (w : Int) (p : Poly) :
    C.dot z (insert k w p) = Int.cast w*z k + C.dot z p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨j,c⟩ := t
    by_cases h : j = k
    · subst j; rw [insert,ite_eq_left rfl]; simp only [C.dot,Ring.intCast_add]; grind only
    · rw [insert,ite_eq_right h]; simp only [C.dot,ih]; grind only

def push : Nat → Nat → Key → Int → Bins → Bins
  | 0, _, k, w, .nil => .bin [(k,w)] .nil .nil
  | 0, _, k, w, .bin t l r => .bin (insert k w t) l r
  | d+1, h, k, w, .nil =>
    if h%2 = 0 then .bin [] (push d (h/2) k w .nil) .nil
                else .bin [] .nil (push d (h/2) k w .nil)
  | d+1, h, k, w, .bin t l r =>
    if h%2 = 0 then .bin t (push d (h/2) k w l) r
                else .bin t l (push d (h/2) k w r)

def Bins.dot (z : Key → R) : Bins → R
  | .nil => 0
  | .bin t l r => C.dot z t + l.dot z + r.dot z

private theorem push_dot (z : Key → R) (d h : Nat) (k : Key) (w : Int) (t : Bins) :
    (push d h k w t).dot z = Int.cast w*z k + t.dot z := by
  induction d generalizing h t with
  | zero =>
    cases t <;> simp only [push,Bins.dot,C.dot,insert_dot] <;> grind only
  | succ d ih =>
    cases t <;> rw [push] <;> split <;> simp only [Bins.dot,C.dot,ih] <;> grind only

def bucket : Poly → Bins → Bins
  | [], t => t
  | (k,w)::p, t =>
    if w = 0 then bucket p t else bucket p (push 8 (37*k.1+k.2) k w t)

private theorem bucket_dot (z : Key → R) (p : Poly) (t : Bins) :
    (bucket p t).dot z = C.dot z p + t.dot z := by
  induction p generalizing t with
  | nil => simp only [bucket,C.dot]; grind only
  | cons a p ih =>
    obtain ⟨k,w⟩ := a
    by_cases h : w = 0
    · subst w; rw [bucket,ite_eq_left rfl,ih]; simp only [C.dot,Ring.intCast_zero]; grind only
    · rw [bucket,ite_eq_right h,ih,push_dot]; simp only [C.dot]; grind only

def Bins.terms : Bins → Poly
  | .nil => []
  | .bin t l r => t ++ l.terms ++ r.terms

private theorem bins_terms (z : Key → R) (t : Bins) : C.dot z t.terms = t.dot z := by
  induction t with
  | nil => rfl
  | bin t l r hl hr => rw [Bins.terms,dot_append,dot_append,hl,hr]; rfl

def grouped (p : Poly) : Poly := (bucket p .nil).terms

theorem grouped_dot (z : Key → R) (p : Poly) : C.dot z (grouped p) = C.dot z p := by
  rw [grouped,bins_terms,bucket_dot,Bins.dot]; grind only

def enclosure (e : Packed) : Nat → Option I
  | 0 => some (S,S)
  | j+1 => e.read j

def moments (e : Packed) (p : Key) : Option I := do
  return mulI (← enclosure e p.1) (← enclosure e p.2)

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem moments_sound {z : Nat → R} {e : Packed} (he : C.InBox e.read z) :
    C.InBox (moments e) (mon z) := by
  have hcoord (i : Nat) {v : I} (h : enclosure e i = some v) : Within (coord z i) v := by
    cases i with
    | zero =>
      simp only [enclosure,Option.some.injEq] at h; subst v; exact ⟨Std.le_refl _,Std.le_refl _⟩
    | succ i => exact he _ _ h
  intro p v hv
  obtain ⟨i,j⟩ := p
  cases hi : enclosure e i with
  | none => simp [moments,hi] at hv
  | some a =>
    cases hj : enclosure e j with
    | none => simp [moments,hi,hj] at hv
    | some b =>
      simp [moments,hi,hj] at hv; subst v
      exact mul_sound (hcoord i hi) (hcoord j hj)


end Erdos1033.Band1Low.Quad
