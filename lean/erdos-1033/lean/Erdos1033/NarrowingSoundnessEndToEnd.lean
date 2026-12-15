import Std

/-! Band 8, high/noncheap: the original seven-dimensional root of 3051.
The 14 columns used in 3057 suffice throughout, not just for the final dual.
Bounds are integer grid endpoints; the point need not lie on the grid. -/

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
set_option autoImplicit false

namespace Narrowing1033

abbrev Col := Fin 14
abbrev I := Int × Int
abbrev Box := Vector I 14
abbrev Term := Col × Int
abbrev Product := Col × Col × Col

def S : Int := 100000000
def atCol (b : Box) (j : Col) : I := b[j.val]
def point (n : Int) : I := (n,n)
def addI (i j : I) : I := (i.1+j.1,i.2+j.2)
def negI (i : I) : I := (-i.2,-i.1)
def scaleI (a : Int) (i : I) : I :=
  if 0 ≤ a then (a*i.1,a*i.2) else (a*i.2,a*i.1)
def hull (i j : I) : I := (min i.1 j.1,max i.2 j.2)
def meet (i j : I) : I := (max i.1 j.1,min i.2 j.2)
def mulI (i j : I) : I := hull (scaleI i.1 j) (scaleI i.2 j)
def ceilDiv (a d : Int) : Int := -((-a)/d)
def outDiv (i : I) (d : Int) : I := (i.1/d,ceilDiv i.2 d)
def fixedMul (i j : I) : I := outDiv (mulI i j) S
def posDiv (i j : I) : I :=
  (i.1 / (if 0 ≤ i.1 then j.2 else j.1), ceilDiv i.2 (if 0 ≤ i.2 then j.1 else j.2))

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def Within (v : R) (i : I) : Prop := Int.cast i.1 ≤ v ∧ v ≤ Int.cast i.2
def Inside (z : Col → R) (b : Box) : Prop := ∀ j, Within (z j) (atCol b j)

private theorem cast_mono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at h'; grind only

private theorem cast_pos {a : Int} (h : 0 < a) : 0 < (Int.cast a : R) := by
  have h' := cast_mono (R := R) (show 1 ≤ a by omega)
  rw [Ring.intCast_ofNat] at h'; grind only

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem point_sound (a : Int) : Within (Int.cast a : R) (point a) :=
  ⟨Std.le_refl _, Std.le_refl _⟩

theorem add_sound {u v : R} {i j : I} (hu : Within u i) (hv : Within v j) :
    Within (u+v) (addI i j) := by
  obtain ⟨a,b⟩ := hu; obtain ⟨c,d⟩ := hv
  simp only [Within,addI,Ring.intCast_add]; constructor <;> grind only

theorem neg_sound {v : R} {i : I} (h : Within v i) : Within (-v) (negI i) := by
  obtain ⟨a,b⟩ := h
  simp only [Within,negI,Ring.intCast_neg]; constructor <;> grind only

theorem scale_sound (k : Int) {v : R} {i : I} (h : Within v i) :
    Within (Int.cast k*v) (scaleI k i) := by
  obtain ⟨l,u⟩ := h
  by_cases hk : 0 ≤ k
  · have hh := OrderedRing.nonneg_intCast_of_nonneg (R := R) k hk
    simpa only [Within,scaleI,ite_eq_left hk,Ring.intCast_mul] using
      And.intro (OrderedRing.mul_le_mul_of_nonneg_left l hh)
        (OrderedRing.mul_le_mul_of_nonneg_left u hh)
  · have hh := cast_mono (R := R) (show k ≤ 0 by omega)
    rw [Ring.intCast_zero] at hh
    simpa only [Within,scaleI,ite_eq_right hk,Ring.intCast_mul] using
      And.intro (OrderedRing.mul_le_mul_of_nonpos_left u hh)
        (OrderedRing.mul_le_mul_of_nonpos_left l hh)

private theorem hull_left {i j : I} {v : R} (h : Within v i) : Within v (hull i j) :=
  ⟨Std.le_trans (cast_mono (Int.min_le_left ..)) h.1,
   Std.le_trans h.2 (cast_mono (Int.le_max_left ..))⟩

private theorem hull_right {i j : I} {v : R} (h : Within v j) : Within v (hull i j) :=
  ⟨Std.le_trans (cast_mono (Int.min_le_right ..)) h.1,
   Std.le_trans h.2 (cast_mono (Int.le_max_right ..))⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem meet_sound {i j : I} {v : R} (a : Within v i) (b : Within v j) :
    Within v (meet i j) := by
  change Int.cast (max i.1 j.1) ≤ v ∧ v ≤ Int.cast (min i.2 j.2)
  constructor
  · rw [Int.max_def]; split <;> first | exact a.1 | exact b.1
  · rw [Int.min_def]; split <;> first | exact a.2 | exact b.2

theorem mul_sound {u v : R} {i j : I} (hu : Within u i) (hv : Within v j) :
    Within (u*v) (mulI i j) := by
  have l : Within (Int.cast i.1*v) (mulI i j) := hull_left (scale_sound _ hv)
  have h : Within (Int.cast i.2*v) (mulI i j) := hull_right (scale_sound _ hv)
  rcases Std.le_total (a := 0) (b := v) with hp|hn
  · exact ⟨Std.le_trans l.1 (OrderedRing.mul_le_mul_of_nonneg_right hu.1 hp),
           Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right hu.2 hp) h.2⟩
  · exact ⟨Std.le_trans h.1 (OrderedRing.mul_le_mul_of_nonpos_right hu.2 hn),
           Std.le_trans (OrderedRing.mul_le_mul_of_nonpos_right hu.1 hn) l.2⟩

private theorem floor_lower {v : R} {a d : Int} (hd : 0 < d)
    (ha : Int.cast a ≤ v*Int.cast d) : Int.cast (a/d) ≤ v := by
  have hh := cast_mono (R := R) (Int.ediv_mul_le a (show d ≠ 0 by omega))
  rw [Ring.intCast_mul] at hh
  by_cases h : Int.cast (a/d) ≤ v
  · exact h
  · have := OrderedRing.mul_lt_mul_of_pos_right (show v < Int.cast (a/d) by grind only)
      (cast_pos (R := R) hd)
    grind only

private theorem ceil_upper {v : R} {a d : Int} (hd : 0 < d)
    (ha : v*Int.cast d ≤ Int.cast a) : v ≤ Int.cast (ceilDiv a d) := by
  have h := floor_lower (v := -v) (a := -a) hd (by rw [Ring.intCast_neg]; grind only)
  unfold ceilDiv; rw [Ring.intCast_neg]; grind only

theorem outDiv_sound {v : R} {i : I} {d : Int} (hd : 0 < d)
    (h : Within (v*Int.cast d) i) : Within v (outDiv i d) :=
  ⟨floor_lower hd h.1,ceil_upper hd h.2⟩

theorem fixedMul_sound {x y z : R} {i j : I} (hx : Within x i) (hy : Within y j)
    (hp : z*Int.cast S = x*y) : Within z (fixedMul i j) :=
  outDiv_sound (by decide : 0 < S) (hp ▸ mul_sound hx hy)

private theorem denom_anti {n l u : Int} (hn : 0 ≤ n) (hl : 0 < l) (hu : l ≤ u) :
    n/u ≤ n/l := by
  apply (Int.le_ediv_iff_mul_le hl).mpr
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hu (Int.ediv_nonneg hn (by omega)))
    (Int.ediv_mul_le _ (by omega))

private theorem denom_mono {n l u : Int} (hn : n ≤ 0) (hl : 0 < l) (hu : l ≤ u) :
    n/l ≤ n/u := by
  have h : n/l ≤ 0 := (Int.ediv_le_iff_le_mul hl).mpr (by omega)
  apply (Int.le_ediv_iff_mul_le (by omega : 0 < u)).mpr
  exact Int.le_trans (Int.mul_le_mul_of_nonpos_left h hu) (Int.ediv_mul_le _ (by omega))

/-- The sign-selected integer quotient is exactly the outward hull, not a heuristic. -/
theorem posDiv_eq_hull (i j : I) (hl : 0 < j.1) (hu : j.1 ≤ j.2) :
    posDiv i j = hull (outDiv i j.1) (outDiv i j.2) := by
  apply Prod.ext
  · change i.1/(if 0 ≤ i.1 then j.2 else j.1) = min (i.1/j.1) (i.1/j.2)
    split
    next h => exact (Int.min_eq_right (denom_anti h hl hu)).symm
    next h => exact (Int.min_eq_left (denom_mono (by omega) hl hu)).symm
  · change ceilDiv i.2 (if 0 ≤ i.2 then j.1 else j.2) = max (ceilDiv i.2 j.1) (ceilDiv i.2 j.2)
    split
    next h =>
      have hh := denom_mono (n := -i.2) (by omega) hl hu
      exact (Int.max_eq_left (by unfold ceilDiv; omega)).symm
    next h =>
      have hh := denom_anti (n := -i.2) (by omega) hl hu
      exact (Int.max_eq_right (by unfold ceilDiv; omega)).symm

theorem posDiv_sound {x y : R} {i j : I} (hd : 0 < j.1)
    (hy : Within y j) (hp : Within (x*y) i) : Within x (posDiv i j) := by
  have hj := OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (Std.le_trans hy.1 hy.2)
  have he : 0 < j.2 := by omega
  rw [posDiv_eq_hull i j hd hj]
  rcases Std.le_total (a := 0) (b := x) with h|h
  · have l := floor_lower he (Std.le_trans hp.1 (OrderedRing.mul_le_mul_of_nonneg_left hy.2 h))
    have u := ceil_upper hd (Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hy.1 h) hp.2)
    exact ⟨Std.le_trans (cast_mono (Int.min_le_right ..)) l,
           Std.le_trans u (cast_mono (Int.le_max_left ..))⟩
  · have l := floor_lower hd (Std.le_trans hp.1 (OrderedRing.mul_le_mul_of_nonpos_left hy.1 h))
    have u := ceil_upper he (Std.le_trans (OrderedRing.mul_le_mul_of_nonpos_left hy.2 h) hp.2)
    exact ⟨Std.le_trans (cast_mono (Int.min_le_left ..)) l,
           Std.le_trans u (cast_mono (Int.le_max_right ..))⟩

structure Row where
  rhs : Int
  terms : List Term
  deriving DecidableEq

def dot (z : Col → R) : List Term → R
  | [] => 0
  | (j,a)::ts => Int.cast a*z j + dot z ts

def Sat (z : Col → R) (r : Row) : Prop := dot z r.terms ≤ Int.cast r.rhs
def ProductEq (z : Col → R) (p : Product) : Prop := z p.2.2 * Int.cast S = z p.1*z p.2.1
def corner (b : Box) (t : Term) : Int :=
  if 0 ≤ t.2 then (atCol b t.1).1 else (atCol b t.1).2
def minDot (b : Box) : List Term → Int
  | [] => 0
  | t::ts => t.2*corner b t + minDot b ts

private theorem term_lower {z : Col → R} {b : Box} (hb : Inside z b) (t : Term) :
    Int.cast (t.2*corner b t) ≤ Int.cast t.2*z t.1 := by
  have h := (scale_sound t.2 (hb t.1)).1
  by_cases hk : 0 ≤ t.2
  · simpa only [corner,scaleI,ite_eq_left hk] using h
  · simpa only [corner,scaleI,ite_eq_right hk] using h

theorem minDot_sound {z : Col → R} {b : Box} (hb : Inside z b) (ts : List Term) :
    Int.cast (minDot b ts) ≤ dot z ts := by
  induction ts with
  | nil => simp only [minDot,dot,Ring.intCast_zero,Std.le_refl]
  | cons t ts ih =>
    obtain ⟨c,k⟩ := t
    have h := term_lower hb (c,k)
    simp only [minDot,dot,Ring.intCast_add]; grind only

/-- The verifier's negative-gap and empty-interval exits cannot reject a feasible point. -/
theorem noEarlyExit {z : Col → R} {b : Box} (hb : Inside z b) {r : Row} (hr : Sat z r) :
    0 ≤ r.rhs-minDot b r.terms ∧ ∀ j, (atCol b j).1 ≤ (atCol b j).2 := by
  have h := Std.le_trans (minDot_sound hb r.terms) hr
  have := OrderedRing.le_of_intCast_le_intCast (R := R) _ _ h
  exact ⟨by omega, fun j => OrderedRing.le_of_intCast_le_intCast (R := R) _ _
    (Std.le_trans (hb j).1 (hb j).2)⟩

/-- In the row minimum replace this occurrence's corner by the actual point.
All the other summands are still bounded below by their corners. -/
private theorem oneTerm_lower {z : Col → R} {b : Box} (hb : Inside z b)
    {t : Term} {ts : List Term} (hm : t ∈ ts) :
    Int.cast (minDot b ts) + Int.cast t.2*(z t.1-Int.cast (corner b t)) ≤ dot z ts := by
  induction ts with
  | nil => simp at hm
  | cons s ss ih =>
    rcases List.mem_cons.mp hm with he|ht
    · subst t
      obtain ⟨c,k⟩ := s
      have h := minDot_sound hb ss
      simp only [minDot,dot,Ring.intCast_add,Ring.intCast_mul]; grind only
    · obtain ⟨c,k⟩ := s
      have h₁ := term_lower hb (c,k); have h₂ := ih ht
      simp only [minDot,dot,Ring.intCast_add]; grind only

def linearBound (b : Box) (gap : Int) (t : Term) : I :=
  let i := atCol b t.1
  if 0 < t.2 then (i.1, i.1 + ceilDiv gap t.2)
  else if t.2 < 0 then (i.2 - ceilDiv gap (-t.2), i.2)
  else i

theorem linearBound_sound {z : Col → R} {b : Box} (hb : Inside z b) {r : Row}
    (hr : Sat z r) {t : Term} (hm : t ∈ r.terms) :
    Within (z t.1) (linearBound b (r.rhs-minDot b r.terms) t) := by
  have h := Std.le_trans (oneTerm_lower hb hm) hr
  have h₀ := hb t.1
  unfold linearBound
  by_cases hp : 0 < t.2
  · rw [ite_eq_left hp]
    have hn : 0 ≤ t.2 := by omega
    simp only [corner,ite_eq_left hn] at h
    have hq := ceil_upper (v := z t.1-Int.cast (atCol b t.1).1)
      (a := r.rhs-minDot b r.terms) hp (by rw [Ring.intCast_sub]; grind only)
    exact ⟨h₀.1,by rw [Ring.intCast_add]; grind only⟩
  · rw [ite_eq_right hp]
    by_cases hn : t.2 < 0
    · rw [ite_eq_left hn]
      have hk : ¬ 0 ≤ t.2 := by omega
      simp only [corner,ite_eq_right hk] at h
      have hq := ceil_upper (v := Int.cast (atCol b t.1).2-z t.1)
        (a := r.rhs-minDot b r.terms) (show 0 < -t.2 by omega)
        (by rw [Ring.intCast_sub,Ring.intCast_neg]; grind only)
      exact ⟨by rw [Ring.intCast_sub]; grind only,h₀.2⟩
    · simpa only [ite_eq_right hn] using h₀

abbrev Update := Col × I
def clip (b : Box) (u : Update) : Box := b.set u.1.val (meet (atCol b u.1) u.2)
def applyUpdates (b : Box) (us : List Update) : Box := us.foldl clip b

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem clip_sound {z : Col → R} {b : Box} (hb : Inside z b) {u : Update}
    (h : Within (z u.1) u.2) : Inside z (clip b u) := by
  intro j
  by_cases he : u.1 = j
  · subst j
    simpa only [clip,atCol,Vector.getElem_set_self] using meet_sound (hb u.1) h
  · have hn : u.1.val ≠ j.val := fun e => he (Fin.ext e)
    simpa only [clip,atCol,Vector.getElem_set_ne _ _ hn] using hb j

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem applyUpdates_sound {z : Col → R} {b : Box} (hb : Inside z b) (us : List Update)
    (hs : ∀ u ∈ us, Within (z u.1) u.2) : Inside z (applyUpdates b us) := by
  induction us generalizing b with
  | nil => exact hb
  | cons u us ih =>
    exact ih (clip_sound hb (hs u (by simp))) (fun v hv => hs v (by simp [hv]))

def linearPass (b : Box) (rs : List Row) : Box :=
  applyUpdates b (rs.flatMap fun r =>
    let gap := r.rhs-minDot b r.terms
    r.terms.map fun t => (t.1,linearBound b gap t))

theorem linearPass_sound {z : Col → R} {b : Box} (hb : Inside z b) (rs : List Row)
    (hs : ∀ r ∈ rs, Sat z r) : Inside z (linearPass b rs) := by
  apply applyUpdates_sound hb
  intro u hu
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact linearBound_sound hb (hs _ hr) ht

def forwardPass (b : Box) (ps : List Product) : Box :=
  applyUpdates b (ps.map fun (i,j,k) => (k,fixedMul (atCol b i) (atCol b j)))

theorem forwardPass_sound {z : Col → R} {b : Box} (hb : Inside z b) (ps : List Product)
    (hs : ∀ p ∈ ps, ProductEq z p) : Inside z (forwardPass b ps) := by
  apply applyUpdates_sound hb
  intro u hu
  obtain ⟨⟨i,j,k⟩,hp,rfl⟩ := List.mem_map.mp hu
  exact fixedMul_sound (hb i) (hb j) (hs _ hp)

/-- The divisor is strictly positive, strictly negative, or cannot be used. -/
def backBound (old num den : I) : I :=
  if 0 < den.1 then posDiv (scaleI S num) den
  else if den.2 < 0 then posDiv (negI (scaleI S num)) (negI den)
  else old

theorem backBound_sound {x y z : R} {i j k : I} (hx : Within x i) (hy : Within y j)
    (hz : Within z k) (hp : z*Int.cast S = x*y) : Within x (backBound i k j) := by
  have hn : Within (x*y) (scaleI S k) := by
    have he : Int.cast S*z = x*y := by grind only
    rw [← he]; exact scale_sound S hz
  unfold backBound
  split
  next h => exact posDiv_sound h hy hn
  next =>
    split
    next h =>
      have hneg : Within (x*(-y)) (negI (scaleI S k)) := by
        have he : x*(-y) = -(x*y) := by grind only
        rw [he]; exact neg_sound hn
      exact posDiv_sound (show 0 < (negI j).1 by change 0 < -j.2; omega) (neg_sound hy) hneg
    next => exact hx

def backwardPass (b : Box) (ps : List Product) (swap : Bool) : Box :=
  applyUpdates b (ps.map fun (i,j,k) =>
    let x := if swap then j else i
    let y := if swap then i else j
    (x,backBound (atCol b x) (atCol b k) (atCol b y)))

theorem backwardPass_sound {z : Col → R} {b : Box} (hb : Inside z b) (ps : List Product)
    (hs : ∀ p ∈ ps, ProductEq z p) (swap : Bool) : Inside z (backwardPass b ps swap) := by
  apply applyUpdates_sound hb
  intro u hu
  obtain ⟨⟨i,j,k⟩,hp,rfl⟩ := List.mem_map.mp hu
  have he : z k*Int.cast S = z i*z j := hs _ hp
  cases swap
  · exact backBound_sound (hb i) (hb j) (hb k) he
  · exact backBound_sound (hb j) (hb i) (hb k) (by grind only)

def round (rs : List Row) (ps : List Product) (b : Box) : Box :=
  let b₁ := linearPass b rs
  let b₂ := forwardPass b₁ ps
  let b₃ := backwardPass b₂ ps false
  backwardPass b₃ ps true

theorem round_sound {z : Col → R} {b : Box} (hb : Inside z b) {rs : List Row}
    {ps : List Product} (hr : ∀ r ∈ rs, Sat z r) (hp : ∀ p ∈ ps, ProductEq z p) :
    Inside z (round rs ps b) :=
  backwardPass_sound (backwardPass_sound (forwardPass_sound (linearPass_sound hb rs hr) ps hp)
    ps hp false) ps hp true

def rounds (rs : List Row) (ps : List Product) (b : Box) : Nat → Box
  | 0 => b
  | n+1 => round rs ps (rounds rs ps b n)

theorem rounds_sound {z : Col → R} {b : Box} (hb : Inside z b) {rs : List Row}
    {ps : List Product} (hr : ∀ r ∈ rs, Sat z r) (hp : ∀ p ∈ ps, ProductEq z p) (n : Nat) :
    Inside z (rounds rs ps b n) := by
  induction n with
  | zero => exact hb
  | succ n ih => exact round_sound ih hr hp

inductive Facet where
  | LL | UU | LU | UL

/-- The RHS is rounded outward to a multiple of `S`, just as in 3051's `_dual_diff`. -/
def plane (p : Product) (a b sign : Int) : Row :=
  ⟨S * ceilDiv (sign*a*b) S,[(p.1,sign*b),(p.2.1,sign*a),(p.2.2,-sign*S)]⟩

def facet (box : Box) (p : Product) (f : Facet) : Row :=
  let x := atCol box p.1
  let y := atCol box p.2.1
  match f with
  | .LL => plane p x.1 y.1 1
  | .UU => plane p x.2 y.2 1
  | .LU => plane p x.1 y.2 (-1)
  | .UL => plane p x.2 y.1 (-1)

private theorem outward_rhs (n : Int) : n ≤ S * ceilDiv n S := by
  have h := Int.ediv_mul_le (-n) (b := S) (by decide)
  unfold S ceilDiv at *; omega

private theorem plane_sound {z : Col → R} {p : Product} (hp : ProductEq z p) (a b sign : Int)
    (h : 0 ≤ Int.cast sign*(z p.1-Int.cast a)*(z p.2.1-Int.cast b)) :
    Sat z (plane p a b sign) := by
  change z p.2.2*Int.cast S = z p.1*z p.2.1 at hp
  have scaled := congrArg (fun v : R => Int.cast sign*v) hp
  apply Std.le_trans (b := Int.cast (sign*a*b)) ?_ (cast_mono (outward_rhs _))
  simp only [dot,plane,Ring.intCast_mul,Ring.intCast_neg]
  grind only

theorem facet_sound {z : Col → R} {box : Box} (hb : Inside z box)
    {p : Product} (hp : ProductEq z p) (f : Facet) : Sat z (facet box p f) := by
  obtain ⟨xl,xu⟩ := hb p.1
  obtain ⟨yl,yu⟩ := hb p.2.1
  cases f
  · apply plane_sound hp
    have := OrderedRing.mul_nonneg (show 0 ≤ z p.1-Int.cast (atCol box p.1).1 by grind only)
      (show 0 ≤ z p.2.1-Int.cast (atCol box p.2.1).1 by grind only)
    grind only
  · apply plane_sound hp
    have := OrderedRing.mul_nonneg (show 0 ≤ Int.cast (atCol box p.1).2-z p.1 by grind only)
      (show 0 ≤ Int.cast (atCol box p.2.1).2-z p.2.1 by grind only)
    grind only
  · apply plane_sound hp
    have := OrderedRing.mul_nonneg (show 0 ≤ z p.1-Int.cast (atCol box p.1).1 by grind only)
      (show 0 ≤ Int.cast (atCol box p.2.1).2-z p.2.1 by grind only)
    grind only
  · apply plane_sound hp
    have := OrderedRing.mul_nonneg (show 0 ≤ Int.cast (atCol box p.1).2-z p.1 by grind only)
      (show 0 ≤ z p.2.1-Int.cast (atCol box p.2.1).1 by grind only)
    grind only

def amp (k : Int) (r : Row) : Row := ⟨k*r.rhs,r.terms.map fun t => (t.1,k*t.2)⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dot_amp (z : Col → R) (k : Int) (ts : List Term) :
    dot z (ts.map fun t => (t.1,k*t.2)) = Int.cast k*dot z ts := by
  induction ts with
  | nil => simp only [List.map_nil,dot]; grind only
  | cons t ts ih =>
    obtain ⟨c,v⟩ := t
    simp only [List.map_cons,dot,ih,Ring.intCast_mul]; grind only

theorem amp_sound {z : Col → R} {r : Row} (hr : Sat z r) {k : Int} (hk : 0 ≤ k) :
    Sat z (amp k r) := by
  simpa only [Sat,amp,dot_amp,Ring.intCast_mul] using
    OrderedRing.mul_le_mul_of_nonneg_left hr (OrderedRing.nonneg_intCast_of_nonneg (R := R) k hk)

def addTerm (t : Term) : List Term → List Term
  | [] => [t]
  | u::us => if t.1 = u.1 then (u.1,t.2+u.2)::us else u::addTerm t us

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dot_addTerm (z : Col → R) (t : Term) (ts : List Term) :
    dot z (addTerm t ts) = Int.cast t.2*z t.1 + dot z ts := by
  obtain ⟨j,k⟩ := t
  induction ts with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨l,a⟩ := u
    by_cases h : j = l
    · subst l
      simp [addTerm,dot,Ring.intCast_add]; grind only
    · simp only [addTerm,ite_eq_right h,dot,ih]; grind only

def addRow (r s : Row) : Row := ⟨r.rhs+s.rhs,r.terms.foldr addTerm s.terms⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dot_fold (z : Col → R) (as bs : List Term) :
    dot z (as.foldr addTerm bs) = dot z as + dot z bs := by
  induction as with
  | nil => simp only [List.foldr_nil,dot]; grind only
  | cons t ts ih =>
    obtain ⟨c,k⟩ := t
    simp only [List.foldr_cons,dot_addTerm,dot,ih]; grind only

private theorem addRow_sound {z : Col → R} {r s : Row} (hr : Sat z r) (hs : Sat z s) :
    Sat z (addRow r s) := by
  unfold Sat at *
  simp only [addRow,dot_fold,Ring.intCast_add]; grind only

abbrev Weighted := List (Nat × Row)

def combine : Weighted → Row
  | [] => ⟨0,[]⟩
  | (n,r)::ws => addRow (amp (n : Int) r) (combine ws)

theorem combine_sound {z : Col → R} (ws : Weighted) (hs : ∀ t ∈ ws, Sat z t.2) :
    Sat z (combine ws) := by
  induction ws with
  | nil => simp only [Sat,combine,dot,Ring.intCast_zero,Std.le_refl]
  | cons t ts ih =>
    obtain ⟨n,r⟩ := t
    exact addRow_sound (amp_sound (k := (n : Int)) (hs (n,r) (by simp)) (by omega))
      (ih fun u hu => hs u (by simp [hu]))

def margin (b : Box) (ws : Weighted) : Int := minDot b (combine ws).terms - (combine ws).rhs

theorem farkas {z : Col → R} {b : Box} (hb : Inside z b) (ws : Weighted)
    (hs : ∀ t ∈ ws, Sat z t.2) (hm : 0 < margin b ws) : False := by
  have h := Std.le_trans (minDot_sound hb (combine ws).terms) (combine_sound ws hs)
  have := OrderedRing.le_of_intCast_le_intCast (R := R) _ _ h
  unfold margin at hm; omega

namespace Band8

/- 3051 column IDs 0,1,2,3,4,5,6,11,12,13,15,16,20,21, in that order.
The seven lifted columns are ds, A, gA, Nl, xNl, m, qm. -/
def dBox : I := (3612270,3940000)
def sBox : I := (2300000,16666670)
def qBox : I := (50000000,94000000)
def gBox : I := (161000,18500100)
def xBox : I := (80500,9250100)
def bBox : I := (161000,16666670)
def wBox : I := (4000000,4950000)

def aBox : I := addI (point S) (negI qBox)
def nBox : I := addI qBox (scaleI (-3) sBox)
def mBox : I := addI (addI (point 50000000) (negI dBox)) (negI gBox)

def seed : Box := #v[dBox,sBox,qBox,gBox,xBox,bBox,wBox,fixedMul dBox sBox,
  aBox,fixedMul gBox aBox,nBox,fixedMul xBox nBox,mBox,fixedMul qBox mBox]

def r1   : Row := ⟨ S, [(2,1),(8,1)] ⟩
def r3   : Row := ⟨ 0, [(2,-1),(1,3),(10,1)] ⟩
def r8   : Row := ⟨ -50000000, [(12,-1),(0,-1),(3,-1)] ⟩
def r9   : Row := ⟨ 50000000, [(0,1),(3,1),(12,1)] ⟩
def r79  : Row := ⟨ 0, [(1,-1),(6,2)] ⟩
def r84  : Row := ⟨ 0, [(5,-100),(1,7)] ⟩
def r86  : Row := ⟨ 0, [(9,-1),(7,2)] ⟩
def r88  : Row := ⟨ 0, [(4,-2),(3,1)] ⟩
def r94  : Row := ⟨ 0, [(11,-1),(7,1)] ⟩
def r97  : Row := ⟨ 0, [(5,-1),(3,1),(7,-2)] ⟩
def r98  : Row := ⟨ S, [(1,3),(7,-2),(13,2)] ⟩
def r102 : Row := ⟨ 0, [(1,-3),(7,-2),(0,2),(3,4),(5,2)] ⟩
def r132 : Row := ⟨ 0, [(1,-1),(6,2),(5,4),(4,2),(7,-2)] ⟩

def rows : List Row := [r1,r3,r8,r9,r79,r84,r86,r88,r94,r97,r98,r102,r132]
def dsPair : Product := (0,1,7)
def agPair : Product := (3,8,9)
def nxPair : Product := (4,10,11)
def qmPair : Product := (2,12,13)
def pairs : List Product := [dsPair,agPair,nxPair,qmPair]

structure State (F : Type) where
  d : F
  s : F
  q : F
  g : F
  x : F
  b : F
  w : F

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def grid (v : F) : F := 100000000*v
def A (p : State F) : F := 1-p.q
def Nl (p : State F) : F := p.q-3*p.s
def m (p : State F) : F := 1/2-p.d-p.g
def c (p : State F) : F := 1/2-(3/2-p.d)*p.s
def e (p : State F) : F := p.g-2*p.d*p.s
def alpha (p : State F) : F := p.x+(3/2-p.d)*p.s-p.s

/-- No input bound on a product, an affine auxiliary, or a latent variable. -/
structure Original (p : State F) : Prop where
  d : Within (grid p.d) dBox
  s : Within (grid p.s) sBox
  q : Within (grid p.q) qBox
  g : Within (grid p.g) gBox
  x : Within (grid p.x) xBox
  b : Within (grid p.b) bBox
  w : Within (grid p.w) wBox

/-- Nine unlifted necessary bills from `build_leaf4_model("noncheap", True, ...)`.
Omitting all unused bills weakens the assumptions. `s-w-b` is `Q`, and `m-c` is `C`. -/
structure Raw (p : State F) : Prop where
  halfS : p.w ≤ p.s/2
  bottom : 7*p.s ≤ 100*p.b
  K : 2*p.d*p.s ≤ A p*p.g
  dt : p.g ≤ 2*p.x
  V0 : p.d*p.s ≤ Nl p*p.x
  paid : e p ≤ p.b
  gamma : 0 ≤ c p-p.q*m p
  capacity : p.b+e p ≤ m p-c p
  noncheap : alpha p+p.b ≤ p.s-p.w-p.b

def lift (p : State F) (j : Col) : F := grid <| match j.val with
  | 0 => p.d | 1 => p.s | 2 => p.q | 3 => p.g | 4 => p.x | 5 => p.b | 6 => p.w
  | 7 => p.d*p.s | 8 => A p | 9 => p.g*A p | 10 => Nl p | 11 => p.x*Nl p
  | 12 => m p | _ => p.q*m p

private theorem all_cols : ∀ j : Col, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
    j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by
  decide +kernel

theorem lift_products (p : State F) : ∀ t ∈ pairs, ProductEq (lift p) t := by
  intro t ht
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl <;>
    simp only [ProductEq,dsPair,agPair,nxPair,qmPair,lift,grid,S] <;> grind only

theorem raw_rows {p : State F} (bills : Raw p) : ∀ r ∈ rows, Sat (lift p) r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := bills
  simp only [A,Nl,m,c,e,alpha] at *
  intro r hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Sat,r1,r3,r8,r9,r79,r84,r86,r88,r94,r97,r98,r102,r132,dot,lift,
      grid,A,Nl,m,S,Ring.intCast_neg] <;> grind only

theorem seed_sound {p : State F} (h : Original p) : Inside (lift p) seed := by
  have ha : Within (grid (A p)) aBox := by
    have eqn : grid (A p) = (Int.cast S : F) + -(grid p.q) := by
      simp only [grid,A,S]; grind only
    rw [eqn]; exact add_sound (point_sound S) (neg_sound h.q)
  have hn : Within (grid (Nl p)) nBox := by
    have eqn : grid (Nl p) = grid p.q + Int.cast (-3 : Int)*grid p.s := by
      simp only [grid,Nl,Ring.intCast_neg]; grind only
    rw [eqn]; exact add_sound h.q (scale_sound _ h.s)
  have hm : Within (grid (m p)) mBox := by
    have eqn : grid (m p) = ((Int.cast (50000000 : Int) : F) + -(grid p.d)) + -(grid p.g) := by
      simp only [grid,m]; grind only
    rw [eqn]; exact add_sound (add_sound (point_sound _) (neg_sound h.d)) (neg_sound h.g)
  have hmul {u v : F} {i j : I} (hu : Within (grid u) i) (hv : Within (grid v) j) :
      Within (grid (u*v)) (fixedMul i j) :=
    fixedMul_sound hu hv (by simp only [grid,S]; grind only)
  intro j
  rcases all_cols j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.d
  · exact h.s
  · exact h.q
  · exact h.g
  · exact h.x
  · exact h.b
  · exact h.w
  · exact hmul h.d h.s
  · exact ha
  · exact hmul h.g ha
  · exact hn
  · exact hmul h.x hn
  · exact hm
  · exact hmul h.q hm

/-- The point generated by the original physical coordinates survives each pass in every round. -/
theorem everyRound {p : State F} (h : Original p) (bills : Raw p) (n : Nat) :
    Inside (lift p) (rounds rows pairs seed n) :=
  rounds_sound (seed_sound h) (raw_rows bills) (lift_products p) n

def published : Box := #v[(3612270,3940000),(12877478,16666670),(52484820,71374200),
  (1918025,3160830),(1385897,3221208),(895299,1831695),(4000000,4950000),
  (465169,656667),(29233334,48175382),(924016,1522742),(14342693,33336368),
  (462008,1073834),(42871387,44512168),(22500970,31471685)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem exactNarrowing : rounds rows pairs seed 18 = published := by decide +kernel

/-- All 19 projections (seed and 18 rounds) exported from the *full* 3051 verifier:
135 variables, 151 static rows, 77 factor pairs. These are comparison data only;
neither the narrowing algorithm nor `originalBoxExcluded` reads this list. -/
def fullModelCheckpoints : List Box := [
  #v[(3612270,3940000),(2300000,16666670),(50000000,94000000),(161000,18500100),(80500,9250100),(161000,16666670),(4000000,4950000),(83082,656667),(6000000,50000000),(9660,9250050),(-10,87100000),(-1,8056838),(27559900,46226730),(13779950,43453127)],
  #v[(3612270,3940000),(8000000,16666670),(50000000,94000000),(332328,10941701),(80500,4668002),(161000,2454751),(4000000,4950000),(288981,656667),(6000000,50000000),(166164,5470851),(1779819,87100000),(83082,4065830),(27559900,46226730),(13779950,43453127)],
  #v[(3612270,3940000),(8000000,16666670),(50000000,94000000),(1155924,3768085),(412830,4668002),(560000,2454751),(4000000,4950000),(288981,656667),(15338348,50000000),(577962,1884043),(6190678,70000000),(288981,3267602),(35118299,46055402),(17559149,38656667)],
  #v[(3612270,3940000),(9752326,16666670),(50000000,84661652),(1155924,3768085),(577962,3870002),(560000,2288586),(4000000,4950000),(352280,656667),(15338348,50000000),(577962,1884043),(7467205,70000000),(288981,2709002),(42291915,45231806),(21145957,38293995)],
  #v[(3612270,3940000),(10082590,16666670),(50000000,84661652),(1409120,3601920),(635830,3870002),(682662,2206020),(4000000,4950000),(364210,656667),(19560678,50000000),(704560,1800960),(9102837,55404674),(352280,2144162),(42291915,45231806),(21145957,36028178)],
  #v[(3612270,3940000),(10688974,16666670),(50000000,80439322),(1456840,3519354),(704560,3624678),(705781,2177086),(4000000,4950000),(386114,656667),(20697548,50000000),(728420,1759677),(10048064,54413882),(364210,1972329),(42458080,44978610),(21229040,35532782)],
  #v[(3612270,3940000),(10918910,16666670),(50000000,79302452),(1544456,3490420),(798211,3578440),(748228,2142721),(4000000,4950000),(394420,656667),(22124214,50000000),(772228,1745210),(10790009,48372400),(386114,1730978),(42540646,44930890),(21270323,34623206)],
  #v[(3612270,3940000),(11276000,16666670),(50000000,77875786),(1577680,3456055),(847381,3493546),(764323,2095896),(4000000,4950000),(407319,656667),(22824868,50000000),(788840,1728028),(11289961,46545722),(394420,1626097),(42569580,44843274),(21284790,34278302)],
  #v[(3612270,3940000),(11438720,16666670),(50000000,77175132),(1629276,3409230),(924720,3461356),(789320,2071311),(4000000,4950000),(413197,656667),(23895073,50000000),(814638,1704615),(11767613,44047786),(407319,1524651),(42603945,44810050),(21301972,33742667)],
  #v[(3612270,3940000),(11693386,16666670),(50000000,76104927),(1652788,3384645),(964085,3411362),(800710,2032641),(4000000,4950000),(422396,656667),(24415972,50000000),(826394,1692323),(12112376,42858972),(413197,1462075),(42650770,44758454),(21325385,33498587)],
  #v[(3612270,3940000),(11817676,16666670),(50000000,75584028),(1689584,3345975),(1029612,3388582),(818537,2012959),(4000000,4950000),(426886,656667),(25248006,50000000),(844792,1672988),(12465273,41024769),(422396,1390158),(42675355,44734942),(21337677,33116588)],
  #v[(3612270,3940000),(12020038,16666670),(50000000,74751994),(1707544,3326293),(1063731,3352928),(827237,1980195),(4000000,4950000),(434196,656667),(25667372,50000000),(853772,1663147),(12731737,40131000),(426886,1345564),(42714025,44698146),(21357012,32930153)],
  #v[(3612270,3940000),(12123076,16666670),(50000000,74332628),(1736784,3293529),(1122188,3335528),(841402,1963136),(4000000,4950000),(437918,656667),(26366611,50000000),(868392,1646765),(13017309,38691880),(434196,1290579),(42733707,44680186),(21366853,32626610)],
  #v[(3612270,3940000),(12296650,16666670),(50000000,73633389),(1751672,3276470),(1153526,3307198),(848615,1933907),(4000000,4950000),(444188,656667),(26731085,50000000),(875836,1638235),(13241360,37963400),(437918,1255525),(42766471,44650946),(21383235,32472053)],
  #v[(3612270,3940000),(12388178,16666670),(50131310,73268915),(1776752,3247241),(1208890,3292772),(860765,1918238),(4000000,4950000),(447494,656667),(27357870,50000000),(888376,1623621),(13489789,36743439),(444188,1209878),(42783530,44636058),(21447944,32211692)],
  #v[(3612270,3940000),(12547506,16666670),(50654323,72642130),(1794689,3231572),(1239445,3268472),(867172,1890556),(4000000,4950000),(453249,656667),(27695127,49868690),(894988,1611543),(13691229,36104381),(447494,1180062),(42812759,44610978),(21686513,32074400)],
  #v[(3612270,3940000),(12634244,16666670),(51333747,72304873),(1837036,3203890),(1295011,3255658),(878325,1875279),(4000000,4950000),(456383,656667),(28293668,49345677),(906498,1580982),(13921886,34999612),(453249,1139468),(42828428,44593041),(21985436,31835408)],
  #v[(3612270,3940000),(12789988,16666670),(51824618,71706332),(1875562,3188613),(1326612,3233352),(884397,1847496),(4000000,4950000),(462008,656667),(28625800,48666253),(912766,1551779),(14114856,34402141),(456383,1112343),(42856110,44550694),(22210015,31705301)],
  published]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem exactRoundTrace :
    (List.range 19).map (rounds rows pairs seed) = fullModelCheckpoints := by decide +kernel

theorem eachCheckpoint {p : State F} (h : Original p) (bills : Raw p)
    {box : Box} (hc : box ∈ fullModelCheckpoints) : Inside (lift p) box := by
  rw [← exactRoundTrace] at hc
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
  exact everyRound h bills n

theorem narrowed_of_raw {p : State F} (h : Original p) (bills : Raw p) :
    Inside (lift p) published := exactNarrowing ▸ everyRound h bills 18

/-- The unchanged 3057 weights, with 3051 row IDs
`1,3,8,86,97,98,132,228,233,306,308,385`. The last five rows are constructed
from the box, never added to `Raw`. -/
def dual (b : Box) : Weighted := [
  (85028,amp S r1), (128951,amp S r3), (70431,amp S r8), (3018233,amp S r86),
  (2206082,amp S r97), (98678,amp (S/2) r98), (1103041,amp (S/2) r132),
  (422584,facet b dsPair .UU), (98678,facet b qmPair .UU),
  (4433076,facet b agPair .LU), (1946860,facet b nxPair .LU), (3165575,facet b nxPair .UL)]

theorem dual_rows {p : State F} {b : Box} (hb : Inside (lift p) b) (bills : Raw p) :
    ∀ t ∈ dual b, Sat (lift p) t.2 := by
  intro t ht
  simp only [dual,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | exact amp_sound (raw_rows bills _ (by decide)) (by decide)
    | exact facet_sound hb (lift_products p _ (by decide)) _

theorem exactMargin : margin published (dual published) = 121204311628477999920 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- With the same weights and freshly generated facets the original root is not
refuted immediately; the margin changes sign between rounds 9 and 10. -/
theorem marginControls :
    margin seed (dual seed) = -2978215602673590525000 ∧
    (let b := rounds rows pairs seed 9; margin b (dual b)) = -22467276880922654956 ∧
    (let b := rounds rows pairs seed 10; margin b (dual b)) = 3010678187955136876 := by
  decide +kernel

/-- End-to-end exclusion over any linearly ordered field, from the physical box and
raw algebra alone. There is no narrowed-box, lifted-matrix, or grid-point premise. -/
theorem originalBoxExcluded : ¬ ∃ p : State F, Original p ∧ Raw p := by
  rintro ⟨p,h,bills⟩
  have hb := narrowed_of_raw h bills
  exact farkas hb (dual published) (dual_rows hb bills) (by rw [exactMargin]; decide)

end Band8
end Narrowing1033
