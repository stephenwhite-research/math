import Std

/-!
Leaf 4: closed strip interfaces and payments from a single marked measure.
The numerical arguments work in an arbitrary linearly ordered field. The moment
arguments start at the common-price row and marked marginal laws (3028), not
at feasibility of any of the verifier's rows.
-/

set_option autoImplicit false
namespace Erdos1033.Leaf4RawBills
open Lean.Grind
universe u v

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

section Seams

/-- Use the root enclosure, not the outward `TopScore` endpoint alone. -/
theorem topScoreBox {β y₀ : R} (lo : 14606/10000 ≤ β) (below : β < y₀)
    (root : y₀ ≤ 1463877226962/1000000000000) :
    β < 14638773/10000000 ∧ β < 1463878/1000000 ∧
      361227/10000000 ≤ 3/2-β ∧ 3/2-β ≤ 394/10000 := by grind only

theorem outwardScoreAloneInsufficient :
    (14606/10000 : Rat) ≤ 14638775/10000000 ∧
    (14638775/10000000 : Rat) < 1463878/1000000 ∧
    ¬ ((361227/10000000 : Rat) ≤ 3/2-14638775/10000000) := by decide +kernel

def lower (s : R) : R := (6/1000)*s
def pivot (s : R) : R := (1/100)*s

/-- An indexed family allows specialization to the actual verifier band type. -/
inductive Band where | b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8
  deriving DecidableEq

def window : Band → R × R
  | .b0 => (13/100000, 167/100000)
  | .b1 => (23/100000, 3/1000)
  | .b2 => (3/1000, 6/1000)
  | .b3 => (6/1000, 10/1000)
  | .b4 => (10/1000, 18/1000)
  | .b5 => (18/1000, 27/1000)
  | .b6 => (27/1000, 34/1000)
  | .b7 => (34/1000, 40/1000)
  | .b8 => (40/1000, 495/10000)

def InBand (i : Band) (s w : R) : Prop :=
  (window i).1 ≤ w ∧ w ≤ (window i).2 ∧
    match i with
    | .b0 => lower s ≤ w ∧ w ≤ pivot s
    | _ => pivot s ≤ w

theorem wideInBandZero {s w : R} (hs : 23/1000 ≤ s) (hu : s ≤ 1666667/10000000)
    (lo : lower s ≤ w) (hi : w ≤ pivot s) : InBand .b0 s w := by
  dsimp [InBand, window, lower, pivot] at *; grind only

theorem bridgeInPositiveBand {s w : R} (hs : 23/1000 ≤ s)
    (lo : pivot s ≤ w) (hi : w ≤ 495/10000) : ∃ i, i ≠ .b0 ∧ InBand i s w := by
  dsimp [pivot] at lo
  by_cases h₁ : w ≤ 3/1000
  · exact ⟨.b1, by decide, by dsimp [InBand, window, pivot]; grind only⟩
  by_cases h₂ : w ≤ 6/1000
  · exact ⟨.b2, by decide, by dsimp [InBand, window, pivot]; grind only⟩
  by_cases h₃ : w ≤ 10/1000
  · exact ⟨.b3, by decide, by dsimp [InBand, window, pivot]; grind only⟩
  by_cases h₄ : w ≤ 18/1000
  · exact ⟨.b4, by decide, by dsimp [InBand, window, pivot]; grind only⟩
  by_cases h₅ : w ≤ 27/1000
  · exact ⟨.b5, by decide, by dsimp [InBand, window, pivot]; grind only⟩
  by_cases h₆ : w ≤ 34/1000
  · exact ⟨.b6, by decide, by dsimp [InBand, window, pivot]; grind only⟩
  by_cases h₇ : w ≤ 40/1000
  · exact ⟨.b7, by decide, by dsimp [InBand, window, pivot]; grind only⟩
  exact ⟨.b8, by decide, by dsimp [InBand, window, pivot]; grind only⟩

/-- Both boundary owners are present at `.006s`, `.01s`, `.0475` and `.0495`.
At `.0475` 3024's *domain* still applies; no invariant is extended past it. -/
theorem closedFaces {s : R} (hs : 23/1000 ≤ s) (hu : s ≤ 1666667/10000000) :
    (0 < lower s ∧ lower s ≤ (6/1000)*s ∧ InBand .b0 s (lower s)) ∧
    (InBand .b0 s (pivot s) ∧ InBand .b1 s (pivot s)) ∧
    (s/100 ≤ 475/10000 ∧ InBand .b8 s (475/10000)) ∧
    InBand .b8 s (485/10000) ∧
    (InBand .b8 s (495/10000) ∧ (495/10000 : R) ≤ 495/10000) ∧
    lower s/s=6/1000 ∧ pivot s/s=1/100 := by
  have normalized (r : R) : r*s/s=r := by
    rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel (by grind only : s≠0),
      Semiring.mul_one]
  dsimp [lower, pivot, InBand, window]
  repeat' apply And.intro
  all_goals first | exact normalized _ | grind only

theorem extensionInBandEight {s w : R} (hu : s ≤ 1666667/10000000)
    (lo : 475/10000 ≤ w) (hi : w ≤ 495/10000) : InBand .b8 s w := by
  dsimp [InBand, window, pivot]; grind only

/-- The forced-invariant shortcut is optional, even below `.0475`. Above it,
use the unrestricted final band, not monotonicity of the invariants. -/
theorem routeForcedOrEight {s w : R} {P : Prop} (hu : s ≤ 1666667/10000000)
    (lo : s/100 ≤ w) (hi : w ≤ 495/10000)
    (forced : s/100 ≤ w → w ≤ 475/10000 → P) :
    (w ≤ 475/10000 ∧ P) ∨ (475/10000 < w ∧ InBand .b8 s w) := by
  by_cases h : w ≤ 475/10000
  · exact .inl ⟨h, forced lo h⟩
  · exact .inr ⟨by grind only, extensionInBandEight hu (by grind only) hi⟩

theorem stripCover {s w : R} (hs : 23/1000 ≤ s) (hu : s ≤ 1666667/10000000) :
    (∃ i, InBand i s w) ↔ lower s ≤ w ∧ w ≤ 495/10000 := by
  constructor
  · rintro ⟨i,h⟩
    cases i <;> dsimp [InBand, window, lower, pivot] at * <;> grind only
  · rintro ⟨lo,hi⟩
    by_cases h : w ≤ pivot s
    · exact ⟨.b0, wideInBandZero hs hu lo h⟩
    · obtain ⟨i,_,ok⟩ := bridgeInPositiveBand hs (show pivot s ≤ w by grind only) hi
      exact ⟨i,ok⟩

end Seams

structure State (R : Type) where
  d : R
  s : R
  q : R
  g : R
  x : R
  b : R
  w : R

namespace State
variable (p : State R)
def β := 3/2-p.d
def D := 1/2+p.x
def t := 1/2+p.g-p.x
def m := 1/2-p.d-p.g
def c := 1/2-p.β*p.s
def A := 1-p.q
def T := 2*p.q-1
def F := p.t-p.m
def M := p.D-p.m
def k := p.D-p.t
def Q := p.s-p.w-p.b
def a := p.s-p.w
def α := p.D-p.c-p.s
def e := p.g-2*p.d*p.s
def N := p.q-3*p.s
def Z := p.c-p.A*p.D
def Γ := p.c-p.q*p.m
def V₀ := p.N*p.x-p.d*p.s
def V := p.V₀-p.k*p.Z
def E := 3*p.s-p.A+p.Γ-p.T*(p.b/p.q)

structure Interior (p : State R) : Prop where
  half : 1/2 ≤ p.q
  price : p.q < 1
  mt : p.m < p.t
  tD : p.t < p.D

theorem identities (p : State R) :
    p.β = p.D+p.t+p.m ∧ p.M = p.F+p.k ∧ p.k = 2*p.x-p.g ∧
    p.α = p.x+(1/2-p.d)*p.s := by
  dsimp [β,D,t,m,M,F,k,α,c]; grind only

theorem Interior.signs {p : State R} (h : p.Interior) :
    0 < p.A ∧ 0 < p.q ∧ 0 ≤ p.T ∧ 0 < p.F ∧ 0 < p.k ∧ 0 < p.M := by
  obtain ⟨_,_,_,_⟩ := h
  dsimp [A,T,F,k,M]; grind only
end State

/-- A total positive linear moment, in particular any finite weighted sum.
`TestIntegral` below is the partial, measurable-function graphon interface. -/
structure Moment (I R : Type) [Field R] [LE R] where
  val : (I → R) → R
  add : ∀ f g, val (fun i => f i + g i) = val f + val g
  scale : ∀ (c : R) f, val (fun i => c*f i) = c*val f
  mono : ∀ {f g}, (∀ i, f i ≤ g i) → val f ≤ val g

namespace Moment
variable {I : Type} (μ : Moment I R)
def mass := μ.val fun _ => 1

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem constVal (a : R) : μ.val (fun _ => a) = a*μ.mass := by
  simpa only [mass, Semiring.mul_one] using μ.scale a (fun _ => 1)

theorem sub (f g : I → R) : μ.val (fun i => f i-g i) = μ.val f-μ.val g := by
  have h := μ.add (fun i => f i-g i) g
  have eqn : (fun i => f i-g i+g i) = f := funext (fun _ => by grind only)
  rw [eqn] at h; grind only

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem nonneg {f : I → R} (ok : ∀ i, 0 ≤ f i) : 0 ≤ μ.val f := by
  have h := μ.mono (f := fun _ => 0) ok
  rw [μ.constVal] at h; grind only

/-- The finite weighted sum, without normalizing an empty marked role. -/
def atoms : List (I × {v : R // 0 ≤ v}) → Moment I R
  | [] => { val := fun _ => 0, add := by intros; grind only,
            scale := by intros; grind only, mono := by intros; grind only }
  | (x,w)::xs =>
    let tail := atoms xs
    { val := fun f => w.val*f x + tail.val f
      add := by intro f g; rw [tail.add]; grind only
      scale := by intro a f; rw [tail.scale]; grind only
      mono := by
        intro f g h
        exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left (h x) w.property)
          (tail.mono h) }
end Moment

open Classical in
noncomputable def pos (x : R) : R := if 0 ≤ x then x else 0
open Classical in
noncomputable def clip (u θ : R) : R := if u ≤ θ then u else θ

private theorem pos_difference (x : R) : pos x - pos (-x) = x := by
  unfold pos; split <;> split <;> grind only

private theorem mul0 {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ u*v :=
  OrderedRing.mul_nonneg hu hv

private theorem scaleLe {x y a : R} (h : x ≤ y) (ha : 0 ≤ a) : a*x ≤ a*y :=
  OrderedRing.mul_le_mul_of_nonneg_left h ha

private theorem cancelDiv (a b : R) (hb : 0 < b) : a/b*b = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (by grind only),
    Semiring.mul_one]

private theorem clip_le (u θ : R) : clip u θ ≤ u ∧ clip u θ ≤ θ := by
  unfold clip; split <;> grind only

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem clip_nonneg {u θ : R} (hu : 0 ≤ u) (ht : 0 ≤ θ) : 0 ≤ clip u θ := by
  unfold clip; split <;> grind only

private theorem clips_subadd {a b θ : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ θ) :
    clip (a+b) θ ≤ clip a θ + clip b θ := by
  unfold clip; split <;> split <;> split <;> grind only

open Classical in
/-- Core price densities, with no division by a slot price on the cheap branch. -/
noncomputable def rate (A q p : R) : R := if p ≤ A then q/A-1 else q/p-1
open Classical in
noncomputable def excess (A p : R) : R := if p ≤ A then 0 else 1-A/p

theorem priceIdentities {A q p : R} (ha : 0 < A) (haq : A+q=1) (aq : A ≤ q)
    (_hp : 0 ≤ p) (pq : p ≤ q) :
    0 ≤ rate A q p ∧ 0 ≤ excess A p ∧ A*rate A q p+q*excess A p=2*q-1 ∧
    p*rate A q p ≤ q-p ∧ p*excess A p = pos (p-A) := by
  by_cases hc : p ≤ A
  · simp only [rate, excess, ite_eq_left hc]
    have eqn := cancelDiv q A ha
    have rn : 0 ≤ q/A-1 := by
      exact Std.not_lt.mp (fun neg => by
        have := OrderedRing.mul_lt_mul_of_pos_right neg ha; grind only)
    have ord := OrderedRing.mul_le_mul_of_nonneg_right hc (show 0 ≤ q/A by grind only)
    unfold pos; split <;> grind only
  · have pp : 0 < p := by grind only
    simp only [rate, excess, ite_eq_right hc]
    have eqn := cancelDiv q p pp
    have eqn' := cancelDiv A p pp
    have rn : 0 ≤ q/p-1 := by
      exact Std.not_lt.mp (fun neg => by
        have := OrderedRing.mul_lt_mul_of_pos_right neg pp; grind only)
    have gn : 0 ≤ 1-A/p := by
      exact Std.not_lt.mp (fun neg => by
        have := OrderedRing.mul_lt_mul_of_pos_right neg pp; grind only)
    have same : A*(q/p) = q*(A/p) := by simp only [Field.div_eq_mul_inv]; grind only
    unfold pos; split <;> grind only

theorem priceAtBottom {A q : R} (ha : 0 < A) (haq : A+q=1) (aq : A ≤ q) :
    excess A q = (2*q-1)/q := by
  have qp : 0 < q := by grind only
  have h := (priceIdentities ha haq aq (Std.le_of_lt qp) (Std.le_refl q)).2.2.2.2
  have c := cancelDiv (2*q-1) q qp
  unfold pos at h
  split at h
  · have eqn : excess A q*q = ((2*q-1)/q)*q := by grind only
    have eqn' := congrArg (· * q⁻¹) eqn
    simpa only [Semiring.mul_assoc, Field.mul_inv_cancel (by grind only : q ≠ 0),
      Semiring.mul_one] using eqn'
  · grind only

inductive Kind where | mixed | wing | center | ordinary | flat
  deriving DecidableEq

namespace Kind
def b : Kind → R | .mixed => 1 | _ => 0
def Q : Kind → R | .wing => 1 | _ => 0
def n : Kind → R | .center => 1 | _ => 0
def w : Kind → R | .mixed | .wing => 0 | _ => 1
def φ : Kind → R | .flat => 1 | _ => 0
end Kind

structure Mark (X : Type) where
  kind : Kind
  i : X
  j : X
  l : X

namespace Mark
variable {X : Type} (z : Mark X)
def total (f : X → R) := f z.i+f z.j+f z.l
def kept (f : X → R) : R := match z.kind with
  | .mixed => 0
  | .wing => f z.j+f z.l
  | _ => z.total f
def Δ (deg : X → R) := deg z.j-deg z.l

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem kept_add (f g : X → R) :
    z.kept (fun i => f i+g i) = z.kept f+z.kept g := by
  cases h : z.kind <;> simp only [kept,h,total] <;> grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem kept_scale (a : R) (f : X → R) :
    z.kept (fun i => a*f i) = a*z.kept f := by
  cases h : z.kind <;> simp only [kept,h,total] <;> grind only

private theorem kept_mono {f g : X → R} (h : ∀ i, f i ≤ g i) : z.kept f ≤ z.kept g := by
  have := h z.i; have := h z.j; have := h z.l
  cases e : z.kind <;> simp only [kept,e,total] <;> grind only

private theorem kept_plus_bottom_le {f : X → R} (h : ∀ i, 0 ≤ f i) :
    z.kept f + z.kind.b*f z.l ≤ z.total f := by
  have := h z.i; have := h z.j; have := h z.l
  cases e : z.kind <;> simp only [kept,e,Kind.b,total] <;> grind only
end Mark

structure Observables (X R : Type) where
  deg : X → R
  price : X → R
  top : X → R
  bottom : X → R
  bridge : X → Prop

namespace Observables
variable {X : Type} (o : Observables X R) (p : State R)
def v (i : X) := p.D-o.deg i-p.k*o.top i
noncomputable def r (i : X) := rate p.A p.q (o.price i)
noncomputable def G (i : X) := excess p.A (o.price i)
end Observables

variable {X I : Type} {p : State R} {o : Observables X R}

/-- At a tied degree, only bridge vertices can have a positive top entry.
In particular `t < d → W=0` alone would not justify the flat payment. -/
structure VertexLaws (p : State R) (o : Observables X R) : Prop where
  interior : p.Interior
  degree : ∀ i, p.m ≤ o.deg i ∧ o.deg i ≤ p.D
  price : ∀ i, 0 ≤ o.price i ∧ o.price i ≤ p.q
  top : ∀ i, 0 ≤ o.top i ∧ o.top i ≤ 1
  bottom : ∀ i, 0 ≤ o.bottom i ∧ o.bottom i ≤ 1
  highMiss : ∀ i, p.t < o.deg i → o.top i = 0
  tieBridge : ∀ i, o.deg i = p.t → 0 < o.top i → o.bridge i

theorem reducedRange (v : VertexLaws p o) (i : X) :
    0 ≤ o.v p i ∧ o.v p i ≤ p.M ∧ p.t-o.deg i ≤ o.v p i := by
  have hi := v.top i
  have hd := v.degree i
  have hk := Std.le_of_lt v.interior.signs.2.2.2.2.1
  have h₀ := mul0 hk hi.1
  have h₁ := scaleLe hi.2 hk
  by_cases h : p.t < o.deg i
  · simp only [Observables.v,v.highMiss i h,Semiring.mul_zero,State.M]
    dsimp [State.k] at hk; grind only
  · dsimp [Observables.v,State.k,State.M] at *; grind only

def PairCap (p : State R) (o : Observables X R) (i j : X) : Prop :=
  p.β < p.D+o.deg i+o.deg j → o.top i*o.top j=0

def Single (a b c : R) : Prop := (b=0 ∧ c=0) ∨ (a=0 ∧ c=0) ∨ (a=0 ∧ b=0)

/-- This is the joint-incidence input on an independent typical top, not an
assumption that a limiting marked triple has three occupied internal edges. -/
structure MarkLaws (p : State R) (o : Observables X R) (z : Mark X) : Prop where
  tight : z.total o.deg = p.β
  cap : PairCap p o z.i z.j ∧ PairCap p o z.i z.l ∧ PairCap p o z.j z.l
  support : match z.kind with
    | .mixed => o.deg z.i=p.D ∧ o.bridge z.j ∧ o.price z.l=p.q
    | .wing => o.deg z.j + o.deg z.l = p.m+p.t ∧ o.deg z.l ≤ o.deg z.j ∧ o.deg z.j ≤ p.t
    | .center => o.deg z.i=p.t ∧ o.deg z.j+o.deg z.l=p.m+p.D ∧
        o.deg z.l ≤ o.deg z.j ∧ o.deg z.j < p.D
    | .ordinary => o.deg z.i < p.D ∧ o.deg z.j < p.D ∧ o.deg z.l < p.D
    | .flat => (p.t ≤ o.deg z.i ∧ p.t ≤ o.deg z.j ∧ p.t ≤ o.deg z.l) ∧
        ¬o.bridge z.i ∧ ¬o.bridge z.j ∧ ¬o.bridge z.l

private theorem single_of_cap {z : Mark X} (s : MarkLaws p o z)
    (hi : o.deg z.i < p.D) (hj : o.deg z.j < p.D) (hl : o.deg z.l < p.D) :
    Single (o.top z.i) (o.top z.j) (o.top z.l) := by
  have t := s.tight
  dsimp [Mark.total] at t
  obtain ⟨ij,il,jl⟩ := s.cap
  have a := ij (by grind only); have b := il (by grind only); have c := jl (by grind only)
  have zeroPair {u v : R} (e : u*v=0) : u=0 ∨ v=0 := by
    by_cases h : u=0
    · exact .inl h
    · have eqn := congrArg (u⁻¹ * ·) e
      exact .inr (by simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel h,
        Semiring.one_mul,Semiring.mul_zero] using eqn)
  have ab := zeroPair a; have ac := zeroPair b; have bc := zeroPair c
  unfold Single; grind only

private theorem one_sum {a b c : R} (h : Single a b c) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) : a+b+c ≤ 1 := by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grind only

private theorem sum_reduced {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (h : Single (o.top z.i) (o.top z.j) (o.top z.l)) : p.M ≤ z.total (o.v p) := by
  have bound := one_sum h (v.top _).2 (v.top _).2 (v.top _).2
  have e := scaleLe bound (Std.le_of_lt v.interior.signs.2.2.2.2.1)
  have id := p.identities.1
  have tight := s.tight
  dsimp [Mark.total,Observables.v,State.M,State.k] at *; grind only

private theorem flatMiss (v : VertexLaws p o) {i : X} (ht : p.t ≤ o.deg i)
    (outside : ¬o.bridge i) : o.top i=0 := by
  by_cases h : p.t < o.deg i
  · exact v.highMiss i h
  · have hi := v.top i
    have hn := v.tieBridge i (by grind only)
    grind only

/-- All three reduced deficits pay at least `F`, including a degree-`t`
slot outside the bridge set. Thus the clipped sum is exactly `3F/2`. -/
theorem flatTrianglePayment {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (flat : z.kind = .flat) :
    (p.F ≤ o.v p z.i ∧ p.F ≤ o.v p z.j ∧ p.F ≤ o.v p z.l) ∧
    z.total (fun i => clip (o.v p i) (p.F/2)) = 3*p.F/2 ∧
    z.total (o.v p) = p.M+p.k := by
  have supp := s.support
  rw [flat] at supp
  obtain ⟨⟨di,dj,dl⟩,ni,nj,nl⟩ := supp
  have hi := flatMiss v di ni; have hj := flatMiss v dj nj; have hl := flatMiss v dl nl
  have tight := s.tight
  have id := p.identities.1
  have fpos := v.interior.signs.2.2.2.1
  have floors : p.F ≤ o.v p z.i ∧ p.F ≤ o.v p z.j ∧ p.F ≤ o.v p z.l := by
    simp only [Observables.v,hi,hj,hl,Semiring.mul_zero,State.F]
    dsimp [Mark.total] at tight; grind only
  refine ⟨floors,?_,?_⟩
  · have cl {x : R} (h : p.F ≤ x) : clip x (p.F/2) = p.F/2 := by
      unfold clip; split <;> grind only
    dsimp only [Mark.total]
    rw [cl floors.1,cl floors.2.1,cl floors.2.2]; grind only
  · simp only [Mark.total,Observables.v,hi,hj,hl,Semiring.mul_zero,State.k,State.M]
    dsimp [Mark.total] at tight; grind only

private theorem wingBounds {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (wing : z.kind=.wing) :
    p.F ≤ o.v p z.j + o.v p z.l ∧
    2*p.F-z.Δ o.deg ≤ 2*(clip (o.v p z.j) (p.F/2)+clip (o.v p z.l) (p.F/2)) := by
  have supp := s.support
  rw [wing] at supp
  obtain ⟨_,_,_⟩ := supp
  have j := (reducedRange v z.j).2.2; have l := (reducedRange v z.l).2.2
  dsimp [State.F,Mark.Δ] at *; unfold clip; split <;> split <;> grind only

private theorem three_clip {a b c θ : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ θ) (sum : θ ≤ a+b+c) : θ ≤ clip a θ+clip b θ+clip c θ := by
  have h := clips_subadd (show 0 ≤ a+b by grind only) hc ht
  have hh := clips_subadd ha hb ht
  have e : clip (a+b+c) θ = θ := by unfold clip; split <;> grind only
  grind only

private theorem reimburse {u k z θ : R} (ht : 0 ≤ θ) (hk : 0 ≤ k)
    (hz : 0 ≤ z ∧ z ≤ 1) (hr : 0 ≤ u-k*z) :
    clip u θ ≤ clip k θ + clip (u-k*z) θ := by
  have h := clips_subadd (mul0 hk hz.1) hr ht
  have eqn : k*z+(u-k*z)=u := by grind only
  rw [eqn] at h
  have zle := scaleLe hz.2 hk
  have sm : clip (k*z) θ ≤ clip k θ := by unfold clip; split <;> split <;> grind only
  grind only

private theorem centerChord {u l F M : R} (fpos : 0 ≤ F) (fm : F ≤ M)
    (hu : 0 ≤ u) (order : u ≤ l) (sum : u+l=M) :
    2*M*F-F*(l-u) ≤ 2*M*(clip u (F/2)+clip l (F/2)) := by
  subst M
  have mm : 0 ≤ u+l := by grind only
  have e₁ := mul0 (show 0 ≤ (u+l)-F by grind only) hu
  have e₂ := mul0 fpos (show 0 ≤ l-u by grind only)
  have hhalf := cancelDiv F 2 (by grind only)
  have cl : clip l (F/2)=F/2 := by
    unfold clip
    split
    · rename_i h; exact Std.le_antisymm h (by grind only)
    · rfl
  rw [cl]; unfold clip
  split
  · have eqn : 2*(u+l)*(u+F/2) - (2*(u+l)*F-F*(l-u)) = 2*((u+l-F)*u) := by grind only
    grind only
  · have eqn : 2*(u+l)*(F/2+F/2) - (2*(u+l)*F-F*(l-u)) = F*(l-u) := by grind only
    grind only

/-- Includes arbitrary fractional top entries. The reimbursing center stays
intact when a wing is hit; no sign for a *reduced* wing spread is assumed. -/
theorem centeredPayment {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (center : z.kind=.center) :
    2*p.M*p.F-p.F*z.Δ o.deg ≤ 2*p.M*z.total (fun i => clip (o.v p i) (p.F/2)) := by
  have supp := s.support
  rw [center] at supp
  obtain ⟨ci,pair,order,hj⟩ := supp
  have sg := v.interior.signs
  have fk := p.identities.2.1
  have hit := single_of_cap s (by have := v.interior.tD; grind only) hj (by grind only)
  let u := p.D-o.deg z.j
  let l := p.D-o.deg z.l
  have uu : 0 ≤ u := by have := (v.degree z.j).2; dsimp [u]; grind only
  have chord := centerChord (F := p.F) (M := p.M) (Std.le_of_lt sg.2.2.2.1)
    (by grind only) uu (show u ≤ l by dsimp [u,l]; grind only)
    (by dsimp [u,l,State.M]; grind only)
  have ht : 0 ≤ p.F/2 := by grind only
  have sub0 (x : R) : x-0=x := by grind only
  have eqn : p.D-o.deg z.i=p.k := by rw [ci]; rfl
  have wings : clip u (p.F/2)+clip l (p.F/2) ≤ z.total (fun i => clip (o.v p i) (p.F/2)) := by
    rcases hit with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have h := clip_nonneg (reducedRange v z.i).1 ht
      simp only [Mark.total,Observables.v,h₁,h₂,Semiring.mul_zero,sub0,u,l] at *
      grind only
    · have h := reimburse (θ := p.F/2) ht (Std.le_of_lt sg.2.2.2.2.1)
        (v.top z.j) (reducedRange v z.j).1
      simp only [Mark.total,Observables.v,h₁,h₂,eqn,Semiring.mul_zero,sub0,u,l] at *
      grind only
    · have h := reimburse (θ := p.F/2) ht (Std.le_of_lt sg.2.2.2.2.1)
        (v.top z.l) (reducedRange v z.l).1
      simp only [Mark.total,Observables.v,h₁,h₂,eqn,Semiring.mul_zero,sub0,u,l] at *
      grind only
  have h := scaleLe wings (show 0 ≤ 2*p.M by grind only)
  have eqΔ : l-u=z.Δ o.deg := by dsimp [l,u,Mark.Δ]; grind only
  rw [eqΔ] at chord; grind only

/-- `μ` is the vertex moment. These are row and marginal identities for the
same price, top row, and bottom star. None is a final clipping inequality. -/
structure GraphRows (p : State R) (o : Observables X R) (μ : Moment X R) : Prop where
  vertex : VertexLaws p o
  one : μ.mass = 1
  mean : μ.val o.deg = 1/2
  priceMass : μ.val o.price = 3*p.s
  paidDegree : μ.val (fun i => o.price i*o.deg i) = p.β*p.s
  topDegree : μ.val o.top = p.D
  topPaid : μ.val (fun i => o.price i*o.top i) = p.D-p.c
  bottomDegree : μ.val o.bottom = p.m
  bottomPaid : μ.val (fun i => o.price i*o.bottom i) = p.m-p.c
  filling : ∀ i, (o.price i < p.A → o.bottom i=1) ∧ (p.A < o.price i → o.bottom i=0)

private theorem vertexPrices (g : VertexLaws p o) (i : X) :
    0 ≤ o.r p i ∧ 0 ≤ o.G p i ∧ p.A*o.r p i+p.q*o.G p i=p.T ∧
    o.price i*o.r p i ≤ p.q-o.price i ∧ o.price i*o.G p i=pos (o.price i-p.A) :=
  priceIdentities g.interior.signs.1 (by dsimp [State.A]; grind only)
    (by have := g.interior.half; dsimp [State.A]; grind only) (g.price i).1 (g.price i).2

variable {μ : Moment X R}

private abbrev prices (g : GraphRows p o μ) := vertexPrices g.vertex

theorem bottomDeficitMoment (g : GraphRows p o μ) :
    μ.val (fun i => pos (p.A-o.price i)) = p.Γ := by
  have localEq (i : X) : pos (p.A-o.price i) = p.A*o.bottom i-o.price i*o.bottom i := by
    have fill := g.filling i
    by_cases h : o.price i < p.A
    · rw [fill.1 h]; unfold pos; split <;> grind only
    by_cases h' : p.A < o.price i
    · rw [fill.2 h']; unfold pos; split <;> grind only
    have eqn : o.price i=p.A := Std.le_antisymm (by grind only) (by grind only)
    rw [eqn]; unfold pos; split <;> grind only
  rw [funext localEq, μ.sub, μ.scale, g.bottomDegree, g.bottomPaid]
  dsimp [State.A,State.Γ]; grind only

theorem allExcessMoment (g : GraphRows p o μ) :
    μ.val (fun i => o.price i*o.G p i) = 3*p.s-p.A+p.Γ := by
  have localEq (i : X) :
      o.price i*o.G p i = pos (p.A-o.price i)+o.price i-p.A := by
    have a := (prices g i).2.2.2.2
    have b := pos_difference (o.price i-p.A)
    have e : -(o.price i-p.A)=p.A-o.price i := by grind only
    rw [e] at b; grind only
  rw [funext localEq, μ.sub, μ.add, bottomDeficitMoment g, g.priceMass, μ.constVal, g.one]
  grind only

private theorem lambdaRow (μ : Moment X R) (p : State R) (o : Observables X R) (f : X → R) :
    μ.val (fun i => (p.q-o.price i)*f i) = p.q*μ.val f-μ.val (fun i => o.price i*f i) := by
  have h (i : X) : (p.q-o.price i)*f i=p.q*f i-o.price i*f i := by grind only
  rw [funext h,μ.sub,μ.scale]

private theorem lambdaMass (g : GraphRows p o μ) :
    μ.val (fun i => p.q-o.price i) = p.N := by
  rw [μ.sub,μ.constVal,g.one,g.priceMass]; dsimp [State.N]; grind only

theorem rawDegreeMoment (g : GraphRows p o μ) :
    μ.val (fun i => (p.q-o.price i)*(p.D-o.deg i)) = p.V₀ := by
  have h (i : X) : (p.q-o.price i)*(p.D-o.deg i) =
      p.D*(p.q-o.price i)-(p.q-o.price i)*o.deg i := by grind only
  rw [funext h, μ.sub, μ.scale, lambdaMass g, lambdaRow μ p o, g.mean, g.paidDegree]
  dsimp [State.D,State.N,State.β,State.V₀]; grind only

theorem reducedDegreeMoment (g : GraphRows p o μ) :
    μ.val (fun i => (p.q-o.price i)*o.v p i)=p.V := by
  have h (i : X) : (p.q-o.price i)*o.v p i =
      (p.q-o.price i)*(p.D-o.deg i)-p.k*((p.q-o.price i)*o.top i) := by
    dsimp [Observables.v]; grind only
  rw [funext h,μ.sub,μ.scale,rawDegreeMoment g,lambdaRow μ p o,g.topDegree,g.topPaid]
  dsimp [State.V,State.Z,State.A]; grind only

structure Sample (I X R : Type) [Field R] [LE R] where
  ν : Moment I R
  mark : I → Mark X

namespace Sample
variable (a : Sample I X R)
def n := a.ν.val fun i => (a.mark i).kind.n
def φ := a.ν.val fun i => (a.mark i).kind.φ
def PQ (deg : X → R) := a.ν.val fun i => (a.mark i).kind.Q*(a.mark i).Δ deg
def Pn (deg : X → R) := a.ν.val fun i => (a.mark i).kind.n*(a.mark i).Δ deg
def kept (f : X → R) := a.ν.val fun i => (a.mark i).kept f
end Sample

variable {a : Sample I X R}

/-- Indices range over the typical marked support. The **sum** of the
marginals is paid mass; their vertex projections need not be disjoint. -/
structure Marking (p : State R) (o : Observables X R) (μ : Moment X R)
    (a : Sample I X R) : Prop where
  tight : ∀ i, MarkLaws p o (a.mark i)
  marginal : ∀ f, a.ν.val (fun i => (a.mark i).total f) = μ.val (fun i => o.price i*f i)
  mass : a.ν.mass = p.s
  mixed : a.ν.val (fun i => (a.mark i).kind.b) = p.b
  neither : a.ν.val (fun i => (a.mark i).kind.w) = p.w

theorem wingMass (m : Marking p o μ a) : a.ν.val (fun i => (a.mark i).kind.Q)=p.Q := by
  have h (i : I) : (a.mark i).kind.b+(a.mark i).kind.Q+(a.mark i).kind.w=(1:R) := by
    cases (a.mark i).kind <;> dsimp [Kind.b,Kind.Q,Kind.w] <;> grind only
  have e := congrArg a.ν.val (funext h)
  change a.ν.val _ = a.ν.mass at e
  rw [a.ν.add, a.ν.add, m.mixed, m.neither, m.mass] at e
  dsimp [State.Q]; grind only

private theorem paid_kept_le (m : Marking p o μ a) {f : X → R} (hf : ∀ i, 0 ≤ f i) :
    a.kept f + a.ν.val (fun i => (a.mark i).kind.b*f (a.mark i).l) ≤
      μ.val (fun i => o.price i*f i) := by
  have h := a.ν.mono (fun i => (a.mark i).kept_plus_bottom_le hf)
  rw [a.ν.add,m.marginal] at h; exact h

theorem keptExcessBudget (g : GraphRows p o μ) (m : Marking p o μ a) :
    a.kept (o.G p) ≤ p.E := by
  have bot : excess p.A p.q=p.T/p.q := priceAtBottom g.vertex.interior.signs.1
    (by dsimp [State.A]; grind only)
    (by have := g.vertex.interior.half; dsimp [State.A]; grind only)
  have point (i : I) : (a.mark i).kind.b*o.G p (a.mark i).l=(p.T/p.q)*(a.mark i).kind.b := by
    have s := (m.tight i).support
    cases h : (a.mark i).kind <;> simp only [h,Kind.b] at *
    · simp only [Observables.G,s.2.2,bot,Semiring.one_mul,Semiring.mul_one]
    all_goals grind only
  have h := paid_kept_le m (fun i => (prices g i).2.1)
  rw [funext point,a.ν.scale,m.mixed,allExcessMoment g] at h
  dsimp [State.E]; simp only [Field.div_eq_mul_inv] at *; grind only

theorem keptReducedBudget (g : GraphRows p o μ) (m : Marking p o μ a) :
    a.kept (fun i => o.v p i*o.r p i) ≤ p.V := by
  let f := fun i => o.v p i*o.r p i
  have nn (i : X) : 0 ≤ f i := mul0 (reducedRange g.vertex i).1 (prices g i).1
  have bnn := a.ν.nonneg (f := fun i => (a.mark i).kind.b*f (a.mark i).l) (fun i => by
    apply mul0 _ (nn _); cases (a.mark i).kind <;> dsimp [Kind.b] <;> grind only)
  have h := paid_kept_le m nn
  have pt (i : X) : o.price i*f i ≤ (p.q-o.price i)*o.v p i := by
    have e := scaleLe (prices g i).2.2.2.1 (reducedRange g.vertex i).1
    dsimp [f]; grind only
  have h' := μ.mono pt
  rw [reducedDegreeMoment g] at h'
  change a.kept f ≤ p.V
  grind only

/-- Counts only retained slots. In particular the mixed bottom's excess
`T*b/q` is removed, not silently charged to the remainder `E`. -/
theorem clipBudget (g : GraphRows p o μ) (m : Marking p o μ a) {θ : R} (ht : 0 ≤ θ) :
    p.T*a.kept (fun i => clip (o.v p i) θ) ≤ p.A*p.V+(p.q*θ)*p.E := by
  let f := fun i => clip (o.v p i) θ
  let v := fun i => o.v p i*o.r p i
  have sg := g.vertex.interior.signs
  have point (i : X) : p.T*f i ≤ p.A*v i+(p.q*θ)*o.G p i := by
    have h := prices g i
    have b := clip_le (o.v p i) θ
    have s₁ := scaleLe b.1 (mul0 (Std.le_of_lt sg.1) h.1)
    have s₂ := scaleLe b.2 (mul0 (Std.le_of_lt sg.2.1) h.2.1)
    have e := congrArg (· * f i) h.2.2.1
    dsimp [f,v] at *; grind only
  have h := a.ν.mono (fun i => (a.mark i).kept_mono point)
  simp only [Mark.kept_scale,Mark.kept_add,a.ν.scale,a.ν.add] at h
  change p.T*a.kept f ≤ p.A*a.kept v+(p.q*θ)*a.kept (o.G p) at h
  have hv := scaleLe (keptReducedBudget g m) (Std.le_of_lt sg.1)
  have he := scaleLe (keptExcessBudget g m) (mul0 (Std.le_of_lt sg.2.1) ht)
  exact Std.le_trans h (OrderedAdd.add_le_add hv he)

private theorem neitherTotal {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (hn : z.kind=.center ∨ z.kind=.ordinary) : p.M ≤ z.total (o.v p) := by
  have supp := s.support
  apply sum_reduced v s
  rcases hn with h | h <;> rw [h] at supp
  · obtain ⟨ci,_,ord,hj⟩ := supp
    exact single_of_cap s (by have := v.interior.tD; grind only) hj (by grind only)
  · exact single_of_cap s supp.1 supp.2.1 supp.2.2

private theorem atomM {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z) :
    p.F*z.kind.Q+p.M*z.kind.w+p.k*z.kind.φ ≤ z.kept (o.v p) := by
  cases h : z.kind with
  | mixed => dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only
  | wing =>
    have he := (wingBounds v s h).1
    dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only
  | center =>
    have he := neitherTotal v s (.inl h)
    dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only
  | ordinary =>
    have he := neitherTotal v s (.inr h)
    dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only
  | flat =>
    have he := (flatTrianglePayment v s h).2.2
    dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only

theorem flatMassNonneg (a : Sample I X R) : 0 ≤ a.φ := by
  apply a.ν.nonneg
  intro i; cases (a.mark i).kind <;> dsimp [Kind.φ] <;> grind only

/-- C1512's extra flat term is derived rather than required. -/
theorem thetaMWithFlat (g : GraphRows p o μ) (m : Marking p o μ a) :
    p.T*(p.F*p.Q+p.M*p.w+p.k*a.φ) ≤ p.A*p.V+p.q*p.M*p.E := by
  have bounds := a.ν.mono fun i => atomM g.vertex (m.tight i)
  simp only [a.ν.add, a.ν.scale, wingMass m, m.neither] at bounds
  change p.F*p.Q+p.M*p.w+p.k*a.φ ≤ a.kept (o.v p) at bounds
  have eqn (i : X) : clip (o.v p i) p.M = o.v p i := by
    unfold clip; exact ite_eq_left (reducedRange g.vertex i).2.1
  have sg := g.vertex.interior.signs
  have avail := clipBudget g m (Std.le_of_lt sg.2.2.2.2.2)
  rw [funext eqn] at avail
  exact Std.le_trans (scaleLe bounds sg.2.2.1) avail

/-- C1341: no cheapness, strict fork, middle-order, or positive role mass
premise. In particular it applies unchanged on `noncheap` and `q=1/2`. -/
theorem C1341 (g : GraphRows p o μ) (m : Marking p o μ a) :
    0 ≤ p.A*p.V+p.q*p.M*p.E-p.T*(p.F*p.Q+p.M*p.w) := by
  have h := thetaMWithFlat g m
  have sg := g.vertex.interior.signs
  have add := mul0 sg.2.2.1 (mul0 (Std.le_of_lt sg.2.2.2.2.1) (flatMassNonneg a))
  grind only

private theorem atomB {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z) :
    p.M*(2*p.F*(z.kind.Q+z.kind.n) - z.kind.Q*z.Δ o.deg +
      p.F*(z.kind.w-z.kind.n+2*z.kind.φ)) ≤
      2*p.M*z.kept (fun i => clip (o.v p i) (p.F/2)) + p.F*(z.kind.n*z.Δ o.deg) := by
  have sg := v.interior.signs
  cases h : z.kind with
  | mixed => dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ,Kind.n]; grind only
  | wing =>
    have e := scaleLe (wingBounds v s h).2 (Std.le_of_lt sg.2.2.2.2.2)
    dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ,Kind.n]; grind only
  | center =>
    have e := centeredPayment v s h
    dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ,Kind.n]; grind only
  | ordinary =>
    have raw := neitherTotal v s (.inr h)
    have ident := p.identities.2.1
    have hf : p.F/2 ≤ z.total (o.v p) := by grind only
    have clipSum := three_clip (reducedRange v z.i).1 (reducedRange v z.j).1
      (reducedRange v z.l).1 (show 0 ≤ p.F/2 by grind only) hf
    have e := scaleLe clipSum (show 0 ≤ 2*p.M by grind only)
    dsimp [Mark.kept,h,Kind.Q,Kind.w,Kind.φ,Kind.n,Mark.total]; grind only
  | flat =>
    have flat := (flatTrianglePayment v s h).2.1
    simp only [Mark.kept,h,Kind.Q,Kind.w,Kind.φ,Kind.n,flat]; grind only

theorem centeredSpreadNonneg (m : Marking p o μ a) : 0 ≤ a.Pn o.deg := by
  apply a.ν.nonneg
  intro i
  have s := (m.tight i).support
  cases h : (a.mark i).kind <;> simp only [h,Kind.n,Semiring.one_mul,Semiring.zero_mul] at *
  all_goals first | exact Std.le_refl _ | dsimp [Mark.Δ]; grind only

def twice (p : State R) (a : Sample I X R) (deg : X → R) : R :=
  2*p.A*p.V+p.q*p.F*p.E -
    p.T*(2*p.F*(p.Q+a.n)-a.PQ deg+p.F*(p.w-a.n+2*a.φ))

/-- The two C1526 inequalities, in the order used by the verifier. Neither
an integrated centered bill nor the strengthened flat payment is an input. -/
theorem theoremB (g : GraphRows p o μ) (m : Marking p o μ a) :
    0 ≤ twice p a o.deg+p.T*a.Pn o.deg ∧
    0 ≤ p.M*twice p a o.deg+p.T*p.F*a.Pn o.deg := by
  have bounds := a.ν.mono fun i => atomB g.vertex (m.tight i)
  simp only [a.ν.add,a.ν.sub,a.ν.scale,wingMass m,m.neither] at bounds
  let bill := a.kept (fun i => clip (o.v p i) (p.F/2))
  change p.M*(2*p.F*(p.Q+a.n)-a.PQ o.deg+p.F*(p.w-a.n+2*a.φ)) ≤
    2*p.M*bill+p.F*a.Pn o.deg at bounds
  have sg := g.vertex.interior.signs
  have budget := clipBudget g m (show 0 ≤ p.F/2 by grind only)
  change p.T*bill ≤ p.A*p.V+p.q*(p.F/2)*p.E at budget
  have pay := scaleLe bounds sg.2.2.1
  have spend := scaleLe budget (show 0 ≤ 2*p.M by grind only)
  have strong : 0 ≤ p.M*twice p a o.deg+p.T*p.F*a.Pn o.deg := by
    dsimp [twice]; grind only
  have diff := mul0 (mul0 sg.2.2.1 (show 0 ≤ p.M-p.F by have := p.identities.2.1; grind only))
    (centeredSpreadNonneg m)
  refine ⟨Std.not_lt.mp (fun h => ?_),strong⟩
  have ne := OrderedRing.mul_lt_mul_of_pos_left h sg.2.2.2.2.2
  grind only

/-! ### Graphon interface: integration need not be total on arbitrary functions -/

/-- `has f x` means that `f` is integrable with integral `x`. The empty
role is allowed. No measurability or finiteness of arbitrary tests is required. -/
structure TestIntegral (I R : Type) [Field R] [LE R] where
  has : (I → R) → R → Prop
  plus : ∀ {f g x y}, has f x → has g y → has (fun i => f i+g i) (x+y)
  minus : ∀ {f g x y}, has f x → has g y → has (fun i => f i-g i) (x-y)
  times : ∀ (c : R) {f x}, has f x → has (fun i => c*f i) (c*x)
  mono : ∀ {f g x y}, has f x → has g y → (∀ i, f i ≤ g i) → x ≤ y

namespace TestIntegral
variable {J : Type} {τ : TestIntegral J R}

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem rename {f g : J → R} {x y : R} (h : τ.has f x)
    (fg : ∀ i, f i=g i) (xy : x=y) : τ.has g y := (funext fg) ▸ xy ▸ h

end TestIntegral

def Moment.asTests (μ : Moment I R) : TestIntegral I R where
  has f x := μ.val f=x
  plus := fun h k => by rw [μ.add,h,k]
  minus := fun h k => by rw [μ.sub,h,k]
  times := by intro c f x h; rw [μ.scale,h]
  mono := by intro f g x y h k pt; rw [← h, ← k]; exact μ.mono pt

/-- These are the ordinary vertex integrals of one graphon and the observed
marked masses/spreads. Only the two *used* paid marginals are requested.
The reduced price payment `paid` is an observed number, not an upper bound. -/
structure GraphonTests (p : State R) (o : Observables X R) (mark : I → Mark X)
    (μ : TestIntegral X R) (ν : TestIntegral I R) (n φ PQ Pn paid : R) : Prop where
  vertex : VertexLaws p o
  marks : ∀ i, MarkLaws p o (mark i)
  one : μ.has (fun _ => 1) 1
  price : μ.has o.price (3*p.s)
  degree : μ.has o.deg (1/2)
  paidDegree : μ.has (fun i => o.price i*o.deg i) (p.β*p.s)
  top : μ.has o.top p.D
  paidTop : μ.has (fun i => o.price i*o.top i) (p.D-p.c)
  bottom : μ.has o.bottom p.m
  paidBottom : μ.has (fun i => o.price i*o.bottom i) (p.m-p.c)
  filling : ∀ i, (o.price i < p.A → o.bottom i=1) ∧ (p.A < o.price i → o.bottom i=0)
  reducedPrice : μ.has (fun i => o.price i*(o.v p i*o.r p i)) paid
  reducedMarginal : ν.has (fun i => (mark i).total (fun j => o.v p j*o.r p j)) paid
  excessMarginal : ∀ x, μ.has (fun i => o.price i*o.G p i) x →
    ν.has (fun i => (mark i).total (o.G p)) x
  zero : ν.has (fun _ => 0) 0
  mixed : ν.has (fun i => (mark i).kind.b) p.b
  wing : ν.has (fun i => (mark i).kind.Q) p.Q
  neither : ν.has (fun i => (mark i).kind.w) p.w
  center : ν.has (fun i => (mark i).kind.n) n
  flat : ν.has (fun i => (mark i).kind.φ) φ
  wingSpread : ν.has (fun i => (mark i).kind.Q*(mark i).Δ o.deg) PQ
  centerSpread : ν.has (fun i => (mark i).kind.n*(mark i).Δ o.deg) Pn

theorem graphonTestsOfMoments (g : GraphRows p o μ) (m : Marking p o μ a) :
    GraphonTests p o a.mark μ.asTests a.ν.asTests a.n a.φ (a.PQ o.deg) (a.Pn o.deg)
      (μ.val (fun i => o.price i*(o.v p i*o.r p i))) := by
  refine ⟨g.vertex,m.tight,g.one,g.priceMass,g.mean,g.paidDegree,g.topDegree,g.topPaid,
    g.bottomDegree,g.bottomPaid,g.filling,rfl,m.marginal _,?_,?_,m.mixed,wingMass m,
    m.neither,rfl,rfl,rfl,rfl⟩
  · intro x hx; exact (m.marginal _).trans hx
  · change a.ν.val (fun _ => 0) = 0
    rw [a.ν.constVal]; grind only

variable {Gμ : TestIntegral X R} {Gν : TestIntegral I R} {mark : I → Mark X}
  {n φ PQ Pn paid : R}

private theorem graphonRawMoments (h : GraphonTests p o mark Gμ Gν n φ PQ Pn paid) :
    paid ≤ p.V ∧ Gν.has (fun i => (mark i).total (o.G p)) (3*p.s-p.A+p.Γ) := by
  have constOne (c : R) : Gμ.has (fun _ => c) c := by
    simpa only [Semiring.mul_one] using Gμ.times c h.one
  have sum := Gμ.minus (Gμ.times p.D (Gμ.minus (constOne p.q) h.price))
    (Gμ.minus (Gμ.times p.q h.degree) h.paidDegree)
  have hit := Gμ.minus (Gμ.times p.q h.top) h.paidTop
  have reduced : Gμ.has (fun i => (p.q-o.price i)*o.v p i) p.V :=
    TestIntegral.rename (τ := Gμ) (Gμ.minus sum (Gμ.times p.k hit)) (fun i => by dsimp [Observables.v]; grind only)
      (by dsimp [State.V,State.V₀,State.D,State.N,State.Z,State.A,State.β]; grind only)
  refine ⟨Gμ.mono h.reducedPrice reduced (fun i => ?_), h.excessMarginal _ ?_⟩
  · have s := scaleLe (vertexPrices h.vertex i).2.2.2.1 (reducedRange h.vertex i).1
    grind only
  · have star : Gμ.has (fun i => pos (p.A-o.price i)) p.Γ :=
      TestIntegral.rename (τ := Gμ) (Gμ.minus (Gμ.times p.A h.bottom) h.paidBottom) (fun i => by
        have fill := h.filling i
        by_cases cheap : o.price i < p.A
        · rw [fill.1 cheap]; unfold pos; split <;> grind only
        by_cases dear : p.A < o.price i
        · rw [fill.2 dear]; unfold pos; split <;> grind only
        rw [show o.price i=p.A from Std.le_antisymm (by grind only) (by grind only)]
        unfold pos; split <;> grind only) (by dsimp [State.A,State.Γ]; grind only)
    exact TestIntegral.rename (τ := Gμ) (Gμ.minus (Gμ.plus star h.price) (constOne p.A)) (fun i => by
      have a := (vertexPrices h.vertex i).2.2.2.2
      have b := pos_difference (o.price i-p.A)
      rw [show -(o.price i-p.A)=p.A-o.price i by grind only] at b; grind only) (by grind only)

private theorem clipAtomBudget {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    {θ : R} (ht : 0 ≤ θ) :
    p.T*z.kept (fun i => clip (o.v p i) θ) ≤
      p.A*z.total (fun i => o.v p i*o.r p i) +(p.q*θ)*(z.total (o.G p)-(p.T/p.q)*z.kind.b) := by
  let f := fun i => clip (o.v p i) θ
  let pay := fun i => o.v p i*o.r p i
  have sg := v.interior.signs
  have pt (i : X) : p.T*f i ≤ p.A*pay i+(p.q*θ)*o.G p i := by
    have x := vertexPrices v i
    have k := clip_le (o.v p i) θ
    have s₁ := scaleLe k.1 (mul0 (Std.le_of_lt sg.1) x.1)
    have s₂ := scaleLe k.2 (mul0 (Std.le_of_lt sg.2.1) x.2.1)
    have e := congrArg (· * f i) x.2.2.1
    dsimp [f,pay] at *; grind only
  have r := z.kept_mono pt
  simp only [Mark.kept_add,Mark.kept_scale] at r
  have nn (i : X) : 0 ≤ pay i := mul0 (reducedRange v i).1 (vertexPrices v i).1
  have nnB : 0 ≤ (z.kind.b : R) := by cases z.kind <;> dsimp [Kind.b] <;> grind only
  have vb := z.kept_plus_bottom_le nn
  have vb' := mul0 nnB (nn z.l)
  have vb'' := scaleLe (show z.kept pay ≤ z.total pay by grind only) (Std.le_of_lt sg.1)
  have eb := z.kept_plus_bottom_le (fun i => (vertexPrices v i).2.1)
  have eqn : z.kind.b*o.G p z.l = (p.T/p.q)*z.kind.b := by
    cases e : z.kind <;> simp only [Kind.b]
    · have h := s.support; rw [e] at h
      have bot : excess p.A p.q=p.T/p.q := priceAtBottom sg.1 (by dsimp [State.A]; grind only)
        (by have := v.interior.half; dsimp [State.A]; grind only)
      simp only [Observables.G,h.2.2,bot,Semiring.one_mul,Semiring.mul_one]
    all_goals grind only
  rw [eqn] at eb
  have eb' := scaleLe (show z.kept (o.G p) ≤ z.total (o.G p)-(p.T/p.q)*z.kind.b by grind only)
    (mul0 (Std.le_of_lt sg.2.1) ht)
  exact Std.le_trans r (OrderedAdd.add_le_add vb'' eb')

/-- The same three verifier rows for actual partially defined integration.
Only the finitely many displayed tests must be integrable: in particular an
arbitrary function on a nonatomic graphon is never assigned an integral. -/
theorem graphonBills (h : GraphonTests p o mark Gμ Gν n φ PQ Pn paid) :
    let b₂ := 2*p.A*p.V+p.q*p.F*p.E-p.T*(2*p.F*(p.Q+n)-PQ+p.F*(p.w-n+2*φ))
    0 ≤ p.A*p.V+p.q*p.M*p.E-p.T*(p.F*p.Q+p.M*p.w) ∧
      0 ≤ b₂+p.T*Pn ∧ 0 ≤ p.M*b₂+p.T*p.F*Pn := by
  dsimp only
  obtain ⟨pv,em⟩ := graphonRawMoments h
  have sg := h.vertex.interior.signs
  have ex := Gν.minus em (Gν.times (p.T/p.q) h.mixed)
  have paidV := Gν.times p.A h.reducedMarginal
  have payPV := scaleLe pv (Std.le_of_lt sg.1)
  have eId : 3*p.s-p.A+p.Γ-(p.T/p.q)*p.b=p.E := by
    dsimp [State.E]; simp only [Field.div_eq_mul_inv]; grind only
  have baseline := Gν.mono
    (Gν.times p.T (Gν.plus (Gν.times p.F h.wing) (Gν.times p.M h.neither)))
    (Gν.plus paidV (Gν.times (p.q*p.M) ex)) (fun i => by
      have h₁ := atomM h.vertex (h.marks i)
      have f0 : 0 ≤ ((mark i).kind.φ : R) := by cases (mark i).kind <;> dsimp [Kind.φ] <;> grind only
      have extra := mul0 (Std.le_of_lt sg.2.2.2.2.1) f0
      have clipped (j : X) : clip (o.v p j) p.M = o.v p j := ite_eq_left (reducedRange h.vertex j).2.1
      have h₂ := clipAtomBudget h.vertex (h.marks i) (Std.le_of_lt sg.2.2.2.2.2)
      rw [funext clipped] at h₂
      exact Std.le_trans (scaleLe (by grind only) sg.2.2.1) h₂)
  rw [eId] at baseline
  have n0 := Gν.mono h.zero h.centerSpread (fun i => by
    have s := (h.marks i).support
    cases e : (mark i).kind <;> simp only [e,Kind.n,Semiring.one_mul,Semiring.zero_mul] at *
    all_goals first | exact Std.le_refl _ | dsimp [Mark.Δ]; grind only)
  let tar := Gν.plus (Gν.minus (Gν.times (2*p.F) (Gν.plus h.wing h.center)) h.wingSpread)
    (Gν.times p.F (Gν.plus (Gν.minus h.neither h.center) (Gν.times 2 h.flat)))
  have strong := Gν.mono (Gν.times p.T (Gν.times p.M tar))
    (Gν.plus (Gν.times (2*p.M) (Gν.plus paidV (Gν.times (p.q*(p.F/2)) ex)))
      (Gν.times (p.T*p.F) h.centerSpread)) (fun i => by
        have cap := clipAtomBudget h.vertex (h.marks i) (show 0 ≤ p.F/2 by grind only)
        have e₁ := scaleLe cap (show 0 ≤ 2*p.M by grind only)
        have e₂ := scaleLe (atomB h.vertex (h.marks i)) sg.2.2.1
        grind only)
  rw [eId] at strong
  have pay₂ := scaleLe payPV (show 0 ≤ 2*p.M by grind only)
  have diff := mul0 (mul0 sg.2.2.1 (show 0 ≤ p.M-p.F by have := p.identities.2.1; grind only)) n0
  refine ⟨by grind only,Std.not_lt.mp (fun neg => ?_),by grind only⟩
  have ne := OrderedRing.mul_lt_mul_of_pos_left neg sg.2.2.2.2.2
  grind only

/-! ### The other universal reduced-deficit rows of C1339–1344 -/

private theorem keptNonneg {z : Mark X} {f : X → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ z.kept f := by
  have := h z.i; have := h z.j; have := h z.l
  cases e : z.kind <;> simp only [Mark.kept,e,Mark.total] <;> grind only

private theorem ordinaryClips {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (role : z.kind=.center ∨ z.kind=.ordinary) {θ : R} (ht : 0 ≤ θ) (hm : θ ≤ p.M) :
    θ ≤ z.total (fun i => clip (o.v p i) θ) :=
  three_clip (reducedRange v z.i).1 (reducedRange v z.j).1 (reducedRange v z.l).1 ht
    (Std.le_trans hm (neitherTotal v s role))

private theorem atomEndpoints {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z) :
    (p.F*(2*z.kind.Q+z.kind.w+2*z.kind.φ)-z.kind.Q*z.Δ o.deg ≤
      2*z.kept (fun i => clip (o.v p i) (p.F/2))) ∧
    (p.F*(z.kind.Q+z.kind.w+2*z.kind.φ) ≤ z.kept (fun i => clip (o.v p i) p.F)) := by
  have sg := v.interior.signs
  have fk := p.identities.2.1
  have keep (e : z.kind=.center ∨ z.kind=.ordinary) :
      p.F/2 ≤ z.total (fun i => clip (o.v p i) (p.F/2)) ∧
      p.F ≤ z.total (fun i => clip (o.v p i) p.F) :=
    ⟨ordinaryClips v s e (by grind only) (by grind only),ordinaryClips v s e (by grind only) (by grind only)⟩
  cases h : z.kind with
  | mixed => simp only [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only
  | center =>
    have := keep (.inl h); simp only [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only
  | ordinary =>
    have := keep (.inr h); simp only [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only
  | wing =>
    have half := (wingBounds v s h).2
    have below (i : X) : p.t-o.deg i ≤ clip (o.v p i) p.F := by
      have := (reducedRange v i).2.2; have := (v.degree i).1
      unfold clip; split <;> dsimp [State.F] at * <;> grind only
    have j := below z.j; have l := below z.l
    have supp := s.support; rw [h] at supp
    have sum : (p.t-o.deg z.j)+(p.t-o.deg z.l)=p.F := by
      have := supp.1; dsimp [State.F]; grind only
    simp only [Mark.kept,h,Kind.Q,Kind.w,Kind.φ]; grind only
  | flat =>
    have flat := flatTrianglePayment v s h
    have top {u : R} (hf : p.F ≤ u) : clip u p.F=p.F := by
      unfold clip
      split
      · exact Std.le_antisymm (by assumption) hf
      · rfl
    constructor
    · simp only [Mark.kept,h,Kind.Q,Kind.w,Kind.φ,flat.2.1]; grind only
    · simp only [Mark.kept,h,Kind.Q,Kind.w,Kind.φ,Mark.total,top flat.1.1,
        top flat.1.2.1,top flat.1.2.2]; grind only

def State.Eall (p : State R) := 3*p.s-p.A+p.Γ

private theorem excessBalance (p : State R) (qp : 0 < p.q) :
    p.q*p.E = p.q*p.Eall-p.T*p.b := by
  have e := congrArg (p.T * ·) (cancelDiv p.b p.q qp)
  dsimp [State.E,State.Eall]; grind only

theorem reducedEndpoints (g : GraphRows p o μ) (m : Marking p o μ a) :
    p.T*(p.F*(2*p.Q+p.w+2*a.φ)-a.PQ o.deg) ≤ 2*p.A*p.V+p.q*p.F*p.E ∧
    0 ≤ p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+2*a.φ)) := by
  have lo := a.ν.mono (fun i => (atomEndpoints g.vertex (m.tight i)).1)
  have hi := a.ν.mono (fun i => (atomEndpoints g.vertex (m.tight i)).2)
  simp only [a.ν.sub,a.ν.add,a.ν.scale,wingMass m,m.neither] at lo hi
  have sg := g.vertex.interior.signs
  have e₁ := scaleLe lo sg.2.2.1
  have e₂ := scaleLe hi sg.2.2.1
  have b₁ := clipBudget g m (show 0 ≤ p.F/2 by grind only)
  have b₂ := clipBudget g m (Std.le_of_lt sg.2.2.2.1)
  have eqn := congrArg (p.F * ·) (excessBalance p sg.2.1)
  dsimp [Sample.kept,Sample.φ,Sample.PQ,State.Q] at *; grind only

private theorem pricePairSum (g : VertexLaws p o) {i j : X} (cap : o.price i+o.price j ≤ 1) :
    o.G p i+o.G p j ≤ 2*p.T := by
  have sg := g.interior.signs
  have qh := g.interior.half
  have one (k : X) : o.G p k ≤ 2*p.T := by
    have x := vertexPrices g k
    have a₀ := mul0 (Std.le_of_lt sg.1) x.1
    have b₀ := OrderedRing.mul_le_mul_of_nonneg_right qh x.2.1
    grind only
  by_cases ci : o.price i ≤ p.A
  · have eqn : o.G p i=0 := by simp only [Observables.G,excess,ite_eq_left ci]
    rw [eqn]; have h := one j; grind only
  by_cases cj : o.price j ≤ p.A
  · have eqn : o.G p j=0 := by simp only [Observables.G,excess,ite_eq_left cj]
    rw [eqn]; have h := one i; grind only
  have ip : 0 < o.price i := by grind only
  have jp : 0 < o.price j := by grind only
  have sq : 0 ≤ (o.price i-o.price j)*(o.price i-o.price j) := by
    by_cases h : o.price i ≤ o.price j
    · have h' := mul0 (show 0 ≤ o.price j-o.price i by grind only) (show 0 ≤ o.price j-o.price i by grind only)
      grind only
    · exact mul0 (by grind only) (by grind only)
  have hsum := scaleLe cap (show 0 ≤ o.price i+o.price j by grind only)
  have four := scaleLe (show 4*(o.price i*o.price j) ≤ o.price i+o.price j by grind only) (Std.le_of_lt sg.1)
  have pi := congrArg (· * o.price j) (cancelDiv p.A (o.price i) ip)
  have pj := congrArg (· * o.price i) (cancelDiv p.A (o.price j) jp)
  have bal : p.T = 1-2*p.A := by dsimp [State.T,State.A]; grind only
  rw [bal]
  simp only [Observables.G,excess,ite_eq_right ci,ite_eq_right cj]
  apply Std.not_lt.mp; intro opp
  have contra := OrderedRing.mul_lt_mul_of_pos_right opp (OrderedRing.mul_pos ip jp)
  grind only

private theorem doubledPair {u l r₁ r₂ g₁ g₂ A q T : R}
    (order : u ≤ l) (non : 0 ≤ q*g₁) (ub : q*g₂ ≤ T)
    (id₁ : A*r₁+q*g₁=T) (id₂ : A*r₂+q*g₂=T) :
    T*(2*(u+l)-(l-u)) - q*(u+l)*(g₁+g₂) ≤ 2*A*(u*r₁+l*r₂) := by
  have slack := mul0 (show 0 ≤ l-u by grind only) (show 0 ≤ T+q*g₁-q*g₂ by grind only)
  have e₁ := congrArg (2*u * ·) id₁; have e₂ := congrArg (2*l * ·) id₂
  grind only

/-- Only the wing component of the excess is bounded by `2TQ`. Replacing
`E` itself by `min(E,2TQ)` as a global hypothesis would be invalid. -/
theorem wingOnlyRows (g : GraphRows p o μ) (m : Marking p o μ a)
    (pairPrice : ∀ i, (a.mark i).kind=.wing → o.price (a.mark i).j+o.price (a.mark i).l ≤ 1) :
    0 ≤ 2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*p.E+p.T*a.PQ o.deg ∧
    0 ≤ 2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*(2*p.T*p.Q)+p.T*a.PQ o.deg := by
  let e (i : I) := (a.mark i).kind.Q*(o.G p (a.mark i).j+o.G p (a.mark i).l)
  let pay (i : X) := o.v p i*o.r p i
  have sg := g.vertex.interior.signs
  have nPay (i : X) : 0 ≤ pay i := mul0 (reducedRange g.vertex i).1 (vertexPrices g.vertex i).1
  have wing {z : Mark X} (s : MarkLaws p o z) (hw : z.kind=.wing) :
      p.T*(2*p.F-z.Δ o.deg)-p.q*p.F*(o.G p z.j+o.G p z.l) ≤ 2*p.A*(pay z.j+pay z.l) := by
    have supp := s.support; rw [hw] at supp
    have x := vertexPrices g.vertex z.j
    have y := vertexPrices g.vertex z.l
    have yn := mul0 (Std.le_of_lt sg.1) y.1
    have hh := doubledPair (u := p.t-o.deg z.j) (l := p.t-o.deg z.l) (by have := supp.2.1; grind only)
      (mul0 (Std.le_of_lt sg.2.1) x.2.1) (show p.q*o.G p z.l ≤ p.T by grind only)
      x.2.2.1 y.2.2.1
    rw [show (p.t-o.deg z.j)+(p.t-o.deg z.l)=p.F by have := supp.1; dsimp [State.F]; grind only,
      show (p.t-o.deg z.l)-(p.t-o.deg z.j)=z.Δ o.deg by dsimp [Mark.Δ]; grind only] at hh
    have j := OrderedRing.mul_le_mul_of_nonneg_right (reducedRange g.vertex z.j).2.2 x.1
    have l := OrderedRing.mul_le_mul_of_nonneg_right (reducedRange g.vertex z.l).2.2 y.1
    exact Std.le_trans hh (scaleLe (OrderedAdd.add_le_add j l) (by grind only))
  have point (i : I) : p.T*(2*p.F*(a.mark i).kind.Q-(a.mark i).kind.Q*(a.mark i).Δ o.deg)
        -(p.q*p.F)*e i ≤ (2*p.A)*(a.mark i).kept pay := by
    have nn := mul0 (show 0 ≤ 2*p.A by grind only) (keptNonneg (z := a.mark i) nPay)
    dsimp [e]
    cases h : (a.mark i).kind <;> simp only [Kind.Q,Semiring.one_mul,Semiring.zero_mul] at *
    all_goals first | grind only | have hw := wing (m.tight i) h; simp only [Mark.kept,h] at *; grind only
  have lowerBound := a.ν.mono point
  simp only [a.ν.sub,a.ν.scale,wingMass m] at lowerBound
  have h₁ := a.ν.mono (f := e) (g := fun i => (a.mark i).kept (o.G p)) (fun i => by
    have t := keptNonneg (z := a.mark i) (fun j => (vertexPrices g.vertex j).2.1)
    dsimp [e]; cases h : (a.mark i).kind <;> simp only [h,Kind.Q,Mark.kept] at * <;> grind only)
  have h₂ := a.ν.mono (f := e) (g := fun i => (2*p.T)*(a.mark i).kind.Q) (fun i => by
    dsimp [e]; cases h : (a.mark i).kind <;> simp only [Kind.Q] <;>
      first | grind only | have := pricePairSum g.vertex (pairPrice i h); grind only)
  rw [a.ν.scale,wingMass m] at h₂
  have cost := scaleLe (keptReducedBudget g m) (show 0 ≤ 2*p.A by grind only)
  have coef := mul0 (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.1)
  have e₁ := scaleLe (Std.le_trans h₁ (keptExcessBudget g m)) coef
  have e₂ := scaleLe h₂ coef
  dsimp [Sample.kept,Sample.PQ,pay] at *; grind only

/-- C1339–1344 in source order. The only extra geometric bill is the
independently sourced 2998 integrated spread ceiling, used solely for C1342. -/
theorem sixUniversalRows (g : GraphRows p o μ) (m : Marking p o μ a)
    (pairPrice : ∀ i, (a.mark i).kind=.wing → o.price (a.mark i).j+o.price (a.mark i).l ≤ 1)
    (spread : a.PQ o.deg ≤ p.a*(p.s-p.α+p.w)-p.b*p.F) :
    0 ≤ 2*p.A*p.V+p.q*p.F*p.E-p.T*(p.F*(2*p.Q+p.w)-a.PQ o.deg) ∧
    0 ≤ p.A*p.V+p.F*(p.q*p.Eall-p.T*p.s) ∧
    0 ≤ p.A*p.V+p.q*p.M*p.E-p.T*(p.F*p.Q+p.M*p.w) ∧
    0 ≤ 2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w) ∧
    0 ≤ 2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*p.E+p.T*a.PQ o.deg ∧
    0 ≤ 2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*(2*p.T*p.Q)+p.T*a.PQ o.deg := by
  obtain ⟨l,u⟩ := reducedEndpoints g m
  have sg := g.vertex.interior.signs
  have flat := mul0 (mul0 sg.2.2.1 (Std.le_of_lt sg.2.2.2.1)) (flatMassNonneg a)
  have widen := scaleLe spread sg.2.2.1
  have eqn := congrArg (p.F * ·) (excessBalance p sg.2.1)
  refine ⟨by grind only,by grind only,C1341 g m,?_,wingOnlyRows g m pairPrice⟩
  dsimp [State.a,State.Q] at *; grind only

/-- An occupied top/bridge probe; its top need not be the noncheap test top.
Outside the bottom level the two rows have disjoint support. -/
structure Probe (p : State R) (o : Observables X R) (μ : Moment X R) (L : X → Bool) where
  h : X → R
  j : X → R
  fh : R
  fj : R
  spokeHi : fh ≤ 1 ∧ fj ≤ 1
  hDegree : μ.val h = p.D
  jDegree : μ.val j = p.t
  hPaid : μ.val (fun i => o.price i*h i) = p.D-p.c
  jPaid : μ.val (fun i => o.price i*j i) = p.t-p.c
  off : ∀ i, L i = false → h i+j i ≤ 1
  onL : ∀ i, L i = true → h i=fh ∧ j i=fj

structure BottomLevel (p : State R) (o : Observables X R) (μ : Moment X R)
    (L : X → Bool) : Prop where
  price : ∀ i, L i=true → o.price i=p.q
  mass : μ.val (fun i => if L i then o.price i else 0)=p.b

variable {L : X → Bool}

theorem probePayments (g : GraphRows p o μ) (b : BottomLevel p o μ L)
    (z : Probe p o μ L) :
    2*p.d*p.s ≤ p.A*p.g ∧ p.e ≤ p.b*(z.fh+z.fj-1) := by
  have zero (i : X) : (p.q-o.price i)*z.h i+(p.q-o.price i)*z.j i ≤ p.q-o.price i := by
    cases e : L i with
    | true => rw [b.price i e]; grind only
    | false =>
      have h := scaleLe (z.off i e) (show 0 ≤ p.q-o.price i by have := (g.vertex.price i).2; grind only)
      grind only
  have hz := μ.mono zero
  rw [μ.add,lambdaRow μ p o,lambdaRow μ p o,z.hDegree,z.jDegree,z.hPaid,z.jPaid,lambdaMass g] at hz
  have surplus (i : X) : o.price i*z.h i+o.price i*z.j i-o.price i ≤
      (z.fh+z.fj-1)*(if L i then o.price i else 0) := by
    cases e : L i with
    | true => obtain ⟨eq₁,eq₂⟩ := z.onL i e; rw [eq₁,eq₂]; simp only [ite_true]; grind only
    | false =>
      have h := scaleLe (z.off i e) (g.vertex.price i).1
      simp only [Bool.false_eq_true,ite_false,Semiring.mul_zero]; grind only
  have he := μ.mono surplus
  rw [μ.sub,μ.add,μ.scale,z.hPaid,z.jPaid,g.priceMass,b.mass] at he
  dsimp [State.N,State.D,State.t,State.c,State.β,State.A,State.e] at *; grind only

/-- Every closed lower bound on the probe overlaps transfers to the marked
mixed spokes. This is the infimum/marked-support input of 3028. No minimizing
occupied pair, and no positive edge between limiting slots, is requested. -/
def SpokeTransfer (p : State R) (o : Observables X R) (μ : Moment X R)
    (a : Sample I X R) (L : X → Bool) : Prop :=
  ∀ c : R, (∀ z : Probe p o μ L, c ≤ z.fh+z.fj-1) →
    ∀ i, (a.mark i).kind=.mixed → c ≤ o.bottom (a.mark i).i+o.bottom (a.mark i).j-1

theorem bottomCapacity (g : GraphRows p o μ) (m : Marking p o μ a)
    (b : BottomLevel p o μ L) (bp : 0 < p.b) (transfer : SpokeTransfer p o μ a L) :
    p.b+p.e ≤ p.m-p.c := by
  have cancel := cancelDiv p.e p.b bp
  have floor := transfer (p.e/p.b) (fun z => Std.not_lt.mp (fun h => by
    have ne := OrderedRing.mul_lt_mul_of_pos_right h bp
    have bound := (probePayments g b z).2; grind only))
  have pt (i : I) : (1+p.e/p.b)*(a.mark i).kind.b ≤ (a.mark i).total o.bottom := by
    have hi := (g.vertex.bottom (a.mark i).i).1
    have hj := (g.vertex.bottom (a.mark i).j).1
    have hl := (g.vertex.bottom (a.mark i).l).1
    cases e : (a.mark i).kind <;> simp only [Kind.b,Mark.total]
    · have h := floor i e; grind only
    all_goals grind only
  have h := a.ν.mono pt
  rw [a.ν.scale,m.mixed,m.marginal,g.bottomPaid] at h; grind only

/-- The off-bottom support restriction rules out every bridge hit by a top
missing `L`, as soon as its occupied top/bridge pair provides a probe. -/
theorem noncheapMissesBridge (g : GraphRows p o μ) (b : BottomLevel p o μ L)
    (bp : 0 < p.b) (ep : 0 < p.e) (miss : ∀ i, L i=true → o.top i=0)
    (occupied : ∀ i, o.bridge i → 0 < o.top i → ∃ z : Probe p o μ L, z.h=o.top) :
    ∀ i, o.bridge i → o.top i=0 := by
  have existsL : ∃ i, L i=true := by
    apply Classical.byContradiction; intro neg
    have none (i : X) : (if L i then o.price i else 0)=0 := by
      cases h : L i
      · rfl
      · exact False.elim (neg ⟨i,h⟩)
    have e := b.mass
    rw [funext none,μ.constVal] at e; grind only
  obtain ⟨l,hl⟩ := existsL
  intro i hi
  by_cases positive : 0 < o.top i
  · obtain ⟨z,eqn⟩ := occupied i hi positive
    have hz := (z.onL l hl).1
    rw [eqn,miss l hl] at hz
    have e := (probePayments g b z).2
    have sm := scaleLe (show z.fh+z.fj-1 ≤ 0 by have := z.spokeHi.2; grind only) (Std.le_of_lt bp)
    grind only
  · have := (g.vertex.top i).1; grind only

theorem noncheapTopBill (g : GraphRows p o μ) (m : Marking p o μ a)
    (mixedL : ∀ i, (a.mark i).kind=.mixed → L (a.mark i).l=true)
    (miss : ∀ i, L i=true → o.top i=0) (missJ : ∀ i, o.bridge i → o.top i=0) :
    p.α+p.b ≤ p.Q := by
  have point (i : I) : (a.mark i).total o.top ≤ 2*(a.mark i).kind.Q + (a.mark i).kind.w := by
    let z := a.mark i
    have s : MarkLaws p o z := m.tight i
    have supp := s.support
    change z.total o.top ≤ 2*z.kind.Q+z.kind.w
    cases h : z.kind with
    | mixed =>
      rw [h] at supp
      have hi := g.vertex.highMiss z.i (by rw [supp.1]; exact g.vertex.interior.tD)
      have hj := missJ z.j supp.2.1
      have hl := miss z.l (mixedL i h)
      simp only [Mark.total,hi,hj,hl,Kind.Q,Kind.w]; grind only
    | wing =>
      rw [h] at supp
      have t := s.tight; have id := p.identities.1
      have d : o.deg z.i=p.D := by dsimp [Mark.total] at t; have := supp.1; grind only
      have hi := g.vertex.highMiss z.i (by rw [d]; exact g.vertex.interior.tD)
      have j := (g.vertex.top z.j).2; have l := (g.vertex.top z.l).2
      simp only [Mark.total,hi,Kind.Q,Kind.w]; grind only
    | center =>
      rw [h] at supp
      obtain ⟨ci,_,ord,hj⟩ := supp
      have hit := single_of_cap s (by rw [ci]; exact g.vertex.interior.tD) hj (by grind only)
      have eqn := one_sum hit (g.vertex.top _).2 (g.vertex.top _).2 (g.vertex.top _).2
      dsimp [Mark.total,Kind.Q,Kind.w]; grind only
    | ordinary =>
      rw [h] at supp
      have hit := single_of_cap s supp.1 supp.2.1 supp.2.2
      have eqn := one_sum hit (g.vertex.top _).2 (g.vertex.top _).2 (g.vertex.top _).2
      dsimp [Mark.total,Kind.Q,Kind.w]; grind only
    | flat =>
      rw [h] at supp
      obtain ⟨⟨di,dj,dl⟩,ni,nj,nl⟩ := supp
      simp only [Mark.total,flatMiss g.vertex di ni,flatMiss g.vertex dj nj,flatMiss g.vertex dl nl,
        Kind.Q,Kind.w]; grind only
  have h := a.ν.mono point
  rw [m.marginal,g.topPaid,a.ν.add,a.ν.scale,wingMass m,m.neither] at h
  dsimp [State.α,State.Q] at *; grind only

/-- Exactly the nine unlifted fields of `Narrowing1033.Band8.Raw`. -/
structure Raw (p : State R) : Prop where
  halfS : p.w ≤ p.s/2
  bottom : 7*p.s ≤ 100*p.b
  K : 2*p.d*p.s ≤ p.A*p.g
  dt : p.g ≤ 2*p.x
  V0 : p.d*p.s ≤ p.N*p.x
  paid : p.e ≤ p.b
  gamma : 0 ≤ p.c-p.q*p.m
  capacity : p.b+p.e ≤ p.m-p.c
  noncheap : p.α+p.b ≤ p.Q

/-- `Q ≥ α+b` is the branch test in 3051, even when every top meets the
bottom. All eight other rows follow without choosing a bottom-missing top. -/
theorem rawAtNoncheapThreshold (g : GraphRows p o μ) (m : Marking p o μ a)
    (b : BottomLevel p o μ L) (probe : Probe p o μ L)
    (transfer : SpokeTransfer p o μ a L) (bp : 0 < p.b) (dlo : 35/1000 ≤ p.d)
    (ncheap : p.α+p.b ≤ p.Q) : Raw p := by
  have sg := g.vertex.interior.signs
  have ss : 0 ≤ p.s := by
    have e := a.ν.nonneg (f := fun _ => 1) (fun _ => by grind only)
    change 0 ≤ a.ν.mass at e
    rw [m.mass] at e; exact e
  have qcap := g.vertex.interior.half
  have posD : 0 ≤ p.d := by grind only
  have ds := mul0 posD ss
  have db := OrderedRing.mul_le_mul_of_nonneg_right dlo ss
  obtain ⟨K,e⟩ := probePayments g b probe
  have gnon : 0 ≤ p.g := Std.not_lt.mp fun h => by
    have h₁ := OrderedRing.mul_lt_mul_of_pos_left h sg.1; grind only
  have ag := OrderedRing.mul_le_mul_of_nonneg_right (show p.A ≤ 1/2 by dsimp [State.A]; grind only) gnon
  have dt := p.identities.2.2.1
  have paid : p.e ≤ p.b := by
    have e₁ := scaleLe (show probe.fh+probe.fj-1 ≤ 1 by have := probe.spokeHi; grind only)
      (Std.le_of_lt bp)
    grind only
  have capacity := bottomCapacity g m b bp transfer
  have Qp : 0 ≤ p.Q := by
    rw [← wingMass m]; apply a.ν.nonneg
    intro i; cases (a.mark i).kind <;> dsimp [Kind.Q] <;> grind only
  have v₀ := μ.nonneg (f := fun i => (p.q-o.price i)*(p.D-o.deg i)) (fun i =>
    mul0 (by have := (g.vertex.price i).2; grind only) (by have := (g.vertex.degree i).2; grind only))
  rw [rawDegreeMoment g] at v₀
  have gamma := μ.nonneg (f := fun i => pos (p.A-o.price i)) (fun i => by unfold pos; split <;> grind only)
  rw [bottomDeficitMoment g] at gamma
  refine ⟨?_,?_,K,?_,?_,paid,gamma,capacity,ncheap⟩
  · have alpha := p.identities.2.2.2
    dsimp [State.Q] at ncheap
    grind only
  · dsimp [State.e] at paid; grind only
  · grind only
  · exact (by dsimp [State.V₀] at v₀; grind only)

/-- A top missing the bottom is a sufficient geometric reason for the
noncheap threshold; it need not be the occupied probe used for the budgets. -/
theorem noncheapRaw (g : GraphRows p o μ) (m : Marking p o μ a)
    (b : BottomLevel p o μ L) (probe : Probe p o μ L)
    (transfer : SpokeTransfer p o μ a L) (bp : 0 < p.b) (dlo : 35/1000 ≤ p.d)
    (mixedL : ∀ i, (a.mark i).kind=.mixed → L (a.mark i).l=true)
    (miss : ∀ i, L i=true → o.top i=0)
    (occupied : ∀ i, o.bridge i → 0 < o.top i → ∃ z : Probe p o μ L, z.h=o.top) : Raw p := by
  have sp : 0 < p.s := by
    have pt (i : I) : ((a.mark i).kind.b : R) ≤ 1 := by
      cases (a.mark i).kind <;> dsimp [Kind.b] <;> grind only
    have h := a.ν.mono pt
    change a.ν.val _ ≤ a.ν.mass at h
    rw [m.mixed,m.mass] at h; grind only
  have dp := OrderedRing.mul_pos (show 0 < p.d by grind only) sp
  have K := (probePayments g b probe).1
  have sg := g.vertex.interior.signs
  have gnon : 0 ≤ p.g := Std.not_lt.mp fun h => by
    have z := OrderedRing.mul_lt_mul_of_pos_left h sg.1; grind only
  have ag := OrderedRing.mul_le_mul_of_nonneg_right
    (show p.A ≤ 1/2 by have := g.vertex.interior.half; dsimp [State.A]; grind only) gnon
  have ep : 0 < p.e := by dsimp [State.e]; grind only
  exact rawAtNoncheapThreshold g m b probe transfer bp dlo
    (noncheapTopBill g m mixedL miss (noncheapMissesBridge g b bp ep miss occupied))

/-- Evidence promised by a *variational selector*, not by an arbitrary step
kernel. S2 is the old-window price on this profile; S4 ranges over its cuts.
The inactive (`β ≤ 263/182`) branch does not need this evidence. -/
structure SelectionEvidence (β m D s u Q r w : R) (S2 S4 : Prop) : Prop where
  star : S2
  separation : m < β-m-D ∧ β-m-D ≤ D
  size : 0 < s ∧ s < 1/6
  paidBottom : 0 ≤ m-(1/2-β*s)
  saturation : β-m-D=D → S4
  masses : β-m-D < D → 0 < u ∧ 0 ≤ Q ∧ 0 ≤ r ∧ 0 ≤ w ∧ u+Q+r+w=s
  bottomPart : β-m-D < D → 0 < Q → r=0
  opposite : β-m-D < D → 0 < Q → r=0 → 1 < D+(β-m-D)

theorem SelectionEvidence.numeric {β m D s u Q r w : R} {S2 S4 : Prop}
    (e : SelectionEvidence β m D s u Q r w S2 S4) :
    2*m+D < β ∧ β ≤ m+2*D ∧ (0 < 3*s ∧ 3*s < 1/2) ∧ 1/2-β*s ≤ m := by
  have := e.separation; have := e.size; have := e.paidBottom; grind only

omit [Field R] [OrderedRing R] in
/-- The selected profile may have a *smaller*, nonrational score. `related`
keeps the original kernel and the chosen profile available to the leaves.
Only one witness is chosen, only on the offending rational root interval. -/
theorem variationalBridge {C : Type u} {P : Type v} (src : C → Rat) (score : P → R)
    (cut : Nat → Rat) (embed : Rat → R) (y₀ : R)
    (strict : ∀ {r s : Rat}, r < s → embed r < embed s)
    (rootLower : ∀ j, embed (cut j) ≤ y₀)
    (related : C → P → Prop) (Active Evidence Selected : P → Prop)
    (select : ∀ c j, src c < cut j → ∃ x, related c x ∧ score x ≤ embed (src c) ∧
      (Active x → Evidence x))
    (pack : ∀ x, Evidence x → Selected x)
    (exclude : ∀ c x, related c x → (Active x → Selected x) → score x < y₀ → False) :
    ¬ ∃ c j, src c < cut j := by
  rintro ⟨c,j,lt⟩
  obtain ⟨x,rel,cap,ev⟩ := select c j lt
  exact exclude c x rel (fun a => pack x (ev a))
    (Std.lt_of_le_of_lt cap (Std.lt_of_lt_of_le (strict lt) (rootLower j)))

/- The existing standalone files have no common import path. The following
   commands emit ordinary typed declarations *in the downstream module* after
   its imports. They do not read files or build modules. Each emitted theorem
   is checked and its transitive dependencies are printed there. -/

macro "leaf4_evidence(" x:term ")" : term => do
  let star := Lean.mkIdent `Erdos1033.MasterGlue.StarInputs
  let sat := Lean.mkIdent `Erdos1033.MasterGlue.Saturated
  `(SelectionEvidence ($x).β ($x).m ($x).D ($x).s ($x).u ($x).q_m ($x).r ($x).w
      ($star ($x).star ($x).m ($x).c ($x).s) (∀ k, ($x).globalCut k → $sat $x k))

/-- Emit `SelectionEvidence … → MasterGlue.Selected x` for the *actual* record. -/
macro "leaf4_link_selected " nm:ident : command => do
  let profile := Lean.mkIdent `Erdos1033.MasterGlue.Profile
  let selected := Lean.mkIdent `Erdos1033.MasterGlue.Selected
  let decl ← `(command| theorem $nm {F : Type} [Field F] [LE F] [LT F]
      [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] {x : $profile F}
      (e : leaf4_evidence(x)) : $selected x := by
    obtain ⟨first,last,mass,paid⟩ := e.numeric
    refine ⟨e.star, first, last, mass, paid, e.saturation, fun hi => e.masses hi.2, ?_, ?_⟩
    · intro hi qpos rpos
      rw [e.bottomPart hi.2 qpos] at rpos
      exact Std.lt_irrefl rpos
    · intro hi qpos zero
      have opp := e.opposite hi.2 qpos zero
      change 0 < x.D+(x.β-x.m-x.D)-1; grind only)
  let audit ← `(command| #print axioms $nm)
  pure ⟨Lean.mkNullNode #[decl,audit]⟩

/-- Emit the typed `FiniteBridge.NormalizedCandidate` to `MasterGlue` handoff.
`pack` is the name emitted by `leaf4_link_selected`, not an analytic premise. -/
macro "leaf4_link_variational " nm:ident " using " pack:ident : command => do
  let cand := Lean.mkIdent `Erdos1033.FiniteBridge.NormalizedCandidate
  let root := Lean.mkIdent `Erdos1033.FiniteBridge.rootBox
  let no := Lean.mkIdent `Erdos1033.FiniteBridge.ContinuousNormalizedContradiction
  let scalar := Lean.mkIdent `Erdos1033.FiniteBridge.scalar
  let mono := Lean.mkIdent `Erdos1033.FiniteBridge.scalar_lt
  let profile := Lean.mkIdent `Erdos1033.MasterGlue.Profile
  let active := Lean.mkIdent `Erdos1033.MasterGlue.Active
  let selected := Lean.mkIdent `Erdos1033.MasterGlue.Selected
  let refutes := Lean.mkIdent `Erdos1033.MasterGlue.Refutations
  let master := Lean.mkIdent `Erdos1033.MasterGlue.erdos1033_from_leaves
  let decl ← `(command| theorem $nm {F : Type} [Field F] [LE F] [LT F]
      [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] (y₀ : F)
      (rootLower : ∀ j, $scalar F ($root j).lo ≤ y₀)
      (rootUpper : y₀ ≤ 1463877226962/1000000000000)
      (related : $cand → $profile F → Prop)
      (select : ∀ (c : $cand) j, c.β < ($root j).lo →
        ∃ x : $profile F, related c x ∧ x.β ≤ $scalar F c.β ∧
          ($active x y₀ → leaf4_evidence(x)))
      (leaves : ∀ c x, related c x → x.β < y₀ → $refutes x y₀) : $no := by
    apply variationalBridge (fun c : $cand => c.β) (fun x : $profile F => x.β)
      (fun j => ($root j).lo) ($scalar F) y₀ (fun h => $mono h) rootLower related
      (fun x : $profile F => $active x y₀) (fun x : $profile F => leaf4_evidence(x))
      (fun x : $profile F => $selected x) select
      (fun _ e => $pack e)
    intro c x rel make below
    have impossible := $master (fun _ : Unit => x) y₀ (by grind only)
      (fun _ hx => make hx) (fun _ hx => leaves c x rel hx)
    exact impossible ⟨(),below⟩)
  let audit ← `(command| #print axioms $nm)
  pure ⟨Lean.mkNullNode #[decl,audit]⟩

/-- Convert `FiniteGraphMoments.FinGraph` to an actual normalized candidate.
The edge threshold is that of the *source* graph, not an extra assumption on
the converted one. The candidate is the upstream equal-cell thinning. -/
macro "leaf4_link_finite " conv:ident edges:ident norm:ident : command => do
  let fg := Lean.mkIdent `Erdos1033.FiniteGraphMoments.FinGraph
  let vsum := Lean.mkIdent `Erdos1033.FiniteGraphMoments.vsum
  let deg := Lean.mkIdent `Erdos1033.FiniteGraphMoments.FinGraph.deg
  let sg := Lean.mkIdent `Erdos1033.FiniteBridge.SimpleGraph
  let cand := Lean.mkIdent `Erdos1033.FiniteBridge.NormalizedCandidate
  let d ← `(command| def $conv {n : Nat} (G : $fg n) : $sg n := ⟨G.adj,G.symm,G.loopless⟩)
  let e ← `(command| theorem $edges {n : Nat} (G : $fg n) : ($conv G).edgeCount=G.edgeCount := by
    have sum (f : Fin n → Nat) : $vsum f = ((List.finRange n).map f).sum := by
      unfold $vsum
      generalize List.finRange n = xs
      induction xs with
      | nil => rfl
      | cons a xs ih => exact congrArg (f a + ·) ih
    have degree (i) : ($conv G).degree i=G.deg i := by
      rw [($conv G).degree_eq_sum]; unfold $deg
      rw [sum]; rfl
    have h := ($conv G).degree_sum
    have h' := G.handshake
    rw [($conv G).degreeSum_eq_sum, funext degree, ← sum] at h
    omega)
  let n ← `(command| def $norm {n : Nat} (G : $fg n) (h : n^2/4<G.edgeCount) : $cand :=
    ($conv G).normalized (by rw [($edges G)]; exact h))
  let ae ← `(command| #print axioms $edges)
  let an ← `(command| #print axioms $norm)
  pure ⟨Lean.mkNullNode #[d,e,ae,n,an]⟩

/-- Feed the nine bills directly to `Narrowing1033.Band8.Raw`. -/
macro "leaf4_link_raw " nm:ident : command => do
  let st := Lean.mkIdent `Narrowing1033.Band8.State
  let raw := Lean.mkIdent `Narrowing1033.Band8.Raw
  let decl ← `(command| theorem $nm {F : Type} [Field F] [LE F] [LT F]
      [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] {p : State F} (h : Raw p) :
      $raw (⟨p.d,p.s,p.q,p.g,p.x,p.b,p.w⟩ : $st F) := by
    refine ⟨h.halfS,h.bottom,h.K,h.dt,h.V0,h.paid,h.gamma,h.capacity,?_⟩
    change p.x+(3/2-p.d)*p.s-p.s+p.b ≤ p.s-p.w-p.b
    have last := h.noncheap
    dsimp [State.α,State.D,State.c,State.β,State.Q] at last; grind only)
  let audit ← `(command| #print axioms $nm)
  pure ⟨Lean.mkNullNode #[decl,audit]⟩

/-- Apply the independent *original*-box narrowing proof, as distinct from
the Farkas sample's published-box exclusion below. -/
macro "leaf4_link_original " nm:ident " using " conv:ident : command => do
  let st := Lean.mkIdent `Narrowing1033.Band8.State
  let orig := Lean.mkIdent `Narrowing1033.Band8.Original
  let excl := Lean.mkIdent `Narrowing1033.Band8.originalBoxExcluded
  let decl ← `(command| theorem $nm {F : Type} [Field F] [LE F] [LT F]
      [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] {p : State F} (h : Raw p) :
      ¬ $orig (⟨p.d,p.s,p.q,p.g,p.x,p.b,p.w⟩ : $st F) :=
    fun box => $excl ⟨_,box,$conv h⟩)
  let audit ← `(command| #print axioms $nm)
  pure ⟨Lean.mkNullNode #[decl,audit]⟩

/-- Convert the actual master context and top-score fields to the tighter
checker box on the *same* profile. -/
macro "leaf4_link_score " nm:ident : command => do
  let profile := Lean.mkIdent `Erdos1033.MasterGlue.Profile
  let ctx := Lean.mkIdent `Erdos1033.MasterGlue.MasterContext
  let score := Lean.mkIdent `Erdos1033.MasterGlue.TopScore
  let decl ← `(command| theorem $nm {F : Type} [Field F] [LE F] [LT F]
      [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] {x : $profile F} {y₀ : F}
      (c : $ctx x y₀) (h : $score x.β) (root : y₀ ≤ 1463877226962/1000000000000) :
      x.β < 14638773/10000000 ∧ x.β < 1463878/1000000 ∧
        361227/10000000 ≤ 3/2-x.β ∧ 3/2-x.β ≤ 394/10000 :=
    topScoreBox h.1 c.below root)
  let audit ← `(command| #print axioms $nm)
  pure ⟨Lean.mkNullNode #[decl,audit]⟩

/-- The master can live in a field containing the irrational root; its
coordinates are not rounded to rational numbers to apply a band test. -/
macro "leaf4_link_fieldstrip " nm:ident : command => do
  let profile := Lean.mkIdent `Erdos1033.MasterGlue.Profile
  let ctx := Lean.mkIdent `Erdos1033.MasterGlue.MasterContext
  let leaf := Lean.mkIdent `Erdos1033.MasterGlue.Leaf4
  let score := Lean.mkIdent `Erdos1033.MasterGlue.TopScore
  let refute := Lean.mkIdent `Erdos1033.MasterGlue.RefuteUpper
  let wide := Lean.mkIdent `Erdos1033.MasterGlue.WideMass
  let bridge := Lean.mkIdent `Erdos1033.MasterGlue.BridgeMass
  let closed := Lean.mkIdent `Erdos1033.MasterGlue.Closed
  let decl ← `(command| theorem $nm {F : Type} [Field F] [LE F] [LT F]
      [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] {x : $profile F} {y₀ : F}
      (bands : ∀ i : Band, $ctx x y₀ → $leaf x → $score x.β → InBand i x.s x.w → False) :
      $refute x y₀ ($wide x.s x.w) ∧ $refute x y₀ ($bridge x.s x.w) ∧
        $refute x y₀ ($closed (485/10000) x.w (495/10000)) := by
    refine ⟨?_,?_,?_⟩
    · intro c l t w
      exact bands .b0 c l t ⟨w.2.2.1,w.2.2.2,w.1⟩
    · intro c l t w
      obtain ⟨i,_,h⟩ := bridgeInPositiveBand (Std.le_of_lt l.floor) w.1
        (show x.w ≤ 495/10000 by have := w.2.2; grind only)
      exact bands i c l t h
    · intro c l t w
      have bound := extensionInBandEight (s := x.s)
        (by have := l.size.2; grind only) (show 475/10000 ≤ x.w by have := w.1; grind only) w.2
      exact bands .b8 c l t bound)
  let audit ← `(command| #print axioms $nm)
  pure ⟨Lean.mkNullNode #[decl,audit]⟩

/-- Specialize the ordered-field master handoff to the actual verifier band
type. The `.0485` split lies inside band eight. -/
macro "leaf4_link_strip " nm:ident " using " gen:ident : command => do
  let profile := Lean.mkIdent `Erdos1033.MasterGlue.Profile
  let ctx := Lean.mkIdent `Erdos1033.MasterGlue.MasterContext
  let leaf := Lean.mkIdent `Erdos1033.MasterGlue.Leaf4
  let score := Lean.mkIdent `Erdos1033.MasterGlue.TopScore
  let band := Lean.mkIdent `Erdos1033.Leaf4Cert.Strip.Band
  let inside := Lean.mkIdent `Erdos1033.Leaf4Cert.Strip.InBand
  let refute := Lean.mkIdent `Erdos1033.MasterGlue.RefuteUpper
  let wide := Lean.mkIdent `Erdos1033.MasterGlue.WideMass
  let bridge := Lean.mkIdent `Erdos1033.MasterGlue.BridgeMass
  let closed := Lean.mkIdent `Erdos1033.MasterGlue.Closed
  let decl ← `(command| theorem $nm {x : $profile Rat} {y₀ : Rat}
      (bands : ∀ i : $band, $ctx x y₀ → $leaf x → $score x.β → $inside i x.s x.w → False) :
      $refute x y₀ ($wide x.s x.w) ∧ $refute x y₀ ($bridge x.s x.w) ∧
        $refute x y₀ ($closed (485/10000) x.w (495/10000)) := by
    apply $gen
    intro i c l t h
    cases i <;> first | exact bands .b0 c l t h | exact bands .b1 c l t h
                      | exact bands .b2 c l t h | exact bands .b3 c l t h | exact bands .b4 c l t h
                      | exact bands .b5 c l t h | exact bands .b6 c l t h | exact bands .b7 c l t h
                      | exact bands .b8 c l t h)
  let audit ← `(command| #print axioms $nm)
  pure ⟨Lean.mkNullNode #[decl,audit]⟩

/-- Use the *physical* `p.w=p.s*p.W` from 3024. Only the small side of the
split uses its proof; the other side gives the actual unrestricted band. -/
macro "leaf4_link_forced " nm:ident : command => do
  let point := Lean.mkIdent `Erdos1033.SlotBounds.Point
  let dom := Lean.mkIdent `Erdos1033.SlotBounds.Numeric.Domain
  let box := Lean.mkIdent `Erdos1033.SlotBounds.Numeric.stripBox
  let rows := Lean.mkIdent `Erdos1033.SlotBounds.Numeric.StripRows
  let forced := Lean.mkIdent `Erdos1033.SlotBounds.Numeric.forcedInvariants3024
  let inside := Lean.mkIdent `Erdos1033.Leaf4Cert.Strip.InBand
  let decl ← `(command| theorem $nm {x : $point} (root : $dom x $box) (h : $rows x)
      (lo : x.s/100 ≤ x.w) (hi : x.w ≤ 495/10000) :
      (x.w ≤ 475/10000 ∧ x.Q < x.α ∧ 2*x.K < x.T*x.a/x.A ∧ 1/100 < x.T) ∨
        (475/10000 < x.w ∧ $inside .b8 x.s x.w) := by
    have high := (root 1).2.2
    change x.s*3000 ≤ (500 : Rat) at high
    exact routeForcedOrEight (by grind only) lo hi ($forced root h))
  let audit ← `(command| #print axioms $nm)
  pure ⟨Lean.mkNullNode #[decl,audit]⟩

/-- Physical variables in the original high/noncheap sample's *uncompressed*
column numbering, scaled once. Unlisted coordinates of this sparse source
are ignored; the four product values are genuine products. -/
def highGrid (p : State R) (j : Nat) : R := 100000000 * match j with
  | 0 => p.d | 1 => p.s | 2 => p.q | 3 => p.g | 4 => p.x | 5 => p.b | 6 => p.w
  | 11 => p.d*p.s | 12 => p.A | 13 => p.g*p.A | 15 => p.N | 16 => p.x*p.N
  | 20 => p.m | 21 => p.q*p.m | _ => 0

/-- Check the actual seven static and five facet records of the sparse Farkas
sample. The resulting box exclusion is explicitly for its *published* box. -/
macro "leaf4_link_farkas " rows:ident excl:ident : command => do
  let high := Lean.mkIdent `Erdos1033.Leaf4Cert.Band8.highNoncheap
  let scale := Lean.mkIdent `Erdos1033.Leaf4Cert.Band8.scale
  let src := Lean.mkIdent `Erdos1033.Leaf4Cert.SourceRow
  let sat := Lean.mkIdent `Erdos1033.Leaf4Cert.SourceSatisfied
  let satLin := Lean.mkIdent `Erdos1033.Leaf4Cert.Satisfies
  let dot := Lean.mkIdent `Erdos1033.Leaf4Cert.dot
  let feasible := Lean.mkIdent `Erdos1033.Leaf4Cert.SourceFeasible
  let box := Lean.mkIdent `Erdos1033.Leaf4Cert.InBox
  let check := Lean.mkIdent `Erdos1033.Leaf4Cert.checkFarkasCert
  let sound := Lean.mkIdent `Erdos1033.Leaf4Cert.checkFarkasCert_source_sound
  let margin := Lean.mkIdent `Erdos1033.Leaf4Cert.Band8.highNoncheap_margin
  let d ← `(command| theorem $rows {F : Type} [Field F] [LE F] [LT F]
      [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] {p : State F} (h : Raw p) :
      $feasible $scale ($high).source (highGrid p) := by
    obtain ⟨_,_,hk,_,_,hp,hg,_,hn⟩ := h
    have allRows (r : $src Nat) (hr : r ∈ ($high).records.map (fun x => x.2.2)) :
        $sat $scale (highGrid p) r := by
      simp only [$high:ident,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with w|w|w|w|w|w|w|w|w|w|w|w <;> subst r
      all_goals
        first | change $sat $scale (highGrid p) (.stated ⟨_,_⟩) | skip
        dsimp [$sat:ident,$satLin:ident,$dot:ident,$scale:ident,highGrid,State.A,State.N,State.m,State.α,State.D,
          State.e,State.c,State.β,State.Q] at * <;> grind only
    intro i r hr
    change ((($high).records.lookup i).map Prod.snd)=some r at hr
    obtain ⟨qr,lookup,eqn⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨left,right,split,_⟩ := List.lookup_eq_some_iff.mp lookup
    have mem : (i,qr) ∈ ($high).records := by rw [split]; simp
    exact allRows r (List.mem_map.mpr ⟨(i,qr),mem,eqn⟩))
  let e ← `(command| theorem $excl {F : Type} [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] {p : State F} (h : Raw p) :
    ¬ $box ($high).box (highGrid p) := by
    have ok : $check $scale ($high).box ($high).relaxation ($high).weights = true := by
      change (match ($high).margin with | some v => decide (0 < v) | none => false) = true
      rw [$margin:ident]; decide
    exact fun hb => ($sound (by decide +kernel : 0 < $scale) ok) ⟨highGrid p,hb,$rows h⟩)
  let ad ← `(command| #print axioms $rows)
  let ae ← `(command| #print axioms $excl)
  pure ⟨Lean.mkNullNode #[d,ad,e,ae]⟩


end Erdos1033.Leaf4RawBills
