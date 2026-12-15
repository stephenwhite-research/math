import NonStripLeafRefutations
import NonStripLeafRefutationsPart2
import Erdos1033.Leaf1AndLeaf2Core
import Erdos1033.RealRootWitness
import Erdos1033.EndToEndBridgeV3

/-! Same-profile deductions for the three outstanding non-strip mechanisms.
The A.3 argument uses the mean on the enlarged apex; a virtual wing need not
be realizable. The numerical score in the assembly is the actual septic root. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Erdos1033.NonStripPart3
open Lean.Grind MasterGlue NonStrip NonStripPart2
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

private theorem cancel {k a b : F} (hk : 0 < k) (h : k*a ≤ k*b) : a ≤ b := by
  apply Std.not_lt.mp; intro opp
  exact (Std.not_lt_of_ge h) (OrderedRing.mul_lt_mul_of_pos_left opp hk)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem unzero {a b : F} (ha : a ≠ 0) (h : a*b=0) : b=0 := by
  calc
    b = a⁻¹*(a*b) := by rw [← Semiring.mul_assoc,Field.inv_mul_cancel ha,Semiring.one_mul]
    _ = 0 := by rw [h,Semiring.mul_zero]

private theorem monoPow {a b : F} (ha : 0 ≤ a) (ab : a ≤ b) (n : Nat) :
    0 ≤ a^n ∧ a^n ≤ b^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; grind only
  | succ n ih =>
    simp only [Semiring.pow_succ]
    have t := OrderedRing.mul_le_mul_of_nonneg_left ab ih.1
    have v := OrderedRing.mul_le_mul_of_nonneg_right ih.2 (show 0 ≤ b by grind only)
    exact ⟨OrderedRing.mul_nonneg ih.1 ha,by grind only⟩

def quartic (z b : F) : F :=
  z^4-2*z^3+(4*b^2+16*b-7)*z^2+(-16*b^2+24*b-8)*z+4*(2*b-1)^2

private def uq (x : F) : F := x^6-30*x^5+333*x^4-544*x^3+820*x^2-112*x+4
private def vq (x : F) : F := -2*x^6+38*x^5-218*x^4-538*x^3+96*x^2-4*x
private def polyX (x : F) : F := 12*x^7-361*x^6+4126*x^5-2817*x^4+12892*x^3-2588*x^2+176*x-4
private def aq (x : F) : F := 2*x^2-20*x+1
private def cq (x : F) : F := -11*x^2-22*x+2
private def eqc (x : F) : F := 14*x^2-2*x
private def dx (x r : F) : F := 2*x^2*r-4*x^2-20*x*r-4*x+4*r^3-6*r^2+4*r

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem bezout1 (x : F) :
    aq x*(-vq x)^2+cq x*(-vq x)*uq x+eqc x*(uq x)^2 = -4*x^2*(aq x)^2*polyX x := by
  dsimp only [polyX,uq,vq,aq,cq,eqc]; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem bezout2 (x r : F) :
    aq x*(aq x*dx x r) = 2*(4*x^2*r+16*x^2-40*x*r+104*x+2*r-7)*
      (aq x*r^2+cq x*r+eqc x)+8*(r*uq x+vq x) := by
  dsimp only [uq,vq,aq,cq,eqc,dx]; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem criticalAlg {x r : F} (pp : polyX x=0) (rr : r*uq x= -vq x)
    (un : uq x ≠ 0) (an : aq x ≠ 0) :
    aq x*r^2+cq x*r+eqc x=0 ∧ dx x r=0 := by
  have quad : aq x*r^2+cq x*r+eqc x=0 := by
    apply unzero (a := uq x) un; apply unzero (a := uq x) un
    calc
      uq x*(uq x*(aq x*r^2+cq x*r+eqc x)) =
          aq x*(r*uq x)^2+cq x*(r*uq x)*uq x+eqc x*(uq x)^2 := by grind only
      _ = aq x*(-vq x)^2+cq x*(-vq x)*uq x+eqc x*(uq x)^2 := by rw [rr]
      _ = 0 := by rw [bezout1,pp,Semiring.mul_zero]
  refine ⟨quad,?_⟩
  apply unzero (a := aq x) an; apply unzero (a := aq x) an
  rw [bezout2,quad,rr]; grind only

private theorem divisionId (y r : F) : quartic r (y-1) =
    (r/4-1/8)*dx (3-2*y) r+(aq (3-2*y)*r^2+cq (3-2*y)*r+eqc (3-2*y))/4 := by
  dsimp only [quartic,dx,aq,cq,eqc]; grind only

private theorem doubleFactor {r b : F} (n0 : quartic r b=0)
    (df : 4*r^3-6*r^2+2*(4*b^2+16*b-7)*r+(-16*b^2+24*b-8)=0) (w : F) :
    quartic w b = (w-r)^2*(w^2+(2*r-2)*w+(4*b^2+16*b-7+3*r^2-4*r)) := by
  have h := congrArg (fun k : F => (w-r)*k) df
  dsimp only [quartic] at n0 ⊢; grind only

private theorem subBounds {x : F}
    (lo : 72245546076/1000000000000 ≤ x) (hi : x ≤ 72245546078/1000000000000) :
    -7697/1000000 ≤ uq x ∧ uq x ≤ -7695/1000000 ∧
    3348/1000000 ≤ vq x ∧ vq x ≤ 3350/1000000 ∧ x^2 ≤ 1/100 := by
  have l := monoPow (show (0:F) ≤ 72245546076/1000000000000 by grind only) lo
  have h := monoPow (show 0 ≤ x by grind only) hi
  have := (l 2).2; have := (l 3).2; have := (l 4).2; have := (l 5).2; have := (l 6).2
  have := (h 2).2; have := (h 3).2; have := (h 4).2; have := (h 5).2; have := (h 6).2
  dsimp only [uq,vq]; grind only

/-- The double root is constructed by a linear polynomial remainder. This
avoids assuming that a zero resultant has its common root in the right box. -/
theorem sharpQuartic {y z : F} (root : P y=0)
    (lo : 1463877226961/1000000000000 ≤ y) (hi : y ≤ 1463877226962/1000000000000)
    (zl : 1/8 ≤ z) (zh : z ≤ 1) : quartic z (y-1) ≤ 0 := by
  let x := 3-2*y
  let u := uq x
  let v := vq x
  let r := -v/u
  have xl : 72245546076/1000000000000 ≤ x := by dsimp [x]; grind only
  have xh : x ≤ 72245546078/1000000000000 := by dsimp [x]; grind only
  obtain ⟨ul,uh,vl,vh,x2⟩ := subBounds xl xh
  change _ ≤ u at ul; change u ≤ _ at uh; change _ ≤ v at vl; change v ≤ _ at vh
  have un : u ≠ 0 := by grind only
  have an : aq x ≠ 0 := by dsimp only [aq]; grind only
  have rr : r*u = -v := by
    dsimp only [r]; rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel un,Semiring.mul_one]
  have rl : 43/100 < r := by
    apply Std.not_le.mp; intro h
    have := OrderedRing.mul_le_mul_of_nonpos_right h (show u ≤ 0 by grind only)
    grind only
  have rh : r < 11/25 := by
    apply Std.not_le.mp; intro h
    have := OrderedRing.mul_le_mul_of_nonpos_right h (show u ≤ 0 by grind only)
    grind only
  have pp : polyX x=0 := by
    have id : polyX x = -4*P y := by dsimp only [polyX,x,P]; grind only
    rw [id,root]; grind only
  obtain ⟨quad,dr⟩ := criticalAlg pp rr un an
  clear pp rr an un ul uh vl vh lo hi root
  let b := y-1
  have n0 : quartic r b=0 := by
    change quartic r (y-1)=0
    rw [divisionId]; change (r/4-1/8)*dx x r+(aq x*r^2+cq x*r+eqc x)/4=0
    rw [dr,quad]; grind only
  let t := 4*b^2+16*b-7+3*r^2-4*r
  have df : 4*r^3-6*r^2+2*(4*b^2+16*b-7)*r+(-16*b^2+24*b-8)=0 := by
    dsimp only [dx,x] at dr; dsimp only [b]; grind only
  have ident (w : F) : quartic w b = (w-r)^2*(w^2+(2*r-2)*w+t) := by
    exact doubleFactor n0 df w
  have const : r^2*t=4*x^2 := by
    have := ident 0; dsimp only [quartic,b,x] at this ⊢; grind only
  have r2 := (monoPow (show (0:F) ≤ 43/100 by grind only) (Std.le_of_lt rl) 2).2
  have xsmall := (monoPow (show 0 ≤ x by grind only) (show x ≤ 723/10000 by grind only) 2).2
  have th : t ≤ 57/500 := by
    apply Std.not_lt.mp; intro ht
    have := OrderedRing.mul_lt_mul_of_pos_left ht (show 0 < r^2 by grind only)
    grind only
  have chord := OrderedRing.mul_nonneg (show 0 ≤ z-1/8 by grind only) (show 0 ≤ 1-z by grind only)
  have upper := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt rh) (show 0 ≤ z by grind only)
  have neg : z^2+(2*r-2)*z+t ≤ 0 := by grind only
  rw [ident]
  have := OrderedRing.mul_le_mul_of_nonneg_left neg (OrderedRing.sq_nonneg (a := z-r))
  grind only

def envelope (z b t c : F) : F :=
  (1-b)*b+(3+b*z)*t-(3+z)*t^2+((2+3*z-z^2)*t-(2+z)*(1-b))*c-4*z*c^2

private theorem largeSpoke {b z t c : F} (zl : 1/8 ≤ z) (zh : z ≤ 1)
    (n : quartic z b ≤ 0) : envelope z b t c ≤ 1 := by
  let a := 2+3*z-z^2
  let d := 16*z*(3+z)-a^2
  have zz := (monoPow (show 0 ≤ z by grind only) zh 3).1
  have := OrderedRing.mul_nonneg zz (show 0 ≤ 6-z by grind only)
  have := OrderedRing.sq_nonneg (a := z)
  have dp : 0 < d := by dsimp only [d,a]; grind only
  let l := 2*(3+z)*t-a*c-(3+b*z)
  let k := d*c-(a*(3+b*z)-2*(3+z)*(2+z)*(1-b))
  have eqn : 4*(3+z)*(d*(1-envelope z b t c)+quartic z b)=d*l^2+k^2 := by
    dsimp only [quartic,envelope,d,a,l,k]; grind only
  have := OrderedRing.mul_nonneg (Std.le_of_lt dp) (OrderedRing.sq_nonneg (a := l))
  have := OrderedRing.sq_nonneg (a := k)
  apply Std.not_lt.mp; intro high
  have h := OrderedRing.mul_pos dp (show 0 < envelope z b t c-1 by grind only)
  have := OrderedRing.mul_pos (show 0 < 4*(3+z) by grind only)
    (show 0 < -(d*(1-envelope z b t c)+quartic z b) by grind only)
  grind only

/-- For the physical enlarged apex, `D' ≥ t` gives `2t ≤ 1+θc`.
This one extra inequality covers small spokes, even dense virtual wings. -/
theorem smallSpoke {z t c : F} (zn : 0 ≤ z) (zh : z ≤ 1/8)
    (tn : 0 ≤ t) (cn : 0 ≤ c) (top : 2*t ≤ 1+z*c) :
    envelope z (58/125) t c < 1 := by
  let a := 2+3*z-z^2
  let b : F := 58/125
  have aa := OrderedRing.mul_nonneg zn (show 0 ≤ 3-z by grind only)
  have sqz := OrderedRing.sq_nonneg (a := z)
  have an : 0 ≤ a := by dsimp [a]; grind only
  have ah : a ≤ 19/8 := by dsimp [a]; grind only
  have cc := OrderedRing.sq_nonneg (a := c)
  have zc := OrderedRing.mul_nonneg zn cc
  have hc := OrderedRing.mul_le_mul_of_nonneg_right top (OrderedRing.mul_nonneg an cn)
  have ac := OrderedRing.mul_le_mul_of_nonneg_right ah zc
  have co : a*(t-1/2)*c ≤ (19/16)*z*c^2 := by grind only
  have c1 := OrderedRing.mul_nonneg (show 0 ≤ 1/8-z by grind only)
    (show 0 ≤ b+1/6-(1/8+z)/2 by dsimp [b]; grind only)
  have cf : 2*b-1+(1/2+b)*z-z^2/2 ≤ z/3 := by dsimp [b] at c1 ⊢; grind only
  have cq := OrderedRing.mul_le_mul_of_nonneg_right cf cn
  have hh := OrderedRing.sq_nonneg (a := t-1/2)
  have price : z*t*(b-t) ≤ 3*(t-1/2)^2 := by
    by_cases h : b ≤ t
    · have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg zn tn) (show 0 ≤ t-b by grind only)
      grind only
    · have zt := OrderedRing.mul_le_mul_of_nonneg_right zh tn
      have lower := OrderedRing.mul_nonneg (show 0 ≤ 3*(1/2-t)-z*t by dsimp [b] at h; grind only)
        (show 0 ≤ b-t by grind only)
      have := OrderedRing.mul_nonneg (show 0 ≤ 1/2-t by dsimp [b] at h; grind only)
        (show 0 ≤ 1/2-b by dsimp [b]; grind only)
      grind only
  have sq := OrderedRing.sq_nonneg (a := 84*c-5)
  have f := OrderedRing.mul_le_mul_of_nonneg_left
    (show c/3-(14/5)*c^2 ≤ 5/504 by grind only) zn
  dsimp only [a,b,envelope] at co cq price ⊢; grind only

private theorem increasingScore {z b B t c : F} (zn : 0 ≤ z) (tn : 0 ≤ t) (cn : 0 ≤ c)
    (lt : b < B) (hi : B < 1/2) : envelope z b t c < envelope z B t c := by
  have := OrderedRing.mul_nonneg zn tn
  have := OrderedRing.mul_nonneg (show 0 ≤ 2+z by grind only) cn
  have := OrderedRing.mul_pos (show 0 < B-b by grind only)
    (show 0 < 1-B-b+z*t+(2+z)*c by grind only)
  dsimp only [envelope]; grind only

private theorem singleCore {z t c j σ : F} (cp : 0 < c) (ap : 0 < t-c) (jn : 0 ≤ j)
    (score : σ=2-t-j+z*t)
    (edge : 1 ≤ 4*t*(1-t)+4*z*c*(t-c)-4*c*j) : 183/125 < σ := by
  let k := c*(t-c)
  have kp : 0 < k := OrderedRing.mul_pos cp ap
  have tp : 0 < t := by grind only
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left edge (Std.le_of_lt tp)
  have cj := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := c)) jn
  have budget : t*(2*t-1)^2 ≤ 4*k*(t*z-j) := by dsimp [k]; grind only
  have positive := OrderedRing.mul_nonneg (Std.le_of_lt tp) (OrderedRing.sq_nonneg (a := 2*t-1))
  have diff : 0 ≤ t*z-j := by
    apply Std.not_lt.mp; intro o
    have := OrderedRing.mul_pos kp (show 0 < j-t*z by grind only); grind only
  have sq := OrderedRing.sq_nonneg (a := t-2*c)
  have upper := OrderedRing.mul_le_mul_of_nonneg_right (show 4*k ≤ t^2 by dsimp [k]; grind only) diff
  have core := cancel tp (a := (2*t-1)^2) (b := t*(t*z-j)) (by grind only)
  have rs := OrderedRing.sq_nonneg (a := 750*t-433)
  apply Std.not_le.mp; intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_left bad (Std.le_of_lt tp)
  have := congrArg (t * ·) score
  grind only

/-- Physical A.3 comparison at the septic root. A zero internal degree
requires only the core score. For positive internal degree the two virtual
scores agree; no restriction `T ≤ j` is made. -/
theorem virtualScore {y z t c j T σ : F} (root : P y=0)
    (lo : 1463877226961/1000000000000 ≤ y) (hi : y ≤ 1463877226962/1000000000000)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (cp : 0 < c) (ap : 0 < t-c) (jn : 0 ≤ j)
    (mean : 2*t ≤ 1+z*c) (score : σ=2-t-j+z*t)
    (wing : T=0 ∨ T=σ-1-t+(2-z)*c)
    (edge : 1 ≤ 4*t*(1-t)+4*z*c*(t-c)-4*c*j+T*j) : y ≤ σ := by
  rcases wing with zero | two
  · rw [zero] at edge
    have h := singleCore cp ap jn score (by grind only)
    grind only
  · have j0 : j=1-(σ-1)-(1-z)*t := by grind only
    rw [two,j0] at edge
    have one : 1 ≤ envelope z (σ-1) t c := by dsimp [envelope]; grind only
    apply Std.not_lt.mp; intro low
    by_cases small : z ≤ 1/8
    · have h := smallSpoke z0 small (show 0 ≤ t by grind only) (Std.le_of_lt cp) mean
      have up := increasingScore (b := σ-1) (B := 58/125) (t := t) (c := c) z0
        (by grind only) (Std.le_of_lt cp) (by grind only) (by grind only)
      grind only
    · have sl : 1/8 ≤ z := by grind only
      have h := largeSpoke (t := t) (c := c) sl z1 (sharpQuartic root lo hi sl z1)
      have up := increasingScore (b := σ-1) (B := y-1) (t := t) (c := c) z0
        (by grind only) (Std.le_of_lt cp) (by grind only) (by grind only)
      grind only

/-- A.2 before shortening the bottom. `k` is a fraction, so its physical
internal degree is `k*(t-a)`. All quantities are independent of the target. -/
def ApexRows (m t a D' ℓ z k : F) : Prop :=
  let v := t-a
  0 < a ∧ 0 < v ∧ v ≤ ℓ ∧ 0 < z ∧ z ≤ 1 ∧ z*v=D'+t-1 ∧ 0 ≤ k ∧ k ≤ 1 ∧
    ((k=0 ∧ m+t ≤ 2*a) ∨ 2*k*v=m+t-2*a) ∧
    1/2 ≤ 2*a*D'+k*v*(1-a-ℓ)+(2-k)*(ℓ*(m-a)+a*(1-a-D'))

private theorem shortenBottom {m t a D' ℓ z k : F} (rows : ApexRows m t a D' ℓ z k) :
    1/2 ≤ 2*a*D'+k*(t-a)*(1-t)+(2-k)*(t-a)*(m-a*z) := by
  obtain ⟨_,vp,vl,_,_,angle,kn,kh,kind,count⟩ := rows
  let v := t-a
  have slope : (2-k)*(m-a)-k*v ≤ 0 := by
    rcases kind with ⟨zero,mp⟩ | middle
    · rw [zero]; grind only
    · have sub : m-a = (2*k-1)*v := by dsimp only [v]; grind only
      rw [sub]
      have := OrderedRing.mul_nonneg (Std.le_of_lt vp) (OrderedRing.sq_nonneg (a := 1-k))
      dsimp only [v] at *; grind only
  have cut := OrderedRing.mul_nonneg (show 0 ≤ ℓ-v by dsimp only [v]; grind only)
    (show 0 ≤ -((2-k)*(m-a)-k*v) by grind only)
  have ed : D' = 1-t+z*v := by dsimp only [v]; grind only
  rw [ed] at count ⊢
  dsimp only [v] at *; grind only

def ind (x : Profile F) (H : x.star.V → Bool) (i : x.star.V) : F :=
  if H i then 1 else 0
def degOn (x : Profile F) (H : x.star.V → Bool) (i : x.star.V) : F :=
  if H i then x.degree i else 0

/-- Measured version of the 3011 enlarged-apex count. `D'` is fixed by
the integral, not freely chosen and not replaced by the top degree. -/
def EnlargedApex (x : Profile F) : Prop :=
  MarkedToLP.PositiveMean x ∧ ∃ (H : x.star.V → Bool) (D' ℓ z k : F),
    x.measurableCut H ∧ x.star.μ.integrable (ind x H) ∧ x.star.μ.integrable (degOn x H) ∧
    (∀ i, x.star.μ.typical i → H i=true → x.t ≤ x.degree i ∧ x.degree i ≤ x.D) ∧
    let a := x.star.μ.val (ind x H)
    a*D'=x.star.μ.val (degOn x H) ∧ ApexRows x.m x.t a D' ℓ z k

private theorem avgBounds {x : Profile F} {H : x.star.V → Bool} {D' : F}
    (pos : MarkedToLP.PositiveMean x) (im : x.star.μ.integrable (ind x H))
    (ig : x.star.μ.integrable (degOn x H))
    (p : ∀ i, x.star.μ.typical i → H i=true → x.t ≤ x.degree i ∧ x.degree i ≤ x.D)
    (ap : 0 < x.star.μ.val (ind x H))
    (mean : x.star.μ.val (ind x H)*D'=x.star.μ.val (degOn x H)) : x.t ≤ D' ∧ D' ≤ x.D := by
  have lin (k : F) := x.star.μ.affine (h := fun i => k*ind x H i) k 0 0 im im
    (fun _ _ => by grind only)
  have lower := pos _ _ (lin x.t).1 ig (fun i typ => by
    cases h : H i <;> simp only [ind,degOn,h,Bool.false_eq_true,ite_false,ite_true,Semiring.mul_zero,
      Semiring.mul_one,Std.le_refl]
    exact (p i typ h).1)
  have upper := pos _ _ ig (lin x.D).1 (fun i typ => by
    cases h : H i <;> simp only [ind,degOn,h,Bool.false_eq_true,ite_false,ite_true,Semiring.mul_zero,
      Semiring.mul_one,Std.le_refl]
    exact (p i typ h).2)
  have := (lin x.t).2; have := (lin x.D).2
  exact ⟨cancel ap (by grind only),cancel ap (by grind only)⟩

/-- Both bridge signs follow from the same unshortened count. In the
positive case the full sharp lower bound is proved, not taken as an input. -/
theorem tinyFromApex {x : Profile F} {y : F} (root : P y=0)
    (lo : 1463877226961/1000000000000 ≤ y) (hi : y ≤ 1463877226962/1000000000000)
    (ctx : MasterContext x y) (data : EnlargedApex x) : TinyExit x y := by
  obtain ⟨pos,H,D',ℓ,z,k,meas,im,ig,limits,mean,rows⟩ := data
  let a := x.star.μ.val (ind x H)
  let v := x.t-a
  let b := x.m-a*z
  let j := 1-x.t-b
  let σ := D'+x.t+x.m
  have short := shortenBottom rows
  obtain ⟨ap,vp,lv,zp,zh,angle,kn,kh,kind,_⟩ := rows
  change 0 < a at ap; change 0 < v at vp; change z*v=D'+x.t-1 at angle
  change ((k=0 ∧ x.m+x.t ≤ 2*a) ∨ 2*k*v=x.m+x.t-2*a) at kind
  change 1/2 ≤ 2*a*D'+k*v*(1-x.t)+(2-k)*v*b at short
  have ⟨td,dd⟩ := avgBounds pos im ig limits ap mean
  have ed : D'=1-x.t+z*v := by grind only
  have prod := OrderedRing.mul_pos zp vp
  have zv := OrderedRing.mul_le_mul_of_nonneg_right zh (Std.le_of_lt vp)
  have dp : 0 < D' := by grind only
  by_cases sign : b ≤ 0
  · left
    have neg := OrderedRing.mul_le_mul_of_nonneg_left sign
      (OrderedRing.mul_nonneg (show 0 ≤ 2-k by grind only) (Std.le_of_lt vp))
    have cut := OrderedRing.mul_le_mul_of_nonneg_left (show 1-x.t ≤ D' by grind only)
      (OrderedRing.mul_nonneg kn (Std.le_of_lt vp))
    refine ⟨a,D',k*v,dp,dd,by dsimp [v] at vp; grind only,td,by dsimp [v] at angle zv; grind only,
      by grind only,?_⟩
    rcases kind with ⟨zero,_⟩ | eqn
    · left; rw [zero,Semiring.zero_mul]
    · right; grind only
  · right
    have xa := ctx.masterHi
    have jn : 0 ≤ j := by
      have := OrderedRing.mul_pos ap zp
      dsimp only [j,b,Profile.t] at td ed xa ⊢; grind only
    have σeq : σ=2-x.t-j+z*x.t := by dsimp only [σ,j,b,v] at angle ⊢; grind only
    have core : 1 ≤ 4*x.t*(1-x.t)+4*z*v*(x.t-v)-4*v*j+(2*k*v)*j := by
      rw [ed] at short
      dsimp only [j,b,v] at short ⊢; grind only
    have wing : 2*k*v=0 ∨ 2*k*v=σ-1-x.t+(2-z)*v := by
      rcases kind with ⟨zero,_⟩ | eqn
      · left; rw [zero]; grind only
      · right; dsimp only [σ,v] at angle eqn ⊢; grind only
    have comp := virtualScore root lo hi (Std.le_of_lt zp) zh vp
      (show 0 < x.t-v by dsimp [v]; grind only) jn (by grind only) σeq wing core
    refine ⟨pos,H,meas,im,ig,fun i h H' => (limits i h H').2,ap,?_⟩
    have pay := OrderedRing.mul_le_mul_of_nonneg_left comp (Std.le_of_lt ap)
    change y*a ≤ x.star.μ.val (degOn x H)+(x.t+x.m)*a
    change a*D'=x.star.μ.val (degOn x H) at mean
    dsimp only [σ] at pay; grind only

namespace Shore
open SlotBounds.Check NonStrip.SlotField
attribute [local instance] Ring.intCast Semiring.natCast

private def pair {n} (p : Poly n) (k : Nat) : Poly (n+2) :=
  let Z : Poly n := .c 0
  let zero : Poly (n+1) := .c 0
  match k with
  | 0 => .x (.x (mul 6 p) Z Z) zero zero
  | 1 => .x (.x Z (mul 3 p) Z) (.x (mul 3 p) Z Z) zero
  | 2 => .x (.x Z Z p) (.x Z (mul 4 p) Z) (.x p Z Z)
  | 3 => .x zero (.x Z Z (mul 3 p)) (.x Z (mul 3 p) Z)
  | _ => .x zero zero (.x Z Z (mul 6 p))

private def pow4 (x : F) : Nat → F
  | 0 => 1 | 1 => x | 2 => x^2 | 3 => x^3 | _ => x^4

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem scaled (w : Nat → F) {n} (p : Poly n) (k : Int) :
    value w (mul k p) = (k:F)*value w p := by
  induction p <;> simp_all only [mul,value,Ring.intCast_mul] <;> grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem summed (w : Nat → F) {n} (p q : Poly n) :
    value w (add p q)=value w p+value w q := by
  induction n with
  | zero => cases p; cases q; simp only [add,value,Ring.intCast_add]
  | succ n ih => cases p <;> cases q <;> simp only [add,value,ih,Ring.intCast_add] <;> grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem paired {n} (w : Nat → F) (p : Poly n) (k : Nat) (eq : w (n+1)=w n) :
    value w (pair p k)=6*pow4 (w n) k*value w p := by
  rcases k with _ | (_ | (_ | (_ | k))) <;> simp only [pair,pow4,value,scaled,eq] <;> grind only

private def project : Nat → Nat
  | 0 | 1 => 0 | 2 | 3 => 1 | 4 | 5 => 2 | 6 => 3 | _ => 4
private def term (a : Nat × Int) : Poly 7 :=
  let k := a.1
  let p := pair (pair (pair (.c (n := 0) a.2) (k%5)) (k/5%5)) (k/25%5)
  match k/125 with
  | 0 => .x p (.c 0) (.c 0) | 1 => .x (.c 0) p (.c 0) | _ => .x (.c 0) (.c 0) p
private def form : List (Nat × Int) → Poly 7
  | [] => .c 0 | a::t => add (term a) (form t)

private def termSum (v : Nat → F) : List (Nat × Int) → F
  | [] => 0
  | (n,k)::t => (k:F)*pow4 (v 0) (n%5)*pow4 (v 1) (n/5%5)*pow4 (v 2) (n/25%5)*
        (match n/125 with | 0 => 1 | 1 => v 3 | _ => (v 3)^2)+termSum v t

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem formValue (v : Nat → F) (p : List (Nat × Int)) :
    value (v ∘ project) (form p)=216*termSum v p := by
  induction p with
  | nil => simp only [form,value,termSum,Ring.intCast_zero,Semiring.mul_zero]
  | cons a t ih =>
    obtain ⟨i,k⟩ := a
    rw [form,summed,ih]
    simp only [termSum,term]
    have p0 := paired (n := 0) (v ∘ project) (.c k) (i%5) (by rfl)
    have p2 := paired (n := 2) (v ∘ project) (pair (.c k) (i%5)) (i/5%5) (by rfl)
    have p4 := paired (n := 4) (v ∘ project) (pair (pair (.c k) (i%5)) (i/5%5)) (i/25%5) (by rfl)
    rcases i/125 with _ | (_ | j) <;>
      simp only [value,p4,p2,p0,Function.comp_apply,project] <;> grind only

private def base : List (List (Nat × Int)) := [
  [(6,6),(5,-6),(0,1)],
  [(6,3),(1,2),(5,-3),(0,-1)],
  [(31,2),(6,3),(26,2),(1,-1),(30,2),(5,-3),(0,1)],
  [(31,1),(6,-3),(26,-1),(1,1),(30,-2),(5,3),(0,-1)],
  [(31,-2),(6,-1),(30,-3),(5,1),(25,-1)],
  [(37,4),(32,4),(7,-2),(2,1),(36,2),(11,-3),(31,-2),(6,3),(1,-1),(35,-2),(10,3),(5,-1)],
  [(61,4),(36,2),(156,-4),(131,-2),(35,-2),(155,-6),(130,2),(150,-2)],
  [(31,4),(6,-3),(126,-4),(1,1),(30,-2),(5,3),(125,2),(0,-1)],
  [(7,-8),(127,-8),(31,-2),(6,15),(26,-2),(126,8),(1,-1),(30,-2),(5,-7),(125,-2),(0,1)],
  [(30,-2),(125,1)],
  [(32,-2),(7,-5),(27,-2),(127,-4),(2,-1),(31,-2),(6,9),(126,2),(1,1),(5,-4)]]

private def first : List (Nat × Int) :=
  [(69,-8),(44,-48),(89,-16),(189,-8),(64,-32),(164,-12),(39,28),(139,18),(84,-16),(59,16),(159,16),(34,-4),(134,-12),(179,8),(154,-8),(129,2),(93,-40),(68,-56),(43,174),(88,-40),(188,-8),(63,112),(163,12),(38,-106),(138,-72),(83,16),(183,-8),(58,-40),(158,-56),(33,16),(133,48),(178,-16),(153,24),(128,-8),(67,152),(42,-240),(87,48),(187,-8),(62,-144),(162,-24),(37,152),(137,108),(82,-8),(182,-16),(57,36),(157,72),(32,-24),(132,-72),(177,8),(152,-24),(127,12),(91,24),(66,-136),(41,150),(86,-24),(61,80),(161,48),(36,-98),(136,-72),(181,16),(56,-12),(156,-40),(31,16),(131,48),(151,8),(126,-8),(90,-16),(65,48),(40,-36),(185,8),(60,-16),(160,-24),(35,24),(135,18),(155,8),(30,-4),(130,-12),(125,2)]
private def firstJ : List (Nat × Int) :=
  [(94,36),(69,10),(44,-48),(89,8),(189,-14),(64,-20),(164,-27),(39,28),(139,18),(84,-12),(184,-8),(59,18),(284,-12),(159,8),(34,-4),(134,-12),(179,6),(279,-4),(154,-9),(129,2),(93,-112),(68,-92),(43,174),(88,-88),(188,-14),(63,94),(163,39),(38,-106),(138,-72),(83,8),(183,-10),(58,-42),(283,6),(158,-44),(33,16),(133,48),(178,-16),(278,2),(153,25),(128,-8),(92,36),(67,170),(42,-240),(87,72),(187,-8),(62,-138),(162,-36),(37,152),(137,108),(82,-4),(182,-16),(57,36),(157,68),(32,-24),(132,-72),(177,8),(152,-24),(127,12),(91,24),(66,-136),(41,150),(86,-24),(61,80),(161,48),(36,-98),(136,-72),(181,16),(56,-12),(156,-40),(31,16),(131,48),(151,8),(126,-8),(90,-16),(65,48),(40,-36),(185,8),(60,-16),(160,-24),(35,24),(135,18),(155,8),(30,-4),(130,-12),(125,2)]
private def second : List (Nat × Int) :=
  [(92,-12),(67,12),(87,-16),(187,-6),(62,12),(162,-12),(82,-4),(182,4),(157,-8),(177,2),(91,-12),(66,-30),(86,-4),(186,-24),(61,-18),(161,24),(181,-20),(156,12),(176,-4),(65,18),(185,18),(60,6),(160,-12),(180,12),(155,-4),(175,2)]
private def secondJ : List (Nat × Int) :=
  [(92,24),(67,30),(87,8),(187,-12),(62,24),(162,-27),(182,-4),(57,2),(282,-12),(157,-16),(277,-4),(152,-1),(91,-84),(66,-66),(86,-52),(186,-30),(61,-36),(161,51),(81,-8),(181,-22),(56,-2),(281,6),(156,24),(176,-4),(276,2),(151,1),(90,36),(65,36),(85,24),(185,18),(60,12),(160,-24),(80,4),(180,12),(155,-8),(175,2)]

private def raw (f : Bool) := base ++ if f then [first,firstJ] else [second,secondJ]
private def rootBox : Nat → SlotBounds.Check.I
  | 0 => ⟨6805,7696,10000⟩ | 1 => ⟨4,9,12⟩ | 2 => ⟨36,50,1000⟩
  | 3 => ⟨0,1,1⟩ | _ => ⟨0,0,1⟩
private inductive Split where
  | stop (w : List Weight)
  | cut (i : Nat) (left right : Split)

private def update (B : Nat → SlotBounds.Check.I) (i : Nat) (v : SlotBounds.Check.I) :=
  fun j => if i=j then v else B j
private def check (ps : List (Poly 7)) (B : Nat → SlotBounds.Check.I) : Split → Bool
  | .stop w => Boxes.verify ps (B ∘ project) (.stop w)
  | .cut i l r => check ps (update B i (B i).left) l && check ps (update B i (B i).right) r

private theorem splitInside {b : SlotBounds.Check.I} {x : F} (h : inside b x) :
    inside b.left x ∨ inside b.right x := by
  obtain ⟨den,lo,hi⟩ := h
  have two : ((2:Nat):F)=2 := by rw [← Semiring.ofNat_eq_natCast]
  have scale : ((2*b.d:Nat):F)=2*(b.d:F) := by rw [Semiring.natCast_mul,two]
  simp only [inside,SlotBounds.Check.I.left,SlotBounds.Check.I.right,Ring.intCast_add,Ring.intCast_mul,scale]
  by_cases side : 2*x*(b.d:F) ≤ Int.cast b.l+Int.cast b.h
  · left; exact ⟨by omega,by grind only,by grind only⟩
  · right; exact ⟨by omega,by grind only,by grind only⟩

private theorem sound (v : Nat → F) (ps : List (Poly 7)) (rows : ∀ p ∈ ps, 0 ≤ value (v ∘ project) p)
    (B : Nat → SlotBounds.Check.I) (box : ∀ i, inside (B i) (v i)) (t : Split)
    (ok : check ps B t=true) : False := by
  induction t generalizing B with
  | stop w => exact Boxes.sound rows (B ∘ project) (fun i => box (project i)) (.stop w) ok
  | cut i l r il ir =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rcases splitInside (box i) with h | h
    · apply il _ _ left
      intro j; by_cases eq : i=j
      · subst j; simpa [update] using h
      · simpa [update,eq] using box j
    · apply ir _ _ right
      intro j; by_cases eq : i=j
      · subst j; simpa [update] using h
      · simpa [update,eq] using box j

private def tree : Bool → Split
  | true => (.cut 3 (.cut 3 (.cut 3 (.cut 1 (.cut 1 (.cut 1 (.stop [(5,1),(6,1),(11,20)]) (.cut 0 (.cut 2 (.cut 3 (.stop [(6,1),(11,100)]) (.cut 0 (.cut 1 (.stop [(5,3),(7,2),(11,10000),(12,1164)]) (.stop [(11,1)])) (.cut 2 (.cut 3 (.cut 1 (.cut 3 (.stop [(6,1),(11,100)]) (.cut 2 (.cut 0 (.cut 1 (.stop [(5,1)]) (.cut 2 (.cut 3 (.stop [(6,75),(7,4),(11,10000),(12,4289)]) (.stop [(7,1),(11,900),(12,1000)])) (.stop [(12,1)]))) (.stop [(6,46),(7,1),(12,1000)])) (.stop [(6,1)]))) (.stop [(6,1),(11,100),(12,77)])) (.stop [(7,1),(12,1000)])) (.stop [(6,1)])))) (.stop [(6,1)])) (.stop [(6,43),(7,1),(8,1),(12,100)]))) (.stop [(6,240),(8,33),(11,10000),(12,50)])) (.stop [(2,2),(6,18),(8,1),(12,100)])) (.stop [(7,3),(8,5)])) (.stop [(10,1)])) (.stop [(10,1)]))
  | false => (.cut 3 (.cut 1 (.cut 3 (.cut 3 (.cut 1 (.cut 3 (.stop [(5,1),(6,15),(11,1000)]) (.cut 2 (.cut 0 (.cut 1 (.stop [(5,1)]) (.stop [(6,8561),(7,1216),(11,1000000),(12,106391)])) (.stop [(6,11),(12,20)])) (.stop [(6,1)]))) (.stop [(6,32),(8,5),(11,1000)])) (.stop [(7,3),(8,5)])) (.stop [(10,1)])) (.stop [(2,1),(4,1)])) (.stop [(10,1)]))

set_option maxHeartbeats 1000000000 in
private theorem checked (f : Bool) : check ((raw f).map form) rootBox (tree f)=true := by
  cases f <;> decide +kernel

def commonRows (q r d l : F) : List F :=
  let A := 1-q
  let T := 2*q-1
  let s := A*r
  let x := d*r
  let g := 2*x
  let f := d*(1+3*r)
  let G := q+(1+q)*r
  let C := 2*d*G-A*(3*r-1)
  let u := l-g
  let Z := A*(q+(5*q-4)*r)-2*q*(d*G+T*l)
  [1-6*s,T-3*s,C,q*f-C,s-f-q*g,A*(3*r*r+T*r-q)+2*T*d*r*G,
    2*l*(s-f-q*g)-g*(s-2*q*x),2*T*(x-l)+A*(3*r-1),
    A*(1+r)-2*(d*G+l)-8*A*(s-q*l),u,Z]

private def bills (alt : Bool) (q r d l : F) : List F :=
  let A := 1-q
  let T := 2*q-1
  let s := A*r
  let x := d*r
  let g := 2*x
  let f := d*(1+3*r)
  let G := q+(1+q)*r
  let C := 2*d*G-A*(3*r-1)
  let u := l-g
  let Z := A*(q+(5*q-4)*r)-2*q*(d*G+T*l)
  let M := x*(T-3*s)
  let P₀ := x*(q-3*s)
  let B := 2*A*P₀-2*A*A*f*l-g*Z
  let J := 2*A*P₀-2*A*A*f*g-l*Z
  let n₀ := 4*A*q*q*M*u-C*(q*B+2*A*A*(q*f-C)*u)
  let n₁ := 4*A*M*u-f*B
  commonRows q r d l ++ if alt then [n₀,n₀-q*q*f*J] else [n₁,n₁-f*J]

private def coordinates (q r d l : F) : Nat → F
  | 0 => q | 1 => r | 2 => d | 3 => l | _ => 0

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem decoded (f : Bool) (q r d l : F) :
    (raw f).map (termSum (coordinates q r d l))=bills f q r d l := by
  cases f <;> dsimp only [raw,base,first,firstJ,second,secondJ,List.append,List.map,termSum,
    pow4,coordinates,bills,commonRows,Bool.false_eq_true,ite_true,ite_false,List.cons_append,List.nil_append]
  all_goals dsimp [List.map,termSum,pow4,coordinates]
  all_goals simp only [List.cons.injEq] <;> (repeat' apply And.intro) <;> grind only

private theorem numeric (f : Bool) (q r d l : F) (qb : Closed (6805/10000) q (7696/10000))
    (rb : Closed (1/3) r (3/4)) (db : Closed (36/1000) d (1/20)) (lb : Closed 0 l 1)
    (h : ∀ a ∈ bills f q r d l, 0 ≤ a) : False := by
  let v := coordinates q r d l
  apply sound v ((raw f).map form) ?_ rootBox ?_ (tree f) (checked f)
  · intro p hp
    obtain ⟨t,tin,rfl⟩ := List.mem_map.mp hp
    have tr : termSum v t ∈ (raw f).map (termSum v) := List.mem_map.mpr ⟨t,tin,rfl⟩
    rw [show (raw f).map (termSum v)=bills f q r d l from decoded f q r d l] at tr
    have pos := h _ tr
    rw [formValue]; grind only
  · intro i
    obtain ⟨q0,q1⟩ := qb; obtain ⟨r0,r1⟩ := rb; obtain ⟨d0,d1⟩ := db; obtain ⟨l0,l1⟩ := lb
    rcases i with _ | (_ | (_ | (_ | i))) <;> simp only [v,coordinates,rootBox,inside] <;> grind only

/-- The four-dimensional box and the eleven necessary 2970 rows, with
positive denominators cleared. The last row is the nonnegative total price
deficit on the two intermediate shores. There is no separation premise. -/
def Necessary (q r d l : F) : Prop :=
  Closed (6805/10000) q (7696/10000) ∧ Closed (1/3) r (3/4) ∧
    Closed (36/1000) d (1/20) ∧ Closed 0 l 1 ∧ ∀ z ∈ commonRows q r d l, 0 ≤ z

private theorem costFails {u A q f σ M B J : F} (ap : 0 < A) (qp : 0 < q) (fn : 0 ≤ f)
    (gap : ¬ TwoShoreSeparation u A f σ M B J) :
    (let n := 4*A*q*q*(M*u-σ*(B+A*(f-2*σ)*u))
     0 ≤ n ∧ 0 ≤ n-2*A*q*q*f*J) ∨
    (let n := 4*A*(M*u-f*B/2)
     0 ≤ n ∧ 0 ≤ n-2*A*f*J) := by
  classical
  unfold TwoShoreSeparation at gap
  let j := if 0 ≤ J then J else 0
  have jn : 0 ≤ j := by dsimp [j]; split <;> grind only
  have jb : J ≤ j := by dsimp [j]; split <;> grind only
  have ja := OrderedRing.mul_nonneg fn jn
  have jj := OrderedRing.mul_le_mul_of_nonneg_left jb fn
  have sc := OrderedRing.mul_pos (OrderedRing.mul_pos ap qp) qp
  by_cases one : M*u < σ*(B+A*(f-2*σ)*u)+f*j/2
  · right
    have a : f*B/2+f*j/2 ≤ M*u := by
      apply Std.not_lt.mp; intro o; exact gap ⟨one,o⟩
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show f*B/2 ≤ M*u by grind only) (Std.le_of_lt ap)
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show f*B/2+f*J/2 ≤ M*u by grind only) (Std.le_of_lt ap)
    grind only
  · left
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show σ*(B+A*(f-2*σ)*u) ≤ M*u by grind only) (Std.le_of_lt sc)
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show σ*(B+A*(f-2*σ)*u)+f*J/2 ≤ M*u by grind only) (Std.le_of_lt sc)
    grind only

/-- Both reflected-tail alternatives are separated on the full closed
2970 box, including vanishing `J`. The extra `10⁻⁶` is not needed here. -/
theorem separated {q r d l σ Z : F} (allowed : Necessary q r d l)
    (sigma : 2*q*σ=2*d*(q+(1+q)*r)-(1-q)*(3*r-1))
    (total : 2*(1-q)*Z=(1-q)*(q+(5*q-4)*r)-2*q*(d*(q+(1+q)*r)+(2*q-1)*l)) :
    let A := 1-q
    let s := A*r
    let x := d*r
    let f := d*(1+3*r)
    let g := 2*x
    let M := x*(2*q-1-3*s)
    let B := x*(q-3*s)-A*f*l-g*Z
    let J := x*(q-3*s)-A*f*g-l*Z
    TwoShoreSeparation (l-g) A f σ M B J := by
  obtain ⟨qb,rb,db,lb,baseRows⟩ := allowed
  obtain ⟨ql,qh⟩ := qb; obtain ⟨rl,rh⟩ := rb; obtain ⟨dl,dh⟩ := db
  let A := 1-q
  let s := A*r
  let x := d*r
  let f := d*(1+3*r)
  let g := 2*x
  let M := x*(2*q-1-3*s)
  let B := x*(q-3*s)-A*f*l-g*Z
  let J := x*(q-3*s)-A*f*g-l*Z
  change TwoShoreSeparation (l-g) A f σ M B J
  apply Classical.byContradiction; intro bad
  have f0 : 0 ≤ f := OrderedRing.mul_nonneg (by grind only) (by grind only)
  rcases costFails (show 0 < A by dsimp [A]; grind only) (show 0 < q by grind only) f0 bad with h | h
  case' inl => apply numeric true q r d l ⟨ql,qh⟩ ⟨rl,rh⟩ ⟨dl,dh⟩ lb
  case' inr => apply numeric false q r d l ⟨ql,qh⟩ ⟨rl,rh⟩ ⟨dl,dh⟩ lb
  all_goals
    intro z hz
    dsimp only [bills,ite_true,ite_false,Bool.false_eq_true] at hz
    obtain hbase | htail := List.mem_append.mp hz
    · exact baseRows z hbase
    · obtain ⟨cost,shift⟩ := h
      dsimp only [M,B,J,g,x,s,A,f] at cost shift
      rcases List.mem_cons.mp htail with head | tail
      · rw [head]
        first | rw [← sigma,← total] | rw [← total]
        grind only
      · rw [List.mem_singleton.mp tail]
        first | rw [← sigma,← total] | rw [← total]
        grind only

end Shore

/-- On two positive shores `ZU,ZV` are measured against one price. `r`
is the endpoint ratio `(D-1/2)/ε`, not the original bottom-only mass. -/
def CutContacts (x : Profile F) (A ℓ : F) : Prop :=
  OneShoreExit x (1-A) ∨ ∃ R ZU ZV : F,
    let d := 3/2-x.β
    let q := 1-A
    let v := x.D-1/2
    let f := x.D-x.m
    let g := 2*v
    let u := ℓ-g
    let M := q*v-f*x.s
    let B := v*(q-3*x.s)-A*f*ℓ-g*(ZU+ZV)
    let J := v*(q-3*x.s)-A*f*g-ℓ*(ZU+ZV)
    x.s=A*R ∧ v=d*R ∧ Shore.Necessary q R d ℓ ∧
    2*A*(ZU+ZV)=A*(q+(5*q-4)*R)-2*q*(d*(q+(1+q)*R)+(2*q-1)*ℓ) ∧
    TwoShoreBudget u A f ((x.c-q*x.m)/q) ZU ZV M B J

theorem shoreFromContacts {x : Profile F} {A ℓ : F} (ep : Endpoint x)
    (data : CutContacts x A ℓ) : ShoreExit x A ℓ := by
  rcases data with one | ⟨R,ZU,ZV,sz,vx,allow,total,paid⟩
  · exact .inl one
  · refine .inr ⟨ZU,ZV,paid,?_⟩
    let q := 1-A
    let d := 3/2-x.β
    let σ := (x.c-q*x.m)/q
    have qlo := allow.1.1
    have qp : q ≠ 0 := by change 6805/10000 ≤ q at qlo; grind only
    have σq : σ*q=x.c-q*x.m := by
      dsimp only [σ]; rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel qp,Semiring.mul_one]
    have endeq := ep.2
    unfold Profile.t at endeq
    change x.D-1/2=d*R at vx
    have degeq : x.D=1/2+d*R := by grind only
    have meq : x.m=x.β-2*x.D := by grind only
    have dq : 1-q=A := by dsimp [q]; grind only
    have sq : 2*q*σ=2*d*(q+(1+q)*R)-(1-q)*(3*R-1) := by
      calc
        2*q*σ = 2*(σ*q) := by grind only
        _ = _ := by
          rw [σq,Profile.c,meq,degeq,sz]
          clear ep total paid allow qlo qp σq endeq vx degeq meq sz dq
          dsimp only [d,q]; grind only
    have result := Shore.separated (q := q) (d := d) (σ := σ) (Z := ZU+ZV) allow sq
      (by rw [dq]; exact total)
    have feq : x.D-x.m=d*(1+3*R) := by rw [meq,degeq]; dsimp only [d]; grind only
    have mo : q*(x.D-1/2)-(x.D-x.m)*x.s=d*R*(2*q-1-3*(A*R)) := by
      rw [vx,feq,sz]; dsimp only [q]; grind only
    change TwoShoreSeparation (ℓ-2*(x.D-1/2)) A (x.D-x.m) σ
      (q*(x.D-1/2)-(x.D-x.m)*x.s) _ _
    rw [mo,vx,feq,sz]
    simpa only [dq] using result

open Classical in
noncomputable def shoreWeight (x : Profile F) (cut : x.Cut) (side : Bool)
    (q : F) (price : x.star.V → F) (i : x.star.V) :=
  if cut.val i=side ∧ x.m<x.degree i ∧ x.degree i<x.D then q-price i else 0

/-- In the two-shore branch the fresh window price is not the old spatial
marginal. Both deficits and both reflected costs are integrals on this cut.
The total moment is paid once, before it is split between the shores. -/
def MeasuredContacts (x : Profile F) (cut : x.Cut) (A ℓ : F) : Prop :=
  OneShoreExit x (1-A) ∨ ∃ (R : F) (price : x.star.V → F) (side : Bool),
    let q := 1-A
    let d := 3/2-x.β
    let v := x.D-1/2
    let f := x.D-x.m
    let g := 2*v
    let u := ℓ-g
    let σ := (x.c-q*x.m)/q
    let M := q*v-f*x.s
    let μ := x.star.μ
    let zU := shoreWeight x cut side q price
    let zV := shoreWeight x cut (!side) q price
    let cU := fun i => (x.D-x.degree i)*zU i
    let cV := fun i => (x.D-x.degree i)*zV i
    let ZU := μ.val zU
    let ZV := μ.val zV
    (∀ i, μ.typical i → 0 ≤ price i ∧ price i ≤ q) ∧ μ.integrable zU ∧ μ.integrable zV ∧
      μ.integrable cU ∧ μ.integrable cV ∧ x.s=A*R ∧ v=d*R ∧ Shore.Necessary q R d ℓ ∧
      2*A*(ZU+ZV)=A*(q+(5*q-4)*R)-2*q*(d*(q+(1+q)*R)+(2*q-1)*ℓ) ∧
      0 < u ∧ 0 ≤ f ∧ 0 ≤ σ ∧ v*(q-3*x.s)-A*f*ℓ-g*(ZU+ZV) ≤ u*ZU ∧
      v*(q-3*x.s)-A*f*g-ℓ*(ZU+ZV) ≤ u*(A*f-ZV) ∧ μ.val (fun i => cU i+cV i) ≤ M ∧
      (σ*(ZU+A*(f-2*σ)) ≤ μ.val cU ∨ f*ZU/2 ≤ μ.val cU) ∧
      0 ≤ μ.val cV ∧ f*(A*f-ZV)/2 ≤ μ.val cV

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem integralPlus {V : Type} (μ : Mean V F) {f g : V → F} (fi : μ.integrable f)
    (gi : μ.integrable g) : μ.val (fun i => f i+g i)=μ.val f+μ.val g := by
  have h := (μ.affine (h := fun i => f i+g i) 1 1 0 fi gi (fun _ _ => by grind only)).2
  grind only

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem contactsFromCut {x : Profile F} {cut : x.Cut} {A ℓ : F}
    (marks : MeasuredContacts x cut A ℓ) : CutContacts x A ℓ := by
  rcases marks with one | ⟨R,price,side,_,_,_,iu,iv,sz,vx,rows,total,up,fn,sn,b,j,paid,cu,cv,v⟩
  · exact .inl one
  · rw [integralPlus x.star.μ iu iv] at paid
    exact .inr ⟨R,_,_,sz,vx,rows,total,up,fn,sn,b,j,_,_,paid,cu,cv,v⟩

open Leaf4RawBills

open Classical in
noncomputable def topPrice (x : Profile F) (i : x.star.V) : F :=
  if x.degree i=x.D then x.star.q-x.star.p i else 0

open Classical in
noncomputable def IsBridge (x : Profile F) (i : x.star.V) : Prop :=
  x.degree i=x.t ∧ 0 < x.star.μ.val (fun j => if x.degree j=x.D then x.entry i j else 0)

def IndependentBridges (x : Profile F) : Prop :=
  x.aePair fun i j => IsBridge x i → IsBridge x j → ¬ 0 < x.entry i j

noncomputable def lost (x : Profile F) (i j : x.star.V) := topPrice x j*(1-x.entry i j)

/-- Fixed-top and occupied-pair purchases for 2992. The two misses and the
top mass use one measure, not independently chosen scalar witnesses. -/
def AnchorMarks (x : Profile F) : Prop :=
  let p := MarkedToLP.state x
  let L := x.star.μ.val (topPrice x)
  let miss := fun i => x.star.μ.val (lost x i)
  let K := p.A*p.g-2*p.d*p.s
  MarkedToLP.PositiveMean x ∧ x.star.μ.integrable (topPrice x) ∧
    (∀ k, x.star.μ.typical k → 0 ≤ topPrice x k) ∧
    (∀ i, IsBridge x i → x.star.μ.integrable (lost x i)) ∧
    p.T*p.α ≤ p.A*L ∧
    (∀ f g : x.star.V → x.star.V → Prop, (∀ i j, f i j → g i j) → x.aePair f → x.aePair g) ∧
    x.aePair fun i j => IsBridge x i → IsBridge x j →
      miss i ≤ K ∧ miss j ≤ K ∧ (0 < x.entry i j → ∀ k, x.star.μ.typical k →
        topPrice x k=0 ∨ x.entry i k+x.entry j k ≤ 1)

private theorem topCovered {x : Profile F} {i j : x.star.V} (pos : MarkedToLP.PositiveMean x)
    (it : x.star.μ.integrable (topPrice x)) (ii : x.star.μ.integrable (lost x i))
    (ij : x.star.μ.integrable (lost x j)) (sign : ∀ k, x.star.μ.typical k → 0 ≤ topPrice x k)
    (tri : ∀ k, x.star.μ.typical k → topPrice x k=0 ∨ x.entry i k+x.entry j k ≤ 1) :
    x.star.μ.val (topPrice x) ≤ x.star.μ.val (lost x i)+x.star.μ.val (lost x j) := by
  obtain ⟨integ,sum⟩ := x.star.μ.affine (h := fun k => lost x i k+lost x j k) 1 1 0 ii ij
    (fun _ _ => by grind only)
  have compare := pos _ _ it integ (fun k hk => by
    dsimp only [lost]
    rcases tri k hk with zero | excl
    · rw [zero]; grind only
    · have := OrderedRing.mul_le_mul_of_nonneg_left excl (sign k hk); grind only)
  rw [sum] at compare; grind only

theorem bridgesIndependent {x : Profile F} (sel : Selected x) (hi : HighThirdBills x)
    (range : SharedAnchorRange x) (marks : AnchorMarks x) : IndependentBridges x := by
  obtain ⟨pos,it,sign,integ,floor,mono,pair⟩ := marks
  obtain ⟨_,two,expensive⟩ := range
  let p := MarkedToLP.state x
  let L := x.star.μ.val (topPrice x)
  let K := p.A*p.g-2*p.d*p.s
  have qb := hi.1 2
  dsimp [SlotBounds.Numeric.leafThreeBox,SlotField.coord,SlotField.inside] at qb
  have ap : 0 < p.A := by change 0 < 1-x.star.q; grind only
  have sp := sel.priceMass.1
  have paid : (19/50)*p.s ≤ L := cancel ap (by grind only)
  have high : 2*K < L := by
    change 0 < 3*p.s at sp
    change 2*K < (32/125)*p.s at two
    grind only
  apply mono _ _ _ pair
  intro i j h bi bj edge
  obtain ⟨a,b,both⟩ := h bi bj
  have c := topCovered pos it (integ i bi) (integ j bj) sign (both edge)
  change _ ≤ K at a b
  change L ≤ _ at c
  grind only

def unseen (p : State F) := p.A*p.g-2*p.d*p.s
def gWing (p : State F) := p.e+p.b-p.α
def jWing (p : State F) := p.b*(p.m-p.c-p.e-p.b)-gWing p*p.w
def spreadCap (p : State F) (δ : F) :=
  p.w*p.A*unseen p/p.T+jWing p+(gWing p+3*p.w)*δ

/-- The two paid wing marginals and the center marginal have densities on
the *same* vertex mean. `P` is their signed degree difference, not a free
upper estimate. The two final inequalities are the 2992 probe and row counts. -/
def WingMeasures (x : Profile F) (δ P : F) : Prop :=
  let p := MarkedToLP.state x
  let μ := x.star.μ
  ∃ hi lo center : x.star.V → F,
    let miss := fun i => p.s-δ-μ.val (fun j => x.entry i j*center j)
    let nh := fun i => hi i*miss i
    let nl := fun i => lo i*miss i
    let bottom := fun i => x.star.f i*(hi i+lo i)
    let spread := fun i => x.degree i*(hi i-lo i)
    let total := μ.val nh+μ.val nl+p.b*μ.val bottom
    (∀ i, μ.typical i → 0 ≤ hi i ∧ 0 ≤ lo i ∧ 0 ≤ center i ∧ (0 < center i → IsBridge x i)) ∧
      μ.integrable hi ∧ μ.integrable lo ∧ μ.integrable center ∧
      (∀ i, μ.typical i → μ.integrable (fun j => x.entry i j*center j)) ∧
      μ.integrable nh ∧ μ.integrable nl ∧ μ.integrable bottom ∧ μ.integrable spread ∧
      μ.val hi=p.w-δ ∧ μ.val lo=p.w-δ ∧ μ.val center=p.s-δ ∧ μ.val spread=P ∧ 0 ≤ P ∧
      total ≤ jWing p+gWing p*δ ∧
      P ≤ total+(p.w-δ)*(p.A*unseen p/p.T)+3*(p.w-δ)*δ

theorem spreadFromMeasures {x : Profile F} {δ P : F} (dn : 0 ≤ δ)
    (ap : 0 ≤ (MarkedToLP.state x).A) (kn : 0 ≤ unseen (MarkedToLP.state x))
    (tp : 0 < (MarkedToLP.state x).T) (marks : WingMeasures x δ P) :
    P ≤ spreadCap (MarkedToLP.state x) δ := by
  let p := MarkedToLP.state x
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,probe,row⟩ := marks
  have ip := Field.IsOrdered.inv_pos_iff.mpr tp
  have extra := OrderedRing.mul_nonneg dn
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ap kn) (Std.le_of_lt ip))
  have sq := OrderedRing.sq_nonneg (a := δ)
  dsimp only [spreadCap]
  rw [Field.div_eq_mul_inv] at row ⊢
  grind only

/-- 2992's deficit, excess, and joint wing purchases in physical units. -/
def SpreadBills (p : State F) (δ P : F) : Prop :=
  let E := 3*p.s-p.A+p.Γ
  let S := p.A*p.x+p.M*E-(3*p.x+p.d)*p.s
  let cent := p.k*(p.s-δ)*p.T
  let wing := p.M*(p.w-δ)
  cent/p.A+p.T*(wing-P) ≤ p.V₀ ∧
    p.M*(p.E-p.T*δ/p.q-2*p.q*unseen p/p.A)/2-p.T*P/(2*p.q) ≤ S ∧
    cent+p.T*wing-p.q*p.M*p.E/2-p.T*P/2 ≤ p.A*p.V₀

/-- The four purchases are in `λ, π, μ, (1-p)μ`. At small uncentered
mass the trivial bound is kept rather than dividing by a signed margin. -/
def WingOther (p : State F) (δ : F) : Prop :=
  let K := unseen p
  let U := p.s+p.b-δ
  let buy := fun R total D₀ l => δ ≤ K/p.T ∨ δ*(R+D₀+l-total) ≤ (R+p.A*l)*K/p.T
  let E := 3*p.s-p.A+p.Γ
  Closed (16/25) p.q (7/8) ∧ Closed (27/125) (p.d/p.s) 1 ∧ Closed (9/250) p.d (11/200) ∧
    Closed 0 (K/p.s) (13/100) ∧ Closed 0 (p.k/p.s) (111/100) ∧
    0 < p.s ∧ 6*p.s ≤ 1 ∧ p.s=p.b+p.w ∧ p.α ≤ p.b ∧ 0 ≤ p.w ∧
    p.k ≤ p.g+2*p.d/3 ∧ 0 ≤ p.V ∧ 0 ≤ p.A*p.x+p.M*E-(3*p.x+p.d)*p.s ∧
    0 ≤ p.E ∧ p.E ≤ 2*p.T*p.w+p.q*K/p.A ∧
    (3*p.x-p.k*(p.β+p.A*(p.x/p.s)))*p.s ≤ p.q*p.g/2-p.d*p.s ∧
    Closed 0 δ p.w ∧ 0 ≤ jWing p ∧ (p.b-gWing p)*δ ≤ jWing p ∧
    buy (p.T*U/p.A) p.N p.Z 0 ∧ buy U (3*p.s) (p.m-p.c) p.b ∧
    buy (U/p.A) 1 p.m (p.b/p.q) ∧ buy (p.q*U/p.A) (1-3*p.s) p.c (p.A*p.b/p.q)

theorem spreadAtBudget {p : State F} {δ P C : F} (qp : 0 < p.q) (tp : 0 ≤ p.T)
    (upper : P ≤ C) (bills : SpreadBills p δ P) : SpreadBills p δ C := by
  have larger := OrderedRing.mul_le_mul_of_nonneg_left upper tp
  have denom : 0 < 2*p.q := by grind only
  have invp := Field.IsOrdered.inv_pos_iff.mpr denom
  have quotient := OrderedRing.mul_le_mul_of_nonneg_right larger (Std.le_of_lt invp)
  obtain ⟨left,mid,right⟩ := bills
  refine ⟨by grind only,?_,by grind only⟩
  rw [Field.div_eq_mul_inv (a := p.T*P) (b := 2*p.q)] at mid
  rw [Field.div_eq_mul_inv (a := p.T*C) (b := 2*p.q)]
  grind only

/-- The remaining 2992 box statement has only seven scalar coordinates and
one uncentered mass; no graphon, implication about a leaf, or marked law. -/
def WingBoxEmpty (F : Type) [Field F] [LE F] [LT F] : Prop :=
  ∀ (p : State F) (δ : F), WingOther p δ → ¬ SpreadBills p δ (spreadCap p δ)

/-- Terminal alternatives of the 3011 dispatch. `K=0` is the completed-cut
consequence; the `4Tw` conflict uses a real opposite wing at positive `w`.
The last alternative uses one common total anchor mass in both purchases. -/
def TinyAlternatives (x : Profile F) : Prop :=
  let p := MarkedToLP.state x
  let K := unseen p
  EnlargedApex x ∨
    (0 < x.w ∧ 0 < p.A ∧ K=0 ∧ (0<K ∨ 4*p.T*x.w < p.A*p.A*p.M) ∧
      ∃ z, p.A*p.M ≤ 2*z ∧ p.A*z ≤ 2*p.T*x.w) ∨
    (∃ h gap outside, 0 < x.w ∧ 0 < p.T ∧ 0 ≤ K ∧ 0 < gap ∧ 0 ≤ outside ∧
      gap ≤ h+p.Z-p.N ∧ p.N-p.Z ≤ outside ∧
      x.w*(h+p.Z-p.N) ≤ h*K/p.T ∧ K*(gap+outside) < x.w*p.T*gap)

private theorem anchorGap {w T K gap outside h Z N : F} (tp : 0 < T)
    (kn : 0 ≤ K) (gp : 0 < gap) (on' : 0 ≤ outside)
    (base : gap ≤ h+Z-N) (out : N-Z ≤ outside)
    (paid : w*(h+Z-N) ≤ h*K/T) (lower : K*(gap+outside) < w*T*gap) : False := by
  have tn : T ≠ 0 := by grind only
  have back : (h*K/T)*T=h*K := by
    rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel tn,Semiring.mul_one]
  have upper := OrderedRing.mul_le_mul_of_nonneg_right paid (Std.le_of_lt tp)
  rw [back] at upper
  have nonneg := OrderedRing.mul_nonneg kn on'
  have sign : 0 ≤ w*T-K := by
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad gp; grind only
  have := OrderedRing.mul_le_mul_of_nonneg_left base sign
  have := OrderedRing.mul_le_mul_of_nonneg_left out kn
  grind only

theorem tinyFromAlternatives {x : Profile Real1033} (ctx : MasterContext x EndToEndBridgeV3.realY0)
    (data : TinyAlternatives x) : TinyExit x EndToEndBridgeV3.realY0 := by
  let p := MarkedToLP.state x
  rcases data with apex | ⟨_,ap,zero,opp,z,lower,cap⟩ | ⟨_,_,_,_,tp,kn,gp,on',base,out,bill,gap⟩
  · exact tinyFromApex Real1033.rootWitness.isRoot (Std.le_of_lt Real1033.decimal_enclosure.1)
      (Std.le_of_lt Real1033.decimal_enclosure.2) ctx apex
  · have := OrderedRing.mul_le_mul_of_nonneg_left lower (Std.le_of_lt ap)
    rcases opp with pos | small <;> exact False.elim (by grind only)
  · exact False.elim (anchorGap tp kn gp on' base out bill gap)

/-- The original thirteen branches at the actual root. The remaining scalar
2992 cover, the 3011 selection of terminals, the middle band and the central
strip are explicit, distinct arguments. -/
theorem NonStripLeafRefutations {x : Profile Real1033}
    (select : Active x EndToEndBridgeV3.realY0 → Selected x)
    (pre : x.β ≤ 263/182 → PreselectionBills x)
    (old : MasterContext x EndToEndBridgeV3.realY0 → Endpoint x → x.β ≤ 145269/100000 → SpokePayments x)
    (fresh : MasterContext x EndToEndBridgeV3.realY0 → Endpoint x → 145269/100000 < x.β →
      ∀ k : x.Cut, x.globalCut k → Saturated x k → ∃ A ℓ h, FreshCutBills x A ℓ h ∧
        (0 < x.c-(1-A)*x.m → MeasuredContacts x k A ℓ))
    (anchors : MasterContext x EndToEndBridgeV3.realY0 → NoCutEndpoint x →
      Closed (145269/100000) x.β (1464/1000) → AnchorPayments x)
    (early : MasterContext x EndToEndBridgeV3.realY0 → Leaf3 x → (0 < x.r ∨ x.t ≤ x.β/3) → SlotField.EarlyRows x)
    (third : MasterContext x EndToEndBridgeV3.realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t → HighThirdBills x)
    (topMarks : MasterContext x EndToEndBridgeV3.realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t →
      16/25 < x.star.q → AnchorMarks x)
    (wings : MasterContext x EndToEndBridgeV3.realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t →
      16/25 < x.star.q → IndependentBridges x → ∃ δ P,
        let p := MarkedToLP.state x
        0 ≤ δ ∧ WingOther p δ ∧ WingMeasures x δ P ∧ SpreadBills p δ P)
    (wingCover : WingBoxEmpty Real1033)
    (marked : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → Closed (263/182) x.β (182/125) → LowMarked x)
    (middle : Refute4 x EndToEndBridgeV3.realY0 (Closed (182/125) x.β (14606/10000)))
    (tinyRows : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → TopScore x.β →
      x.β ≤ Numeric.tinyScoreCeiling → Closed 0 x.w ((6/1000)*x.s) →
      BandBills (MarkedToLP.state x) ∧ WingPayments (MarkedToLP.state x))
    (tinyDispatch : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → TopScore x.β →
      Numeric.tinyScoreCeiling < x.β → Closed 0 x.w ((6/1000)*x.s) → TinyAlternatives x)
    (upper : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → TopScore x.β → 495/10000 ≤ x.w → UpperBills x)
    (cap : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → PriceCeiling x)
    (half : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → x.star.q=1/2 → HalfBills x)
    (central : MainStrip x EndToEndBridgeV3.realY0 → False) : Refutations x EndToEndBridgeV3.realY0 := by
  have bound := Real1033.decimal_enclosure.2
  apply NonStripPart2.assemble (by change Real1033.rootWitness.y₀ < _; grind only) select
  refine ⟨pre,old,?_,anchors,early,third,?_,marked,middle,tinyRows,?_,upper,cap,half,central⟩
  · intro ctx ep hi k cut sat
    obtain ⟨A,ℓ,h,paid,contacts⟩ := fresh ctx ep hi k cut sat
    exact ⟨A,ℓ,h,paid,fun pos => shoreFromContacts ep (contactsFromCut (contacts pos))⟩
  · intro ctx leaf zero high q range
    have independent := bridgesIndependent (select ctx.toActive) (third ctx leaf zero high) range
      (topMarks ctx leaf zero high q)
    obtain ⟨δ,P,dn,other,measures,bills⟩ := wings ctx leaf zero high q independent
    have qb := other.1.2
    have raw := (third ctx leaf zero high).2.1
    have ub := spreadFromMeasures dn (by change 0 ≤ 1-x.star.q; change x.star.q ≤ 7/8 at qb; grind only)
      (by dsimp only [unseen]; grind only) (by change 0 < 2*x.star.q-1; grind only) measures
    apply wingCover _ δ other
    apply spreadAtBudget _ _ ub bills
    · change 0 < x.star.q; grind only
    · change 0 ≤ 2*x.star.q-1; grind only
  · intro ctx leaf score hi window
    exact tinyFromAlternatives ctx (tinyDispatch ctx leaf score hi window)

/-- The 2962 positive-contact tuple satisfies every necessary 2970 row.
The reflected budget itself has nonzero two-shore examples, separately. -/
theorem shoreControls :
    Shore.Necessary (141/200 : Rat) (241/600) (363/10000) (883/10000) ∧
      TwoShoreBudget (1:Rat) 1 1 0 1 1 0 0 0 := by
  constructor
  · refine ⟨by unfold Closed; decide +kernel,by unfold Closed; decide +kernel,
      by unfold Closed; decide +kernel,by unfold Closed; decide +kernel,?_⟩
    intro z hz
    simp only [Shore.commonRows,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,0,0,?_,.inl ?_,?_,?_⟩ <;> decide +kernel

/-- Actual symmetric two-atom kernel: the two degrees are its row integrals,
the overall mean is `1/2`, and the positive apex has mass `2/5`. This is a
test of the terminal data, not an offending selected profile. -/
theorem apexControl : ∃ x : Profile Rat, EnlargedApex x ∧ x.m < x.t ∧ x.t < x.D ∧
    x.star.μ.val x.degree=1/2 ∧ (∀ i, x.star.μ.val (x.entry i)=x.degree i) ∧
    ∀ i j, x.entry i j=x.entry j i ∧ Closed 0 (x.entry i j) 1 := by
  let x : Profile Rat := {
    β := 91/60, m := 7/15, D := 11/20, s := 1/8, u := 0, q_m := 0, r := 0, w := 0
    star := EndToEndBridgeV3.twoAtomStar Rat
    degree := fun (i : Bool) => if i then 7/15 else 11/20
    entry := fun i j => if i && j then 1/6 else if i || j then 11/12 else 0
    aePair := fun f => ∀ i j, f i j
    measurableCut := fun _ => True, capacity₀ := fun _ => 0, capacity₁ := fun _ => 0}
  refine ⟨x,?_,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · refine ⟨fun f g _ _ h => (EndToEndBridgeV3.twoAtomMean_positiveNormalized Rat).1 f g h,
      (fun i : Bool => !i),11/20,1/10,1/2,5/6,trivial,trivial,trivial,?_,by decide +kernel,?_⟩
    · intro i _ h; change Bool at i; cases i <;> revert h <;> decide +kernel
    · unfold ApexRows
      decide +kernel
  · intro i; change Bool at i; cases i <;> decide +kernel
  · intro i j; change Bool at i j; cases i <;> cases j <;> unfold Closed <;> decide +kernel

/-- The marked top and the active bridge are both nonempty. The `aePair`
in this control is ordinary universal quantification on two positive atoms;
its bridge really sees the top. This tests the price bills, not `HighThirdBills`. -/
theorem anchorControl : ∃ x : Profile Rat, 16/25 < x.star.q ∧ AnchorMarks x ∧
    SharedAnchorRange x ∧ (∃ i, IsBridge x i) ∧ IndependentBridges x := by
  let x : Profile Rat := {
    β := 29/20, m := 2/5, D := 13/20, s := 3/25, u := 0, q_m := 0, r := 0, w := 0
    star := {EndToEndBridgeV3.twoAtomStar Rat with q := 7/10, p := fun _ => 0}
    degree := fun (i : Bool) => if i then 2/5 else 13/20
    entry := fun i j => if i && j then 0 else if i || j then 1 else 1/8
    aePair := fun f => ∀ i j, f i j
    measurableCut := fun _ => True, capacity₀ := fun _ => 0, capacity₁ := fun _ => 0}
  have ftop : x.degree false=x.D := rfl
  have ntop : x.degree true ≠ x.D := by decide +kernel
  have fprice : topPrice x false=7/10 := by unfold topPrice; rw [ite_eq_left ftop]; decide +kernel
  have tprice : topPrice x true=0 := by unfold topPrice; rw [ite_eq_right ntop]
  have nbridge : ¬ IsBridge x false := fun h => (show x.degree false ≠ x.t by decide +kernel) h.1
  have avg (f : x.star.V → Rat) : x.star.μ.val f=(4/10)*f false+(6/10)*f true := rfl
  have bridge : IsBridge x true := by
    refine ⟨by decide +kernel,?_⟩
    rw [avg]
    rw [ite_eq_left ftop,ite_eq_right ntop]; decide +kernel
  have mass : x.star.μ.val (topPrice x)=7/25 := by
    change (4/10:Rat)*topPrice x false+(6/10)*topPrice x true=_
    rw [fprice,tprice]; decide +kernel
  have miss : x.star.μ.val (lost x true)=0 := by
    change (4/10:Rat)*(topPrice x false*(1-x.entry true false))+
      (6/10)*(topPrice x true*(1-x.entry true true))=0
    rw [fprice,tprice]; decide +kernel
  have room : x.star.μ.val (lost x true) ≤ unseen (MarkedToLP.state x) := by
    rw [miss]; decide +kernel
  have unoccupied : ¬ 0 < x.entry true true := by decide +kernel
  refine ⟨x,by decide +kernel,?_,by unfold SharedAnchorRange; decide +kernel,⟨true,bridge⟩,?_⟩
  · refine ⟨fun f g _ _ h => (EndToEndBridgeV3.twoAtomMean_positiveNormalized Rat).1 f g h,
      trivial,?_,fun _ _ => trivial,?_,fun _ _ imp pair i j => imp i j (pair i j),?_⟩
    · intro k _; change Bool at k; cases k
      · rw [fprice]; decide +kernel
      · rw [tprice]; decide +kernel
    · rw [mass]; decide +kernel
    · intro i j bi bj
      change Bool at i j
      cases i <;> cases j
      all_goals first | exact (nbridge bi).elim | exact (nbridge bj).elim |
        exact ⟨room,room,fun e => (unoccupied e).elim⟩
  · intro i j bi bj; change Bool at i j
    cases i <;> cases j <;> first | exact (nbridge bi).elim | exact (nbridge bj).elim | exact unoccupied

/-- All four anchor purchases can hold on the strict side of their
uncentered-mass threshold. The three wing bills also hold at a larger
spread, but not at the correct common budget for the same scalar state. -/
theorem wingControl : ∃ (p : State Rat) (δ : Rat), 0 < unseen p/p.T ∧ unseen p/p.T < δ ∧
    WingOther p δ ∧ 0 < spreadCap p δ ∧ spreadCap p δ < 1/100 ∧ SpreadBills p δ (1/100) ∧
      ¬ SpreadBills p δ (spreadCap p δ) := by
  let p : State Rat := ⟨374441/10000000,1212964/10000000,6811140/10000000,
    289619/10000000,215901/10000000,778116/10000000,434848/10000000⟩
  refine ⟨p,1/1000,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals (try dsimp only [WingOther,SpreadBills,Closed]); decide +kernel

/-- A midpoint tie with positive center, uncentered and wing masses. Both
wing marginals have density `3/100` on a genuine constant-`1/2` kernel. -/
theorem midpointControl : ∃ (x : Profile Rat) (δ : Rat), 0 < δ ∧ δ < x.w ∧ x.w < x.s ∧
    WingMeasures x δ 0 := by
  let x : Profile Rat := {
    β := 3/2, m := 1/2, D := 1/2, s := 1/10, u := 1/16, q_m := 0, r := 0, w := 1/25
    star := {EndToEndBridgeV3.twoAtomStar Rat with q := 7/10, f := fun _ => 0}
    degree := fun _ => 1/2, entry := fun _ _ => 1/2, aePair := fun f => ∀ i j, f i j
    measurableCut := fun _ => True, capacity₀ := fun _ => 0, capacity₁ := fun _ => 0}
  have bridge (i : x.star.V) : IsBridge x i := by
    refine ⟨by change (1/2:Rat)=3/2-1/2-1/2; decide +kernel,?_⟩
    simp only [x,EndToEndBridgeV3.twoAtomStar,EndToEndBridgeV3.twoAtomMean,ite_true,eq_self]
    decide +kernel
  refine ⟨x,1/100,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  refine ⟨fun _ => 3/100,fun _ => 3/100,fun _ => 9/100,fun i _ =>
    ⟨(show 0 ≤ (3/100:Rat) by decide +kernel),(show 0 ≤ (3/100:Rat) by decide +kernel),
      (show 0 ≤ (9/100:Rat) by decide +kernel),fun _ => bridge i⟩,
    trivial,trivial,trivial,fun _ _ => trivial,trivial,trivial,trivial,trivial,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    decide +kernel

/-- Dropping the analytical dispatch does not work even above `1.463`,
at the true root, for every tiny mass including zero and the upper seam. -/
theorem highTinyControls {w : Real1033} (wl : 0 ≤ w) (wh : w ≤ 3/4000) :
    ∃ x : Profile Real1033, Selected x ∧ MasterContext x EndToEndBridgeV3.realY0 ∧ Leaf4 x ∧
      x.β=2927/2000 ∧ x.w=w ∧ Closed 0 x.w ((6/1000)*x.s) ∧
      ¬ TinyAlternatives x ∧ ¬ Refutations x EndToEndBridgeV3.realY0 := by
  have lb := Real1033.decimal_enclosure.1
  obtain ⟨x,sel,ctx,leaf,_,β,s,m,_⟩ := bareLeaf4Family true (β := (2927/2000:Real1033))
    (y₀ := EndToEndBridgeV3.realY0) (w := w) (by grind only) (by grind only)
    (by change _ < Real1033.rootWitness.y₀; grind only) wl (by grind only)
  have score : TopScore x.β := by unfold TopScore; rw [β]; grind only
  refine ⟨x,sel,ctx,leaf,β,m,by unfold Closed; rw [s,m]; grind only,
    fun alt => noTinyExit ctx (tinyFromAlternatives ctx alt),?_⟩
  intro ref
  by_cases z : w=0
  · exact ref.zero ctx leaf score (m.trans z)
  · apply ref.small ctx leaf score
    unfold SmallMass Closed; rw [s,m]; grind only


end Erdos1033.NonStripPart3
