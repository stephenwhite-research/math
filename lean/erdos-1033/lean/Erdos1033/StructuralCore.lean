import Std

/-!
Leaf 4 scalar layer.
The common positive denominator is `U = 2*h`. Degrees, prices and masses
are stored times `U`; `e`, `K`, `Z` and `Zt` are stored times `U²`.
Every finite collection of rational inputs admits such an even denominator.
No graphon compactness, cut existence or interval-cover result is assumed as a theorem.
-/
namespace Erdos1033.StructuralCore

private theorem twoI : (2 : Int) = 1+1 := rfl
private theorem threeI : (3 : Int) = 1+1+1 := rfl
private theorem fourI : (4 : Int) = 1+1+1+1 := rfl
local macro "expand_products" : tactic =>
  `(tactic| simp only [fourI, threeI, twoI, Int.one_mul, Int.mul_one,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at *)

/-- In the finite input `e/n² > 1/4`; the common thinning factor is `n²/(4e)`.
The third equality says that the thinned unordered density is *exactly* `1/4`.
The last implication transfers an upper bound on the maximum triangle score. -/
theorem finiteThinning (n e score capNum capDen : Int) (hn : 0 < n)
    (he : n*n < 4*e) (hc : 0 ≤ capNum) (_hd : 0 < capDen)
    (hcap : capDen*score ≤ capNum*n) :
    0 < n*n ∧ n*n < 4*e ∧ 4*(n*n*e) = (4*e)*(n*n) ∧
      capDen*(n*score) ≤ capNum*(4*e) := by
  have hl := Int.mul_le_mul_of_nonneg_left hcap (Int.le_of_lt hn)
  have hr := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt he) hc
  refine ⟨Int.mul_pos hn hn, he, ?_, ?_⟩ <;> expand_products <;> omega

structure Window where
  both : Int
  topOnly : Int
  bottomOnly : Int
  neither : Int

namespace Window
def sum (v : Window) := v.both + v.topOnly + v.bottomOnly + v.neither
def top (v : Window) := v.both + v.topOnly
def bottom (v : Window) := v.both + v.bottomOnly

theorem split (v : Window) :
    v.top + v.bottom + v.neither = v.sum + v.both ∧
    (v.topOnly = 0 → v.neither = v.sum - v.bottom) ∧
    (v.bottomOnly = 0 → v.bottom = v.both ∧ v.top = v.sum - v.neither) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sum,top,bottom]; omega
  · intro h; simp only [sum,bottom]; omega
  · intro h; constructor <;> simp only [sum,top,bottom] <;> omega
end Window

structure Params where
  (h q m t D c b Q w n : Int)

namespace Params
def U (p : Params) := 2*p.h
def beta (p : Params) := p.m+p.t+p.D
def s (p : Params) := p.b+p.Q+p.w
def a (p : Params) := p.b+p.Q
def B (p : Params) := p.b+p.n
def A (p : Params) := p.U-p.q
def T (p : Params) := 2*p.q-p.U
def M (p : Params) := p.D-p.m
def F (p : Params) := p.t-p.m
def x (p : Params) := p.D-p.h
def gamma (p : Params) := p.D+p.t-p.U
def eps (p : Params) := 3*p.h-p.beta
def alpha (p : Params) := p.D-p.c-p.s
def e (p : Params) := p.U*p.gamma-2*p.eps*p.s
def K (p : Params) := p.A*p.gamma-2*p.eps*p.s
def Z (p : Params) := p.U*p.c-p.A*p.D
def Zt (p : Params) := p.U*p.c-p.A*p.t

/-- Inputs from the common price, marking and opposite-anchor/top rows;
`n` counts centered neither-triangles, not all degree-`t` vertices. -/
structure Laws (p : Params) : Prop where
  half : 0 < p.h
  price : p.h ≤ p.q ∧ p.q < p.U
  masses : 0 < p.b ∧ 0 < p.Q ∧ 0 ≤ p.w ∧ 0 ≤ p.n ∧ p.n ≤ p.w
  paid : 3*p.s < p.h
  degrees : p.c ≤ p.m ∧ p.m < p.t ∧ p.t < p.D
  subcap : 0 < p.eps
  mean : p.U*(p.h-p.c) = p.beta*p.s
  anchors : 0 ≤ p.K ∧ p.e ≤ p.U*p.b
  top : p.alpha ≤ p.a

theorem conservation (p : Params) :
    p.s = p.b+p.Q+p.w ∧ p.a = p.s-p.w ∧ p.B+(p.w-p.n) = p.b+p.w ∧
    p.A+p.T = p.q ∧ p.m+p.t+p.D = p.beta ∧ p.M-p.F = p.D-p.t ∧
    p.D-p.t = 2*p.x-p.gamma ∧ p.m = p.h-p.eps-p.gamma ∧
    p.e-p.K = p.q*p.gamma := by
  have h : p.e-p.K = p.q*p.gamma := by
    simp only [e,K,A]; expand_products; omega
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, h⟩ <;>
    simp only [s, a, B, A, T, U, beta, M, F, x, gamma, eps] <;> omega

theorem anchorBalance (p : Params) (hp : p.Laws) :
    p.Z+p.Zt+p.K = p.U*(p.q-3*p.s) := by
  have hc := hp.mean
  simp only [Z, Zt, K, A, gamma, eps, U] at *
  expand_products; omega

theorem signs (p : Params) (hp : p.Laws) :
    0 < p.A ∧ 0 ≤ p.T ∧ 0 < p.s ∧ 0 ≤ p.w ∧ p.w < p.s ∧
    0 < p.b ∧ p.b < p.a ∧ p.a ≤ p.s ∧ p.b ≤ p.B ∧ p.B ≤ p.b+p.w ∧
    0 < p.F ∧ p.F < p.M ∧ 0 < p.gamma ∧ 0 < p.e ∧ p.e ≤ p.U*p.b := by
  obtain ⟨hh, ⟨hq,hq'⟩, ⟨hb,hQ,hw,hn,hnw⟩, _, ⟨_,hmt,htD⟩,
    hε, _, ⟨hK,he⟩, _⟩ := hp
  have hs : 0 < p.s := by unfold s; omega
  have hA : 0 < p.A := by unfold A; omega
  have hεs := Int.mul_pos hε hs
  have hg : 0 < p.gamma := by
    by_cases h : 0 < p.gamma
    · exact h
    · have h' := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hA) (Int.le_of_not_gt h)
      unfold K at hK; simp only [Int.mul_assoc] at hK; omega
  have hqg := Int.mul_pos (Int.lt_of_lt_of_le hh hq) hg
  have hd : p.e-p.K = p.q*p.gamma := (conservation p).2.2.2.2.2.2.2.2
  refine ⟨hA, ?_, hs, hw, ?_, hb, ?_, ?_, ?_, ?_, ?_, ?_, hg, ?_, he⟩
  all_goals simp only [T, U, s, a, B, F, M] at *; omega

/-- Boundary `3t = beta` belongs to the low-middle branch. -/
theorem middleThreshold (p : Params) :
    (3*p.t ≤ p.beta ↔ 2*p.F ≤ p.M) ∧
    (3*p.t ≤ p.beta ↔ 3*p.gamma+p.eps ≤ 3*p.x) ∧
    (p.beta < 3*p.t ↔ p.M < 2*p.F) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro H <;>
    simp only [beta, F, M, gamma, eps, x, U] at * <;> omega

/-- The scale-free inequalities preceding the 3000/3003 box covers. -/
theorem boxBounds (p : Params) (hp : p.Laws) :
    3*p.s < p.h ∧ p.U*p.eps < p.beta*p.s ∧
    4*p.eps*p.s ≤ p.U*p.gamma ∧ p.gamma ≤ 2*p.x ∧
    p.U*(p.x+p.w) ≤ (p.h+p.eps)*p.s ∧ p.U*p.w ≤ (p.h-p.eps)*p.s := by
  obtain ⟨hA, _, hs, _, _, _, _, _, _, _, _, _, hg, _, _⟩ := signs p hp
  obtain ⟨hh, ⟨hq,hq'⟩, _, hpaid, ⟨hcm,_,htD⟩, _, hc, ⟨hK,_⟩, htop⟩ := hp
  have hU : 0 < p.U := by unfold U; omega
  have hγx : p.gamma ≤ 2*p.x := by simp only [gamma,x,U]; omega
  have hAh : p.A ≤ p.h := by simp only [A,U]; omega
  have hAg := Int.mul_le_mul_of_nonneg_right hAh (Int.le_of_lt hg)
  have gg : 4*p.eps*p.s ≤ p.U*p.gamma := by
    unfold K at hK; simp only [U, Int.mul_assoc] at *; omega
  have low : 2*p.eps*p.s ≤ p.U*p.x := by
    have h := Int.mul_le_mul_of_nonneg_left hγx (Int.le_of_lt hU)
    expand_products; omega
  have hms : p.eps < p.h-p.m := by simp only [eps,beta,gamma,U] at *; omega
  have hl := Int.mul_lt_mul_of_pos_left hms hU
  have hr := Int.mul_le_mul_of_nonneg_left hcm (Int.le_of_lt hU)
  have ht : p.x+p.w+p.h-p.c ≤ 2*p.s := by
    simp only [alpha,a,s,x] at *; omega
  have hu := Int.mul_le_mul_of_nonneg_left ht (Int.le_of_lt hU)
  refine ⟨hpaid, ?_, gg, hγx, ?_, ?_⟩
  all_goals simp only [U,eps] at *; expand_products; omega

theorem degreeRange (p : Params) (hp : p.Laws) :
    p.U < 4*p.c ∧ p.c ≤ p.m ∧ p.m < p.h ∧ p.h < p.D ∧ p.D < p.U := by
  have hh := hp.half
  have paid := hp.paid
  have hc := hp.mean
  have hε := hp.subcap
  have ⟨hcm,hmt,htD⟩ := hp.degrees
  obtain ⟨_,_,hs,_,_,_,_,has,_,_,_,_,hg,_,_⟩ := signs p hp
  have βhi : p.beta < 3*p.h := by unfold eps at hε; omega
  have h₁ := Int.mul_lt_mul_of_pos_right βhi hs
  have h₂ := Int.mul_lt_mul_of_pos_left paid hh
  have hc4 : p.h < 2*p.c := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hh)
    simp only [U] at hc; expand_products; omega
  have hβ : 0 < p.beta := by unfold beta; omega
  have hsβ := Int.mul_pos hβ hs
  have hU : 0 < p.U := by unfold U; omega
  have hcl : p.c < p.h := by
    have h : p.U*0 < p.U*(p.h-p.c) := by rw [Int.mul_zero,hc]; exact hsβ
    have := Int.lt_of_mul_lt_mul_left h (Int.le_of_lt hU); omega
  have ht := hp.top
  simp only [U,gamma,eps,beta,alpha] at *
  exact ⟨by omega,hcm,by omega,by omega,by omega⟩

/-- A degree cap on an occupied triangle follows from any safe pair on it
and the complementary degree bound; no assumption about the other pairs. -/
theorem safePairCap (p : Params) (d₁ d₂ d₃ : Int)
    (hs : (d₁+d₂ ≤ p.m+p.t ∧ d₃ ≤ p.D) ∨ (d₁+d₂ ≤ p.m+p.D ∧ d₃ ≤ p.t)) :
    d₁+d₂+d₃ ≤ p.beta := by unfold beta; omega

def lambdaH (p : Params) (topSize : Int) := p.q*topSize-p.U*p.a

/-- Fresh completed-cut row data. `degreeSum` is the integral of the two
Y-wing endpoint degrees (scale U²); purchases are their integrated lambda
rows (scale U³). Neither endpoint can buy any of H. All four integrated
tests make sense, and vanish on the empty family, when w = 0. -/
structure CutRows (p : Params) where
  (topSize degreeSum buyX buyY : Int)
  topPrice : p.U*p.a ≤ p.A*topSize
  pairCap : degreeSum ≤ p.w*(p.D+p.m)
  row : buyX+buyY = 2*p.w*p.U*p.c-p.A*degreeSum
  xBudget : buyX ≤ 2*p.w*p.Z
  yBudget : buyY ≤ 2*p.w*(p.Zt-p.lambdaH topSize)

/-- 3011 / 3020 / 3034 M2: `Zt ≥ T*a/A + A*M/2`, with denominators
cleared. This uses a first-moment pair cap, not an unconditional variance bound. -/
theorem guardedWing (p : Params) (k : p.CutRows) (hw : 0 < p.w)
    (hA : 0 < p.A) (hq : 0 ≤ p.q) :
    2*p.U*p.T*p.a+p.A*p.A*p.M ≤ 2*p.A*p.Zt := by
  have hcap := Int.mul_le_mul_of_nonneg_left k.pairCap (Int.le_of_lt hA)
  have hx := k.xBudget
  have hy := k.yBudget
  have hr := k.row
  have hwgt : p.w*(p.A*p.M) ≤ p.w*(2*(p.Zt-p.lambdaH k.topSize)) := by
    simp only [Z, M] at *
    expand_products; omega
  have hwing := Int.le_of_mul_le_mul_left hwgt hw
  have hprice := Int.mul_le_mul_of_nonneg_left k.topPrice hq
  have htop : p.U*p.T*p.a ≤ p.A*p.lambdaH k.topSize := by
    simp only [lambdaH, A, T] at *; expand_products; omega
  have hwing' := Int.mul_le_mul_of_nonneg_left hwing (Int.le_of_lt hA)
  expand_products; omega

private theorem cancelScale (u x c s a b : Int) (hu : 0 < u) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hx : u*x ≤ c*s) (hc : a*c ≤ b*u) : a*x ≤ b*s := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hx ha
  have h₂ := Int.mul_le_mul_of_nonneg_right hc hs
  apply Int.le_of_mul_le_mul_left (a := u) _ hu
  expand_products; omega

/-- Physical and ratio bounds for the 3000/3003 base boxes. In particular
`X ≤ 68/125`, `G ≤ 136/125`, `q < .94`, and `w/s < 1/2`. -/
theorem numericalBox (p : Params) (hp : p.Laws)
    (lo : 182*p.U ≤ 125*p.beta) (hi : 125*p.beta ≤ 183*p.U) :
    23*p.U < 1000*p.s ∧ 6*p.s < p.U ∧ 100*p.q < 94*p.U ∧
    0 < p.x ∧ 125*p.x ≤ 68*p.s ∧ 125*p.gamma ≤ 136*p.s ∧ 2*p.w < p.s := by
  obtain ⟨hA, _, hs, hw, _, _, _, _, _, _, _, _, hg, _, _⟩ := signs p hp
  obtain ⟨paid, floor, _, gx, ceil, wceil⟩ := boxBounds p hp
  have hu : 0 < p.U := by have := hp.half; unfold U; omega
  have hε := hp.subcap
  have hεlo : 9*p.U ≤ 250*p.eps := by simp only [U,eps] at *; omega
  have hεhi : 125*(p.h+p.eps) ≤ 68*p.U := by simp only [U,eps] at *; omega
  have hratio := cancelScale p.U (p.x+p.w) _ p.s 125 68 hu (Int.le_of_lt hs)
    (by decide) ceil hεhi
  have gceil : 125*p.gamma ≤ 136*p.s := by omega
  have qtest : 100*p.q < 94*p.U := by
    have hAg := Int.mul_le_mul_of_nonneg_left gceil (Int.le_of_lt hA)
    have hδs := Int.mul_le_mul_of_nonneg_right hεlo (Int.le_of_lt hs)
    have hk := hp.anchors.1
    have h : (9*p.U)*p.s ≤ (136*p.A)*p.s := by
      simp only [K] at hk
      simp only [Int.mul_assoc, Int.mul_left_comm p.A (125:Int),
        Int.mul_left_comm p.A (136:Int)] at *; omega
    have := (Int.mul_le_mul_right hs).mp h
    simp only [A] at this; omega
  have smin : 23*p.U < 1000*p.s := by
    have h := Int.mul_le_mul_of_nonneg_left hεlo (Int.le_of_lt hu)
    have m : 2*p.beta ≤ 3*p.U := by simp only [eps,U] at *; omega
    have m' := Int.mul_le_mul_of_nonneg_right m (Int.le_of_lt hs)
    have r : p.U*(23*p.U) < p.U*(1000*p.s) := by
      simp only [Int.mul_assoc, Int.mul_left_comm p.U (9:Int),
        Int.mul_left_comm p.U (250:Int), Int.mul_left_comm p.U (23:Int),
        Int.mul_left_comm p.U (1000:Int)] at *
      have hsq := Int.mul_pos hu hu
      omega
    exact Int.lt_of_mul_lt_mul_left r (Int.le_of_lt hu)
  have whalf : 2*p.w < p.s := by
    have epos := Int.mul_pos hε hs
    have r : p.h*(2*p.w) < p.h*p.s := by
      simp only [U] at wceil; expand_products; omega
    exact Int.lt_of_mul_lt_mul_left r (Int.le_of_lt hp.half)
  refine ⟨smin, ?_, qtest, by omega, by omega, gceil, whalf⟩
  unfold U; omega

/-- A rational consistency check on the *same* hypotheses, not claimed to be
a minimizing graphon. The actual algebraic butterfly is verified below. -/
def emptyExample : Params := ⟨768,1152,648,748,844,523,96,72,0,0⟩

theorem emptyExampleFails : emptyExample.Laws ∧ Nonempty emptyExample.CutRows ∧
    emptyExample.w = 0 ∧ emptyExample.K = 0 ∧ 0 < emptyExample.A ∧
    2*emptyExample.A*emptyExample.Zt <
      2*emptyExample.U*emptyExample.T*emptyExample.a+emptyExample.A*emptyExample.A*emptyExample.M := by
  refine ⟨?_, ⟨⟨672,0,0,0,?_,?_,?_,?_,?_⟩⟩, ?_⟩
  · constructor <;> decide
  all_goals decide
end Params

/-- Surviving-wing payment. `v=w` above the middle threshold and `v=0`
below it. `j,k,ψ` are bottom spoke entries, not degrees or prices. -/
theorem survivingWingBill (U b Q v C e j k ψ : Int) (hb : 0 ≤ b)
    (hQ : 0 ≤ Q) (hv : 0 ≤ v) (hs : j+k=U+ψ) (hj : ψ ≤ j) (hk : ψ ≤ k)
    (hmix : e ≤ b*ψ) (hrow : U*b+e+Q*j+v*k ≤ U*C) :
    U*b*min Q v + e*max Q v ≤ b*(U*(C-b)-e) := by
  rcases Int.le_total Q v with h | h
  · rw [Int.min_eq_left h, Int.max_eq_right h]
    have h₁ := Int.mul_le_mul_of_nonneg_left hk (Int.sub_nonneg.mpr h)
    have h₂ := congrArg (fun z : Int => Q*z) hs
    have h₃ : U*Q+ψ*v ≤ U*(C-b)-e := by expand_products; omega
    have h₄ := Int.mul_le_mul_of_nonneg_left h₃ hb
    have h₅ := Int.mul_le_mul_of_nonneg_right hmix hv
    expand_products; omega
  · rw [Int.min_eq_right h, Int.max_eq_left h]
    have h₁ := Int.mul_le_mul_of_nonneg_left hj (Int.sub_nonneg.mpr h)
    have h₂ := congrArg (fun z : Int => v*z) hs
    have h₃ : U*v+ψ*Q ≤ U*(C-b)-e := by expand_products; omega
    have h₄ := Int.mul_le_mul_of_nonneg_left h₃ hb
    have h₅ := Int.mul_le_mul_of_nonneg_right hmix hQ
    expand_products; omega

/-- 3003 missing-top quadratic: this is independent of every grid check.
All inputs here have the same scale, including e and C = m-c. -/
theorem missingTopQuadratic (b Q w s α e C : Int)
    (hw : 0 ≤ w) (hs : b+Q+w = s) (hQ : α+b ≤ Q) (he : 0 ≤ e)
    (hbill : e*Q ≤ b*(C-b-e)) :
    2*b ≤ s-α ∧ e*α ≤ b*(C-2*e-b) ∧ 4*e*α ≤ (C-2*e)*(C-2*e) := by
  have h := Int.mul_le_mul_of_nonneg_left hQ he
  let z := C-2*e-2*b
  have hz : 0 ≤ z*z := by
    cases Int.le_total z 0 with
    | inl h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    | inr h => exact Int.mul_nonneg h h
  dsimp [z] at hz
  expand_products; exact ⟨by omega, by omega, by omega⟩

/-- 3000's actual paired reciprocal second-moment bound. For prices u/S,v/S
and k=S/u+S/v this is `(S/u-S/v)² ≤ k(k-4)` after clearing. -/
theorem reciprocalMoment (S u v : Int) (hu : 0 < u) (hv : 0 < v) (hp : u+v ≤ S) :
    S*(u-v)*(u-v) ≤ (u+v)*(S*(u+v)-4*u*v) := by
  have h := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hu hv)) (Int.sub_nonneg.mpr hp)
  expand_products; omega

structure Moments where (mass first second : Int)
def moments : List (Int × Int) → Moments
  | [] => ⟨0,0,0⟩
  | (u,x)::xs =>
    let m := moments xs
    ⟨u+m.mass,u*x+m.first,u*x*x+m.second⟩

/-- Finite weighted Cauchy--Schwarz, including zero and empty measures.
The second assertion is the nonnegative integral of `(x-z)²`. -/
theorem weightedCauchy (xs : List (Int × Int)) (hw : ∀ v ∈ xs, 0 ≤ v.1) :
    (moments xs).first*(moments xs).first ≤ (moments xs).mass*(moments xs).second ∧
    ∀ z, 0 ≤ (moments xs).second-2*z*(moments xs).first+z*z*(moments xs).mass := by
  induction xs with
  | nil =>
    refine ⟨Int.le_refl _, fun z => ?_⟩
    change 0 ≤ (0:Int)-2*z*0+z*z*0
    rw [Int.mul_zero,Int.mul_zero]; decide
  | cons v xs ih =>
    obtain ⟨u,x⟩ := v
    have hu := hw (u,x) (List.mem_cons_self ..)
    obtain ⟨hh,hz⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    constructor
    · have h := Int.mul_nonneg hu (hz x)
      simp only [moments]; expand_products; omega
    · intro z
      have hsq : 0 ≤ (x-z)*(x-z) := by
        cases Int.le_total (x-z) 0 with
        | inl h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
        | inr h => exact Int.mul_nonneg h h
      have h := Int.mul_nonneg hu hsq
      have hj := hz z
      simp only [moments]; expand_products; omega

namespace Butterfly

/- The endpoint is not rational. Name it by its integer polynomial and
shrinking, sign-bracketing rational intervals. No rounded value of y is
substituted into a purported exact equality. -/
def P : List Int := [-215708,617212,-697963,379016,-86712,-832,1744,384]
def L : Int := 14638772269613257139275579560532124000406
def N : Int := 10^40

/-- `d^cs.length` times the polynomial at `n/d` (ascending coefficients). -/
def hom : List Int → Int → Int → Int
  | [], _, _ => 0
  | c::cs, n, d => c*d^(cs.length+1) + n*hom cs n d

private theorem homScale (cs : List Int) (n d k : Int) :
    hom cs (k*n) (k*d) = k^cs.length * hom cs n d := by
  induction cs with
  | nil => simp [hom]
  | cons c cs ih =>
    simp only [hom, List.length_cons]
    rw [ih]
    simp only [Int.mul_pow,Int.pow_succ,Int.mul_add,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

/-- The bracket is `[l/d,(l+1)/d]`. -/
structure Bracket where (l d : Int)
def Bracket.valid (b : Bracket) := 0 < b.d ∧ hom P b.l b.d ≤ 0 ∧ 0 ≤ hom P (b.l+1) b.d
def Bracket.next (b : Bracket) : Bracket :=
  if hom P (2*b.l+1) (2*b.d) ≤ 0 then ⟨2*b.l+1,2*b.d⟩ else ⟨2*b.l,2*b.d⟩

private theorem nextSpec (b : Bracket) (hb : b.valid) :
    b.next.valid ∧ b.next.d=2*b.d ∧ 2*b.l ≤ b.next.l ∧ b.next.l+1 ≤ 2*(b.l+1) := by
  obtain ⟨hd,hlo,hhi⟩ := hb
  have hl := Int.mul_nonpos_of_nonneg_of_nonpos (by decide : 0 ≤ (2:Int)^P.length) hlo
  have hr := Int.mul_nonneg (by decide : 0 ≤ (2:Int)^P.length) hhi
  rw [← homScale P b.l b.d 2] at hl
  rw [← homScale P (b.l+1) b.d 2] at hr
  unfold Bracket.next
  split <;> rename_i hm
  all_goals dsimp only [Bracket.valid]
  · have eq : 2*b.l+1+1 = 2*(b.l+1) := by omega
    exact ⟨⟨by omega,hm,eq ▸ hr⟩,rfl,by omega,by omega⟩
  · exact ⟨⟨by omega,hl,by omega⟩,rfl,by omega,by omega⟩

def bracket : Nat → Bracket
  | 0 => ⟨L,N⟩
  | n+1 => (bracket n).next

theorem rootName (n : Nat) :
    (bracket n).valid ∧ (bracket n).d = 2^n*N ∧
    2*(bracket n).l ≤ (bracket (n+1)).l ∧ (bracket (n+1)).l+1 ≤ 2*((bracket n).l+1) := by
  have base : (bracket 0).valid := by unfold Bracket.valid; decide +kernel
  have h : (bracket n).valid ∧ (bracket n).d = 2^n*N := by
    induction n with
    | zero => exact ⟨base,by simp [bracket]⟩
    | succ i ih =>
      have h := nextSpec (bracket i) ih.1
      refine ⟨h.1, ?_⟩
      rw [bracket,h.2.1,ih.2,Int.pow_succ]
      ac_rfl
  exact ⟨h.1,h.2,(nextSpec _ h.1).2.2⟩

private theorem inside (n : Nat) :
    L*(bracket n).d ≤ N*(bracket n).l ∧ N*((bracket n).l+1) ≤ (L+1)*(bracket n).d := by
  induction n with
  | zero => change L*N ≤ N*L ∧ N*(L+1) ≤ (L+1)*N; decide +kernel
  | succ i ih =>
    have h := nextSpec (bracket i) (rootName i).1
    change L*(bracket i).next.d ≤ N*(bracket i).next.l ∧
      N*((bracket i).next.l+1) ≤ (L+1)*(bracket i).next.d
    have hl := Int.mul_le_mul_of_nonneg_left h.2.2.1 (by decide : 0 ≤ N)
    have hr := Int.mul_le_mul_of_nonneg_left h.2.2.2 (by decide : 0 ≤ N)
    rw [h.2.1]
    obtain ⟨a,b⟩ := ih
    constructor <;> expand_products <;> omega

/- In the basis 1,z,...,z^6, z=384*y, the modulus 384^6*P(z/384)
is monic. `shift` replaces z^7 by its six-degree remainder. -/
structure Seven where
  (a b c d e f g : Int)
deriving DecidableEq

namespace Seven
def scale (k : Int) (x : Seven) : Seven :=
  ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f,k*x.g⟩
def add (x y : Seven) : Seven :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g⟩
def relation : Seven :=
  ⟨215708*384^6,-(617212*384^5),697963*384^4,-(379016*384^3),86712*384^2,832*384,-1744⟩
def shift (x : Seven) : Seven :=
  add ⟨0,x.a,x.b,x.c,x.d,x.e,x.f⟩ (relation.scale x.g)
def mul (x y : Seven) : Seven :=
  [x.a,x.b,x.c,x.d,x.e,x.f].foldr (fun c r => add (scale c y) (shift r)) (scale x.g y)
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.ofNat
variable {R : Type} [CommRing R]
local instance : Std.Associative (α := R) (· + ·) := ⟨Semiring.add_assoc⟩
local instance : Std.Commutative (α := R) (· + ·) := ⟨Semiring.add_comm⟩
local instance : Std.Associative (α := R) (· * ·) := ⟨Semiring.mul_assoc⟩
local instance : Std.Commutative (α := R) (· * ·) := ⟨CommSemiring.mul_comm⟩

def eval (z : R) (v : Seven) : R :=
  v.a+z*(v.b+z*(v.c+z*(v.d+z*(v.e+z*(v.f+z*v.g)))))

def monicRoot (z : R) : Prop := z*(z*(z*(z*(z*(z*z))))) = eval z relation

local macro "collect_terms" : tactic =>
  `(tactic| simp only [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_zero,
    Semiring.left_distrib,Semiring.right_distrib,Semiring.zero_mul,Semiring.mul_zero,
    Semiring.add_zero,AddCommMonoid.zero_add] <;> ac_rfl)

private theorem evalAdd (z : R) (u v : Seven) : eval z (add u v) = eval z u + eval z v := by
  unfold eval add; collect_terms
private theorem evalScale (z : R) (k : Int) (u : Seven) :
    eval z (scale k u) = (k:R)*eval z u := by unfold eval scale; collect_terms
private theorem evalShift (z : R) (hr : monicRoot z) (u : Seven) :
    eval z (shift u) = z*eval z u := by
  rw [shift,evalAdd,evalScale,← hr]
  unfold eval; collect_terms

/-- Multiplication of the finite power-basis representatives is multiplication
at the root in *any* commutative ring, not an unchecked numerical rule. -/
theorem evalMul (z : R) (hr : monicRoot z) (u v : Seven) :
    eval z (mul u v) = eval z u * eval z v := by
  simp only [mul,List.foldr_cons,List.foldr_nil,evalAdd,evalShift z hr,evalScale]
  generalize eval z v = k
  unfold eval; collect_terms

def term (c : Int) (i : Nat) (n d : Int) := c*n^i*d^(6-i)
def endpt (c : Int) := 384*(if c < 0 then L+1 else L)
def loTerm (c : Int) (i : Nat) := term c i (endpt c) N
def atFraction (x : Seven) (n d : Int) :=
  term x.a 0 n d + term x.b 1 n d + term x.c 2 n d + term x.d 3 n d +
    term x.e 4 n d + term x.f 5 n d + term x.g 6 n d

/-- Termwise lower bound for `N^6 * x(z)`, valid throughout the isolator:
the upper endpoint is used for negative coefficients, the lower otherwise. -/
def lower (x : Seven) : Int :=
  loTerm x.a 0 + loTerm x.b 1 + loTerm x.c 2 + loTerm x.d 3 +
    loTerm x.e 4 + loTerm x.f 5 + loTerm x.g 6

private theorem powMono (i : Nat) {a b : Int} (ha : 0 ≤ a) (hle : a ≤ b) :
    a^i ≤ b^i := by
  induction i with
  | zero => simp only [Int.pow_zero]; exact Int.le_refl _
  | succ i ih =>
    simp only [Int.pow_succ]
    exact Int.mul_le_mul ih hle ha (Int.pow_nonneg (Int.le_trans ha hle))

private theorem termBound (c : Int) (i : Nat) (hi : i ≤ 6) (n d : Int) (hd : 0 < d)
    (hl : (384*L)*d ≤ N*n) (hh : N*n ≤ (384*(L+1))*d) :
    loTerm c i*d^6 ≤ term c i n d*N^6 := by
  have hN : 0 ≤ N := by decide
  have hlo := Int.mul_nonneg (by decide : 0 ≤ 384*L) (Int.le_of_lt hd)
  have hn := Int.le_trans hlo hl
  have h : c*((endpt c)*d)^i ≤ c*(N*n)^i := by
    unfold endpt; split <;> rename_i h
    · exact Int.mul_le_mul_of_nonpos_left (Int.le_of_lt h) (powMono i hn hh)
    · exact Int.mul_le_mul_of_nonneg_left (powMono i hlo hl) (by omega)
  have hd6 : d^i*d^(6-i) = d^6 := by rw [← Int.pow_add,Nat.add_sub_of_le hi]
  have hn6 : N^i*N^(6-i) = N^6 := by rw [← Int.pow_add,Nat.add_sub_of_le hi]
  have hm := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg
    (Int.pow_nonneg (n := N) (m := 6-i) hN) (Int.pow_nonneg (n := d) (m := 6-i) (Int.le_of_lt hd)))
  unfold loTerm term
  rw [← hd6,← hn6]
  simpa only [Int.mul_pow,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using hm

/-- The sign test holds uniformly at every rational point of the isolating
interval. `n/d` is a coordinate for z (not y). -/
theorem lowerSound (x : Seven) (n d : Int) (hd : 0 < d)
    (hl : (384*L)*d ≤ N*n) (hh : N*n ≤ (384*(L+1))*d) :
    x.lower*d^6 ≤ x.atFraction n d*N^6 := by
  simp only [lower,atFraction,Int.add_mul]
  repeat' apply Int.add_le_add
  all_goals exact termBound _ _ (by decide) n d hd hl hh
end Seven

/-- Exact polynomial divided by a constant ordinary integer denominator.
Equality tests cross-multiply; strict positivity tests a rigorous lower bound. -/
structure Alg where
  num : Seven
  den : Int

namespace Alg
def lit (n : Int) (d : Int := 1) : Alg := ⟨⟨n,0,0,0,0,0,0⟩,d⟩
def fromY (v : Seven) (d : Int) : Alg :=
  ⟨⟨v.a*384^6,v.b*384^5,v.c*384^4,v.d*384^3,v.e*384^2,v.f*384,v.g⟩,d*384^6⟩
instance (n : Nat) : OfNat Alg n := ⟨lit n⟩
instance : Add Alg := ⟨fun x y => ⟨(x.num.scale y.den).add (y.num.scale x.den),x.den*y.den⟩⟩
instance : Sub Alg := ⟨fun x y => ⟨(x.num.scale y.den).add (y.num.scale (-x.den)),x.den*y.den⟩⟩
instance : Mul Alg := ⟨fun x y => ⟨x.num.mul y.num,x.den*y.den⟩⟩
def eqAt (x y : Alg) : Bool :=
  0 < x.den && 0 < y.den && x.num.scale y.den == y.num.scale x.den
def pos (x : Alg) : Bool := 0 < x.den && 0 < x.num.lower

open Lean.Grind
attribute [local instance] Ring.intCast
theorem eqAtSound {R : Type} [CommRing R] (z : R) (x y : Alg) (h : x.eqAt y) :
    (y.den:R)*Seven.eval z x.num = (x.den:R)*Seven.eval z y.num := by
  have v : x.num.scale y.den = y.num.scale x.den := by
    simp only [eqAt,Bool.and_eq_true,beq_iff_eq] at h; exact h.2
  rw [← Seven.evalScale,← Seven.evalScale,v]
end Alg

def y : Alg := ⟨⟨0,1,0,0,0,0,0⟩,384⟩
def half := Alg.lit 1 2
def r := Alg.fromY ⟨2087287118380,-4546009646316,3647162836839,-1175148356062,
  35999760396,32651578760,5437384896⟩ 6239096
def top := Alg.fromY ⟨-897349590805442,1956896865361493,-1571681009591138,
  507005830542492,-15638942312808,-14107111631584,-2346981455616⟩ 55047544008
def k := Alg.fromY ⟨6626666479007882,-14443567467948737,11595329784022376,
  -3738766494220104,115014759184416,103971181663984,17304041519232⟩ 55047544008
def f := Alg.fromY ⟨-10045596996857,21889180735232,-17568348779667,5663197988568,
  -173944326092,-157437176576,-26208097536⟩ 13258079
def A := Alg.fromY ⟨-2455847303260,5348307876519,-4290502235256,1382355554024,
  -42341964544,-38407858640,-6396131712⟩ 43673672

def rDen := 4*y*y*y-428*y*y+1269*y-953
def topDen := 25500*y*y*y-203232*y*y+389219*y-214046
def q := 1-A
def T := 2*q-1
def ell := half*k*r
def j := half*k*(4*r*r-5*r+2)
def wing := 1-top-j-ell
def D := j+wing+f*ell
def t := top+ell
def m := j+f*top
def di := top+half*k
def b := q*ell
def Q := Alg.lit 1 4*wing
def a := b+Q
def s := A*top
def w := s-b-Q
def c := half-y*s
def M := D-m
def Z := c-A*D
def Zt := c-A*t
def K := A*(D+t-1)-2*(3*half-y)*s
def wingGap := Zt-T*top-half*A*M

def derivative := Alg.fromY ⟨617212,-1395926,1137048,-346848,-4160,10464,2688⟩ 1

/-- Opposite endpoint signs and a strictly positive derivative on the whole
isolator, plus the defining polynomial evaluated in the power basis. -/
theorem isolator :
    146* N < 100*L ∧ 1000*(L+1) < 1464*N ∧
    hom P L N < 0 ∧ 0 < hom P (L+1) N ∧
    (P.foldr (fun c rest => Alg.lit c + y*rest) 0).eqAt 0 ∧
    (P.drop 1).zipIdx.map (fun (c,i) => c*((i+1:Nat):Int)) =
      [617212,-1395926,1137048,-346848,-4160,10464,2688] ∧ derivative.pos := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem sourceCoordinates :
    rDen.pos ∧ topDen.pos ∧ (r-1).pos ∧ top.pos ∧
    (r*rDen).eqAt (76*y*y*y-388*y*y+703*y-436) ∧
    (top*topDen).eqAt (0-13988*y*y*y+69464*y*y-131761*y+87992) ∧
    (2*r*(r-1)*(r-1)*k).eqAt (r-(r+2)*top) ∧
    (top*(1-f)).eqAt (2*k*r*(r-1)) ∧ (2*r*A).eqAt 1 := by decide +kernel

set_option maxRecDepth 8192 in
theorem butterflyProfile :
    top.pos ∧ j.pos ∧ ell.pos ∧ wing.pos ∧ k.pos ∧ (2*wing-k).pos ∧
    f.pos ∧ (1-f).pos ∧ A.pos ∧ (half-A).pos ∧
    (D-t).pos ∧ (t-di).pos ∧ (di-m).pos ∧ m.pos ∧
    (top*D+j*t+ell*m+wing*di).eqAt half ∧
    (D+t+m).eqAt y ∧ (D+2*di).eqAt y ∧ (y-3*di).pos := by decide +kernel

set_option maxRecDepth 8192 in
/-- `top=a/A`, so `wingGap` really is `Zt-T*a/A-A*M/2`. The last
two strict tests enclose the gap in (-.013461,-.013460), not at zero. -/
theorem butterflyBoundary :
    w.eqAt 0 ∧ K.eqAt 0 ∧ b.pos ∧ Q.pos ∧ A.pos ∧ M.pos ∧
    a.eqAt (A*top) ∧ Zt.eqAt (T*top) ∧ (T*(a+b)-A*(Z+K)).pos ∧
    wingGap.eqAt (0-half*A*M) ∧
    (wingGap-Alg.lit (-13461) 1000000).pos ∧ (Alg.lit (-13460) 1000000-wingGap).pos := by
  decide +kernel

/-- The strict negative upper bound also holds along the entire constructive
root name for the reduced slack coordinate. No rational root is assumed. -/
theorem rootMargin (n : Nat) :
    0 < (Alg.lit (-13460) 1000000-wingGap).num.atFraction
      (384*(bracket n).l) (bracket n).d := by
  let u := Alg.lit (-13460) 1000000-wingGap
  have hl := (inside n).1
  have hr := (inside n).2
  have hb := (rootName n).1.1
  have h₁ := Int.mul_le_mul_of_nonneg_left hl (by decide : (0:Int) ≤ 384)
  have h₂ := Int.mul_le_mul_of_nonneg_left (Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (show (bracket n).l ≤ (bracket n).l+1 by omega)
      (by decide : 0 ≤ N)) hr)
    (by decide : (0:Int) ≤ 384)
  have lo : (384*L)*(bracket n).d ≤ N*(384*(bracket n).l) := by
    simpa only [Int.mul_assoc,Int.mul_left_comm N (384:Int)] using h₁
  have hi : N*(384*(bracket n).l) ≤ (384*(L+1))*(bracket n).d := by
    simpa only [Int.mul_assoc,Int.mul_left_comm N (384:Int)] using h₂
  have h := Seven.lowerSound u.num _ _ hb lo hi
  have bound : 0 < u.num.lower := by decide +kernel
  have pos := Int.lt_of_lt_of_le (Int.mul_pos bound (Int.pow_pos hb)) h
  apply Int.lt_of_mul_lt_mul_right _ (Int.pow_nonneg (n := N) (m := 6) (by decide))
  simpa only [Int.zero_mul] using pos

end Butterfly


end Erdos1033.StructuralCore
