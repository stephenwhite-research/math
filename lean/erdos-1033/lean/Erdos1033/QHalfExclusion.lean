import Erdos1033.QBoxes
import Erdos1033.QCoefficients

namespace Erdos1033.QHalf
open Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
  [Std.IsLinearOrder K] [OrderedRing K]

/-- Necessary Leaf 4 bills on the half-price slice. `mass` is the lower-wing
    mass called `b` in the source; `qMass` is the upper-case `Q`, not the price. -/
structure HalfSlice (β s x mass qMass m c γ e : K) : Prop where
  betaLo : 263 ≤ 182*β
  betaHi : 125*β ≤ 183
  scalePos : 0 < s
  cEq : c = 1/2-β*s
  boxed : c-m/2+3*s-1/2 = 0
  gammaEq : γ = β-1-m
  eEq : e = γ-2*(3/2-β)*s
  reserve : 0 ≤ γ/2-2*(3/2-β)*s
  massLo : e ≤ mass
  massHi : mass ≤ s
  xLo : γ ≤ 2*x
  qLo : 0 ≤ qMass
  qAlpha : x+(β-1)*s-mass ≤ qMass
  qHi : qMass ≤ s-mass
  bill : qMass*(x+(β-1)*s-qMass) ≤ mass*(m-c-mass-e)
  raw : 0 ≤ (1/2-3*s)*x-(3/2-β)*s
  corrected : 0 ≤ (1/2-3*s)*x-(3/2-β)*s-(2*x-γ)*(1/4-β*s-x/2)

theorem halfPriceIdentities {β q A s m c γ e : K} (half : 2*q=1) (a : A=1-q)
    (c0 : c=1/2-β*s) (zeroExcess : c-q*m+3*s-A=0) (g0 : γ=β-1-m)
    (e0 : e=γ-2*(3/2-β)*s) :
    m=2*(3-β)*s ∧ m-c=(6-β)*s-1/2 ∧ γ=β-1-2*(3-β)*s ∧ e=β-1-(9-4*β)*s := by
  have hq : q = 1/2 := by grind only
  rw [hq] at a zeroExcess
  grind only

theorem lowDiscriminant (b : K) (bl : 263/182 ≤ b) (bu : b ≤ 727/500) :
    (hNum b 1)^2 < 4*hNum b 0*hNum b 2 := by
  have hh := hDisc b 0 bl bu (by grind) (by grind)
  change 0 < 4*hNum b 0*hNum b 2-(hNum b 1)^2 at hh
  grind only

private theorem cancelPos {d a b : K} (hd : 0 < d) (h : d*a < d*b) : a < b :=
  (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hd).mp h

private theorem cancelLe {d a b : K} (hd : 0 < d) (h : d*a ≤ d*b) : a ≤ b :=
  (Field.IsOrdered.mul_le_mul_iff_of_pos_left hd).mp h

private theorem denDiv (a d : K) (hd : 0 < d) : d*(a/d) = a := by
  have hn : d ≠ 0 := by grind
  have hi := Field.mul_inv_cancel hn
  rw [Field.div_eq_mul_inv]
  grind only

private theorem endpoints {q l u a bill : K} (hl : l ≤ q) (hu : q ≤ u)
    (h : q*(a-q) ≤ bill) : l*(a-l) ≤ bill ∨ u*(a-u) ≤ bill := by
  by_cases e : q+l ≤ a
  · have := OrderedRing.mul_nonneg (by grind : 0 ≤ q-l) (by grind : 0 ≤ a-q-l)
    left; grind only
  · have := OrderedRing.mul_nonneg (by grind : 0 ≤ u-q) (by grind : 0 ≤ q+u-a)
    right; grind only

private theorem massElim {s e b q α mc : K} (he : 0 < e) (heb : e ≤ b)
    (hα : α ≤ s) (hmc : mc-e < s) (hq : 0 ≤ q) (hql : α-b ≤ q) (hqu : q ≤ s-b)
    (bill : q*(α-q) ≤ b*(mc-b-e)) :
    α ≤ mc-e ∨ 0 ≤ s*(s-α)-e*(2*s-α+e-mc) := by
  have bp : 0 < b := by grind
  have high (h : (s-b)*(α-(s-b)) ≤ b*(mc-b-e)) :
      0 ≤ s*(s-α)-e*(2*s-α+e-mc) := by
    have := OrderedRing.mul_nonneg (by grind : 0 ≤ b-e) (by grind : 0 ≤ 2*s-α+e-mc)
    grind only
  by_cases ha : α ≤ b
  · rcases endpoints hq hqu bill with lo | hi
    · left; have hh : b*0 ≤ b*(mc-b-e) := by grind only
      have := cancelLe bp hh; grind only
    · exact Or.inr (high hi)
  · rcases endpoints hql hqu bill with lo | hi
    · left
      apply cancelLe bp
      grind only
    · exact Or.inr (high hi)

private theorem convexEnds {l x u v c : K} (hl : l ≤ x) (hu : x ≤ u)
    (ll : l^2+v*l+c < 0) (uu : u^2+v*u+c < 0) : x^2+v*x+c < 0 := by
  by_cases h : 0 ≤ x+l+v
  · have := OrderedRing.mul_nonneg (by grind : 0 ≤ u-x) (by grind : 0 ≤ u+x+v)
    grind only
  · have := OrderedRing.mul_nonneg (by grind : 0 ≤ x-l) (by grind : 0 ≤ -(x+l+v))
    grind only

set_option maxHeartbeats 1200000 in
theorem halfExcluded (β s x b q m c γ e : K) (h : HalfSlice β s x b q m c γ e) : False := by
  obtain ⟨bl,bu,sp,ce,box,ge,eeq,res,eb,bs,xg,qpos,ql,qu,bill,raw,corr⟩ := h
  have ah : x+(β-1)*s ≤ s := by grind only
  have me : m = 2*(3-β)*s := by grind only
  have mcEq : m-c = (6-β)*s-1/2 := by grind only
  have eEq : e = β-1-(9-4*β)*s := by grind only
  have gEq : γ = β-1-2*(3-β)*s := by grind only
  have dp : 0 < den β := by unfold den; grind only
  have smax : den β*s ≤ β-1 := by unfold den; grind only
  have ep : 0 < e := by
    have := OrderedRing.mul_pos (by grind : (0:K) < 3/2-β) sp
    grind only
  have disc : β^2+4*β-8 < 0 := by
    have := OrderedRing.mul_nonneg (by grind : (0:K) ≤ 183/125-β)
      (by grind : (0:K) ≤ 183/125+β+4)
    grind only
  have deficit : m-c-e < s := by
    have := OrderedRing.mul_le_mul_of_nonneg_right smax (by grind : (0:K) ≤ 14-5*β)
    apply cancelPos dp
    rw [mcEq,eEq]
    simp only [den] at this ⊢
    grind +distrib only
  have zdPos : 0 < 1/4-β*s-x/2 := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right smax (by grind : (0:K) ≤ 2+β)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left ah (by grind : 0 ≤ den β)
    apply cancelPos dp
    simp only [den] at *
    grind only
  have es : e < s := by
    by_cases h : e = s
    · have be : b = s := by grind only
      have qe : q = 0 := by grind only
      rw [be,qe] at bill
      have eq := OrderedRing.mul_neg_of_pos_of_neg sp (by grind : m-c-s-e < 0)
      grind only
    · grind only
  let α := x+(β-1)*s
  have fpos : 0 ≤ s*(s-α)-e*(2*s-α+e-(m-c)) := by
    rcases massElim ep eb ah deficit qpos ql qu bill with low | high
    · have se : 2*e ≤ s := by
        by_cases h : 2*e ≤ s
        · exact h
        · have hs : s < 128/1000 := by
            have := OrderedRing.mul_nonneg (by grind : (0:K) ≤ 183/125-β) (by grind : 0 ≤ s)
            grind only
          have hh := OrderedRing.mul_nonneg (by grind : (0:K) ≤ 7*β-10) (by grind : 0 ≤ s)
          grind only
      have h1 := OrderedRing.mul_nonneg (by grind : 0 ≤ s-2*e)
        (by grind : 0 ≤ s+e-(m-c))
      have h2 := OrderedRing.mul_nonneg (by grind : 0 ≤ s-e)
        (by dsimp [α]; grind : 0 ≤ m-c-e-α)
      grind only
    · exact high
  let u := (β-1)/den β-s
  have de := denDiv (β-1) (den β) dp
  have useq : den β*u = β-1-den β*s := by dsimp [u]; grind only
  have u0 : 0 ≤ u := cancelLe dp (by grind only)
  have uHi : u ≤ 3/20 := by
    apply cancelLe dp
    have := OrderedRing.mul_pos dp sp
    simp only [den] at *; grind only
  have sHi : s ≤ 3/20 := by
    have := OrderedRing.mul_nonneg (by grind : (0:K) ≤ 183/125-β) (by grind : 0 ≤ s)
    simp only [den] at smax; grind only
  have scaledS : ss β u = den β*s := by simp only [ss]; grind only
  have scaledE : ee β u = den β*e := by simp only [ee, scaledS]; grind only
  have scaledG : gg β u = den β*γ := by simp only [gg, scaledS]; grind only
  have scaledM : mc β u = den β*(m-c) := by simp only [mc, scaledS]; grind only
  let X := den β*x
  have gp : 0 < gap β u := by
    have := OrderedRing.mul_pos dp (by grind : 0 < s-e)
    simp only [gap,scaledS,scaledE]; grind only
  have zp : 0 < zz β u := by
    have := OrderedRing.mul_pos dp (by grind : (0:K) < 1/2-3*s)
    simp only [zz,scaledS]; grind only
  have d2 := OrderedRing.mul_pos dp dp
  have flo : gap β u*X ≤ fc β u := by
    have := OrderedRing.mul_nonneg (Preorder.le_of_lt d2) fpos
    dsimp only [α] at *
    simp only [fc,gap,scaledS,scaledE,scaledM,X]; grind only
  have xlo : ln β u ≤ zz β u*X := by
    have := OrderedRing.mul_nonneg (Preorder.le_of_lt d2) raw
    simp only [ln,zz,scaledS,X]; grind only
  have zdx : 0 < zd β u-X/2 := by
    have := OrderedRing.mul_pos dp zdPos
    simp only [zd,scaledS,X]; grind only
  have vge : 0 ≤ X^2+v1 β u*X+v0 β u := by
    have := OrderedRing.mul_nonneg (Preorder.le_of_lt d2) corr
    simp only [v1,v0,zz,zd,ln,scaledS,scaledG,X]; grind only
  have H : 0 ≤ hh β u := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left flo (Preorder.le_of_lt zp)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left xlo (Preorder.le_of_lt gp)
    simp only [hh]; grind only
  have jp : 0 < jj β u ∧ pp β u < 0 := by
    by_cases b1 : β ≤ 727/500
    · have := highU0 β u (by grind) b1 u0 uHi; grind only
    by_cases b2 : β ≤ 7303/5000
    · by_cases cut : u ≤ 7/1000
      · exact ⟨posJ1 β u (by grind) b2 u0 cut, by
          have := negP1 β u (by grind) b2 u0 cut; grind only⟩
      · have := highU1 β u (by grind) b2 (by grind) uHi; grind only
    · by_cases cut : u ≤ 9/1000
      · exact ⟨posJ2 β u (by grind) (by grind) u0 cut, by
          have := negP2 β u (by grind) (by grind) u0 cut; grind only⟩
      · have := highU2 β u (by grind) (by grind) (by grind) uHi; grind only
  let l := ln β u/zz β u
  let v := fc β u/gap β u
  have ll : zz β u*l = ln β u := denDiv _ _ zp
  have vv : gap β u*v = fc β u := denDiv _ _ gp
  have lx : l ≤ X := cancelLe zp (by grind only)
  have xv : X ≤ v := cancelLe gp (by grind only)
  have jl := jp.1
  have pl := jp.2
  have gl : gg β u < 2*l := by apply cancelPos zp; unfold jj at jl; grind only
  have neglo : l^2+v1 β u*l+v0 β u < 0 := by
    have := OrderedRing.mul_pos (by grind : 0 < 2*l-gg β u) (by grind : 0 < zd β u-l/2)
    simp only [v1,v0]; grind only
  have neghi : v^2+v1 β u*v+v0 β u < 0 := by
    apply cancelPos (OrderedRing.mul_pos gp gp)
    unfold pp at pl
    rw [← vv] at pl
    grind only
  have := convexEnds lx xv neglo neghi
  grind only

end Erdos1033.QHalf
