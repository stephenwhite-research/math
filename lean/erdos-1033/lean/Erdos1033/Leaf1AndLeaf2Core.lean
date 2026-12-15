import Std

/-!
Scalar cores of 2987 S4, 2968 §1 (the rational cutoff only), and 2988.
The ambient scalar type can be any linearly ordered field. The geometric
inputs (cut payments, window charges, and localization of cheap rows) are
arguments, not postulates about measurable graphons.
-/

namespace Erdos1033.LeafCore

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

private theorem sq (x : F) : 0 ≤ x ^ 2 := OrderedRing.sq_nonneg

private theorem nn {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b :=
  OrderedRing.mul_nonneg ha hb

omit [Std.LawfulOrderLT F] in
private theorem pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a*b :=
  OrderedRing.mul_pos ha hb

private theorem mulL {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c*a ≤ c*b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc

private theorem mulR {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a*c ≤ b*c :=
  OrderedRing.mul_le_mul_of_nonneg_right h hc

private theorem cancelPos {a b c : F} (hc : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  apply Classical.byContradiction; intro hn
  have := OrderedRing.mul_lt_mul_of_pos_left (show b < a by grind) hc
  grind

/-- The two discriminants, including the closed left endpoint `9/250`.
The second is four times the discriminant in the normalization of 2987. -/
theorem cutDiscriminants (d : F) (lo : 9 ≤ 250*d) (hi : 10*d ≤ 1) :
    4*d^2 - 28*d + 1 < 0 ∧ 16*d^2 - 40*d + 1 < 0 := by
  have := nn (a := d-9/250) (b := 28-4*(d+9/250)) (by grind) (by grind)
  have := nn (a := d-9/250) (b := 40-16*(d+9/250)) (by grind) (by grind)
  grind

private theorem positiveQuadratic (a b c z : F) (ha : 0 < a)
    (hd : b^2-4*a*c < 0) : 0 < a*z^2+b*z+c := by
  have hh := sq (2*a*z+b)
  apply Classical.byContradiction; intro hn
  have := mulL (show a*z^2+b*z+c ≤ 0 by grind) (show 0 ≤ 4*a by grind)
  grind

/-- S4's first obstruction, starting before the elimination of `h,ℓ,x`.
`gap` spells out `2Γ=2(c-(1-A)m)` at the endpoint `β=m+2D`. -/
theorem cutGapPositive (d x s A ℓ h b Γ : F)
    (lo : 9 ≤ 250*d) (hi : 10*d ≤ 1) (ap : 0 < A) (aq : A ≤ 1)
    (sp : 0 < s) (balance : A*x = d*s) (bottom : b = (1-A)*ℓ)
    (codegree : 2*x ≤ ℓ) (middle : 4*(s-b) ≤ 1-ℓ-h)
    (gap : 2*Γ = 1-(3-2*d)*s-(1-A)*(1-2*d-4*x)) (cheap : 0 ≤ Γ)
    (zeroPrices : Γ = 0 → A*h = s+b) : 0 < Γ := by
  apply Classical.byContradiction; intro hz
  have he : Γ = 0 := by grind
  have ht := zeroPrices he
  have hm := mulL middle (Std.le_of_lt ap)
  have hc := mulL codegree (sq (1-2*A))
  have h1 : (1+4*A)*s + 2*x*(1-2*A)^2 ≤ A := by
    rw [bottom] at hm ht
    grind
  let C := 3*A-2*d*(2-A)
  let T := A*(1+4*A)+2*d*(1-2*A)^2
  have h2 : s*T ≤ A^2 := by
    have hh := mulL h1 (Std.le_of_lt ap)
    have hx : A*(2*x*(1-2*A)^2) = 2*(d*s)*(1-2*A)^2 := by
      rw [← balance]; grind
    dsimp [T]; grind
  have h3 : s*C = A*(A+2*d*(1-A)) := by
    have hh := congrArg (fun z : F => A*z) gap
    have hx : A*((1-A)*4*x) = 4*(1-A)*(d*s) := by rw [← balance]; grind
    dsimp [C]; grind
  have dp : 0 < d := by grind
  have hq := nn (Std.le_of_lt dp) (show 0 ≤ 1-A by grind)
  have hp := pos ap (show 0 < A+2*d*(1-A) by grind)
  have Cpos : 0 < C := by
    apply Classical.byContradiction; intro hc'
    have := mulL (show C ≤ 0 by grind) (Std.le_of_lt sp)
    grind
  have h4 : A*((A+2*d*(1-A))*T) ≤ A*(A*C) := calc
    _ = (s*C)*T := by rw [h3]; grind
    _ = (s*T)*C := by grind
    _ ≤ A^2*C := mulR h2 (Std.le_of_lt Cpos)
    _ = _ := by grind
  have h5 := cancelPos ap h4
  have hd := (cutDiscriminants d lo hi).1
  have hdisc : (-(1+2*d))^2-4*2*(4*d) < 0 := by grind
  have term := positiveQuadratic 2 (-(1+2*d)) (4*d) A (by grind) hdisc
  have hp1 := pos ap term
  have hp2 := nn (nn (sq d) (show 0 ≤ 1-A by grind)) (sq (1-2*A))
  dsimp [T,C] at h5
  grind

/-- S4's other obstruction: two saturated shores would pay `s+b ≤ m-c`. -/
theorem cutNotBoth (d x s A ℓ b : F)
    (lo : 9 ≤ 250*d) (hi : 10*d ≤ 1) (aq : A ≤ 1)
    (small : 6*s < 1) (balance : A*x = d*s) (bottom : b = (1-A)*ℓ)
    (codegree : 2*x ≤ ℓ) (moment : (3*x+d)*s ≤ (1-A)*x) :
    ¬ 2*(s+b) ≤ (3-2*d)*s-2*d-4*x := by
  intro payment
  have := mulL codegree (show 0 ≤ 1-A by grind)
  have hx : 8*x ≤ (1+2*d)*s-2*d := by grind
  have hm := mulL hx (show 0 ≤ 1-3*s by grind)
  have hd := (cutDiscriminants d lo hi).2
  have hdisc : (8*d-1)^2-4*(3+6*d)*(2*d) < 0 := by grind
  have := positiveQuadratic (3+6*d) (8*d-1) (2*d) s (by grind) hdisc
  grind

/-- Cauchy's inequality for the middle slots, with total price `2z`
and second moment at most `z`; includes zero middle mass. -/
theorem middleMassFloor (j z second : F) (jp : 0 ≤ j) (cost : second ≤ z)
    (cauchy : 4*z^2 ≤ j*second) : 4*z ≤ j := by
  by_cases zp : 0 < z
  · have := mulL cost jp
    exact cancelPos zp (by grind)
  · grind

/-- Any cut furnishing S4's measured bills has exactly one saturated shore.
`E₀,E₁` are the exterior shore masses, `g₀,g₁` their cheap deficits, and
`p₀,p₁` their top payments. Cheap rows fill the opposite exterior and `L`,
so their integrated degree is at most `D Γ` (`cheapCost`). On each shore
the missed bottom mass of a top is at most its unfilled capacity (`missed`).
Saturation here is the numerical equality `ℓ + E_opposite = D`. -/
theorem cutSaturation (d x s A ℓ h b Γ second E₀ E₁ g₀ g₁ p₀ p₁ : F)
    (lo : 9 ≤ 250*d) (hi : 10*d ≤ 1) (ap : 0 < A) (aq : A ≤ 1)
    (sp : 0 < s) (small : 6*s < 1)
    (price : 1-A-3*s = 2*(1/2-(3/2-d)*s-A*(1/2+x)))
    (bottom : b = (1-A)*ℓ) (codegree : 2*x ≤ ℓ) (mass : 0 ≤ 1-ℓ-h)
    (cost : second ≤ s-b) (cauchy : 4*(s-b)^2 ≤ (1-ℓ-h)*second)
    (gap : 2*Γ = 1-(3-2*d)*s-(1-A)*(1-2*d-4*x)) (cheap : 0 ≤ Γ)
    (zeroPrices : Γ = 0 → A*h = s+b)
    (room₀ : 1/2+x ≤ ℓ+E₁) (room₁ : 1/2+x ≤ ℓ+E₀)
    (g₀p : 0 ≤ g₀) (g₁p : 0 ≤ g₁) (split : Γ = g₀+g₁)
    (cheapCost : g₀*(ℓ+E₁)+g₁*(ℓ+E₀) ≤ (1/2+x)*Γ)
    (missed : ℓ*(2*(s+b)-(3-2*d)*s+2*d+4*x) ≤
      2*((ℓ+E₁-(1/2+x))*p₀+(ℓ+E₀-(1/2+x))*p₁))
    (moment : (3*x+d)*s ≤ (1-A)*x) :
    0 < Γ ∧ ((ℓ+E₁ = 1/2+x ∧ 1/2+x < ℓ+E₀) ∨
      (ℓ+E₀ = 1/2+x ∧ 1/2+x < ℓ+E₁)) := by
  have balance : A*x = d*s := by grind
  have middle := middleMassFloor (1-ℓ-h) (s-b) second mass cost cauchy
  have hp := cutGapPositive d x s A ℓ h b Γ lo hi ap aq sp balance bottom
    codegree middle gap cheap zeroPrices
  have hn := cutNotBoth d x s A ℓ b lo hi aq small balance bottom codegree moment
  have ds := pos (show 0 < d by grind) sp
  have lp : 0 < ℓ := by
    apply Classical.byContradiction; intro hneg
    have := mulL (show x ≤ 0 by grind) (Std.le_of_lt ap); grind
  have notBoth : ¬ (ℓ+E₁ = 1/2+x ∧ ℓ+E₀ = 1/2+x) := by
    intro ⟨h0,h1⟩
    rw [h0,h1] at missed
    exact hn (cancelPos lp (by grind))
  rw [split] at cheapCost
  have n0 := nn g₀p (show 0 ≤ ℓ+E₁-(1/2+x) by grind)
  have n1 := nn g₁p (show 0 ≤ ℓ+E₀-(1/2+x) by grind)
  refine ⟨hp, ?_⟩
  by_cases e0 : ℓ+E₁ = 1/2+x
  · exact Or.inl ⟨e0, by grind⟩
  · have t0 : 0 < ℓ+E₁-(1/2+x) := by grind
    have free : g₀ = 0 := by
      apply Classical.byContradiction; intro hg
      have := pos (show 0 < g₀ by grind) t0; grind
    have e1 : ℓ+E₀ = 1/2+x := by
      apply Classical.byContradiction; intro ht
      have := pos (show 0 < g₁ by grind) (show 0 < ℓ+E₀-(1/2+x) by grind); grind
    exact Or.inr ⟨e1, by grind⟩

/-! ### The uncolored endpoint -/

private theorem belowConcave (c p k lo z hi L : F) (hk : 0 ≤ k)
    (hl : lo ≤ z) (hr : z ≤ hi) (left : L < c+lo*(p-k*lo))
    (right : L < c+hi*(p-k*hi)) : L < c+z*(p-k*z) := by
  by_cases h : 0 ≤ p-k*(z+lo)
  · have := nn (show 0 ≤ z-lo by grind) h
    grind
  · have ht := mulL (show lo ≤ hi by grind) hk
    have := nn (show 0 ≤ hi-z by grind) (show 0 ≤ k*(hi+z)-p by grind)
    grind

/-- Case 1 of the master bound, without a square root or differentiation. -/
private theorem belowFirstFloor (A S y b M : F) (ap : 0 < A) (ay : A ≤ y)
    (yb : y ≤ b) (paid : b+y ≤ M) (small : M < S)
    (bad : (M-A)^2 < 4*A*(S-2*A)) :
    b*M < b*(b+y)+y*(S-2*y) := by
  by_cases h : S ≤ 3*y
  · have h1 := nn (a := b-y) (b := b+2*y-S) (by grind) (by grind)
    have h2 := pos (a := b) (b := S-M) (by grind) (by grind)
    grind
  · have h1 := pos (a := S-M) (b := M+S/3) (by grind) (by grind)
    have h2 := belowConcave (-M^2) (2*M+4*S) 9 A y (S/3) 0 (by grind)
      ay (by grind) (by grind) (by grind)
    have h3 := sq (2*b+y-M)
    grind

/-- At the crossing `2w=b+y`, a completed square replaces both AM–GM steps. -/
private theorem belowCrossing (A α b w M : F) (ap : 0 < A) (aw : A ≤ w)
    (bw : b ≤ 2*w-A) (paid : 2*w ≤ M) (bad : (M-A)^2 < 4*A*(α-A)) :
    b*M < b*(2*w)+w*(α-w) := by
  apply Classical.byContradiction; intro hn
  have wp : 0 < w := by grind
  have h1 := mulR bw (show 0 ≤ M-2*w by grind)
  have h2 : w*(α-A) ≤ w*(w-A)+(2*w-A)*(M-2*w) := by grind
  have h3 := mulL h2 (show 0 ≤ 4*A*w by
    have := pos ap wp; grind)
  have h4 := OrderedRing.mul_lt_mul_of_pos_left bad (pos wp wp)
  have hs := sq (w*(M-2*w)+(2*w-A)*(w-2*A))
  have ht := nn (nn (Std.le_of_lt ap) (sq (w-A))) (show 0 ≤ 3*w-A by grind)
  grind

/-- The two-top and one-top invoices in 2968 §1 steps 1–2 imply its
master bound. Since `M≥2A`, the square formulation loses no sign when
`α>A`; when `α≤A` the squared inequality is automatic. -/
theorem endpointMaster (A α b y e M : F) (ap : 0 < A) (ay : A ≤ y)
    (yb : y ≤ b) (ep : 0 ≤ e) (paid : b+y ≤ M)
    (active : y*(e-y+A) ≤ b*(M-b-y))
    (oneTop : e*(α-e) ≤ b*(M-b-y))
    (allTop : (2*b+e)*(α-e) ≤ b*M) :
    2*A ≤ M ∧ 4*A*(α-A) ≤ (M-A)^2 := by
  refine ⟨by grind, ?_⟩
  apply Classical.byContradiction; intro hn
  have bad : (M-A)^2 < 4*A*(α-A) := by grind
  have mp : 0 < M := by grind
  have aa : A < α := by
    apply Classical.byContradiction; intro hh
    have := mulL (show α-A ≤ 0 by grind) (show 0 ≤ 4*A by grind)
    have := sq (M-A)
    grind
  have small : M < α+A := by
    apply Classical.byContradiction; intro hh
    have := nn (a := M-A-α) (b := M-A+α) (by grind) (by grind)
    have := sq (α-2*A)
    grind
  have first := belowFirstFloor A (α+A) y b M ap ay yb paid small (by grind)
  by_cases big : α-y ≤ e
  · have := mulL big (show 0 ≤ y by grind)
    grind
  · let mid := (b+y)/2
    have left : y ≤ mid := by dsimp [mid]; grind
    have right : mid ≤ α := by dsimp [mid]; grind
    have cross := belowCrossing A α b mid M ap (by grind)
      (by dsimp [mid]; grind) (by dsimp [mid]; grind) bad
    by_cases h : α-e ≤ mid
    · have h1 := nn (a := y) (b := y-A) (by grind) (by grind)
      have h2 := belowConcave (b*(b+y)) α 1 y (α-e) mid (b*M) (by grind)
        (by grind) h (by grind) (by dsimp [mid] at *; grind)
      grind
    · have h1 := pos (a := b) (b := 2*α-M) (by grind) (by grind)
      have h2 := belowConcave 0 (2*b+α) 1 mid (α-e) α (b*M) (by grind)
        (by grind) (by grind) (by dsimp [mid] at *; grind) (by grind)
      grind

/-- `K=2(1-3s)(m₀-c₀-A₀)` and `N` is the cleared squared gap at `x₀`. -/
def cutK (u s : F) := 3*s*(1-3*s)-2*u*(1+4*s+3*s^2)
def cutN (u s : F) :=
  (cutK u s)^2-16*u*s^2*(1+3*s)*(1-3*s-2*u*(1+3*s))

/-- Both cleared denominators at `x=x₀`, as polynomial identities. The
second is the squared upper-branch test before fixing the rational cutoff. -/
theorem clearedAtLowerX (u s x A α M : F) (xmin : (1-3*s)*x = 2*u*s)
    (defA : A = 2*x-2*u*s) (defα : α = x+(1/2-u)*s)
    (defM : M = (3/2-u)*s-u-2*x) :
    cutK u s = 2*(1-3*s)*(M-A) ∧
    cutN u s = 4*(1-3*s)^2*((M-A)^2-4*A*(α-A)) := by
  rw [defA,defα,defM]; unfold cutN cutK; grind

theorem cutoffRadicand (s : F) (hs : 6*s ≤ 1) :
    0 < 1-3*s-2*(4731/100000)*(1+3*s) := by grind

def kPoly (s : F) := -154731*s^2+43692*s-1577
def nPoly (s : F) := 78039423747*s^4-40204923336*s^3+6619923610*s^2-413413704*s+7460787

theorem clearedAtCutoff (s : F) :
    100000*cutK (4731/100000) s = 6*kPoly s ∧
    100000^2*cutN (4731/100000) s = 12*nPoly s := by
  unfold cutN cutK kPoly nPoly; grind

private def bern4 (a b c d e u v : F) : F :=
  a*v^4 + b*u*v^3 + c*u^2*v^2 + d*u^3*v + e*u^4

private theorem bern4Nonneg (a b c d e u v : F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ bern4 a b c d e u v := by
  have := nn ha (sq (v^2))
  have := nn (nn (nn hb hu) hv) (sq v)
  have := nn (nn hc (sq u)) (sq v)
  have := nn (nn (nn hd hu) (sq u)) hv
  have := nn he (sq (u^2))
  unfold bern4; grind

/-- Uniform signs on the *closed* Sturm intervals. Two homogeneous Bernstein
expansions also prove the quartic sign directly, without invoking calculus,
root counting, polynomial continuity or completeness of the field. -/
theorem cutoffIntervalSigns (s : F) :
    (0 ≤ s → 25*s ≤ 1 → cutK (4731/100000) s < 0) ∧
    (1 ≤ 25*s → 6*s ≤ 1 → cutN (4731/100000) s < 0) := by
  obtain ⟨hk,hn⟩ := clearedAtCutoff s
  constructor
  · intro hs hl
    have := nn (a := 1/25-s) (b := 43692-154731*(1/25+s)) (by grind) (by grind)
    unfold kPoly at hk; grind
  · intro hl hr
    by_cases h : 200000*s ≤ 21899
    · have hpos := bern4Nonneg 334850215903 23056075743925088 117541904268712033068
        316546464645144919988 633228864038554853593453 (25*s-1) (21899-200000*s)
        (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      unfold bern4 at hpos; unfold nPoly at hn; grind
    · have hpos := bern4Nonneg 633228864038554853593453 76000883267818854572
        4583262575119344806 323499545382396 4501045125 (200000*s-21899) (1-6*s)
        (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      unfold bern4 at hpos; unfold nPoly at hn; grind

private def kDer (s : F) := 43692-309462*s
private def nDer (s : F) := 312157694988*s^3-120614770008*s^2+13239847220*s-413413704
private def nRem2 (s : F) := 4974912438697447037*s^2-1008029414647074856*s+50732624892403155
private def nRem3 (s : F) := 1221634658643004032108193177*s-133775385194450022879118941

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- The first remainders after the linear Taylor terms are divisible by `h²`;
this also checks that the two chains start at the actual formal derivatives. -/
theorem sturmDerivatives (s h : F) :
    kPoly (s+h) = kPoly s+h*kDer s-154731*h^2 ∧
    nPoly (s+h) = nPoly s+h*nDer s+
      h^2*(78039423747*(6*s^2+4*s*h+h^2)-40204923336*(3*s+h)+6619923610) := by
  unfold kPoly kDer nPoly nDer; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Positive multiples of the signed Euclidean division identities.
Both chains start with the polynomial and its derivative and end at `-1`. -/
theorem sturmRemainders (s : F) :
    103154*kPoly s = (51577*s-7282)*kDer s + 155491286 ∧
    34684188332*nPoly s = (8671047083*s-1116803426)*nDer s - 4*nRem2 s ∧
    24749753772706579722921524781420079369*nDer s =
      36*(43137699989747914449725843071*s-7927327251308255580524001238)*nRem2 s
        - 31742617879986973504*nRem3 s ∧
    1492391239197808986127681366872051254103485091549353329*nRem2 s =
      (6077525458826990433986271200936947720722266549*s-565922842069074747093573914930024881856429695)
        *nRem3 s + 6378742802774797153201889833466053053194812740418801934167500000000 := by
  unfold kPoly kDer nPoly nDer nRem2 nRem3; grind

private def sign (x : Rat) : Ordering := if x < 0 then .lt else if x = 0 then .eq else .gt
private def kSigns (x : Rat) := [kPoly x, kDer x, -1].map sign
private def nSigns (x : Rat) := [nPoly x, nDer x, nRem2 x, nRem3 x, -1].map sign

private def variations (xs : List Ordering) : Nat :=
  let signs := xs.filter (· != .eq)
  ((signs.zip signs.tail).filter (fun (a,b) => a != b)).length

/-- Exact endpoint signs, not floating-point samples. -/
theorem sturmEndpointSigns :
    kSigns 0 = [.lt,.gt,.lt] ∧ kSigns (1/25) = [.lt,.gt,.lt] ∧
    nSigns (1/25) = [.lt,.lt,.gt,.lt,.lt] ∧ nSigns (1/6) = [.lt,.lt,.gt,.gt,.lt] ∧
    [kSigns 0, kSigns (1/25), nSigns (1/25), nSigns (1/6)].map variations = [2,2,2,2] := by
  decide +kernel

/-- Feasibility descends from `(A,B)` to `(a,b)`. This polynomial
monotonicity replaces both piecewise derivative arguments of 2968. -/
private theorem lowerParameters (S A B a b : F) (hs : 0 ≤ S) (ha : 0 ≤ a)
    (order : a ≤ A) (paid : A ≤ B) (shift : B+2*(A-a) ≤ b)
    (budget : 2*A*(S-A) ≤ B^2) : 0 ≤ b ∧ 2*a*(S-a) ≤ b^2 := by
  have h1 := nn (a := b-(B+2*(A-a))) (b := b+B+2*(A-a)) (by grind) (by grind)
  have h2 := nn (a := A-a) (b := 4*(B-A)+6*(A-a)+2*S) (by grind) (by grind)
  grind

/-- From the uncolored step-2 bills themselves, without a cut hypothesis.
`xFloor` is the cleared bound `x ≥ 2us/(1-3s)`; `M=m-c`. -/
theorem uncoloredEndpointLowerBound (β u s x A α b y e M : F)
    (score : β+u = 3/2) (sp : 0 < s) (small : 6*s < 1)
    (xFloor : 2*u*s ≤ (1-3*s)*x)
    (defA : A = 2*x-2*u*s) (defα : α = x+(1/2-u)*s)
    (defM : M = (3/2-u)*s-u-2*x)
    (ay : A ≤ y) (yb : y ≤ b) (ep : 0 ≤ e) (paid : b+y ≤ M)
    (active : y*(e-y+A) ≤ b*(M-b-y))
    (oneTop : e*(α-e) ≤ b*(M-b-y))
    (allTop : (2*b+e)*(α-e) ≤ b*M) : 145269/100000 < β := by
  apply Classical.byContradiction; intro hn
  let u₀ : F := 4731/100000
  let D := 2*(1-3*s)
  let a := 4*u₀*s*(1+3*s)
  have dp : 0 < D := by dsimp [D]; grind
  have uc : 0 ≤ u-u₀ := by dsimp [u₀]; grind
  have tp := pos sp (show 0 < 1+3*s by grind)
  have h0 := nn uc (Std.le_of_lt tp)
  have hp := pos (show 0 < 4*u₀ by dsimp [u₀]; grind) tp
  have ap : 0 < a := by dsimp [a]; grind
  have order : a ≤ D*A := by rw [defA]; dsimp [D,a]; grind
  have actual : 0 < A := by
    apply Classical.byContradiction; intro hh
    have := mulL (show A ≤ 0 by grind) (Std.le_of_lt dp); grind
  obtain ⟨m1,m2⟩ := endpointMaster A α b y e M actual ay yb ep paid active oneTop allTop
  have ratio : 4*A*(α-A) = 2*A*(s-A) := by rw [defA,defα]; grind
  rw [ratio] at m2
  have h1 := mulL m1 (Std.le_of_lt dp)
  have h2 := mulL m2 (sq D)
  have h3 := nn (nn uc (show 0 ≤ 1+3*s by grind)) (Std.le_of_lt dp)
  have shift : D*(M-A)+2*(D*A-a) ≤ cutK u₀ s := by
    rw [defA,defM]; unfold cutK; dsimp [D,a] at *; grind
  have pair := lowerParameters (D*s) (D*A) (D*(M-A)) a (cutK u₀ s)
    (nn (Std.le_of_lt dp) (Std.le_of_lt sp)) (Std.le_of_lt ap) order
    (by grind) shift (by grind)
  have hN : 0 ≤ cutN u₀ s := by
    obtain ⟨_,hh⟩ := pair
    unfold cutN; dsimp [a,D] at hh; grind
  obtain ⟨hk,hn'⟩ := cutoffIntervalSigns s
  by_cases hl : 25*s ≤ 1
  · exact (Std.not_lt_of_ge pair.1) (hk (Std.le_of_lt sp) hl)
  · exact (Std.not_lt_of_ge hN) (hn' (by grind) (by grind))

/-- 2988/3001: the disjoint-slot bill rules out `r>0, w=0` throughout
the whole closed upper range `β ≤ 183/125`, even when `q=0`.
Here `e = γ-k`, `M=m-c`, and `g=α` are *unnormalized*. -/
theorem noNeitherImpliesNoBottomOnly (β s u q r w a b e g M : F)
    (cap : 125*β ≤ 183) (sp : 0 < s) (small : 6*s < 1)
    (_up : 0 ≤ u) (qp : 0 ≤ q) (rp : 0 ≤ r)
    (top : a = u+q) (bottom : b = u+r) (total : s = u+q+r+w)
    (edge : (3-2*β)*s ≤ e) (alpha : s+e ≤ 2*g) (floor : g+r-q ≤ b)
    (extra : 0 < r → e ≤ b-a) (moment : M = (3*β-3)*s-(3/2-β)-e)
    (slot : a*r+q*(g+r-q) ≤ b*(M-b-e)) (hw : w = 0) : r = 0 := by
  apply Classical.byContradiction; intro hr
  have hδ := extra (by grind)
  have strict := pos (a := 3/2-β) (b := 1-6*s) (by grind) (by grind)
  have bound : M < (11*β-15)*s := by grind
  have hcap := mulR cap (Std.le_of_lt sp)
  have ha : 67*s ≤ 125*a := by grind
  have he : 9*s ≤ 125*(b-a) := by grind
  have hM : 125*(M-s-e) ≤ 4*s := by grind
  have hq := nn qp (show 0 ≤ g by grind)
  have hh : a*(b-a) ≤ b*(M-s-e) := by
    rw [top, bottom, total, hw] at *
    grind
  have p1 := mulL he (show 0 ≤ 125*a by grind)
  have p2 := mulR ha (show 0 ≤ 9*s by grind)
  have p3 := mulL hM (show 0 ≤ b by grind)
  have p4 := mulR (show b ≤ s by grind) (show 0 ≤ 4*s by grind)
  have ps := pos sp sp
  grind

/-! ### The sharp five-block butterfly -/

namespace Butterfly

def polynomial (y : F) :=
  384*y^7+1744*y^6-832*y^5-86712*y^4+379016*y^3-697963*y^2+617212*y-215708

def lo : F := 1463877226961325713/1000000000000000000
def hi : F := 1463877226961325714/1000000000000000000

theorem rootBracket : polynomial (lo : Rat) < 0 ∧ 0 < polynomial (hi : Rat) := by
  decide +kernel

-- Power-basis representatives modulo `polynomial`, with positive constant
-- denominators. `chart` checks them against the paper's rational functions.
private def coord (y z₀ z₁ z₂ z₃ z₄ z₅ z₆ den : F) :=
  (z₀+z₁*y+z₂*y^2+z₃*y^3+z₄*y^4+z₅*y^5+z₆*y^6)/den

def nu (y : F) := coord y 2087287118380 (-4546009646316) 3647162836839
  (-1175148356062) 35999760396 32651578760 5437384896 6239096
def lam (y : F) := coord y 6626666479007882 (-14443567467948737) 11595329784022376
  (-3738766494220104) 115014759184416 103971181663984 17304041519232 55047544008
def apex (y : F) := coord y (-897349590805442) 1956896865361493 (-1571681009591138)
  507005830542492 (-15638942312808) (-14107111631584) (-2346981455616) 55047544008
def bridge (y : F) := coord y 4458689932680160 (-9715519823264215) 7797786289461778
  (-2513653858193094) 77210613819240 69880469571800 11632710266688 13761886002
def bottom (y : F) := coord y 5674107933267706 (-12366050029642465) 9926615232154162
  (-3200420337147828) 98402828740776 88990872737600 14811924071424 55047544008
def wing (y : F) := (1-apex y-bridge y-bottom y)/2
def spoke (y : F) := coord y (-10045596996857) 21889180735232 (-17568348779667)
  5663197988568 (-173944326092) (-157437176576) (-26208097536) 13258079
def crossWing (y : F) := coord y 1419436221141472 (-3094376977149013) 2484565442995480
  (-801260261974440) 24675930124800 22287217086128 3708731040384 636387792
def apexPrice (y : F) := coord y (-2455847303260) 5348307876519 (-4290502235256)
  1382355554024 (-42341964544) (-38407858640) (-6396131712) 43673672

theorem chart (y : F) (hy : polynomial y = 0) :
    nu y*(4*y^3-428*y^2+1269*y-953) = 76*y^3-388*y^2+703*y-436 ∧
    apex y*(25500*y^3-203232*y^2+389219*y-214046) = -13988*y^3+69464*y^2-131761*y+87992 ∧
    2*nu y*(nu y-1)^2*lam y = nu y-(nu y+2)*apex y ∧
    2*bridge y = lam y*(4*(nu y)^2-5*nu y+2) ∧ 2*bottom y = lam y*nu y ∧
    apex y*(1-spoke y) = 2*lam y*nu y*(nu y-1) ∧
    2*wing y*crossWing y = lam y ∧ 2*nu y*apexPrice y = 1 := by
  unfold polynomial at hy
  unfold wing nu lam apex bridge bottom spoke crossWing apexPrice coord
  grind

def topDegree (y : F) := bridge y+spoke y*bottom y+2*wing y
def bridgeDegree (y : F) := apex y+bottom y
def minDegree (y : F) := bridge y+spoke y*apex y
def wingDegree (y : F) := apex y+crossWing y*wing y
def edgeMass (y : F) :=
  apex y*bridge y+bridge y*bottom y+spoke y*apex y*bottom y+2*apex y*wing y+crossWing y*(wing y)^2

private def edge : Fin 5 → Fin 5 → Bool
  | 0,1 | 1,0 | 0,2 | 2,0 | 1,2 | 2,1 | 0,3 | 3,0 | 0,4 | 4,0 | 3,4 | 4,3 => true
  | _,_ => false

/-- In block order `H,B,L,K,K'`, exactly one triangle uses the bottom and
one avoids it; both use the top. Hence the other two window masses vanish. -/
theorem triangleTypes : ∀ i j k : Fin 5, i < j → j < k →
    ((edge i j && edge j k && edge k i) = true ↔
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=3 ∧ k=4)) := by decide +kernel

theorem densityAndCaps (y : F) (hy : polynomial y = 0) :
    apex y+bridge y+bottom y+2*wing y = 1 ∧ 4*edgeMass y = 1 ∧
    topDegree y+bridgeDegree y+minDegree y = y ∧ topDegree y+2*wingDegree y = y := by
  unfold polynomial at hy
  unfold edgeMass topDegree bridgeDegree minDegree wingDegree wing apex bridge bottom spoke crossWing coord
  grind

def s (y : F) := apexPrice y*apex y
def b (y : F) := (1-apexPrice y)*bottom y
def q (y : F) := wing y/2
def c (y : F) := 1/2-y*s y

/-- The two supported triples above, weighted by their actual slot masses. -/
def windowMass (y : F) (hasTop hasBottom : Bool) : F :=
  let triangles : List (List (Fin 5) × F) := [([0,1,2], b y), ([0,3,4], q y)]
  let chosen := triangles.filter fun (vertices, _) =>
    (vertices.contains 0 == hasTop) && (vertices.contains 2 == hasBottom)
  (chosen.map Prod.snd).foldr (·+·) 0

theorem windowMasses (y : F) :
    windowMass y true true = b y ∧ windowMass y true false = q y ∧
    windowMass y false true = 0 ∧ windowMass y false false = 0 := by
  change b y+0 = b y ∧ q y+0 = q y ∧ (0 : F) = 0 ∧ (0 : F) = 0
  grind

/-- Paid masses are `s,b,b,q,q` on `H,B,L,K,K'`. Each component of
`Wπ=d-c` is checked from its actual block entries. -/
theorem paidRows (y : F) (hy : polynomial y = 0) :
    s y = b y+q y ∧
    topDegree y-c y = b y+spoke y*b y+2*q y ∧
    bridgeDegree y-c y = s y+b y ∧
    minDegree y-c y = b y+spoke y*s y ∧
    wingDegree y-c y = s y+crossWing y*q y := by
  unfold polynomial at hy
  unfold topDegree bridgeDegree minDegree wingDegree c s b q wing apexPrice
    apex bridge bottom spoke crossWing coord
  grind

theorem degreePayment (y : F) (hy : polynomial y = 0) :
    topDegree y*s y+bridgeDegree y*b y+minDegree y*b y+2*wingDegree y*q y = y*s y := by
  obtain ⟨_,_,cap1,cap2⟩ := densityAndCaps y hy
  have h1 := congrArg (·*b y) cap1
  have h2 := congrArg (·*q y) cap2
  rw [(paidRows y hy).1]
  grind

/-- Zero residual in the actual 2988 slot bill, `r=w=0`, with the physical
parameters substituted. This is not a decimal or a formal zero-times-zero
test: `positiveProfile` verifies `b,q>0` on the sharp-root interval. -/
theorem slotEquality (y : F) (hy : polynomial y = 0) :
    b y*(minDegree y-c y-b y-(topDegree y+bridgeDegree y-1)+(3-2*y)*s y) =
      q y*(topDegree y-c y-s y-q y) := by
  obtain ⟨hs,hD,ht,hm,_⟩ := paidRows y hy
  have hg : topDegree y+bridgeDegree y-1-(3-2*y)*s y = spoke y*b y := by
    unfold c at hD ht; grind
  have ha : topDegree y-c y-s y-q y = spoke y*b y := by grind
  rw [ha]
  calc
    _ = b y*((minDegree y-c y)-b y-(topDegree y+bridgeDegree y-1-(3-2*y)*s y)) := by grind
    _ = _ := by rw [hm,hg,hs]; grind

private theorem powers (l z h : F) (hp : 0 ≤ l) (hl : l ≤ z) (hh : z ≤ h) (n : Nat) :
    0 ≤ l^n ∧ l^n ≤ z^n ∧ z^n ≤ h^n := by
  induction n with
  | zero => simp [Semiring.pow_zero]; grind
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have a1 := mulL hl h0
    have a2 := mulR h1 (show 0 ≤ z by grind)
    have b1 := mulL hh (show 0 ≤ z^n by grind)
    have b2 := mulR h2 (show 0 ≤ h by grind)
    have c0 := nn h0 hp
    simp only [Semiring.pow_succ]; grind

-- Write z = h/(1+t). At h = hi every nonconstant coefficient of this
-- polynomial in t is strictly negative. This identifies the first root,
-- rather than just verifying equations common to all algebraic conjugates.
private def transform (h t : F) :=
  384*h^7+1744*h^6*(1+t)-832*h^5*(1+t)^2-86712*h^4*(1+t)^3+
  379016*h^3*(1+t)^4-697963*h^2*(1+t)^5+617212*h*(1+t)^6-215708*(1+t)^7

private theorem transformDecreases (v w : F) (vp : 0 ≤ v) (lt : v < w) :
    transform hi w < transform hi v := by
  have pw := powers v w w vp (Std.le_of_lt lt) (by grind)
  have h2 := (pw 2).2.1
  have h3 := (pw 3).2.1
  have h4 := (pw 4).2.1
  have h5 := (pw 5).2.1
  have h6 := (pw 6).2.1
  have h7 := (pw 7).2.1
  unfold transform hi; grind

private theorem mappedRoot (z : F) (zp : 0 < z) (zu : z ≤ hi) (hz : polynomial z = 0) :
    ∃ t : F, 0 ≤ t ∧ z*(1+t) = hi ∧ transform hi t = 0 := by
  let t := hi/z-1
  have inv := Field.div_mul_cancel (x := hi) (show z ≠ 0 by grind)
  have he : z*(1+t) = hi := by dsimp [t]; grind
  have nonneg : 0 ≤ t := by
    apply Classical.byContradiction; intro hn
    have := OrderedRing.mul_lt_mul_of_pos_left (show t < 0 by grind) zp
    grind
  refine ⟨t,nonneg,he,?_⟩
  have clearDen : transform (z*(1+t)) t = (1+t)^7*polynomial z := by
    unfold transform polynomial; grind
  rw [he,hz] at clearDen; grind

/-- No two positive roots can lie at or below `hi`. Together with the
rational sign bracket, this singles out the *smallest* positive real root. -/
theorem uniqueSmallPositiveRoot (x y : F) (xp : 0 < x) (yp : 0 < y)
    (xu : x ≤ hi) (yu : y ≤ hi) (px : polynomial x = 0) (py : polynomial y = 0) :
    x = y := by
  obtain ⟨v,vp,hv,tv⟩ := mappedRoot x xp xu px
  obtain ⟨w,wp,hw,tw⟩ := mappedRoot y yp yu py
  have eq : v = w := by
    by_cases h : v < w
    · have := transformDecreases v w vp h; grind
    · by_cases h' : w < v
      · have := transformDecreases w v wp h'; grind
      · grind
  rw [← eq] at hw
  have hp : 0 < 1+v := by grind
  exact Std.le_antisymm (cancelPos hp (by grind)) (cancelPos hp (by grind))

theorem coordinateBounds (y : F) (low : lo ≤ y) (high : y ≤ hi) :
    427 < 1000*apex y ∧ 1000*apex y < 428 ∧
    247 < 1000*bridge y ∧ 1000*bridge y < 248 ∧
    70 < 1000*bottom y ∧ 1000*bottom y < 71 ∧
    435 < 1000*spoke y ∧ 1000*spoke y < 436 ∧
    301 < 1000*crossWing y ∧ 1000*crossWing y < 302 ∧
    270 < 1000*apexPrice y ∧ 1000*apexPrice y < 271 ∧
    0 < 4*y^3-428*y^2+1269*y-953 ∧ 0 < 25500*y^3-203232*y^2+389219*y-214046 ∧
    1 < nu y := by
  have pw := powers lo y hi (by unfold lo; grind) low high
  obtain ⟨_,l₂,h₂⟩ := pw 2
  obtain ⟨_,l₃,h₃⟩ := pw 3
  obtain ⟨_,l₄,h₄⟩ := pw 4
  obtain ⟨_,l₅,h₅⟩ := pw 5
  obtain ⟨_,l₆,h₆⟩ := pw 6
  unfold lo hi at *
  unfold apex bridge bottom spoke crossWing apexPrice nu coord
  repeat' apply And.intro
  all_goals grind

/-- Feasible, strict-interior profile at the isolated butterfly root; the
two strictly positive selected triangle masses are `b` and `q`. -/
theorem positiveProfile (y : F) (hy : polynomial y = 0) (low : lo ≤ y) (high : y ≤ hi) :
    0 < apex y ∧ 0 < bridge y ∧ 0 < bottom y ∧ 0 < wing y ∧
    0 < spoke y ∧ spoke y < 1 ∧ 0 < crossWing y ∧ crossWing y < 1 ∧
    minDegree y < wingDegree y ∧ wingDegree y < bridgeDegree y ∧ bridgeDegree y < topDegree y ∧
    2*wingDegree y = minDegree y+bridgeDegree y ∧
    0 < b y ∧ 0 < q y ∧ s y = b y+q y ∧ 6*s y < 1 := by
  obtain ⟨al,ah,tl,th,ml,mh,pl,ph,fl,fh,vl,vh,_⟩ := coordinateBounds y low high
  obtain ⟨_,_,cap1,cap2⟩ := densityAndCaps y hy
  have hs := (paidRows y hy).1
  have ww : 0 < wing y := by unfold wing; grind
  have bp := pos (a := 1-apexPrice y) (b := bottom y) (by grind) (by grind)
  have bl := nn (a := apexPrice y) (b := bottom y) (by grind) (by grind)
  have hm := mulR (show spoke y ≤ 1/2 by grind) (show 0 ≤ apex y by grind)
  have hd := nn (a := spoke y) (b := bottom y) (by grind) (by grind)
  unfold minDegree topDegree bridgeDegree at *
  unfold b q wing at *
  repeat' apply And.intro
  all_goals grind

/-- Explicit prices on all five blocks: `p_B=b/μ(B)`, `p_H`, `1/2` on
each wing, `1-p_H` on `L`. The two partial pairs have price sum exactly one. -/
theorem priceProfile (y : F) (hy : polynomial y = 0) (low : lo ≤ y) (high : y ≤ hi) :
    0 < b y/bridge y ∧ b y/bridge y < apexPrice y ∧
    apexPrice y < 1/2 ∧ 1/2 < 1-apexPrice y ∧ 1-apexPrice y < 1 ∧
    (b y/bridge y)*bridge y = b y := by
  obtain ⟨_,_,bl,_,_,lh,_,_,_,_,pl,ph,_⟩ := coordinateBounds y low high
  have bp : 0 < bridge y := by grind
  obtain ⟨_,_,lp,_,_,_,_,_,_,_,_,_,pay,_⟩ := positiveProfile y hy low high
  have paid := Field.div_mul_cancel (x := b y) (show bridge y ≠ 0 by grind)
  have upper := mulR (show 1-apexPrice y ≤ 3/4 by grind) (Std.le_of_lt lp)
  have lower := mulR (show 1/4 ≤ apexPrice y by grind) (Std.le_of_lt bp)
  have lt : b y < apexPrice y*bridge y := by unfold b; grind
  have ppos : 0 < b y/bridge y := by
    apply Classical.byContradiction; intro hn
    have := mulR (show b y/bridge y ≤ 0 by grind) (Std.le_of_lt bp); grind
  have plt : b y/bridge y < apexPrice y := by
    apply Classical.byContradiction; intro hn
    have := mulR (show apexPrice y ≤ b y/bridge y by grind) (Std.le_of_lt bp); grind
  grind

end Butterfly


end Erdos1033.LeafCore
