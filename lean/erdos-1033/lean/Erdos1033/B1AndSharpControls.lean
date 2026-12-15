import Std

/-!
# B1 rational moment interfaces and algebraic sharp controls

The boundary of this file is the marked law of B1, not the analytic construction
of a graphon limit. `Moment` is a positive linear bill, not a probability (an
empty role has mass zero). No conditional law of a null role is needed.
-/
namespace Erdos1033.B1

private theorem sq0 (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hn hn
    grind only

private theorem ratio_mul (x d : Rat) (hd : 0 < d) : x/d*d = x :=
  Rat.div_mul_cancel (by grind)

private theorem mul_mono (a b c d : Rat) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d := by
  have := Rat.mul_le_mul_of_nonneg_right hab hc
  have := Rat.mul_le_mul_of_nonneg_left hcd (show 0 ≤ b by grind)
  grind only

private theorem scale0 {x y : Rat} (h : x ≤ y) {c : Rat} (hc : 0 ≤ c) :
    c*x ≤ c*y := Rat.mul_le_mul_of_nonneg_left h hc

private theorem div_bounds {x d : Rat} (h : 0 ≤ x) (h' : x ≤ d) (hd : 0 < d) :
    0 ≤ x/d ∧ x/d ≤ 1 := by
  have he := ratio_mul x d hd
  exact ⟨Rat.le_of_mul_le_mul_right (by grind only) hd,
    Rat.le_of_mul_le_mul_right (by grind only) hd⟩

structure Moment (X : Type) where
  eval : (X → Rat) → Rat
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  scale : ∀ (c : Rat) f, eval (fun x => c * f x) = c * eval f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → eval f ≤ eval g

namespace Moment
def mass (m : Moment X) := m.eval fun _ => 1
theorem const (m : Moment X) (c : Rat) : m.eval (fun _ => c) = c*m.mass := by
  simpa [mass] using m.scale c (fun _ => 1)
theorem nonneg (m : Moment X) {f : X → Rat} (h : ∀ x, 0 ≤ f x) : 0 ≤ m.eval f := by
  have he := m.mono (f := fun _ => 0) h
  simpa [m.const] using he
theorem sub (m : Moment X) (f g : X → Rat) :
    m.eval (fun x => f x - g x) = m.eval f - m.eval g := by
  have h := m.add (fun x => f x - g x) g
  have he : (fun x => f x - g x + g x) = f := funext (fun x => by grind only)
  rw [he] at h
  grind only
end Moment

inductive Role
  | mixed | wing (tied : Bool) | center (tied : Bool) | high | low
  deriving DecidableEq, Repr

namespace Role
def b : Role → Rat | .mixed => 1 | _ => 0
def Q : Role → Rat | .wing _ => 1 | _ => 0
def n : Role → Rat | .center _ => 1 | _ => 0
def hi : Role → Rat | .high => 1 | _ => 0
def lo : Role → Rat | .low => 1 | _ => 0
def w (k : Role) := k.n + k.hi + k.lo
theorem partition (k : Role) : k.b+k.Q+k.w = 1 := by
  cases k <;> simp [b,Q,w,n,hi,lo] <;> decide +kernel
end Role

structure Base where
  β : Rat
  q : Rat
  D : Rat
  t : Rat
  m : Rat
  deriving Repr

namespace Base
def A (p : Base) := 1-p.q
def T (p : Base) := 2*p.q-1
def F (p : Base) := p.t-p.m
def M (p : Base) := p.D-p.m
def dp (p : Base) := p.D-p.t
def eps (p : Base) := 3/2-p.β
def γ (p : Base) := p.D+p.t-1
structure Valid (p : Base) : Prop where
  half : 1/2 ≤ p.q
  ltOne : p.q < 1
  mt : p.m < p.t
  tD : p.t < p.D
  score : p.D+p.t+p.m = p.β
theorem Valid.domain {p : Base} (h : p.Valid) :
    0 < p.A ∧ 0 < p.q ∧ 0 ≤ p.T ∧ 0 < p.F ∧ p.F ≤ p.M ∧ 0 < p.dp := by
  obtain ⟨_,_,_,_,_⟩ := h
  unfold A T F M dp; grind only
end Base

structure Profile extends Base where
  s : Rat
  b : Rat
  Q : Rat
  w : Rat
  n : Rat
  u₃ : Rat
  PQ : Rat
  Pn : Rat
  deriving Repr

namespace Profile
def a (p : Profile) := p.b+p.Q
def δ (p : Profile) := p.w-p.n
def B (p : Profile) := p.b+p.n
def c (p : Profile) := 1/2-p.β*p.s
def N (p : Profile) := p.q-3*p.s
def α (p : Profile) := p.D-p.c-p.s
def e (p : Profile) := p.γ-2*p.eps*p.s
def K (p : Profile) := p.A*p.γ-2*p.eps*p.s
def ZD (p : Profile) := p.c-p.A*p.D
def Zt (p : Profile) := p.c-p.A*p.t
def V₀ (p : Profile) := p.N*(p.D-1/2)-p.eps*p.s
def V (p : Profile) := p.V₀-p.dp*p.ZD
def Γ (p : Profile) := p.c-p.q*p.m
def Eall (p : Profile) := p.Γ+3*p.s-p.A
def Estar (p : Profile) := p.Eall-p.T*p.b/p.q
def ψ₀ (p : Profile) := p.e/p.b
def P₀ (p : Profile) := min (p.F*p.Q) (p.a*(p.s-p.α+p.w)-p.b*p.F)
def Aleft (p : Profile) (θ : Rat) := p.A*p.V+p.q*θ*p.Estar
def Aright (p : Profile) (θ : Rat) := p.T*(p.F*p.Q-(1-θ/p.F)*p.PQ+θ*(p.w+2*p.u₃))
def Bfloor (p : Profile) (H₀ : Rat) :=
  p.Γ+(p.A/p.q)*(H₀+p.T*(2*p.w+p.u₃)-(p.N-p.ZD))
def C1right (p : Profile) := p.b+p.e+p.w*(1+p.ψ₀)+(p.Q-p.w)*max (p.α-p.Q) 0/p.b
def C3right (p : Profile) := p.T*(p.F*p.Q+p.M*p.n-p.PQ-p.Pn)+3*p.T*p.F*p.u₃

/-- Every use of `AK/T` requires the strict price hypothesis. -/
def u (p : Profile) (_ : 1/2 < p.q) := p.A*p.K/p.T
def clip (p : Profile) (h : 1/2 < p.q) := min p.Q (p.u h)
def z (p : Profile) (h : 1/2 < p.q) := p.t-p.c-p.s-p.w-p.clip h-p.u₃
def f₀ (p : Profile) := max p.ψ₀ ((p.α-p.Q+p.u₃)/p.b)
def k₀ (p : Profile) (h : 1/2 < p.q) := max p.ψ₀ (p.z h/p.b)
def R (p : Profile) (h : 1/2 < p.q) := p.b*(p.m-p.c-p.a*p.f₀)-p.z h*p.B
def C2right (p : Profile) (h : 1/2 < p.q) := p.a*(p.s-p.α+p.w)-p.b*p.F+
  p.n*(2*p.u h+p.clip h-p.b*p.k₀ h+3*p.δ)+p.R h

theorem row_conservation (p : Profile) :
    p.N-p.ZD-p.Zt = p.K ∧ p.e = p.D+p.t-2*p.c-3*p.s ∧
    p.V = p.D*p.N-(p.q/2-p.β*p.s)-p.dp*p.ZD := by
  dsimp [N,ZD,Zt,K,e,c,Base.γ,Base.eps,Base.A,V,V₀]; grind only
end Profile

def rate (A q p : Rat) := q/max A p-1
def excess (A p : Rat) := if p ≤ A then 0 else 1-A/p

theorem price_split {A q p : Rat} (ha : 0 < A) (haq : A+q=1) (haq' : A ≤ q)
    (_hp : 0 ≤ p) (hpq : p ≤ q) :
    0 ≤ rate A q p ∧ rate A q p ≤ (2*q-1)/A ∧ 0 ≤ excess A p ∧
    A*rate A q p+q*excess A p=2*q-1 ∧
    q-p=rate A q p*p+(q/A)*max (A-p) 0 ∧ excess A p*p=max (p-A) 0 := by
  have hc := ratio_mul q A ha
  have ht := ratio_mul (2*q-1) A ha
  unfold rate excess
  by_cases hh : p ≤ A
  · have hm : max A p = A := by grind
    have hp' : max (p-A) 0 = 0 := by grind
    have ha' : max (A-p) 0 = A-p := by grind
    have hn : 0 ≤ q/A-1 := Rat.le_of_mul_le_mul_right (by grind only) ha
    have he : q/A-1 = (2*q-1)/A := by grind only
    rw [hm,ite_eq_left hh,hp',ha']; grind only
  · have hpos : 0 < p := by grind
    have hd := ratio_mul q p hpos
    have he := ratio_mul A p hpos
    have hr : 0 ≤ q/p-1 := Rat.le_of_mul_le_mul_right (by grind only) hpos
    have hg : 0 ≤ 1-A/p := Rat.le_of_mul_le_mul_right (by grind only) hpos
    have hi : A*(q/p-1)+q*(1-A/p)=2*q-1 := by grind only
    have hbound : q/p-1 ≤ (2*q-1)/A :=
      Rat.le_of_mul_le_mul_right (by have := scale0 hg (show 0 ≤ q by grind); grind only) ha
    simp [Rat.max_def,hh,show A ≤ p by grind, show ¬p-A ≤ 0 by grind,
      show A-p ≤ 0 by grind]
    grind only

theorem pair_rate {A q p v : Rat} (ha : 0 < A) (haq : A+q=1)
    (haq' : A ≤ q) (hp : p ≤ q) (hv : v ≤ q) (hcap : p+v ≤ 1) :
    2*(2*q-1) ≤ rate A q p + rate A q v := by
  let x := max A p
  let y := max A v
  have hx : 0 < x := by dsimp [x]; grind
  have hy : 0 < y := by dsimp [y]; grind
  have hs : x+y ≤ 1 := by dsimp [x,y]; grind
  have hq : 0 ≤ q := by grind only
  have hxy := Rat.mul_pos hx hy
  have h1 := sq0 (x-y)
  have h2 := scale0 hs (show 0 ≤ x+y by grind)
  have h3 := scale0 (show 4*(x*y) ≤ x+y by grind only) hq
  have dx := ratio_mul q x hx
  have dy := ratio_mul q y hy
  change 2*(2*q-1) ≤ q/x-1+(q/y-1)
  apply Rat.le_of_mul_le_mul_right (c := x*y) _ hxy
  have ex := congrArg (· * y) dx
  have ey := congrArg (· * x) dy
  grind only

structure Slot (P : Base) where
  d : Rat
  p : Rat
  hit : Rat
  spoke : Rat
  bridge : Bool
  degree : P.m ≤ d ∧ d ≤ P.D
  price : 0 ≤ p ∧ p ≤ P.q
  edge : 0 ≤ hit ∧ hit ≤ 1
  spokeRange : 0 ≤ spoke ∧ spoke ≤ 1
  active : bridge=true → d=P.t ∧ 0 < spoke ∧ p ≤ P.A
  topCap : P.t < d → hit=0

namespace Slot
def r (x : Slot P) := rate P.A P.q x.p
def G (x : Slot P) := excess P.A x.p
def v (x : Slot P) := P.D-x.d-P.dp*x.hit
def charge (x : Slot P) := x.v*x.r
def miss (x : Slot P) := (1-x.hit)*x.r
theorem facts {P : Base} (h : P.Valid) (x : Slot P) :
    0 ≤ x.r ∧ x.r ≤ P.T/P.A ∧ 0 ≤ x.G ∧ P.A*x.r+P.q*x.G=P.T := by
  have H := price_split h.domain.1 (by unfold Base.A; grind only)
    (by have := h.half; unfold Base.A; grind only) x.price.1 x.price.2
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩
theorem deficit {P : Base} (h : P.Valid) (x : Slot P) : 0 ≤ x.v ∧ P.t-x.d ≤ x.v := by
  have := x.degree; have := x.edge; have := h.domain
  have hx := scale0 x.edge.2 (Rat.le_of_lt h.domain.2.2.2.2.2)
  by_cases hd : P.t < x.d
  · simp only [v,x.topCap hd,Rat.mul_zero]
    have := h.tD; grind only
  · dsimp [v,Base.dp] at *; grind only
theorem cheap {P : Base} (h : P.Valid) (x : Slot P) (hc : x.p ≤ P.A) :
    x.r=P.T/P.A ∧ x.G=0 ∧ P.A*x.r=P.T := by
  have H := x.facts h
  have hg : x.G=0 := by simp [G,excess,hc]
  have ht := ratio_mul P.T P.A h.domain.1
  grind only
end Slot

def Role.supports (k : Role) (P : Base) (x y z : Slot P) : Prop :=
  match k with
  | .mixed => 0 < x.spoke ∧ y.bridge=true
  | .wing tie => P.m < z.d ∧ y.d < P.t ∧
      (if tie then y.d=(P.m+P.t)/2 ∧ z.d=(P.m+P.t)/2
       else z.d < (P.m+P.t)/2 ∧ (P.m+P.t)/2 < y.d)
  | .center tie => x.bridge=true ∧ P.m < z.d ∧ y.d < P.D ∧
      (if tie then y.d=(P.m+P.D)/2 ∧ z.d=(P.m+P.D)/2
       else z.d < (P.m+P.D)/2 ∧ (P.m+P.D)/2 < y.d)
  | .high => x.bridge=false ∧ y.bridge=false ∧ z.bridge=false ∧
      x.d < P.D ∧ y.d < P.D ∧ z.d < P.D
  | .low => x.bridge=false ∧ y.bridge=false ∧ z.bridge=false ∧
      P.m < x.d ∧ x.d < P.D ∧ P.m < y.d ∧ y.d < P.D ∧ P.m < z.d ∧ z.d < P.D ∧
      (x.d < P.t ∨ y.d < P.t ∨ z.d < P.t)

structure Triangle (P : Base) where
  role : Role
  x : Slot P
  y : Slot P
  z : Slot P
  score : x.d+y.d+z.d=P.β
  cap : x.p+y.p ≤ 1 ∧ x.p+z.p ≤ 1 ∧ y.p+z.p ≤ 1
  sorted : match role with
    | .mixed => x.d=P.D ∧ x.hit=0 ∧ y.d=P.t ∧ y.p ≤ P.A ∧ z.d=P.m ∧ z.p=P.q
    | .wing tie => x.d=P.D ∧ x.hit=0 ∧ y.d+z.d=P.m+P.t ∧ z.d ≤ y.d ∧ y.d ≤ P.t ∧
        (tie=true → y.d=z.d)
    | .center tie => x.d=P.t ∧ x.p ≤ P.A ∧ y.d+z.d=P.m+P.D ∧ z.d ≤ y.d ∧
        (tie=true → y.d=z.d)
    | .high => x.hit=0 ∧ y.hit=0 ∧ z.hit=0 ∧
        x.d ≤ P.D-P.F ∧ y.d ≤ P.D-P.F ∧ z.d ≤ P.D-P.F
    | .low => True
  oneHit : (role.w=1) → x.hit+y.hit+z.hit ≤ 1
  highFloor : role=.high → P.t ≤ x.d ∧ P.t ≤ y.d ∧ P.t ≤ z.d
  mixedTop : role=.mixed → x.p ≤ P.A
  positiveSlots : 0 < x.p ∧ 0 < y.p ∧ 0 < z.p
  pairDegrees : x.d+y.d ≤ P.D+P.t ∧ x.d+z.d ≤ P.D+P.t ∧ y.d+z.d ≤ P.D+P.t
  support : role.supports P x y z

namespace Triangle
def spread (j : Triangle P) := j.y.d-j.z.d
def bMiss (j : Triangle P) := j.role.b*(1-j.y.hit)
def hRate (j : Triangle P) := (j.role.b+j.role.Q)*j.x.r
def vBill (j : Triangle P) := j.x.charge+j.y.charge+j.z.charge
def gBill (j : Triangle P) := j.x.G+j.y.G+(1-j.role.b)*j.z.G
def missBill (j : Triangle P) := j.x.miss+j.y.miss+j.z.miss
theorem rates {P : Base} (h : P.Valid) (j : Triangle P) :
    2*P.T ≤ j.x.r+j.y.r ∧ 2*P.T ≤ j.x.r+j.z.r ∧ 2*P.T ≤ j.y.r+j.z.r ∧
    3*P.T ≤ j.x.r+j.y.r+j.z.r := by
  have pair (x y : Slot P) (hc : x.p+y.p ≤ 1) : 2*P.T ≤ x.r+y.r :=
    pair_rate h.domain.1 (by unfold Base.A; grind only)
      (by have := h.half; unfold Base.A; grind only) x.price.2 y.price.2 hc
  have := pair j.x j.y j.cap.1
  have := pair j.x j.z j.cap.2.1
  have := pair j.y j.z j.cap.2.2
  grind only
end Triangle

def markedProfile (P : Base) (μ : Moment (Triangle P)) : Profile :=
  { P with
    s := μ.mass, b := μ.eval (fun j => j.role.b), Q := μ.eval (fun j => j.role.Q)
    w := μ.eval (fun j => j.role.w), n := μ.eval (fun j => j.role.n)
    u₃ := μ.eval (fun j => j.role.hi), PQ := μ.eval (fun j => j.role.Q*j.spread)
    Pn := μ.eval (fun j => j.role.n*j.spread) }

def onRole (μ : Moment (Triangle P)) (k : Role) (f : Triangle P → Rat) :=
  μ.eval (fun j => if j.role=k then f j else 0)
/-- The two adjacent transpositions generate all permutations on uncentered
triples. Neither tied-marginal statement is a pointwise equality of vertices. -/
structure RoleSymmetry (μ : Moment (Triangle P)) : Prop where
  tied : ∀ k, (k=Role.wing true ∨ k=Role.center true) → ∀ f : Slot P → Rat,
    onRole μ k (fun j => f j.y)=onRole μ k (fun j => f j.z)
  uncentered : ∀ k, (k=Role.high ∨ k=Role.low) → ∀ f : Slot P → Slot P → Slot P → Rat,
    onRole μ k (fun j => f j.x j.y j.z)=onRole μ k (fun j => f j.y j.x j.z) ∧
    onRole μ k (fun j => f j.x j.y j.z)=onRole μ k (fun j => f j.x j.z j.y)

theorem midpoint_cancellation {μ : Moment (Triangle P)} (sym : RoleSymmetry μ) (k : Role)
    (tie : k=.wing true ∨ k=.center true) (integratedTest : Slot P → Rat) :
    onRole μ k (fun j => integratedTest j.y-integratedTest j.z)=0 := by
  have E := sym.tied k tie integratedTest
  have eq (j : Triangle P) :
      (if j.role=k then integratedTest j.y-integratedTest j.z else 0) =
      (if j.role=k then integratedTest j.y else 0)-(if j.role=k then integratedTest j.z else 0) := by
    by_cases h : j.role=k <;> simp [h] <;> grind only
  change μ.eval _=0
  rw [funext eq,μ.sub]; dsimp [onRole] at E; grind only

theorem mass_partition (P : Base) (μ : Moment (Triangle P)) :
    let p := markedProfile P μ
    p.s=p.b+p.Q+p.w ∧ p.δ=p.u₃+μ.eval (fun j => j.role.lo) ∧
    0 ≤ p.u₃ ∧ p.u₃ ≤ p.δ := by
  have h (j : Triangle P) := j.role.partition
  have he := congrArg μ.eval (funext h)
  have hlo := μ.nonneg (f := fun j => j.role.lo)
    (fun j => by cases j.role <;> simp [Role.lo] <;> decide +kernel)
  have hhi := μ.nonneg (f := fun j => j.role.hi)
    (fun j => by cases j.role <;> simp [Role.hi] <;> decide +kernel)
  dsimp [markedProfile,Profile.δ,Role.w,Moment.mass] at *
  simp only [μ.add] at *
  grind only

theorem truncation_chord {F θ z vUp vDn : Rat} (hF : 0 < F)
    (hθ : F/2 ≤ θ) (hθ' : θ ≤ F) (hz : 0 ≤ z) (hz' : z ≤ F)
    (hv : (F-z)/2 ≤ vUp) (hv' : (F+z)/2 ≤ vDn) :
    F-(1-θ/F)*z ≤ min vUp θ+min vDn θ := by
  have hr := ratio_mul θ F hF
  have hb := div_bounds (show 0 ≤ θ by grind only) hθ' hF
  have half : 1/2 ≤ θ/F := Rat.le_of_mul_le_mul_right (by grind only) hF
  have h₁ := Rat.mul_nonneg (show 0 ≤ 1-θ/F by grind only) hz
  have h₂ := Rat.mul_nonneg (show 0 ≤ θ/F-1/2 by grind only) (show 0 ≤ F-z by grind only)
  simp only [Rat.min_def]; split <;> split <;> grind only

theorem centered_deduction {r₁ r₂ r₃ w₁ w₂ w₃ : Rat}
    (hr : 0 ≤ r₁) (h₂ : r₂ ≤ r₁) (h₃ : r₃ ≤ r₁)
    (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (h : w₁+w₂+w₃ ≤ 1) :
    0 ≤ r₁*(1-w₁)-r₂*w₂-r₃*w₃ := by
  have := Rat.mul_le_mul_of_nonneg_right h₂ hw₂
  have := Rat.mul_le_mul_of_nonneg_right h₃ hw₃
  have := scale0 h hr
  grind only

theorem fractional_missed_rates {T r₁ r₂ r₃ w₁ w₂ w₃ : Rat}
    (h : 2*T ≤ r₁+r₂ ∧ 2*T ≤ r₁+r₃ ∧ 2*T ≤ r₂+r₃ ∧ 2*T ≤ r₁+r₂+r₃)
    (hw : 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁+w₂+w₃ ≤ 1) :
    2*T ≤ (1-w₁)*r₁+(1-w₂)*r₂+(1-w₃)*r₃ := by
  have := scale0 h.1 hw.2.2.1
  have := scale0 h.2.1 hw.2.1
  have := scale0 h.2.2.1 hw.1
  have := scale0 h.2.2.2 (show 0 ≤ 1-w₁-w₂-w₃ by grind only)
  grind only

private theorem pair_payment {s r r' x y T : Rat} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hp : 2*T ≤ r+r') (hx : s/2 ≤ x) (hy : s/2 ≤ y) :
    T*s ≤ x*r+y*r' := by
  have := Rat.mul_le_mul_of_nonneg_right hx hr
  have := Rat.mul_le_mul_of_nonneg_right hy hr'
  have := scale0 hp (show 0 ≤ s/2 by grind only)
  grind only

namespace Slot
theorem trunc {P : Base} (h : P.Valid) (x : Slot P) {θ : Rat} :
    P.T*min x.v θ ≤ P.A*x.charge+P.q*θ*x.G := by
  have hF := x.facts h
  have h₁ := scale0 (show min x.v θ ≤ x.v by grind) (Rat.mul_nonneg (Rat.le_of_lt h.domain.1) hF.1)
  have h₂ := scale0 (show min x.v θ ≤ θ by grind) (Rat.mul_nonneg (Rat.le_of_lt h.domain.2.1) hF.2.2.1)
  have he := congrArg (· * min x.v θ) hF.2.2.2
  dsimp [charge]; grind only
theorem payments {P : Base} (h : P.Valid) (x : Slot P) :
    0 ≤ x.charge ∧ 0 ≤ x.miss := by
  exact ⟨Rat.mul_nonneg (x.deficit h).1 (x.facts h).1,
    Rat.mul_nonneg (by have := x.edge; grind only) (x.facts h).1⟩
end Slot

macro "role_simp" : tactic => `(tactic|
  simp only [Role.b, Role.Q, Role.n, Role.hi, Role.lo, Role.w,
    Rat.zero_add, Rat.add_zero, Rat.mul_one, Rat.one_mul, Rat.mul_zero, Rat.zero_mul,
    Rat.sub_self] at *)

namespace Triangle
theorem A_atom {P : Base} (h : P.Valid) (j : Triangle P) {θ : Rat}
    (hθ : P.F/2 ≤ θ) (hθ' : θ ≤ P.F) :
    P.T*(P.F*j.role.Q-(1-θ/P.F)*(j.role.Q*j.spread)+θ*(j.role.w+2*j.role.hi))+
      P.T*P.dp*j.bMiss ≤ P.A*j.vBill+(P.q*θ)*j.gBill := by
  have dom := h.domain
  have hθ₀ : 0 ≤ θ := by grind only
  have H (x : Slot P) := x.trunc (θ := θ) h
  have v0 (x : Slot P) := (x.deficit h).1
  have non (x : Slot P) : 0 ≤ P.A*x.charge+P.q*θ*x.G := by
    have := scale0 (show 0 ≤ min x.v θ by have := v0 x; grind) dom.2.2.1
    have := H x; grind only
  have paid := non j.x
  have sort := j.sorted
  dsimp [vBill,gBill,bMiss]
  cases hk : j.role with
  | mixed =>
    rw [hk] at sort
    have cheap := j.y.cheap h sort.2.2.2.1
    have vy : j.y.v=P.dp*(1-j.y.hit) := by
      dsimp [Slot.v,Base.dp]; rw [sort.2.2.1]; grind only
    have hpay : P.A*j.y.charge=P.T*P.dp*(1-j.y.hit) := by
      dsimp [Slot.charge]; rw [vy]
      have := congrArg (· * (P.dp*(1-j.y.hit))) cheap.2.2
      grind only
    have := scale0 (j.z.payments h).1 (Rat.le_of_lt dom.1)
    role_simp
    rw [cheap.2.1]; grind only
  | wing tie =>
    rw [hk] at sort
    obtain ⟨_,_,hd,hs,hy,_⟩ := sort
    have := j.z.degree
    have vy := (j.y.deficit h).2; have vz := (j.z.deficit h).2
    have chord := truncation_chord dom.2.2.2.1 hθ hθ'
      (z := j.spread) (vUp := j.y.v) (vDn := j.z.v)
      (by dsimp [spread]; grind only) (by dsimp [spread,Base.F]; grind only)
      (by dsimp [spread,Base.F]; grind only) (by dsimp [spread,Base.F]; grind only)
    have := scale0 chord dom.2.2.1
    have := H j.y; have := H j.z
    role_simp; grind only
  | high =>
    rw [hk] at sort
    obtain ⟨hx,hy,hz,hxd,hyd,hzd⟩ := sort
    have hv (x : Slot P) (hh : x.hit=0) (hd : x.d ≤ P.D-P.F) : min x.v θ = θ := by
      dsimp [Slot.v]; rw [hh,Rat.mul_zero]; grind
    have X := H j.x; have Y := H j.y; have Z := H j.z
    rw [hv _ hx hxd] at X; rw [hv _ hy hyd] at Y; rw [hv _ hz hzd] at Z
    role_simp; grind only
  | center tie | low =>
    have hit := j.oneHit (by rw [hk]; role_simp <;> decide +kernel)
    have scaled := scale0 hit (Rat.le_of_lt dom.2.2.2.2.2)
    have vtotal : θ ≤ j.x.v+j.y.v+j.z.v := by
      have := j.score; have := h.score
      dsimp [Slot.v,Base.M,Base.dp] at *; grind only
    have hc : θ ≤ min j.x.v θ+min j.y.v θ+min j.z.v θ := by
      have := v0 j.x; have := v0 j.y; have := v0 j.z
      grind
    have := scale0 hc dom.2.2.1
    have := H j.x; have := H j.y; have := H j.z
    role_simp; grind only

theorem B_atom {P : Base} (h : P.Valid) (j : Triangle P) :
    j.hRate+P.T*(2*j.role.w+j.role.hi)+(P.T/P.A)*j.bMiss ≤ j.missBill := by
  have X := (j.x.payments h).2; have Y := (j.y.payments h).2; have Z := (j.z.payments h).2
  have sort := j.sorted
  dsimp [hRate,bMiss,missBill]
  cases hk : j.role with
  | mixed =>
    rw [hk] at sort
    have cheap := (j.y.cheap h sort.2.2.2.1).1
    simp only [Slot.miss,sort.2.1,cheap] at *
    role_simp; grind only
  | wing tie =>
    rw [hk] at sort
    simp only [Slot.miss,sort.2.1] at *
    role_simp; grind only
  | high =>
    rw [hk] at sort
    have := (j.rates h).2.2.2
    simp only [Slot.miss,sort.1,sort.2.1,sort.2.2.1] at *
    role_simp; grind only
  | center tie | low =>
    have ht := h.domain.2.2.1
    have rs := j.rates h
    have hit := j.oneHit (by rw [hk]; role_simp <;> decide +kernel)
    have H := fractional_missed_rates (T := P.T)
      ⟨rs.1,rs.2.1,rs.2.2.1,by grind only⟩ ⟨j.x.edge.1,j.y.edge.1,j.z.edge.1,hit⟩
    role_simp; dsimp [Slot.miss]; grind only

theorem C3_atom {P : Base} (h : P.Valid) (j : Triangle P) :
    P.T*(P.F*j.role.Q+P.M*j.role.n-j.role.Q*j.spread-j.role.n*j.spread)+
      (3*P.T*P.F)*j.role.hi ≤ j.vBill := by
  have dom := h.domain
  have X := (j.x.payments h).1; have Y := (j.y.payments h).1; have Z := (j.z.payments h).1
  have ry := (j.y.facts h).1; have rz := (j.z.facts h).1
  have rs := j.rates h
  have sort := j.sorted
  dsimp [vBill]
  cases hk : j.role with
  | mixed | low => role_simp; grind only
  | wing tie =>
    rw [hk] at sort
    obtain ⟨_,_,hd,hs,hy,_⟩ := sort
    have := j.z.degree
    have := (j.y.deficit h).2; have := (j.z.deficit h).2
    have pay := pair_payment (s := P.F-j.spread)
      (by dsimp [Base.F,spread]; grind only) ry rz rs.2.2.1 (x := j.y.v) (y := j.z.v)
      (by dsimp [Base.F,spread]; grind only) (by dsimp [Base.F,spread]; grind only)
    role_simp; dsimp [Slot.charge] at *; grind only
  | center tie =>
    rw [hk] at sort
    obtain ⟨hx,hp,hd,hs,_⟩ := sort
    have cheap := j.x.cheap h hp
    have := j.y.degree; have := j.z.degree
    have := j.y.facts h; have := j.z.facts h
    have hit := j.oneHit (by rw [hk]; role_simp <;> decide +kernel)
    have cov := centered_deduction (j.x.facts h).1
      (show j.y.r ≤ j.x.r by grind only) (show j.z.r ≤ j.x.r by grind only)
      j.y.edge.1 j.z.edge.1 hit
    have cover := scale0 cov (Rat.le_of_lt dom.2.2.2.2.2)
    have pay := pair_payment (s := P.M-j.spread)
      (by dsimp [Base.M,spread]; grind only) ry rz rs.2.2.1 (x := P.D-j.y.d) (y := P.D-j.z.d)
      (by dsimp [Base.M,spread]; grind only) (by dsimp [Base.M,spread]; grind only)
    role_simp; dsimp [Slot.charge,Slot.v,Base.dp] at *; rw [hx]; grind only
  | high =>
    rw [hk] at sort
    obtain ⟨hx,hy,hz,hxd,hyd,hzd⟩ := sort
    have pay (x : Slot P) (hh : x.hit=0) (hd : x.d ≤ P.D-P.F) :
        P.F*x.r ≤ x.charge := by
      apply Rat.mul_le_mul_of_nonneg_right _ (x.facts h).1
      dsimp [Slot.v]; rw [hh,Rat.mul_zero]; grind only
    have := pay _ hx hxd; have := pay _ hy hyd; have := pay _ hz hzd
    have := scale0 rs.2.2.2 (Rat.le_of_lt dom.2.2.2.1)
    role_simp; grind only
end Triangle

/-- Ordinary row budgets after splitting the density of λ; the marked bottom
slot, and only that slot, is removed in `gBill`. -/
structure TopRows (P : Base) (μ : Moment (Triangle P)) (low : Rat) : Prop where
  vRow : μ.eval Triangle.vBill ≤ (markedProfile P μ).V
  eRow : μ.eval Triangle.gBill = (markedProfile P μ).Estar
  missRow : let p := markedProfile P μ
            μ.eval Triangle.missBill+(P.q/P.A)*(p.Γ-low) ≤ p.N-p.ZD

theorem theoremA_marked {P : Base} (h : P.Valid) (μ : Moment (Triangle P)) {low : Rat}
    (rows : TopRows P μ low) {θ : Rat} (hθ : P.F/2 ≤ θ) (hθ' : θ ≤ P.F) :
    let p := markedProfile P μ
    p.Aright θ+P.T*P.dp*μ.eval Triangle.bMiss ≤ p.Aleft θ := by
  have H := μ.mono (fun j => j.A_atom h hθ hθ')
  simp only [μ.add,μ.sub,μ.scale] at H
  have hv := scale0 rows.vRow (Rat.le_of_lt h.domain.1)
  rw [rows.eRow] at H
  exact Rat.le_trans H (show _ ≤ P.A*(markedProfile P μ).V+P.q*θ*(markedProfile P μ).Estar by
    grind only)

theorem theoremB_marked {P : Base} (h : P.Valid) (μ : Moment (Triangle P)) {low H₀ : Rat}
    (rows : TopRows P μ low) (h₀ : H₀ ≤ μ.eval Triangle.hRate) :
    let p := markedProfile P μ
    p.Bfloor (H₀+(P.T/P.A)*μ.eval Triangle.bMiss) ≤ low := by
  let p := markedProfile P μ
  have H := μ.mono (fun j => j.B_atom h)
  simp only [μ.add,μ.scale] at H
  have hm := rows.missRow
  have hab := ratio_mul P.q P.A h.domain.1
  have haq := ratio_mul P.A P.q h.domain.2.1
  have ha : 0 < P.A/P.q := (Rat.lt_div_iff h.domain.2.1).2 (by have := h.domain.1; grind only)
  have step : H₀+(P.T/P.A)*μ.eval Triangle.bMiss+P.T*(2*p.w+p.u₃)-(p.N-p.ZD)
      ≤ (P.q/P.A)*(low-p.Γ) := by
    change μ.eval Triangle.missBill+_ ≤ p.N-p.ZD at hm
    change _+P.T*(2*p.w+p.u₃)+_ ≤ _ at H; grind only
  have mult := scale0 step (Rat.le_of_lt ha)
  have inverse : (P.A/P.q)*(P.q/P.A)=1 := by grind only
  have I := congrArg (· * (low-p.Γ)) inverse
  change p.Γ+(P.A/P.q)*(H₀+(P.T/P.A)*μ.eval Triangle.bMiss+P.T*(2*p.w+p.u₃)-(p.N-p.ZD)) ≤ low
  grind only

theorem theoremC3 {P : Base} (h : P.Valid) (μ : Moment (Triangle P)) {low : Rat}
    (rows : TopRows P μ low) : (markedProfile P μ).C3right ≤ (markedProfile P μ).V := by
  have H := μ.mono (fun j => j.C3_atom h)
  simp only [μ.add,μ.sub,μ.scale] at H
  exact Rat.le_trans H rows.vRow

theorem theoremA {P : Base} (h : P.Valid) (μ : Moment (Triangle P)) {low : Rat}
    (rows : TopRows P μ low) {θ : Rat} (hθ : P.F/2 ≤ θ) (hθ' : θ ≤ P.F) :
    (markedProfile P μ).Aright θ ≤ (markedProfile P μ).Aleft θ := by
  have H := theoremA_marked h μ rows hθ hθ'
  have b0 := μ.nonneg (f := Triangle.bMiss) (fun j => by
    apply Rat.mul_nonneg _ (show 0 ≤ 1-j.y.hit by have := j.y.edge; grind only)
    cases j.role <;> simp [Role.b] <;> decide +kernel)
  have := Rat.mul_nonneg (Rat.mul_nonneg h.domain.2.2.1 (Rat.le_of_lt h.domain.2.2.2.2.2)) b0
  grind only

theorem theoremB {P : Base} (h : P.Valid) (μ : Moment (Triangle P)) {low H₀ : Rat}
    (rows : TopRows P μ low) (h₀ : H₀ ≤ μ.eval Triangle.hRate) :
    (markedProfile P μ).Bfloor H₀ ≤ low := by
  have H := theoremB_marked h μ rows h₀
  have b0 := μ.nonneg (f := Triangle.bMiss) (fun j => by
    apply Rat.mul_nonneg _ (show 0 ≤ 1-j.y.hit by have := j.y.edge; grind only)
    cases j.role <;> simp [Role.b] <;> decide +kernel)
  have nn (a b : Rat) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a/b :=
    Rat.le_of_mul_le_mul_right (by have := ratio_mul a b hb; grind only) hb
  have hpos := Rat.mul_nonneg (nn P.A P.q (Rat.le_of_lt h.domain.1) h.domain.2.1)
    (Rat.mul_nonneg (nn P.T P.A h.domain.2.2.1 h.domain.1) b0)
  let p := markedProfile P μ
  change p.Γ+(P.A/P.q)*(H₀+(P.T/P.A)*μ.eval Triangle.bMiss+P.T*(2*p.w+p.u₃)-(p.N-p.ZD)) ≤ low at H
  change p.Γ+(P.A/P.q)*(H₀+P.T*(2*p.w+p.u₃)-(p.N-p.ZD)) ≤ low
  grind only

theorem B2a (p : Profile) {f topMixed topWings neither : Rat}
    (hs : p.s=p.b+p.Q+p.w) (row : p.D-p.c ≤ topMixed+topWings+neither)
    (mix : topMixed ≤ p.b+p.b*f) (wing : topWings ≤ 2*p.Q) (w : neither ≤ p.w-p.u₃) :
    p.α-p.Q+p.u₃ ≤ p.b*f := by dsimp [Profile.α]; grind only

/-- Take the rational infimum by testing a positive half-gap, without an
attaining probe or a limiting operation in Lean. -/
private theorem all_errors {x y k : Rat} (hk : 0 < k)
    (h : ∀ η : Rat, 0 < η → x ≤ y+k*η) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hx : 0 < (x-y)/2/k := (Rat.lt_div_iff hk).2 (by grind only)
    have := h _ hx
    have := ratio_mul ((x-y)/2) k hk
    grind only

/-- The analytic choice is an almost-minimal occupied HB probe for each `η`.
The three inequalities are *per role*, before multiplying by its mass. -/
structure SpokeProbe (P : Base) (μ : Moment (Triangle P)) (ψ η : Rat) where
  jh : Rat
  kj : Rat
  spoke : Triangle P → Rat
  gap : Triangle P → Rat
  sumLo : 1+ψ ≤ jh+kj
  sumHi : jh+kj ≤ 1+ψ+η
  topFloor : let p := markedProfile P μ; max (p.α-p.Q) 0/p.b ≤ jh
  spokeRow : μ.eval spoke = P.m-(markedProfile P μ).c
  gapRow : let p := markedProfile P μ; μ.eval gap = p.b*(jh+kj-1)-p.e
  localBill : ∀ j : Triangle P, match j.role with
    | .mixed => 1+ψ ≤ spoke j + gap j
    | .wing _ => jh-η ≤ spoke j + gap j
    | _ => kj-η ≤ spoke j + gap j

theorem theoremC1 {P : Base} (μ : Moment (Triangle P))
    (highMiddle : 3*P.t>P.β) {ψ : Rat}
    (regular : let p := markedProfile P μ; 0 < p.b ∧ 0 < p.s ∧ p.w ≤ p.Q ∧ p.ψ₀ ≤ ψ)
    (probes : 3*P.t>P.β → ∀ η : Rat, 0 < η → Nonempty (SpokeProbe P μ ψ η)) :
    (markedProfile P μ).C1right ≤ P.m-(markedProfile P μ).c := by
  let p := markedProfile P μ
  change p.C1right ≤ P.m-p.c
  change 0 < p.b ∧ 0 < p.s ∧ p.w ≤ p.Q ∧ p.ψ₀ ≤ ψ at regular
  have mass := (mass_partition P μ).1
  change p.s=p.b+p.Q+p.w at mass
  have hw : 0 ≤ p.w := μ.nonneg (fun j => by cases j.role <;> role_simp <;> decide +kernel)
  apply all_errors regular.2.1
  intro η ηpos
  obtain ⟨a⟩ := probes highMiddle η ηpos
  have loc (j : Triangle P) : (1+ψ)*j.role.b+(a.jh-η)*j.role.Q+(a.kj-η)*j.role.w
      ≤ a.spoke j+a.gap j := by
    have H := a.localBill j
    cases hk : j.role <;> rw [hk] at H <;> role_simp <;> grind only
  have H := μ.mono loc
  simp only [μ.add,μ.scale,a.spokeRow,a.gapRow] at H
  change (1+ψ)*p.b+(a.jh-η)*p.Q+(a.kj-η)*p.w ≤ P.m-p.c+(p.b*(a.jh+a.kj-1)-p.e) at H
  have upper := scale0 a.sumHi (Rat.le_of_lt regular.1)
  have lower := scale0 a.sumLo hw
  have floor := scale0 a.topFloor (show 0 ≤ p.Q-p.w by grind only)
  change (p.Q-p.w)*(max (p.α-p.Q) 0/p.b) ≤ _ at floor
  have := scale0 regular.2.2.2 hw
  have paid := congrArg (· * η) mass
  have inv := ratio_mul (max (p.α-p.Q) 0) p.b regular.1
  dsimp [Profile.C1right]
  grind only

/-- Local fractional-hit argument underlying `SpokeProbe.localBill`. In a
neither triangle every slot is exterior to L; a zero hit is different from a
fractional hit. The bridge cap uses the complementary slot's degree. -/
structure ProbeHit (t k η : Rat) where
  d : Rat
  f : Rat
  top : Rat
  bridge : Rat
  fnn : 0 ≤ f
  unit : 0 ≤ top ∧ top ≤ 1 ∧ 0 ≤ bridge ∧ bridge ≤ 1
  disjoint : top*bridge=0
  degree : 0 < top → d ≤ t
  transfer : 0 < top → d=t → k-η ≤ f
def ProbeHit.bill (x : ProbeHit t k η) := x.f+(1-x.top-x.bridge)
theorem ProbeHit.floor (x : ProbeHit t k η) : x.f ≤ x.bill ∧ 0 ≤ x.bill := by
  have := x.unit; have := x.fnn; have := Rat.mul_eq_zero.mp x.disjoint
  dsimp [ProbeHit.bill]; grind only

theorem neither_spoke_floor {t k η : Rat} (x y z : ProbeHit t k η)
    (middle : x.d+y.d+z.d < 3*t) (ku : k ≤ 1) (ep : 0 ≤ η)
    (one : x.top*y.top=0 ∧ x.top*z.top=0 ∧ y.top*z.top=0)
    (bridge : (0 < y.bridge → 0 < z.bridge → t ≤ x.d) ∧
      (0 < x.bridge → 0 < z.bridge → t ≤ y.d) ∧ (0 < x.bridge → 0 < y.bridge → t ≤ z.d)) :
    k-η ≤ x.bill+y.bill+z.bill := by
  have px := x.floor; have py := y.floor; have pz := z.floor
  have unc (i : ProbeHit t k η) (h : i.top=0 ∧ i.bridge=0) : k-η ≤ i.bill := by
    dsimp [ProbeHit.bill]; rw [h.1,h.2]; have := i.fnn; grind only
  by_cases a : x.top=0 ∧ x.bridge=0
  · have := unc x a; grind only
  by_cases b : y.top=0 ∧ y.bridge=0
  · have := unc y b; grind only
  by_cases c : z.top=0 ∧ z.bridge=0
  · have := unc z c; grind only
  have := x.unit; have := y.unit; have := z.unit
  have := Rat.mul_eq_zero.mp one.1; have := Rat.mul_eq_zero.mp one.2.1
  have := Rat.mul_eq_zero.mp one.2.2
  have pay (i : ProbeHit t k η) (h : 0 < i.top) (hd : t ≤ i.d) : k-η ≤ i.bill :=
    Rat.le_trans (i.transfer h (Rat.le_antisymm (i.degree h) hd)) i.floor.1
  by_cases hx : 0 < x.top
  · have := pay x hx (bridge.1 (by grind only) (by grind only)); grind only
  by_cases hy : 0 < y.top
  · have := pay y hy (bridge.2.1 (by grind only) (by grind only)); grind only
  by_cases hz : 0 < z.top
  · have := pay z hz (bridge.2.2 (by grind only) (by grind only)); grind only
  have bx : 0 < x.bridge := by grind only
  have by' : 0 < y.bridge := by grind only
  have bz : 0 < z.bridge := by grind only
  have := bridge.1 by' bz; have := bridge.2.1 bx bz; have := bridge.2.2 bx by'; grind only

theorem wing_spoke_floor {t k η j : Rat} (x : ProbeHit t k η) (topMiss : x.top=0)
    (transfer : 0 < x.bridge → j-η ≤ x.f) (ju : j ≤ 1) (ep : 0 ≤ η) : j-η ≤ x.bill := by
  by_cases hit : 0 < x.bridge
  · exact Rat.le_trans (transfer hit) x.floor.1
  · dsimp [ProbeHit.bill]; rw [topMiss]; have := x.unit; have := x.fnn; grind only

/-! The seven columns in the signed square calculation are not seven new
independently optimized laws. Each is the indicated projection of the same μ. -/
inductive Part | H | U | L | C | Y | Z | O deriving DecidableEq
open Part

def slotBill (j : Triangle P) (k : Part) (f : Slot P → Rat) : Rat :=
  match k with
  | H => (j.role.b+j.role.Q)*f j.x
  | U => (j.role.b+j.role.Q)*f j.y
  | L => (j.role.b+j.role.Q)*f j.z
  | C => j.role.n*f j.x
  | Y => j.role.n*f j.y
  | Z => j.role.n*f j.z
  | O => (j.role.hi+j.role.lo)*(f j.x+f j.y+f j.z)

def slots (μ : Moment (Triangle P)) (k : Part) (f : Slot P → Rat) := μ.eval fun j => slotBill j k f
def sum7 (g : Part → Rat) := g H+g U+g L+g C+g Y+g Z+g O

theorem marked_slots (μ : Moment (Triangle P)) (f : Slot P → Rat) :
    sum7 (fun k => slots μ k f) = μ.eval (fun j => f j.x+f j.y+f j.z) := by
  have h (j : Triangle P) : sum7 (fun k => slotBill j k f) = f j.x+f j.y+f j.z := by
    dsimp [sum7,slotBill]; cases j.role <;> role_simp <;> grind only
  have := congrArg μ.eval (funext h)
  simpa only [sum7,slots,μ.add] using this

theorem degree_moments (μ : Moment (Triangle P)) (c : Rat) :
    let p := markedProfile P μ
    let row := fun k => slots μ k (fun x => x.d-c)
    row H=p.a*(P.D-c) ∧ row U-row L=p.b*P.F+p.PQ ∧ row Y-row Z=p.Pn := by
  let f := fun x : Slot P => x.d-c
  have hx (j : Triangle P) : slotBill j H f=(P.D-c)*(j.role.b+j.role.Q) := by
    have hs := j.sorted
    dsimp [slotBill,f]; cases hk : j.role <;> rw [hk] at hs <;> role_simp <;> grind only
  have hu (j : Triangle P) : slotBill j U f-slotBill j L f=P.F*j.role.b+j.role.Q*j.spread := by
    have hs := j.sorted
    dsimp [slotBill,f,Triangle.spread,Base.F]
    cases hk : j.role <;> rw [hk] at hs <;> role_simp <;> grind only
  have hy (j : Triangle P) : slotBill j Y f-slotBill j Z f=j.role.n*j.spread := by
    dsimp [slotBill,f,Triangle.spread]; grind only
  have X := congrArg μ.eval (funext hx)
  have U' := congrArg μ.eval (funext hu)
  have Y' := congrArg μ.eval (funext hy)
  simp only [μ.sub,μ.add,μ.scale] at X U' Y'
  dsimp [Profile.a,markedProfile,slots]; dsimp [f] at X U' Y'
  grind only

structure Edges where
  val : Part → Part → Rat
  symm : ∀ k l, val k l=val l k
namespace Edges
def row (E : Edges) (k : Part) := sum7 (E.val k)
def DH (E : Edges) (k : Part) := E.val H k+E.val U k-E.val L k
def sqTop (E : Edges) := 2*E.val H U+E.val U U-E.val L L
def other (E : Edges) := E.DH C+E.DH Y+E.DH Z+E.DH O
def t₁ (E : Edges) := E.val H C+2*E.val H Y
def t₂ (E : Edges) := 2*E.val U Y-2*E.val L Z
def t₃ (E : Edges) := E.val U C-E.val L C
def t₄ (E : Edges) := E.DH O+E.val Y O-E.val Z O
def t₅ (E : Edges) := E.val Y C-E.val Z C+E.val Y Y-E.val Z Z
theorem top_expansion (E : Edges) (hh : E.val H H=0) :
    E.row H+E.row U-E.row L = E.sqTop+E.other := by
  dsimp [row,sum7,sqTop,other,DH]
  rw [E.symm U H,E.symm L H,E.symm L U,hh]; grind only
theorem five_terms (E : Edges) : E.other+(E.row Y-E.row Z) = E.t₁+E.t₂+E.t₃+E.t₄+E.t₅ := by
  dsimp [other,DH,row,sum7,t₁,t₂,t₃,t₄,t₅]
  rw [E.symm Y H,E.symm Z H,E.symm Y U,E.symm Z U,E.symm Y L,E.symm Z L,E.symm Z Y]
  grind only
end Edges

/-- The strict, two-direction part of (S1). If all upper-wing edges are
positive, forward B1b places every opposing degree above the upper sample;
reverse B1b then kills each top edge. -/
theorem strict_product_count {β D u d₁ d₂ d₃ t₁ t₂ t₃ w₁ w₂ w₃ : Rat}
    (strict : β < D+2*u) (top : t₁+t₂+t₃ ≤ 1)
    (unit : 0 ≤ w₁ ∧ w₁ ≤ 1 ∧ 0 ≤ w₂ ∧ w₂ ≤ 1 ∧ 0 ≤ w₃ ∧ w₃ ≤ 1)
    (forward : 0 < w₁ → 0 < w₂ → 0 < w₃ → u ≤ d₁ ∧ u ≤ d₂ ∧ u ≤ d₃)
    (back : (β < D+u+d₁ → t₁*w₁=0) ∧ (β < D+u+d₂ → t₂*w₂=0) ∧
      (β < D+u+d₃ → t₃*w₃=0)) : t₁+t₂+t₃+w₁+w₂+w₃ ≤ 3 := by
  by_cases a : 0 < w₁ <;> by_cases b : 0 < w₂ <;> by_cases c : 0 < w₃ <;> try grind only
  have H := forward a b c
  have zero {t w : Rat} (h : 0 < w) (e : t*w=0) : t=0 := by
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by grind only) h)
      (Rat.le_of_mul_le_mul_right (by grind only) h)
  have := zero a (back.1 (by grind only)); have := zero b (back.2.1 (by grind only))
  have := zero c (back.2.2 (by grind only))
  grind only

theorem spread_S1 {a mass tied strict tiedTop plus minus strictNet : Rat}
    (partition : a=tied+strict) (non : 0 ≤ tied ∧ 0 ≤ mass)
    (midpointMarginals : plus=minus) (one : tiedTop ≤ tied*mass)
    (three : strictNet ≤ 3*strict*mass) :
    tiedTop+plus-minus+strictNet ≤ 3*a*mass := by
  have := Rat.mul_nonneg non.1 non.2
  rw [partition]; grind only

/-- (S2) for arbitrary positive linear bills: `mid` singles out the common
midpoint submeasure. The bound is only required off the common square. -/
def square (m : Moment X) (W : X → X → Rat) := m.eval fun x => m.eval (W x)
theorem spread_S2 (p m : Moment X) (mid : X → Bool) (W : X → X → Rat) (Δ : X → Rat)
    (same : ∀ f : X → Rat, p.eval (fun x => if mid x then f x else 0) =
      m.eval (fun x => if mid x then f x else 0))
    (nn : ∀ x y, 0 ≤ W x y) (miss : ∀ x, 0 ≤ Δ x)
    (anchor : ∀ x y, (mid x=false ∨ mid y=false) → W x y ≤ Δ x+Δ y) :
    square p W-square m W ≤ 2*p.mass*p.eval Δ := by
  let midW := fun x y => if mid x then (if mid y then W x y else 0) else 0
  have inner (b : Moment X) (x : X) :
      b.eval (midW x) = if mid x then b.eval (fun y => if mid y then W x y else 0) else 0 := by
    cases hx : mid x <;> simp [midW,hx,b.const]
  have eqMid : square p midW=square m midW := by
    unfold square
    simp only [inner,same]
  have L := m.mono (f := fun x => m.eval (midW x)) (g := fun x => m.eval (W x))
    (fun x => m.mono fun y => by dsimp [midW]; cases mid x <;> cases mid y <;> simp [nn])
  have u (x y : X) : W x y ≤ midW x y+(Δ x+Δ y) := by
    have := miss x; have := miss y
    cases hx : mid x <;> cases hy : mid y <;> simp only [midW,hx,hy,Bool.false_eq_true,
      ↓reduceIte] <;> grind
  have U := p.mono (fun x => p.mono (u x))
  simp only [p.add,p.const] at U
  change square m midW ≤ square m W at L
  change square p W ≤ square p midW+_ at U
  have he := p.scale p.mass Δ
  have e : (fun x => Δ x*p.mass) = fun x => p.mass*Δ x := funext (fun x => by grind only)
  rw [e,he] at U; grind only

structure SpreadRows (p : Profile) (E : Edges) : Prop where
  mass : p.s=p.a+p.w
  top : E.row H=p.a*(p.D-p.c)
  wings : E.row U-E.row L=p.b*p.F+p.PQ
  centered : E.row Y-E.row Z=p.Pn
  noTop : E.val H H=0
  square : E.val U U-E.val L L ≤ 2*(p.a*p.a-E.val H U)

theorem spread_S3 {p : Profile} {E : Edges} (r : SpreadRows p E) :
    p.b*p.F+p.PQ ≤ p.a*(2*p.a-p.D+p.c)+E.other := by
  have H := E.top_expansion r.noTop
  have := r.square; have := r.wings; rw [r.top] at H
  dsimp [Edges.sqTop] at H; grind only

theorem spread_S {p : Profile} {E : Edges} (r : SpreadRows p E)
    (independent : E.other ≤ 3*p.a*p.w) (wingRange : 0 ≤ p.PQ ∧ p.PQ ≤ p.F*p.Q) :
    0 ≤ p.PQ ∧ p.PQ ≤ p.P₀ := by
  have H := spread_S3 r
  have mass := congrArg (p.a * ·) r.mass
  dsimp [Profile.P₀,Profile.α]; grind

theorem sharp_wing_range {P : Base} (h : P.Valid) (μ : Moment (Triangle P)) :
    let p := markedProfile P μ; 0 ≤ p.PQ ∧ p.PQ ≤ p.F*p.Q := by
  have H (j : Triangle P) : 0 ≤ j.role.Q*j.spread ∧ j.role.Q*j.spread ≤ P.F*j.role.Q := by
    have hs := j.sorted; have := j.z.degree; have := h.mt
    dsimp [Triangle.spread,Base.F]; cases hk : j.role <;> rw [hk] at hs <;> role_simp <;> grind only
  have U := μ.mono (fun j => (H j).2); rw [μ.scale] at U
  exact ⟨μ.nonneg (fun j => (H j).1),U⟩

theorem spread_rows_of_marked {P : Base} (μ : Moment (Triangle P)) (E : Edges)
    (row : ∀ k, E.row k=slots μ k (fun x => x.d-(markedProfile P μ).c))
    (hh : E.val H H=0) (sq : let p := markedProfile P μ
      E.val U U-E.val L L ≤ 2*(p.a*p.a-E.val H U)) : SpreadRows (markedProfile P μ) E := by
  have d := degree_moments μ (markedProfile P μ).c
  exact ⟨by have := (mass_partition P μ).1; dsimp [Profile.a]; grind only,
    (row H).trans d.1,by rw [row U,row L]; exact d.2.1,
    by rw [row Y,row Z]; exact d.2.2,hh,sq⟩

structure TripleR where
  a : Rat
  b : Rat
  c : Rat
def TripleR.total (v : TripleR) := v.a+v.b+v.c
def TripleR.unit (v : TripleR) := 0 ≤ v.a ∧ v.a ≤ 1 ∧ 0 ≤ v.b ∧ v.b ≤ 1 ∧ 0 ≤ v.c ∧ v.c ≤ 1

/-- A sample from the *independent* top-triangle × neither-submeasure law.
The cap tests belong to that product's full-measure set, not to all pairs of
arbitrary vertices. Midpoint symmetry is imposed only on its integral below. -/
structure ProductSample (P : Base) where
  tied : Bool
  upperD : Rat
  opp : TripleR
  top : TripleR
  up : TripleR
  down : TripleR
  score : opp.total=P.β
  one : top.total ≤ 1
  upUnit : up.unit
  downUnit : down.unit
  strict : tied=false → P.β < P.D+2*upperD
  forward : (P.β < upperD+opp.b+opp.c → up.b*up.c=0) ∧
    (P.β < upperD+opp.a+opp.c → up.a*up.c=0) ∧ (P.β < upperD+opp.a+opp.b → up.a*up.b=0)
  backward : (P.β < P.D+upperD+opp.a → top.a*up.a=0) ∧
    (P.β < P.D+upperD+opp.b → top.b*up.b=0) ∧ (P.β < P.D+upperD+opp.c → top.c*up.c=0)

theorem spread_product {P : Base} (joint : Moment (ProductSample P)) {a submass : Rat}
    (independentMass : joint.mass=a*submass)
    (equalMarginals : joint.eval (fun v => if v.tied then v.up.total else 0)=
      joint.eval (fun v => if v.tied then v.down.total else 0)) :
    joint.eval (fun v => v.top.total+v.up.total-v.down.total) ≤ 3*a*submass := by
  have per (v : ProductSample P) :
      v.top.total+v.up.total-v.down.total ≤
      3+(if v.tied then v.up.total else 0)-(if v.tied then v.down.total else 0) := by
    cases ht : v.tied with
    | true => simp only [↓reduceIte]; have := v.one; grind only
    | false =>
      have sc := v.score; dsimp [TripleR.total] at sc
      have fwd (x : 0 < v.up.a) (y : 0 < v.up.b) (z : 0 < v.up.c) :
          v.upperD ≤ v.opp.a ∧ v.upperD ≤ v.opp.b ∧ v.upperD ≤ v.opp.c := by
        have := Rat.mul_pos y z; have := Rat.mul_pos x z; have := Rat.mul_pos x y
        have := v.forward; grind only
      have := strict_product_count (v.strict ht) v.one v.upUnit fwd v.backward
      have := v.downUnit; dsimp [TripleR.unit,TripleR.total] at *
      grind only
  have H := joint.mono per
  simp only [joint.sub,joint.add,joint.const,equalMarginals,independentMass] at H ⊢
  grind only

theorem square_anchor {z x y w : Rat} (hz : 0 < z) (hw : w ≤ 1)
    (hx : x ≤ z) (hy : y ≤ z) (cap : 0 < w → x+y ≤ z) :
    w ≤ (1-x/z)+(1-y/z) := by
  have X := ratio_mul x z hz; have Y := ratio_mul y z hz
  apply Rat.le_of_mul_le_mul_right (c := z) _ hz
  by_cases occupied : 0 < w
  · have := cap occupied; have := Rat.mul_le_mul_of_nonneg_right hw (Rat.le_of_lt hz); grind only
  · have := Rat.mul_le_mul_of_nonneg_right (show w ≤ 0 by grind only) (Rat.le_of_lt hz); grind only

def partner (upper : Bool) (j : Triangle P) := if upper then j.y else j.z
def topPartners (μ : Moment (Triangle P)) (upper : Bool) : Moment (Slot P) where
  eval f := μ.eval fun j => (j.role.b+j.role.Q)*f (partner upper j)
  add f g := by
    have eq (j : Triangle P) : (j.role.b+j.role.Q)*(f (partner upper j)+g (partner upper j)) =
        (j.role.b+j.role.Q)*f (partner upper j)+(j.role.b+j.role.Q)*g (partner upper j) := by grind only
    rw [funext eq,μ.add]
  scale c f := by
    have eq (j : Triangle P) : (j.role.b+j.role.Q)*(c*f (partner upper j)) =
        c*((j.role.b+j.role.Q)*f (partner upper j)) := by grind only
    rw [funext eq,μ.scale]
  mono h := μ.mono (fun j => scale0 (h _) (by cases j.role <;> role_simp <;> decide +kernel))
def topMid (x : Slot P) := decide (x.d=(P.m+P.t)/2)
theorem top_midpoint_marginals {P : Base} (valid : P.Valid) (μ : Moment (Triangle P))
    (ties : RoleSymmetry μ) (f : Slot P → Rat) :
    (topPartners μ true).eval (fun x => if topMid x then f x else 0)=
    (topPartners μ false).eval (fun x => if topMid x then f x else 0) := by
  have localEq (upper : Bool) (j : Triangle P) :
      (j.role.b+j.role.Q)*(if topMid (partner upper j) then f (partner upper j) else 0)=
      (if j.role=.wing true then f (partner upper j) else 0) := by
    have hs := j.sorted; have sup := j.support; have := valid.mt
    cases hr : j.role with
    | mixed =>
      rw [hr] at hs
      cases upper <;> dsimp [partner,topMid] <;> role_simp <;> grind
    | wing tie =>
      rw [hr] at sup
      cases tie <;> cases upper <;> dsimp [Role.supports,partner,topMid] at * <;> role_simp <;> grind
    | center tie | high | low => role_simp; rfl
  have u := congrArg μ.eval (funext (localEq true))
  have l := congrArg μ.eval (funext (localEq false))
  exact u.trans ((ties.tied (.wing true) (Or.inl rfl) f).trans l.symm)

/-- (S) with its square and independent-triangle terms discharged from the
same slot measures. The hypotheses here are raw graphon moment identities,
the off-midpoint anchor cap, and the product's tied-marginal identity. -/
theorem spread_from_joint_law {P : Base} (valid : P.Valid) (μ : Moment (Triangle P))
    (sym : RoleSymmetry μ) (E : Edges) (W : Slot P → Slot P → Rat) (Δ topRow : Slot P → Rat)
    (row : ∀ k, E.row k=slots μ k (fun x => x.d-(markedProfile P μ).c))
    (hh : E.val H H=0) (nn : ∀ x y, 0 ≤ W x y) (miss : ∀ x, 0 ≤ Δ x)
    (cap : ∀ x y, (topMid x=false ∨ topMid y=false) → W x y ≤ Δ x+Δ y)
    (uu : E.val U U=square (topPartners μ true) W) (ll : E.val L L=square (topPartners μ false) W)
    (hU : (topPartners μ true).eval topRow=E.val H U)
    (defect : let a := (markedProfile P μ).a; ∀ x, a*Δ x=a-topRow x)
    (joint : Moment (ProductSample P)) (independent : let p := markedProfile P μ; joint.mass=p.a*p.w)
    (tie : joint.eval (fun v => if v.tied then v.up.total else 0)=
      joint.eval (fun v => if v.tied then v.down.total else 0))
    (pairing : E.other=joint.eval (fun v => v.top.total+v.up.total-v.down.total)) :
    let p := markedProfile P μ; 0 ≤ p.PQ ∧ p.PQ ≤ p.P₀ := by
  let p := markedProfile P μ
  let u := topPartners μ true
  have mass : u.mass=p.a := by
    change μ.eval (fun j => (j.role.b+j.role.Q)*1)=_
    simp only [Rat.mul_one,μ.add,Profile.a,p,markedProfile]
  have sq := spread_S2 u (topPartners μ false) topMid W Δ (top_midpoint_marginals valid μ sym) nn miss cap
  change ∀ x, p.a*Δ x=p.a-topRow x at defect
  have he := congrArg u.eval (funext defect)
  change u.eval (fun x => p.a*Δ x)=u.eval (fun x => p.a-topRow x) at he
  rw [u.scale,u.sub,u.const,mass] at he
  change u.eval topRow=E.val H U at hU
  rw [hU] at he; rw [mass,←uu,←ll] at sq
  apply spread_S (spread_rows_of_marked μ E row hh (by change _ ≤ 2*(p.a*p.a-_); grind only))
  · rw [pairing]; exact spread_product joint independent tie
  · exact sharp_wing_range valid μ

/-! The four `N` entries are the b- and C-parts of the two misses. Layering
the edge estimates this way retains the negative payment in `t₂`. -/
structure ForkRows (p : Profile) (E : Edges) (hp : 1/2 < p.q) where
  lambdaH : Rat
  active : 2*p.K < lambdaH
  masses : 0 < p.b ∧ 0 ≤ p.n
  nbP : Rat
  nbM : Rat
  ncP : Rat
  ncM : Rat
  nn : 0 ≤ nbP ∧ 0 ≤ nbM ∧ 0 ≤ ncP ∧ 0 ≤ ncM
  capMiss : nbP+ncP+nbM+ncM ≤ p.R hp
  hc : E.val H C ≤ p.a*p.n
  hy : E.val H Y ≤ p.u hp*p.n
  uy : E.val U Y ≤ p.a*p.n-nbP
  lz : 0 ≤ E.val L Z
  uc : E.val U C ≤ p.n*p.clip hp
  lc : p.n*(p.b*p.k₀ hp) ≤ E.val L C
  other : E.DH O ≤ 3*p.a*p.δ
  yo : E.val Y O ≤ 3*p.n*p.δ
  zo : 0 ≤ E.val Z O
  linear : E.val Y C-E.val Z C=ncM-ncP
  square : E.val Y Y-E.val Z Z ≤ (2*p.n/p.B)*(nbP+ncP)

theorem theoremC2 {p : Profile} {E : Edges} (r : SpreadRows p E) {hp : 1/2 < p.q}
    (f : ForkRows p E hp) : p.PQ+p.Pn ≤ p.C2right hp := by
  have hs := spread_S3 r; have add := E.five_terms
  rw [r.centered] at add
  have hn := f.nn
  have hb : 0 < p.B := by have := f.masses; dsimp [Profile.B]; grind only
  have hscale : 2*p.n/p.B ≤ 2 := Rat.le_of_mul_le_mul_right (c := p.B)
    (by have := ratio_mul (2*p.n) p.B hb; have := f.masses; dsimp [Profile.B] at *; grind only) hb
  have hlast := Rat.mul_le_mul_of_nonneg_right hscale (show 0 ≤ f.nbP+f.ncP by grind only)
  have := f.hc; have := f.hy; have := f.uy; have := f.lz; have := f.uc; have := f.lc
  have := f.other; have := f.yo; have := f.zo; have := f.linear; have := f.square; have := f.capMiss
  have mass := congrArg (p.a * ·) r.mass
  dsimp [Edges.t₁,Edges.t₂,Edges.t₃,Edges.t₄,Edges.t₅] at add
  dsimp [Profile.C2right,Profile.α,Profile.δ] at *; grind only

theorem high_middle (μ : Moment (Triangle P)) (h : P.β < 3*P.t) :
    (markedProfile P μ).u₃=0 := by
  have val (j : Triangle P) : j.role.hi=0 := by
    have := j.score
    cases hk : j.role <;> try rfl
    have := j.highFloor hk; grind only
  have := congrArg μ.eval (funext val)
  simpa only [markedProfile,μ.const,Rat.zero_mul] using this

theorem middle_tie (j : Triangle P) (h : j.role=.high) (hβ : 3*P.t=P.β) :
    j.x.d=P.t ∧ j.y.d=P.t ∧ j.z.d=P.t := by
  have := j.highFloor h; have := j.score; grind only

theorem top_rate_clips {P : Base} (h : P.Valid) (μ : Moment (Triangle P)) :
    let p := markedProfile P μ
    (P.T/P.A)*p.b ≤ μ.eval Triangle.hRate ∧
      ((∀ j : Triangle P, j.role.Q=1 → j.x.p ≤ P.A) →
        μ.eval Triangle.hRate=(P.T/P.A)*p.a) := by
  have lo (j : Triangle P) : (P.T/P.A)*j.role.b ≤ j.hRate := by
    dsimp [Triangle.hRate]; have := (j.x.facts h).1
    cases hk : j.role <;> role_simp <;> try grind only
    have := j.x.cheap h (j.mixedTop hk); grind only
  have H := μ.mono lo; rw [μ.scale] at H
  refine ⟨H,?_⟩
  intro contact
  have all (j : Triangle P) : j.hRate=(P.T/P.A)*(j.role.b+j.role.Q) := by
    dsimp [Triangle.hRate]
    cases hk : j.role <;> role_simp <;> try grind only
    · have := j.x.cheap h (j.mixedTop hk); grind only
    · have := j.x.cheap h (contact j (by rw [hk])); grind only
  have E := congrArg μ.eval (funext all); simpa only [μ.scale,μ.add,Profile.a,markedProfile] using E

theorem nonflat_miss {p : Profile} {ψ : Rat} (bpos : 0 < p.b)
    (probes : ∀ η : Rat, 0 < η → ∃ j k gap : Rat, j+k ≤ 1+ψ+η ∧
      p.δ-p.u₃ ≤ gap ∧ gap=p.b*(j+k-1)-p.e) : p.δ-p.u₃ ≤ p.b*ψ-p.e := by
  apply all_errors bpos
  intro η hh
  obtain ⟨j,k,gap,hs,hg,he⟩ := probes η hh
  have := scale0 hs (Rat.le_of_lt bpos); grind only

theorem B2_bridge {p : Profile} {hp : 1/2 < p.q} {fJ bought : Rat}
    (mass : p.s=p.b+p.Q+p.w)
    (row : p.t-p.c ≤ p.b*fJ+p.b+p.Q+p.clip hp+bought+2*p.δ+p.u₃)
    (units : bought ≤ 2*p.n) : p.z hp ≤ p.b*fJ := by
  dsimp [Profile.z,Profile.δ] at *; grind only

theorem B2_misses {p : Profile} {hp : 1/2 < p.q} {missP missM fJ : Rat}
    (bpos : 0 ≤ p.b) (bridge : missP+missM ≤ p.b*fJ-p.z hp*p.B)
    (spokes : p.a*p.f₀+fJ ≤ p.m-p.c) : missP+missM ≤ p.R hp := by
  have := scale0 spokes bpos
  dsimp [Profile.R]; grind only

theorem combined_partner_contact (μ : Moment X) (w₁ w₂ w₃ : X → Rat) {K : Rat}
    (cap : ∀ h, w₁ h+w₂ h+w₃ h ≤ 1) (centerMiss : μ.eval (fun h => 1-w₁ h) ≤ K) :
    μ.eval w₂+μ.eval w₃ ≤ K := by
  have H := μ.mono (f := fun h => w₂ h+w₃ h) (g := fun h => 1-w₁ h)
    (fun h => by have := cap h; grind only)
  rw [μ.add] at H; exact Rat.le_trans H centerMiss

theorem top_lambda_clip {P : Base} (valid : P.Valid) (μH : Moment X) (price : X → Rat)
    (cheap : ∀ x, price x ≤ P.A) :
    (P.T/P.A)*μH.eval price ≤ μH.eval (fun x => P.q-price x) := by
  have da := ratio_mul P.T P.A valid.domain.1
  have H (x : X) : (P.T/P.A)*price x ≤ P.q-price x := by
    have bound := scale0 (cheap x) (Rat.le_of_lt valid.domain.2.1)
    have c := congrArg (· * price x) da
    apply Rat.le_of_mul_le_mul_right (c := P.A) _ valid.domain.1
    dsimp [Base.T,Base.A] at *; grind only
  have H' := μH.mono H; rwa [μH.scale] at H'

theorem clipped_fork {p : Profile} (valid : p.toBase.Valid) {lambdaH : Rat} (k : 0 ≤ p.K)
    (clip : (p.T/p.A)*p.a ≤ lambdaH) (strict : 2*p.K < (p.T/p.A)*p.a) :
    1/2 < p.q ∧ 2*p.K < lambdaH := by
  have := valid.half
  by_cases hh : p.q=1/2
  · have t : p.T=0 := by dsimp [Base.T]; rw [hh]; decide +kernel
    rw [t] at strict; grind only
  · grind only

theorem fractional_bridge_charge {T r₁ r₂ r₃ x y z : Rat}
    (rates : 2*T ≤ r₁ ∧ 2*T ≤ r₂+r₃ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃)
    (edge : 0 ≤ x ∧ x ≤ 1 ∧ y ≤ 1-x ∧ z ≤ 1-x) :
    2*T ≤ (1-x)*r₁+(1-y)*r₂+(1-z)*r₃ := by
  have := scale0 rates.1 (show 0 ≤ 1-x by grind only)
  have := scale0 rates.2.1 edge.1
  have := Rat.mul_le_mul_of_nonneg_right (show x ≤ 1-y by grind only) rates.2.2.1
  have := Rat.mul_le_mul_of_nonneg_right (show x ≤ 1-z by grind only) rates.2.2.2
  grind only

theorem bridge_missing_budget (μQ : Moment X) (lost : X → Rat) {T lambdaJ N Zt : Rat}
    (bridgeMiss : lambdaJ+μQ.eval lost ≤ N-Zt) (localMiss : ∀ x, 2*T ≤ lost x) :
    lambdaJ+2*T*μQ.mass ≤ N-Zt := by
  have H := μQ.mono (f := fun _ => 2*T) localMiss
  rw [μQ.const] at H; grind only

theorem flat_floor {p : Profile} (hp : 1/2 < p.q) (mass : p.s=p.b+p.Q+p.w)
    (zle : p.z hp ≤ p.b) (nn : 0 ≤ p.u₃) :
    max (p.Q-p.α+p.e-p.u hp) 0 ≤ max (p.Q-p.α+p.e-p.clip hp) 0 ∧
    max (p.Q-p.α+p.e-p.clip hp) 0 ≤ p.u₃ := by
  have := p.row_conservation.2.1
  dsimp [Profile.z,Profile.α] at *
  have hclip : p.clip hp ≤ p.u hp := by dsimp [Profile.clip]; grind
  grind

theorem weaker_fork {p : Profile} {hp : 1/2 < p.q} {f k z : Rat}
    (hf : f ≤ p.f₀) (hk : k ≤ p.k₀ hp) (hz : z ≤ p.z hp)
    (mass : 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.n) :
    p.C2right hp ≤ p.a*(p.s-p.α+p.w)-p.b*p.F+
      p.n*(2*p.u hp+p.clip hp-p.b*k+3*p.δ)+p.b*(p.m-p.c-p.a*f)-z*p.B := by
  have := scale0 (scale0 hf mass.1) mass.2.1
  have := scale0 (scale0 hk mass.2.1) mass.2.2
  have := Rat.mul_le_mul_of_nonneg_right hz (show 0 ≤ p.B by dsimp [Profile.B]; grind only)
  dsimp [Profile.C2right,Profile.R]; grind only

theorem middle_order_relaxation {p : Profile} (hp : 1/2 < p.q)
    (bpos : 0 < p.b) (range : 0 ≤ p.u₃ ∧ p.u₃ ≤ p.δ) (high : p.β < 3*p.t → p.u₃=0)
    (mass : 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.n) :
    let z' := p.t-p.c-p.s-p.w-p.clip hp-(if 3*p.t ≤ p.β then p.δ else 0)
    let f' := max p.ψ₀ ((p.α-p.Q)/p.b)
    let k' := max p.ψ₀ (z'/p.b)
    p.C2right hp ≤ p.a*(p.s-p.α+p.w)-p.b*p.F+
      p.n*(2*p.u hp+p.clip hp-p.b*k'+3*p.δ)+p.b*(p.m-p.c-p.a*f')-z'*p.B := by
  dsimp only
  have zle : p.t-p.c-p.s-p.w-p.clip hp-(if 3*p.t ≤ p.β then p.δ else 0) ≤ p.z hp := by
    dsimp [Profile.z]; split <;> grind only
  have mono {x y : Rat} (h : x ≤ y) : x/p.b ≤ y/p.b :=
    Rat.le_of_mul_le_mul_right (by rw [ratio_mul _ _ bpos,ratio_mul _ _ bpos]; exact h) bpos
  apply weaker_fork (hp := hp) _ _ zle mass
  · have := mono (show p.α-p.Q ≤ p.α-p.Q+p.u₃ by grind only); dsimp [Profile.f₀]; grind
  · have := mono zle; dsimp [Profile.k₀]; grind

theorem flat_half_A {p : Profile} {flat : Rat} (valid : p.toBase.Valid)
    (flatBound : flat ≤ p.u₃) (spread : p.PQ ≤ p.P₀) (bill : p.Aright (p.F/2) ≤ p.Aleft (p.F/2)) :
    p.T*(p.F*p.Q-p.P₀/2+(p.F/2)*(p.w+2*flat)) ≤ p.Aleft (p.F/2) := by
  have pos := valid.domain.2.2.2.1
  have r : (p.F/2)/p.F=1/2 := by have := ratio_mul (p.F/2) p.F pos; grind only
  have H := scale0 flatBound (Rat.le_of_lt pos)
  have b := scale0 (show p.F*p.Q-p.P₀/2+(p.F/2)*(p.w+2*flat) ≤
      p.F*p.Q-(1-(p.F/2)/p.F)*p.PQ+(p.F/2)*(p.w+2*p.u₃) by rw [r]; grind only)
    valid.domain.2.2.1
  exact Rat.le_trans b bill

theorem shared_interfaces {P : Base} (valid : P.Valid) (μ : Moment (Triangle P)) {low : Rat}
    (rows : TopRows P μ low) {E : Edges} (signed : SpreadRows (markedProfile P μ) E)
    (product : let p := markedProfile P μ; E.other ≤ 3*p.a*p.w) :
    let p := markedProfile P μ
    (0 ≤ p.PQ ∧ p.PQ ≤ p.P₀) ∧
    (∀ θ, p.F/2 ≤ θ → θ ≤ p.F → p.Aright θ ≤ p.Aleft θ) ∧
    (∀ H₀, H₀ ≤ μ.eval Triangle.hRate → p.Bfloor H₀ ≤ low) ∧
    ((p.β < 3*p.t) → ∀ ψ, (0 < p.b ∧ 0 < p.s ∧ p.w ≤ p.Q ∧ p.ψ₀ ≤ ψ) →
       (∀ η, 0 < η → Nonempty (SpokeProbe P μ ψ η)) → p.C1right ≤ p.m-p.c) ∧
    (∀ hp : 1/2 < p.q, ForkRows p E hp → p.PQ+p.Pn ≤ p.C2right hp) ∧ p.C3right ≤ p.V := by
  exact ⟨spread_S signed product (sharp_wing_range valid μ),
    fun _ lo hi => theoremA valid μ rows lo hi, fun _ ho => theoremB valid μ rows ho,
    fun ht _ hpr make => theoremC1 μ ht hpr (fun _ => make),
    fun _ f => theoremC2 signed f,theoremC3 valid μ rows⟩

theorem half_price (p : Profile) (half : p.q=1/2) (noExcess : p.Eall=0) (k : 0 ≤ p.K) :
    p.T=0 ∧ p.Estar=0 ∧ p.Γ=p.N ∧ (3-p.β)*p.s=p.m/2 ∧
    (∀ θ, p.Aleft θ-p.Aright θ=p.V/2) ∧ p.Bfloor 0=p.ZD ∧
    p.C3right=0 ∧ ¬(2*p.K < p.T*p.a/p.A) := by
  have e : p.Estar=0 := by dsimp [Profile.Estar,Base.T]; rw [half,noExcess]; grind only
  have t : p.T=0 := by dsimp [Base.T]; rw [half]; decide +kernel
  have a : p.A=1/2 := by dsimp [Base.A]; rw [half]; decide +kernel
  have g : p.Γ=p.N := by dsimp [Profile.Eall] at noExcess; dsimp [Profile.N]; grind only
  have m : (3-p.β)*p.s=p.m/2 := by dsimp [Profile.Γ,Profile.N,Profile.c] at g; rw [half] at g; grind only
  refine ⟨t,e,g,m,?_,?_,?_,?_⟩
  · intro θ; dsimp [Profile.Aleft,Profile.Aright]; rw [a,t,e]; grind only
  · dsimp [Profile.Bfloor]; rw [g,half,a,t]; grind only
  · dsimp [Profile.C3right]; rw [t]; grind only
  · rw [t,a]; grind only

theorem half_price_rows {P : Base} (μ : Moment (Triangle P)) (h : P.Valid) (half : P.q=1/2)
    {low : Rat} (rows : TopRows P μ low) :
    let p := markedProfile P μ; p.Eall=0 ∧ 0 ≤ p.V ∧ p.ZD ≤ low := by
  let p := markedProfile P μ
  have t : P.T=0 := by dsimp [Base.T]; rw [half]; decide +kernel
  have z (x : Slot P) : x.r=0 ∧ x.G=0 := by
    have := x.facts h
    have e : x.p ≤ P.A := by have := x.price; dsimp [Base.A]; grind only
    have ch := x.cheap h e; rw [t] at ch; grind only
  have zeroG (j : Triangle P) : j.gBill=0 := by
    dsimp [Triangle.gBill]; rw [(z j.x).2,(z j.y).2,(z j.z).2]; grind only
  have E := congrArg μ.eval (funext zeroG)
  rw [μ.const,Rat.zero_mul,rows.eRow] at E
  have e : p.Eall=0 := by change p.Eall-P.T*p.b/P.q=0 at E; rw [t,half] at E; grind only
  have v := theoremC3 h μ rows
  change P.T*(P.F*p.Q+P.M*p.n-p.PQ-p.Pn)+3*P.T*P.F*p.u₃ ≤ p.V at v; rw [t] at v
  have non := μ.nonneg (f := Triangle.hRate) (fun j => by
    dsimp [Triangle.hRate]; rw [(z j.x).1,Rat.mul_zero]; exact Rat.le_refl)
  have B := theoremB h μ rows non
  change p.Bfloor 0 ≤ low at B
  have a : P.A=1/2 := by dsimp [Base.A]; rw [half]; decide +kernel
  change p.Γ+(P.A/P.q)*(0+P.T*(2*p.w+p.u₃)-(p.N-p.ZD)) ≤ low at B
  rw [a,half,t] at B
  change p.Γ+3*p.s-P.A=0 at e
  have g : p.Γ=p.N := by dsimp [Profile.N]; change p.Γ=P.q-3*p.s; grind only
  exact ⟨e,by grind only,by grind only⟩

namespace Controls

structure Ival where
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr

namespace Ival
def point (x : Rat) : Ival := ⟨x,x⟩
def has (i : Ival) (x : Rat) := i.lo ≤ x ∧ x ≤ i.hi
def add (i j : Ival) : Ival := ⟨i.lo+j.lo,i.hi+j.hi⟩
def sub (i j : Ival) : Ival := ⟨i.lo-j.hi,i.hi-j.lo⟩
def mul (i j : Ival) : Ival :=
  let a := i.lo*j.lo; let b := i.lo*j.hi; let c := i.hi*j.lo; let d := i.hi*j.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def inv (i : Ival) : Ival := ⟨1/i.hi,1/i.lo⟩
def minimum (i j : Ival) : Ival := ⟨min i.lo j.lo,min i.hi j.hi⟩
theorem segment {a b x : Rat} (h : a ≤ x ∧ x ≤ b) (v : Rat) :
    min (a*v) (b*v) ≤ x*v ∧ x*v ≤ max (a*v) (b*v) := by
  by_cases hv : 0 ≤ v
  · have := Rat.mul_le_mul_of_nonneg_right h.1 hv
    have := Rat.mul_le_mul_of_nonneg_right h.2 hv; grind
  · have hn : 0 ≤ -v := by grind only
    have := Rat.mul_le_mul_of_nonneg_right h.1 hn
    have := Rat.mul_le_mul_of_nonneg_right h.2 hn; grind
theorem mul_has {i j : Ival} {x y : Rat} (a : i.has x) (b : j.has y) : (i.mul j).has (x*y) := by
  have H := segment a y
  have L := segment b i.lo; have R := segment b i.hi
  rw [Rat.mul_comm j.lo i.lo,Rat.mul_comm j.hi i.lo,Rat.mul_comm y i.lo] at L
  rw [Rat.mul_comm j.lo i.hi,Rat.mul_comm j.hi i.hi,Rat.mul_comm y i.hi] at R
  dsimp [has,mul]
  have combine {a b c d p q z : Rat}
      (hp : a ≤ p ∧ p ≤ b) (hq : c ≤ q ∧ q ≤ d) (hz : min p q ≤ z ∧ z ≤ max p q) :
      min a c ≤ z ∧ z ≤ max b d := by grind
  exact combine L R H
theorem inv_has {i : Ival} {x : Rat} (a : i.has x) (positive : 0 < i.lo) :
    i.inv.has (1/x) := by
  have anti (b c : Rat) (hb : 0 < b) (hbc : b ≤ c) : 1/c ≤ 1/b := by
    have hc : 0 < c := by grind only
    have h₁ := ratio_mul 1 c hc; have h₂ := ratio_mul 1 b hb
    apply Rat.le_of_mul_le_mul_right (c := b*c) _ (Rat.mul_pos hb hc)
    have := congrArg (· * b) h₁; have := congrArg (· * c) h₂; grind only
  exact ⟨anti _ _ (by have := a.1; grind only) a.2,anti _ _ positive a.1⟩
end Ival

inductive Expr
  | lit (r : Rat) | var (i : Fin 7)
  | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr) | div (a b : Expr)
  | minimum (a b : Expr)
namespace Expr
instance : Add Expr := ⟨add⟩
instance : Sub Expr := ⟨sub⟩
instance : Mul Expr := ⟨mul⟩
instance : Div Expr := ⟨div⟩
instance (n : Nat) : OfNat Expr n := ⟨lit n⟩
def atRat (v : Fin 7 → Rat) : Expr → Rat
  | .lit r => r | .var i => v i
  | .add a b => a.atRat v+b.atRat v | .sub a b => a.atRat v-b.atRat v
  | .mul a b => a.atRat v*b.atRat v | .div a b => a.atRat v/b.atRat v
  | .minimum a b => min (a.atRat v) (b.atRat v)
def atBox (v : Fin 7 → Ival) : Expr → Option Ival
  | .lit r => some (.point r) | .var i => some (v i)
  | .add a b => return (← a.atBox v).add (← b.atBox v)
  | .sub a b => return (← a.atBox v).sub (← b.atBox v)
  | .mul a b => return (← a.atBox v).mul (← b.atBox v)
  | .div a b => do
      let i ← a.atBox v; let j ← b.atBox v
      guard (0 < j.lo)
      return i.mul j.inv
  | .minimum a b => return (← a.atBox v).minimum (← b.atBox v)
theorem encloses (e : Expr) (v : Fin 7 → Rat) (box : Fin 7 → Ival)
    (hv : ∀ i, (box i).has (v i)) {r : Ival} (value : e.atBox box=some r) :
    r.has (e.atRat v) := by
  induction e generalizing r with
  | lit c => simp [atBox] at value; subst r; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | var i => simp [atBox] at value; subst r; exact hv i
  | add a b ia ib | sub a b ia ib | minimum a b ia ib =>
    cases ha : a.atBox box with
    | none => simp [atBox,ha] at value
    | some i =>
      cases hb : b.atBox box with
      | none => simp [atBox,ha,hb] at value
      | some j =>
        have A := ia ha; have B := ib hb
        simp [atBox,ha,hb] at value; subst r
        dsimp only [Ival.has,Ival.add,Ival.sub,Ival.minimum,atRat] at A B ⊢
        grind
  | mul a b ia ib =>
    cases ha : a.atBox box with
    | none => simp [atBox,ha] at value
    | some i =>
      cases hb : b.atBox box with
      | none => simp [atBox,ha,hb] at value
      | some j =>
        simp [atBox,ha,hb] at value; subst r; exact Ival.mul_has (ia ha) (ib hb)
  | div a b ia ib =>
    cases ha : a.atBox box with
    | none => simp [atBox,ha] at value
    | some i =>
      cases hb : b.atBox box with
      | none => simp [atBox,ha,hb] at value
      | some j =>
        by_cases H : 0 < j.lo
        · simp [atBox,ha,hb,guard,H] at value; subst r
          simpa only [atRat,Rat.div_def,Rat.one_mul] using Ival.mul_has (ia ha) (Ival.inv_has (ib hb) H)
        · simp [atBox,ha,hb,guard,H] at value
          cases value
end Expr

def proxy : Expr :=
  let ε := Expr.var 0; let s := Expr.var 1; let q := Expr.var 2
  let G := Expr.var 3; let X := Expr.var 4; let P := Expr.var 5; let w := Expr.var 6
  let β := 3/2-ε; let A := 1-q; let T := 2*q-1; let U := 1-w; let J := U-P
  let F := ε+s*(2*G-X)
  let Z := q/2-s*(β+A*X)
  let V := 2*s*X*(A*X-ε)+G*Z-ε
  let E := (3-β)+q*G+(q*ε-A/2)/s-T*P/q
  let cap := Expr.minimum (F*J) (U*s*(1/2+ε+w-X)-P*F)
  A*V+q*(F/2)*E-T*(F*J-cap/2+(F/2)*w)

def pointProfile (β s q x γ b Q : Rat) : Profile :=
  let D := 1/2+x; let t := 1+γ-D
  { β,q,D,t,m := β-D-t,s,b,Q,w := s-b-Q,n := 0,u₃ := 0,PQ := 0,Pn := 0 }

def normalizedPoint (β s q X G P J : Rat) := pointProfile β s q (s*X) (s*G) (s*P) (s*J)
def p3011 := pointProfile 1.46387 0.11281 0.68766 0.032894 0.026770 0.033659 0.066208
def pDraft := normalizedPoint 1.46335655 0.1126599 0.6907089 0.3123065 0.2371642 0.3056786 0.5778894
def p3000 := pointProfile 1.46387 0.118 0.707 0.023482 0.029382 0.05369 0.05431
def p146372 := normalizedPoint 1.46372 0.112660 0.68852 0.20688 0.23308 0.31784 0.51152
def p3012 := normalizedPoint 1.463877 0.1134706 0.6906348 0.2691739 0.2349962 0.3065616 0.5689977
def halfSlack (p : Profile) (spread : Rat) := p.Aleft (p.F/2)-
  p.T*(p.F*p.Q-spread/2+p.F/2*p.w)
def pointB (p : Profile) := p.Bfloor ((p.T/p.A)*(if p.Q < p.α then p.a else p.b))
def pointTest (p : Profile) (floor : Int) (sa sc : Rat) : Bool :=
  decide (p.β < 3*p.t ∧ p.w ≤ p.Q ∧ p.Q < p.α ∧ (pointB p*1000000).floor=floor ∧
    0 < sa*halfSlack p p.P₀ ∧ 0 < sc*(p.m-p.c-p.C1right))

theorem five_benchmarks :
    [pointTest p3011 11077 (-1) (-1),pointTest pDraft 10999 (-1) (-1),
     pointTest p3000 12522 1 (-1),pointTest p146372 10895 (-1) 1,
     pointTest p3012 10772 (-1) 1].all id = true := by decide +kernel

theorem exact_3011 :
    pointB p3011=3173993868871/286525000000000 ∧
    p3011.m-p3011.c-p3011.C1right= -7803935907/33659000000000 ∧
    3*p3011.F*p3011.Q/4 > p3011.P₀ ∧
    halfSlack p3011 (3*p3011.F*p3011.Q/4)/p3011.s=78503581213019079/141012500000000000000 ∧
    (p3011.Aleft p3011.F-p3011.Aright p3011.F)/p3011.s=269756088621352509/141012500000000000000 :=
  by decide +kernel

theorem positive_part_and_half_controls :
    let p := pointProfile 1.46387 0.11281 0.68766 0.032894 0.026770 0.01 0.09
    let h := pointProfile 1.461 (1/8) (1/2) 0.06 0.07625 0.01 0.11
    p.w < p.Q ∧ p.α < p.Q ∧ p.C1right=p.b+p.e+p.w*(1+p.ψ₀) ∧
    h.m=0.38475 ∧ h.t=0.51625 ∧ h.K ≥ 0 ∧ h.Eall=0 ∧ pointB h=h.ZD := by decide +kernel

def grid (a b : Nat) : Ival := ⟨(a:Rat)/10000000,(b:Rat)/10000000⟩
inductive BoxKind | slice | hull | literal deriving DecidableEq
def box (k : BoxKind) (i : Fin 7) : Ival :=
  match i.val with
  | 0 => if k=.literal then grid 360300 362300 else grid 361227 362000
  | 1 => grid 1127100 1129100
  | 2 => grid 6875600 6877600
  | 3 => grid (if k=.hull then 2372000 else 2372016) 2374017
  | 4 => grid (if k=.hull then 2914800 else 2914876) 2916877
  | 5 => grid (if k=.hull then 2982600 else 2982689) 2984690
  | _ => grid (if k=.hull then 1146300 else 1146327) 1148328
def upper (k : BoxKind) : Rat :=
  (match k with
   | .slice => -15855050152440352254655684973 | .hull => -15833204759418802999900493309
   | .literal => -13480620302336515524545959973) / 35284375000000000000000000000000
def decimals : BoxKind → Int × Int
  | .slice => (-7297,-4493) | .hull => (-7305,-4487) | .literal => (-7758,-3820)
def checkBox (k : BoxKind) : Bool :=
  match proxy.atBox (box k) with
  | none => false
  | some i => decide (i.hi=upper k ∧ i.hi < 0 ∧
      ((10000000*i.lo).floor,(10000000*i.hi).ceil)=decimals k)
theorem exact_boxes (k : BoxKind) : checkBox k=true := by cases k <;> decide +kernel

theorem boxes_exclude (k : BoxKind) (v : Fin 7 → Rat) (inside : ∀ i, (box k i).has (v i)) :
    proxy.atRat v ≤ upper k ∧ upper k < 0 := by
  have h := exact_boxes k
  cases he : proxy.atBox (box k) with
  | none => simp [checkBox,he] at h
  | some I =>
    simp [checkBox,he] at h
    have bound := (proxy.encloses v (box k) inside he).2
    grind only

theorem proxy_is_upper (p : Profile) (valid : p.toBase.Valid) (non : 0 ≤ p.u₃)
    (spread : p.PQ ≤ p.P₀) :
    p.Aleft (p.F/2)-p.Aright (p.F/2) ≤ halfSlack p p.P₀ := by
  have fpos := valid.domain.2.2.2.1
  have ht := valid.domain.2.2.1
  have ratio : (p.F/2)/p.F=1/2 := by
    have := ratio_mul (p.F/2) p.F fpos; grind only
  have fflat := Rat.mul_nonneg (Rat.le_of_lt fpos) non
  have bound := scale0 (show p.F*p.Q-p.P₀/2+p.F/2*p.w ≤
      p.F*p.Q-(1-(p.F/2)/p.F)*p.PQ+(p.F/2)*(p.w+2*p.u₃) by rw [ratio]; grind only) ht
  dsimp [Profile.Aright,halfSlack]; grind only

def seven (a b c d e f g : Rat) (i : Fin 7) : Rat :=
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g
private theorem cancel_proxy_scale (s A v q F e T J cap w : Rat) (hs : 0 < s) :
    (A*(s*v)+q*(F/2)*(s*e)-T*(F*(s*J)-(s*cap)/2+F/2*(s*w)))/s =
    A*v+q*(F/2)*e-T*(F*J-cap/2+F/2*w) := by
  have factor : A*(s*v)+q*(F/2)*(s*e)-T*(F*(s*J)-(s*cap)/2+F/2*(s*w)) =
      (A*v+q*(F/2)*e-T*(F*J-cap/2+F/2*w))*s := by grind only
  rw [factor]
  have nz : s ≠ 0 := by grind only
  grind only
theorem normalized_proxy (ε s q G X P w : Rat) (hs : 0 < s) (hq : 0 < q) :
    let p := normalizedPoint (3/2-ε) s q X G P (1-w-P)
    halfSlack p p.P₀ / s = proxy.atRat (seven ε s q G X P w) := by
  let p := normalizedPoint (3/2-ε) s q X G P (1-w-P)
  let A := 1-q; let T := 2*q-1; let U := 1-w; let J := U-P
  let F := ε+s*(2*G-X); let Z := q/2-s*((3/2-ε)+A*X)
  let vh := 2*s*X*(A*X-ε)+G*Z-ε
  let eh := (3-(3/2-ε))+q*G+(q*ε-A/2)/s-T*P/q
  let cap := min (F*J) (U*s*(1/2+ε+w-X)-P*F)
  have Fdef : p.F=F := by dsimp [p,F,normalizedPoint,pointProfile,Base.F]; grind only
  have vdef : p.V=s*vh := by
    dsimp [p,vh,Z,A,normalizedPoint,pointProfile,Profile.V,Profile.V₀,Profile.N,
      Profile.ZD,Profile.c,Base.A,Base.dp,Base.eps]; grind only
  have ee := ratio_mul (q*ε-A/2) s hs
  have eq := ratio_mul (T*P) q hq; have eb := ratio_mul (T*(s*P)) q hq
  have ehdef : p.Estar=s*eh := by
    dsimp [p,normalizedPoint,pointProfile,Profile.Estar,Profile.Eall,Profile.Γ,
      Profile.c,eh,Base.A,Base.T,T,A] at *; grind only
  have minscale (l r : Rat) : min (s*l) (s*r)=s*min l r := by
    rcases (Rat.le_total : l ≤ r ∨ r ≤ l) with hh | hh
    · have := scale0 hh (Rat.le_of_lt hs); grind
    · have := scale0 hh (Rat.le_of_lt hs); grind
  have capdef : p.P₀=s*cap := by
    dsimp only [Profile.P₀,cap]; rw [Fdef,← minscale]
    congr 1 <;> dsimp [p,U,J,F,normalizedPoint,pointProfile,Profile.a,Profile.α,
      Profile.c] <;> grind only
  have wdef : p.w=s*w := by dsimp [p,normalizedPoint,pointProfile]; grind only
  change halfSlack p p.P₀/s = A*vh+q*(F/2)*eh-T*(F*J-cap/2+(F/2)*w)
  dsimp only [halfSlack,Profile.Aleft]; rw [Fdef,vdef,ehdef,capdef,wdef]
  change (A*(s*vh)+q*(F/2)*(s*eh)-T*(F*(s*J)-(s*cap)/2+F/2*(s*w)))/s=_
  exact cancel_proxy_scale _ _ _ _ _ _ _ _ _ _ hs

/-! An exact power basis for the selected real algebraic number. No rational
is asserted to be a root. `realize_mul` transports the computed identities to
*any* characteristic-zero field realization at the septic root. -/
structure A7 where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat
  c4 : Rat
  c5 : Rat
  c6 : Rat
  deriving DecidableEq, Repr
namespace A7
def scalar (r : Rat) : A7 := ⟨r,0,0,0,0,0,0⟩
def root : A7 := ⟨0,1,0,0,0,0,0⟩
def add (a b : A7) : A7 :=
  ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3,a.c4+b.c4,a.c5+b.c5,a.c6+b.c6⟩
def smul (v : Rat) (b : A7) : A7 :=
  ⟨v*b.c0,v*b.c1,v*b.c2,v*b.c3,v*b.c4,v*b.c5,v*b.c6⟩
def shift (a : A7) : A7 :=
  ⟨(215708/384)*a.c6,a.c0+(-617212/384)*a.c6,a.c1+(697963/384)*a.c6,
   a.c2+(-379016/384)*a.c6,a.c3+(86712/384)*a.c6,a.c4+(832/384)*a.c6,a.c5+(-1744/384)*a.c6⟩
def mul (a b : A7) : A7 :=
  add (smul a.c0 b) (shift (add (smul a.c1 b) (shift (add (smul a.c2 b)
    (shift (add (smul a.c3 b) (shift (add (smul a.c4 b) (shift
      (add (smul a.c5 b) (shift (smul a.c6 b))))))))))))
instance : Add A7 := ⟨add⟩
instance : Sub A7 := ⟨fun a b => add a (smul (-1) b)⟩
instance : Mul A7 := ⟨mul⟩
instance (n : Nat) : OfNat A7 n := ⟨scalar n⟩

structure Realization (K : Type) [Lean.Grind.CommRing K] where
  cast : Rat → K
  c0 : cast 0=0
  c1 : cast 1=1
  plus : ∀ a b, cast (a+b)=cast a+cast b
  times : ∀ a b, cast (a*b)=cast a*cast b
  y : K
  rootEq : y^7 = cast (215708/384)+cast (-617212/384)*y+cast (697963/384)*y^2+
    cast (-379016/384)*y^3+cast (86712/384)*y^4+cast (832/384)*y^5+cast (-1744/384)*y^6

variable {K : Type} [Lean.Grind.CommRing K]
def realize (φ : Realization K) (v : A7) : K :=
  φ.cast v.c0+φ.cast v.c1*φ.y+φ.cast v.c2*φ.y^2+φ.cast v.c3*φ.y^3+
  φ.cast v.c4*φ.y^4+φ.cast v.c5*φ.y^5+φ.cast v.c6*φ.y^6
theorem realize_add (φ : Realization K) (a b : A7) :
    realize φ (add a b)=realize φ a+realize φ b := by
  simp only [realize,add,φ.plus]; grind only
theorem realize_plus (φ : Realization K) (a b : A7) :
    realize φ (a+b)=realize φ a+realize φ b := realize_add φ a b
theorem realize_scale (φ : Realization K) (r : Rat) (a : A7) :
    realize φ (smul r a)=φ.cast r*realize φ a := by
  simp only [realize,smul,φ.times]; grind only
theorem realize_shift (φ : Realization K) (a : A7) :
    realize φ (shift a)=φ.y*realize φ a := by
  have he := congrArg (· * φ.cast a.c6) φ.rootEq
  simp only [realize,shift,φ.plus,φ.times]; grind only
theorem realize_mul (φ : Realization K) (a b : A7) :
    realize φ (a*b)=realize φ a*realize φ b := by
  change realize φ (mul a b)=_
  simp only [mul,realize_add,realize_scale,realize_shift]
  generalize realize φ b = B
  dsimp [realize]; grind only
theorem realize_scalar (φ : Realization K) (r : Rat) : realize φ (scalar r)=φ.cast r := by
  simp only [realize,scalar,φ.c0]; grind only
theorem realize_sub (φ : Realization K) (a b : A7) :
    realize φ (a-b)=realize φ a-realize φ b := by
  have f := φ.plus (-1) 1
  have z : ((-1)+1 : Rat)=0 := by decide +kernel
  rw [z,φ.c0,φ.c1] at f
  change realize φ (add a (smul (-1) b))=_
  rw [realize_add,realize_scale]; grind only
theorem realize_root (φ : Realization K) : realize φ root=φ.y := by
  simp only [realize,root,φ.c0,φ.c1]; grind only

def coeffs (d : Nat) (a b c e f g h : Int) : A7 :=
  ⟨(a:Rat)/d,(b:Rat)/d,(c:Rat)/d,(e:Rat)/d,(f:Rat)/d,(g:Rat)/d,(h:Rat)/d⟩
def enclose (v : A7) (i : Ival) : Ival :=
  [v.c5,v.c4,v.c3,v.c2,v.c1,v.c0].foldl
    (fun s r => (s.mul i).add (.point r)) (.point v.c6)
end A7

namespace Sharp
open A7
def y := A7.root
def bracket : Ival := ⟨1463877226961/1000000000000,1463877226962/1000000000000⟩
def septic (v : Rat) := (((((((384*v+1744)*v-832)*v-86712)*v+379016)*v-697963)*v+617212)*v-215708)
theorem root_bracket : septic bracket.lo < 0 ∧ 0 < septic bracket.hi ∧
    bracket.hi < 14638773/10000000 ∧ 361227/10000000 < 3/2-bracket.hi := by decide +kernel

private def homogeneous (x v : Rat) : List Rat → Rat
  | [] => 0
  | c::cs => c*v^cs.length+x*homogeneous x v cs

/-- Coefficients of `(x+v)^7 P(L*x/(x+v))`, from x-degree zero to seven. -/
private def bernstein (L : Rat) : List Rat :=
  let a := (-215708 : Rat); let b := 617212*L; let c := (-697963)*L^2
  let d := 379016*L^3; let e := (-86712)*L^4; let f := (-832)*L^5
  let g := 1744*L^6; let h := 384*L^7
  [a,7*a+b,21*a+6*b+c,35*a+15*b+5*c+d,35*a+20*b+10*c+4*d+e,
   21*a+15*b+10*c+6*d+3*e+f,7*a+6*b+5*c+4*d+3*e+2*f+g,a+b+c+d+e+f+g+h]

private theorem homogeneous_id (L x : Rat) : homogeneous x (L-x) (bernstein L)=L^7*septic x := by
  simp only [homogeneous,bernstein,List.length_cons,List.length_nil,septic]
  grind only

private theorem homogeneous_nonpos (x v : Rat) (hx : 0 ≤ x) (hv : 0 ≤ v) (cs : List Rat)
    (nc : (cs.all fun c => decide (c ≤ 0))=true) : homogeneous x v cs ≤ 0 := by
  induction cs with
  | nil => exact Rat.le_refl
  | cons c cs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at nc
    have L := Rat.mul_le_mul_of_nonneg_right nc.1 (Rat.pow_nonneg (n := cs.length) hv)
    have R := scale0 (ih nc.2) hx
    dsimp [homogeneous]; grind only

theorem no_earlier_root (x : Rat) (hx : 0 ≤ x) (hL : x ≤ bracket.lo) : septic x < 0 := by
  let L := bracket.lo
  have positive : 0 < L := by decide +kernel
  have hi := homogeneous_id L x
  by_cases eq : x=L
  · rw [eq]; exact root_bracket.1
  · have vpos : 0 < L-x := by change x ≤ L at hL; grind only
    have allN : ((bernstein L).tail.all fun c => decide (c ≤ 0))=true := by decide +kernel
    have tailN := scale0 (homogeneous_nonpos x (L-x) hx (Rat.le_of_lt vpos) _ allN) hx
    have expand : homogeneous x (L-x) (bernstein L) =
        (-215708)*(L-x)^7+x*homogeneous x (L-x) (bernstein L).tail := rfl
    have headN := Rat.mul_lt_mul_of_pos_right (show (-215708 : Rat)<0 by decide +kernel)
      (Rat.pow_pos (n := 7) vpos)
    have lhs : L^7*septic x < L^7*0 := by rw [← hi,expand]; grind only
    rw [Rat.mul_comm (L^7) (septic x),Rat.mul_comm (L^7) 0] at lhs
    exact Rat.lt_of_mul_lt_mul_right lhs (Rat.pow_nonneg (Rat.le_of_lt positive))

private def secant : Expr :=
  let x := Expr.var 0; let z := Expr.var 1
  let step := fun (pair : Expr × Expr) (c : Rat) => (z*pair.1+Expr.lit c,pair.1+x*pair.2)
  ([1744,-832,-86712,379016,-697963,617212,-215708].foldl step (384,0)).2

theorem increasing_in_bracket {x z : Rat} (hx : bracket.has x) (hz : bracket.has z) (lt : x < z) :
    septic x < septic z := by
  let coords := fun j : Fin 7 => if j.val=0 then x else z
  have id : septic z-septic x=(z-x)*secant.atRat coords := by
    dsimp [septic,secant,coords,Expr.atRat,List.foldl]; grind only
  have chk : (secant.atBox (fun _ => bracket)).any (fun b => decide (0 < b.lo))=true :=
    by decide +kernel
  cases he : secant.atBox (fun _ => bracket) with
  | none => rw [he] at chk; contradiction
  | some box =>
    rw [he] at chk
    have pos : 0 < box.lo := of_decide_eq_true chk
    have bd := (secant.encloses coords _ (fun j => by dsimp [coords]; split <;> assumption) he).1
    have := Rat.mul_pos (show 0 < z-x by grind only) (show 0 < secant.atRat coords by grind only)
    grind only

/-- Exact real-root representation without importing real analysis: nested,
sign-bracketing rational intervals of explicitly halving width. -/
def refine (I : Ival) : Ival :=
  let mid := (I.lo+I.hi)/2
  if septic mid ≤ 0 then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩
def isolator : Nat → Ival | 0 => bracket | n+1 => refine (isolator n)
theorem isolator_spec (n : Nat) :
    bracket.lo ≤ (isolator n).lo ∧ (isolator n).hi ≤ bracket.hi ∧
    septic (isolator n).lo ≤ 0 ∧ 0 < septic (isolator n).hi ∧
    (isolator n).hi-(isolator n).lo=(bracket.hi-bracket.lo)*(1/2)^n ∧
    (isolator n).lo < (isolator n).hi := by
  induction n with
  | zero =>
    have h := root_bracket; have w : bracket.lo < bracket.hi := by decide +kernel
    dsimp [isolator]; grind only
  | succ n ih =>
    simp only [isolator,refine,Rat.pow_succ]
    split <;> dsimp <;> grind only

-- Reduced representatives are witnesses, not premises: the equations below
-- multiply them back against the original denominators.
def xi := coeffs 6239096 2087287118380 (-4546009646316) 3647162836839 (-1175148356062)
  35999760396 32651578760 5437384896
def h := coeffs 55047544008 (-897349590805442) 1956896865361493 (-1571681009591138)
  507005830542492 (-15638942312808) (-14107111631584) (-2346981455616)
def k := coeffs 55047544008 6626666479007882 (-14443567467948737) 11595329784022376
  (-3738766494220104) 115014759184416 103971181663984 17304041519232
def j := coeffs 13761886002 4458689932680160 (-9715519823264215) 7797786289461778
  (-2513653858193094) 77210613819240 69880469571800 11632710266688
def l := coeffs 55047544008 5674107933267706 (-12366050029642465) 9926615232154162
  (-3200420337147828) 98402828740776 88990872737600 14811924071424
def i := coeffs 2293647667 (-942144292734954) 2052968019055743 (-1647753307517089)
  531167914140738 (-16316930904372) (-14766901641384) (-2458157653440)
def f := coeffs 13258079 (-10045596996857) 21889180735232 (-17568348779667)
  5663197988568 (-173944326092) (-157437176576) (-26208097536)
def pA := coeffs 43673672 (-2455847303260) 5348307876519 (-4290502235256)
  1382355554024 (-42341964544) (-38407858640) (-6396131712)
def pB := coeffs 895160537696 (-59260408741186406) 129062925606323563 (-103541364274095720)
  33360770561513496 (-1021711579605152) (-926881033734224) (-154356465859968)
def cross := coeffs 636387792 1419436221141472 (-3094376977149013) 2484565442995480
  (-801260261974440) 24675930124800 22287217086128 3708731040384
def D := coeffs 55047544008 (-4831967297396998) 10529828784769759 (-8451967764840100)
  2724754833135120 (-83736874558800) (-75756958400816) (-12610078608000)
def t := coeffs 13761886002 1194189585615566 (-2602288291070243) 2088733555640756
  (-673353626651334) 20690971606992 18720940276504 3116235653952
def m := coeffs 55047544008 55208954934734 (-120620572944779) 97033542277076
  (-31340326529784) 972988130832 873197294800 145135992192
def dI := coeffs 110095088016 4831967297396998 (-10529773737225751) 8451967764840100
  (-2724754833135120) 83736874558800 75756958400816 12610078608000
def b := coeffs 12952363296 945280309062526 (-2060037214742419) 1653595949682016
  (-533112638492424) 16388032692864 14823077016848 2467273809792
def s := coeffs 220190176032 (-6541697771575954) 14250599806716709 (-11434948235815864)
  3685115085006504 (-113009785926240) (-102413330106800) (-17052128916096)
def c := coeffs 110095088016 4789482943681034 (-10433289906609737) 8371776990736844
  (-2697929128528320) 82734387929712 74978032622224 12484122306432
def α := coeffs 220190176032 (-22365137305374106) 48735295145581801 (-39116476805018224)
  12609762504590616 (-387406488168384) (-350570568740912) (-58356430128768)
def e := coeffs 12952363296 14489748250870 (-31525724220943) 25270739728936
  (-8133378516888) 247050208032 225592391312 37609032576
def ZD := coeffs 513777077408 52530325767156066 (-114433264151749105) 91824036935305888
  (-29592687020950104) 907763832976384 822460861184944 136937554516608
def V := coeffs 64222134676 54393906954525 (-118641714115381) 95303798804888
  (-30725273294876) 937608309936 853013993824 142086361344
def E := coeffs 64222134676 (-3673249713168618) 8005451338203037 (-6426368005407558)
  2071977068425412 (-63708783339064) (-57613700010560) (-9589317740544)
def Γ := coeffs 513777077408 9549196161927234 (-20806246174925385) 16697095153233424
  (-5380971150456472) 164978222595520 149536292741168 24898697938560
def q := 1-pA
def Q := smul (1/4) i
def r₀ := smul (1/2) k
def F := t-m
def T := smul 2 q-1
def ε := scalar (3/2)-y
def γ := D+t-1
def N := q-smul 3 s
def H₀ := T*h
def nuDen := ((smul 4 y-428)*y+1269)*y-953
def hDen := ((smul 25500 y-203232)*y+389219)*y-214046
def wingDen := smul 4 (xi*xi)-smul 5 xi+2

theorem parameters :
    nuDen*xi=((smul 76 y-388)*y+703)*y-436 ∧
    hDen*h=((smul (-13988) y+69464)*y-131761)*y+87992 ∧
    (smul 2 xi*(xi-1)*(xi-1))*k=xi-(xi+2)*h ∧
    smul 2 j=k*wingDen ∧ smul 2 l=k*xi ∧ h+j+l+i=1 ∧
    h*(1-f)=smul 2 k*xi*(xi-1) ∧ i*cross=k ∧
    smul 2 xi*pA=1 ∧ smul 2 wingDen*pB=smul 2 xi-1 := by decide +kernel

theorem degrees_prices :
    D=j+i+f*l ∧ t=h+l ∧ m=j+f*h ∧ dI=h+r₀ ∧ D+t+m=y ∧ D+smul 2 dI=y ∧
    smul 2 dI=m+t ∧ h*D+j*t+l*m+i*dI=scalar (1/2) ∧
    q*l=b ∧ pB*j=b ∧ pA*h=s ∧ s=b+Q ∧ smul 2 Q=smul (1/2) i ∧
    s*D+b*t+b*m+smul 2 Q*dI=y*s ∧ c=scalar (1/2)-y*s := by decide +kernel

theorem paid_rows :
    b+f*b+smul 2 Q=D-c ∧ s+b=t-c ∧ b+f*s=m-c ∧ s+smul (1/4) k=dI-c :=
  by decide +kernel

theorem scalar_controls :
    α=D-c-s ∧ e=γ-smul 2 ε*s ∧ ZD=c-pA*D ∧ pA*γ-smul 2 ε*s=0 ∧
    Γ=(pA-pB)*j ∧ Γ=c-q*m ∧ E=Γ+smul 3 s-pA-T*l ∧ E=smul 2 T*Q ∧
    V=N*(D-scalar (1/2))-ε*s-(D-t)*ZD ∧ V=T*F*Q ∧
    (q-pA)*h=H₀ ∧ pA*H₀=T*s ∧ α-Q=b*f ∧ e=b*f ∧ t-c-s=b ∧
    b*(m-c-s*f)-b*b=0 ∧ s*(s-α)=b*F := by decide +kernel

/-- (A) at the full endpoint has **nonzero** residual, unlike the half endpoint. -/
theorem sharp_residuals :
    pA*V+q*smul (1/2) F*E-T*F*Q=0 ∧ pA*V+q*F*E-T*F*Q=q*smul (1/2) F*E ∧
    H₀-(N-ZD)=0 ∧ m-c-(b+e+Q*f)=0 ∧ s*(s-α)-b*F=0 ∧ V-T*F*Q=0 := by decide +kernel

def positive (a : A7) := decide (0 < (a.enclose bracket).lo)
theorem strict_controls :
    [xi-1,h,k,j,l,i,f,1-f,cross,1-cross,pB,pA-pB,scalar (1/2)-pA,q-scalar (1/2),1-q,
     1-(pA+pB),1-(pB+q),1-(pA+scalar (1/2)),D-t,t-dI,dI-m,m,smul 3 t-y,
     y-smul 3 dI-scalar (67/1000),ZD,V,H₀,α-Q,q*smul (1/2) F*E].all positive=true :=
  by decide +kernel
theorem nonzero_denominators :
    let away := fun a : A7 => decide ((a.enclose bracket).hi < 0 ∨ 0 < (a.enclose bracket).lo)
    [nuDen,hDen,xi,xi-1,wingDen,h,i,r₀,b,q,pA,T].all away=true := by decide +kernel
end Sharp

section OrderTransport
variable {K : Type} [Lean.Grind.CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

/-- Precisely the order properties used to read a rational enclosure in an
ordered extension containing the isolated root. -/
structure RootOrder (φ : A7.Realization K) : Prop where
  mono : ∀ {a b : Rat}, a ≤ b → φ.cast a ≤ φ.cast b
  strict : ∀ {a b : Rat}, a < b → φ.cast a < φ.cast b
  nn : ∀ {a b : K}, 0 ≤ a → 0 ≤ b → 0 ≤ a*b
  location : φ.cast Sharp.bracket.lo ≤ φ.y ∧ φ.y ≤ φ.cast Sharp.bracket.hi

def containsAt (φ : A7.Realization K) (I : Ival) (x : K) := φ.cast I.lo ≤ x ∧ x ≤ φ.cast I.hi
private theorem cast_segment (φ : A7.Realization K) (ord : RootOrder φ)
    {l x h : K} (hh : l ≤ x ∧ x ≤ h) (v : K) :
    (l*v ≤ x*v ∧ x*v ≤ h*v) ∨ (h*v ≤ x*v ∧ x*v ≤ l*v) := by
  by_cases hv : 0 ≤ v
  · have := ord.nn (show 0 ≤ x-l by grind only) hv
    have := ord.nn (show 0 ≤ h-x by grind only) hv; grind only
  · have hn : 0 ≤ -v := by grind only
    have := ord.nn (show 0 ≤ x-l by grind only) hn
    have := ord.nn (show 0 ≤ h-x by grind only) hn; grind only

theorem cast_mul_box {φ : A7.Realization K} (ord : RootOrder φ) {I J : Ival} {x y : K}
    (X : containsAt φ I x) (Y : containsAt φ J y) : containsAt φ (I.mul J) (x*y) := by
  have mid := cast_segment φ ord X y
  have left := cast_segment φ ord Y (φ.cast I.lo)
  have right := cast_segment φ ord Y (φ.cast I.hi)
  have corner (a b : Rat) (h : (I.mul J).lo ≤ a*b ∧ a*b ≤ (I.mul J).hi) :
      φ.cast (I.mul J).lo ≤ φ.cast a*φ.cast b ∧ φ.cast a*φ.cast b ≤ φ.cast (I.mul J).hi := by
    have L := ord.mono h.1; have H := ord.mono h.2
    rw [φ.times] at L H; exact ⟨L,H⟩
  have := corner I.lo J.lo (by dsimp [Ival.mul]; grind)
  have := corner I.lo J.hi (by dsimp [Ival.mul]; grind)
  have := corner I.hi J.lo (by dsimp [Ival.mul]; grind)
  have := corner I.hi J.hi (by dsimp [Ival.mul]; grind)
  dsimp [containsAt]
  rcases mid with m | m <;> rcases left with l | l <;> rcases right with r | r <;> grind only

theorem power_basis_encloses (φ : A7.Realization K) (ord : RootOrder φ) (a : A7) :
    containsAt φ (a.enclose Sharp.bracket) (A7.realize φ a) := by
  have step {I : Ival} {v : K} (h : containsAt φ I v) (r : Rat) :
      containsAt φ ((I.mul Sharp.bracket).add (.point r)) (v*φ.y+φ.cast r) := by
    have M := cast_mul_box ord h ord.location
    dsimp [containsAt,Ival.add,Ival.point] at *
    rw [φ.plus,φ.plus]; grind only
  have fold (rs : List Rat) (I : Ival) (v : K) (hh : containsAt φ I v) :
      containsAt φ (rs.foldl (fun s r => (s.mul Sharp.bracket).add (.point r)) I)
        (rs.foldl (fun s r => s*φ.y+φ.cast r) v) := by
    induction rs generalizing I v with
    | nil => exact hh
    | cons r rs ih => exact ih _ _ (step hh r)
  have H := fold [a.c5,a.c4,a.c3,a.c2,a.c1,a.c0] (.point a.c6) (φ.cast a.c6)
    (by dsimp [containsAt,Ival.point]; grind only)
  have e : [a.c5,a.c4,a.c3,a.c2,a.c1,a.c0].foldl (fun s r => s*φ.y+φ.cast r) (φ.cast a.c6) =
      A7.realize φ a := by dsimp [List.foldl,A7.realize]; grind only
  rw [e] at H; exact H
theorem positive_at_root (φ : A7.Realization K) (ord : RootOrder φ) {a : A7}
    (h : Sharp.positive a=true) : 0 < A7.realize φ a := by
  have L := (power_basis_encloses φ ord a).1
  have P := ord.strict (of_decide_eq_true h : 0 < (a.enclose Sharp.bracket).lo)
  rw [φ.c0] at P; grind only

theorem sharp_strict_not_half (φ : A7.Realization K) (ord : RootOrder φ) :
    φ.cast (1/2) < A7.realize φ Sharp.q ∧
      0 < A7.realize φ (Sharp.q*A7.smul (1/2) Sharp.F*Sharp.E) := by
  have H := positive_at_root φ ord (a := Sharp.q-A7.scalar (1/2)) (by decide +kernel)
  rw [A7.realize_sub,A7.realize_scalar] at H
  exact ⟨by grind only,positive_at_root φ ord (by decide +kernel)⟩
end OrderTransport

/-! A wing is accessed by its actual rows, not a constant fitted to its
average. Only constants and actual kernel rows have unconditional integral
rules. `Test` requests scalar linearity and Fubini for the *particular* test
(for example a Borel indicator); not for arbitrary nonmeasurable functions. -/
inductive Vertex (X : Type) | A | B | C | I (x : X)
def butterfly {K X : Type} [OfNat K 0] [OfNat K 1] (ac : K) (inside : X → X → K) :
    Vertex X → Vertex X → K
  | .A,.B | .B,.A | .B,.C | .C,.B | .A,.I _ | .I _,.A => 1
  | .A,.C | .C,.A => ac
  | .I x,.I y => inside x y
  | _,_ => 0

def twoHalfKernel {K : Type} [OfNat K 0] (cross : K) (x y : Bool) : K :=
  if x=y then 0 else cross

structure WingBill (K X : Type) [Lean.Grind.CommRing K] where
  integral : (X → K) → K
  constRule : ∀ (k : K), integral (fun _ => k)=k*integral (fun _ => 1)
  inside : X → X → K
  rowScale : ∀ x (k : K), integral (fun y => k*inside x y)=k*integral (inside x)
  symmetry : ∀ x y, inside x y=inside y x

namespace WingBill
variable {K X : Type} [Lean.Grind.CommRing K]
def size (L : WingBill K X) := L.integral (fun _ => 1)
theorem const (L : WingBill K X) (c : K) : L.integral (fun _ => c)=c*L.size := L.constRule c
def WQ (L : WingBill K X) (ac : K) := butterfly ac L.inside
def density (a b c i : K) : Vertex X → K | .A => a | .B => b | .C => c | .I _ => i
def row (L : WingBill K X) (h j l ac : K) (v : Vertex X) (f : Vertex X → K) :=
  L.WQ ac v .A*(h*f .A)+L.WQ ac v .B*(j*f .B)+L.WQ ac v .C*(l*f .C)+
    L.integral (fun x => L.WQ ac v (.I x)*f (.I x))
theorem four_rows (L : WingBill K X) (h j l ac r a b c i : K)
    (reg : ∀ x, L.integral (L.inside x)=r) (v : Vertex X) :
    L.row h j l ac v (density a b c i)=
      density (j*b+ac*l*c+L.size*i) (h*a+l*c) (ac*h*a+j*b) (h*a+r*i) v := by
  cases v with
  | A | B | C =>
    dsimp [row,WQ,density,butterfly]
    rw [L.const]; grind only
  | I x =>
    dsimp [row,WQ,density,butterfly]
    have eq : (fun y => L.inside x y*i)=fun y => i*L.inside x y := funext (fun _ => by grind only)
    rw [eq,L.rowScale,reg]; grind only

def weightedPair (L : WingBill K X) (f : X → X → K) :=
  L.integral (fun x => L.integral (fun y => L.inside x y*f x y))
structure Test (L : WingBill K X) (g : X → K) : Prop where
  scaled : ∀ r, L.integral (fun x => r*g x)=r*L.integral g
  swap : L.weightedPair (fun _ y => g y) = L.integral (fun y => L.integral (fun x => L.inside x y*g y))
theorem unnormalized_marginals (L : WingBill K X) (r : K)
    (reg : ∀ x, L.integral (L.inside x)=r) (g : X → K) (test : L.Test g) :
    L.weightedPair (fun x _ => g x)=r*L.integral g ∧
    L.weightedPair (fun _ y => g y)=r*L.integral g := by
  have E (x : X) : L.integral (fun y => L.inside x y*g x) = r*g x := by
    have eq : (fun y => L.inside x y*g x)=fun y => g x*L.inside x y := funext (fun _ => by grind only)
    rw [eq,L.rowScale,reg]; grind only
  constructor
  · simp only [weightedPair,E,test.scaled]
  · rw [test.swap]
    have right (y : X) : L.integral (fun x => L.inside x y*g y)=r*g y := by
      have eq : (fun x => L.inside x y*g y)=(fun x => L.inside y x*g y) :=
        funext (fun x => by rw [L.symmetry x y])
      rw [eq]; exact E y
    simp only [right,test.scaled]

theorem occupied_support (L : WingBill K X) (g : X → X → K)
    (off : ∀ x y, L.inside x y ≠ 0 → g x y=0) : L.weightedPair g=0 := by
  have zero (x y : X) : L.inside x y*g x y=0 := by
    by_cases h : L.inside x y=0
    · rw [h]; grind only
    · rw [off x y h]; grind only
  simp only [weightedPair,zero,L.const]; grind only

end WingBill

section WingField
variable {K X : Type} [Lean.Grind.Field K]
def normalizedPair (L : WingBill K X) (r : K) (g : X → X → K) := L.weightedPair g/(L.size*r)
theorem regular_wing_marginals (L : WingBill K X) {r : K} (mass : L.size ≠ 0) (pos : r ≠ 0)
    (reg : ∀ x, L.integral (L.inside x)=r) (g : X → K) (test : L.Test g) :
    normalizedPair L r (fun x _ => g x)=L.integral g/L.size ∧
    normalizedPair L r (fun _ y => g y)=L.integral g/L.size ∧
    normalizedPair L r (fun _ _ => 1)=1 := by
  have A := L.unnormalized_marginals r reg g test
  have B : L.weightedPair (fun _ _ => 1)=r*L.size := by
    have eq (x : X) : (fun y => L.inside x y*1)=L.inside x := funext (fun _ => by grind only)
    simp only [WingBill.weightedPair,eq,reg,L.const]
  unfold normalizedPair; rw [A.1,A.2,B]
  change _ ∧ _ ∧ r*L.size/(L.size*r)=1
  grind only
end WingField

section Star
variable {K : Type} [Lean.Grind.CommRing K]
def starWing (halfMass cross : K) : WingBill K Bool where
  integral := fun f => halfMass*f false+halfMass*f true
  constRule := by intros; grind only
  inside := twoHalfKernel cross
  rowScale := by intros; grind only
  symmetry := by intro x y; cases x <;> cases y <;> rfl
theorem star_tests (halfMass cross : K) (g : Bool → K) : (starWing halfMass cross).Test g := by
  constructor
  · intro r; dsimp [starWing]; grind only
  · dsimp [WingBill.weightedPair,starWing,twoHalfKernel]; grind only
theorem Wstar_specializes (halfMass cross : K) :
    (starWing halfMass cross).size=halfMass+halfMass ∧
    (∀ x, (starWing halfMass cross).integral ((starWing halfMass cross).inside x)=halfMass*cross) ∧
    (∀ ac, (starWing halfMass cross).WQ ac=butterfly ac (twoHalfKernel cross)) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · dsimp [WingBill.size,starWing]; grind only
  · intro x; cases x <;> dsimp [starWing,twoHalfKernel] <;> grind only
end Star

theorem sharp_marginal_on_tests {K : Type} [Lean.Grind.CommRing K] (φ : A7.Realization K)
    (testA testB testC testI : K) :
    let R := A7.realize φ
    (R Sharp.b+R Sharp.Q)*testA+R Sharp.b*testB+R Sharp.b*testC+(2*R Sharp.Q)*testI =
      (R Sharp.pA*R Sharp.h)*testA+(R Sharp.pB*R Sharp.j)*testB+(R Sharp.q*R Sharp.l)*testC+
        (φ.cast (1/2)*R Sharp.i)*testI := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hb,ha,hs,hi,_,_⟩ := Sharp.degrees_prices
  have c := congrArg (A7.realize φ) hc; have b := congrArg (A7.realize φ) hb
  have a := congrArg (A7.realize φ) ha; have s := congrArg (A7.realize φ) hs
  have i := congrArg (A7.realize φ) hi
  have two : φ.cast 2=2 := by
    have p := φ.plus 1 1; have e : (1+1 : Rat)=2 := by decide +kernel
    rw [e,φ.c1] at p; grind only
  change A7.realize φ Sharp.s=A7.realize φ (A7.add Sharp.b Sharp.Q) at s
  simp only [A7.realize_mul,A7.realize_add,A7.realize_scale,two] at c b a s i
  dsimp only; rw [← s,← a,b,c,i]

theorem WQ_joint_marginal {K X : Type} [Lean.Grind.Field K] (φ : A7.Realization K) (L : WingBill K X)
    (size : L.size=A7.realize φ Sharp.i) (nonzero : L.size ≠ 0 ∧ A7.realize φ Sharp.r₀ ≠ 0)
    (regular : ∀ x, L.integral (L.inside x)=A7.realize φ Sharp.r₀)
    (a b c : K) (g : X → K) (test : L.Test g) :
    let R := A7.realize φ
    R Sharp.b*(a+b+c)+R Sharp.Q*(a+normalizedPair L (R Sharp.r₀) (fun x _ => g x)+
      normalizedPair L (R Sharp.r₀) (fun _ y => g y)) =
    (R Sharp.pA*R Sharp.h)*a+(R Sharp.pB*R Sharp.j)*b+(R Sharp.q*R Sharp.l)*c+
      φ.cast (1/2)*L.integral g := by
  have M := regular_wing_marginals L nonzero.1 nonzero.2 regular g test
  have S := sharp_marginal_on_tests φ a b c (L.integral g/L.size)
  dsimp only at S ⊢
  rw [M.1,M.2.1]; rw [← size] at S
  have div : L.size*(L.integral g/L.size)=L.integral g := by have := nonzero.1; grind only
  have mult := congrArg (φ.cast (1/2) * ·) div
  grind only

theorem sharp_affine_A {K : Type} [Lean.Grind.CommRing K] (φ : A7.Realization K) (θ : K) :
    let R := A7.realize φ
    R Sharp.pA*R Sharp.V+R Sharp.q*θ*R Sharp.E-R Sharp.T*R Sharp.F*R Sharp.Q =
      R Sharp.q*(θ-φ.cast (1/2)*R Sharp.F)*R Sharp.E := by
  have H := congrArg (A7.realize φ) Sharp.sharp_residuals.1
  have z : A7.realize φ (0:A7)=0 := (A7.realize_scalar φ 0).trans φ.c0
  simp only [A7.realize_sub,A7.realize_plus,A7.realize_mul,A7.realize_scale,z] at H
  dsimp only; grind only

structure SharpRows {K X : Type} [Lean.Grind.CommRing K] (φ : A7.Realization K) (L : WingBill K X) : Prop where
  degree : ∀ v, let R := A7.realize φ
    L.row (R Sharp.h) (R Sharp.j) (R Sharp.l) (R Sharp.f) v (WingBill.density 1 1 1 1)=
      WingBill.density (R Sharp.D) (R Sharp.t) (R Sharp.m) (R Sharp.dI) v
  paid : ∀ v, let R := A7.realize φ
    L.row (R Sharp.h) (R Sharp.j) (R Sharp.l) (R Sharp.f) v
      (WingBill.density (R Sharp.pA) (R Sharp.pB) (R Sharp.q) (φ.cast (1/2)))=
      WingBill.density (R Sharp.D) (R Sharp.t) (R Sharp.m) (R Sharp.dI) v-R Sharp.c

theorem WQ_rows {K X : Type} [Lean.Grind.CommRing K] (φ : A7.Realization K) (L : WingBill K X)
    (size : L.size=A7.realize φ Sharp.i)
    (regular : ∀ x, L.integral (L.inside x)=A7.realize φ Sharp.r₀) : SharpRows φ L := by
  have raw :
      Sharp.j*Sharp.pB+Sharp.f*Sharp.l*Sharp.q+Sharp.i*A7.scalar (1/2)=Sharp.D-Sharp.c ∧
      Sharp.h*Sharp.pA+Sharp.l*Sharp.q=Sharp.t-Sharp.c ∧
      Sharp.f*Sharp.h*Sharp.pA+Sharp.j*Sharp.pB=Sharp.m-Sharp.c ∧
      Sharp.h*Sharp.pA+Sharp.r₀*A7.scalar (1/2)=Sharp.dI-Sharp.c := by decide +kernel
  constructor
  · intro v; dsimp only; rw [L.four_rows _ _ _ _ _ _ _ _ _ regular,size]
    obtain ⟨a,b,c,d,_⟩ := Sharp.degrees_prices
    have a' := congrArg (A7.realize φ) a; have b' := congrArg (A7.realize φ) b
    have c' := congrArg (A7.realize φ) c; have d' := congrArg (A7.realize φ) d
    simp only [A7.realize_plus,A7.realize_mul] at a' b' c' d'
    cases v <;> dsimp only [WingBill.density] <;> grind only
  · intro v; dsimp only; rw [L.four_rows _ _ _ _ _ _ _ _ _ regular,size]
    obtain ⟨a,b,c,d⟩ := raw
    cases v <;> dsimp only [WingBill.density]
    all_goals first
      | simpa only [A7.realize_plus,A7.realize_mul,A7.realize_sub,A7.realize_scalar] using congrArg (A7.realize φ) a
      | simpa only [A7.realize_plus,A7.realize_mul,A7.realize_sub,A7.realize_scalar] using congrArg (A7.realize φ) b
      | simpa only [A7.realize_plus,A7.realize_mul,A7.realize_sub,A7.realize_scalar] using congrArg (A7.realize φ) c
      | simpa only [A7.realize_plus,A7.realize_mul,A7.realize_sub,A7.realize_scalar] using congrArg (A7.realize φ) d

theorem Wstar_rows {K : Type} [Lean.Grind.CommRing K] (φ : A7.Realization K) :
    SharpRows φ (starWing (A7.realize φ (A7.smul (1/2) Sharp.i)) (A7.realize φ Sharp.cross)) := by
  let R := A7.realize φ
  have star := Wstar_specializes (R (A7.smul (1/2) Sharp.i)) (R Sharp.cross)
  have sz : A7.smul (1/2) Sharp.i+A7.smul (1/2) Sharp.i=Sharp.i := by decide +kernel
  have rg : A7.smul (1/2) Sharp.i*Sharp.cross=Sharp.r₀ := by decide +kernel
  have s := congrArg R sz; have k := congrArg R rg
  exact WQ_rows φ _ (star.1.trans ((A7.realize_plus φ _ _).symm.trans s))
    (fun x => (star.2.1 x).trans ((A7.realize_mul φ _ _).symm.trans k))

inductive Colour | A | B | C | I deriving DecidableEq
def colour : Vertex X → Colour | .A => .A | .B => .B | .C => .C | .I _ => .I
def permitted : Colour → Colour → Bool
  | .A,.B | .B,.A | .A,.C | .C,.A | .B,.C | .C,.B | .A,.I | .I,.A | .I,.I => true
  | _,_ => false
theorem occupied_colour {K X : Type} [OfNat K 0] [OfNat K 1] {f : K} {wing : X → X → K}
    {x y : Vertex X} (edge : butterfly f wing x y ≠ 0) : permitted (colour x) (colour y)=true := by
  cases x <;> cases y <;> first | rfl | exact False.elim (edge rfl)
def multiplicity (target a b c : Colour) : Nat :=
  (if a=target then 1 else 0)+(if b=target then 1 else 0)+(if c=target then 1 else 0)
def types (a b c : Colour) :=
  (multiplicity .A a b c,multiplicity .B a b c,multiplicity .C a b c,multiplicity .I a b c)
theorem occupied_types (a b c : Colour) (ab : permitted a b=true) (bc : permitted b c=true)
    (ca : permitted c a=true) :
    types a b c=(1,1,1,0) ∨ types a b c=(1,0,0,2) ∨ types a b c=(0,0,0,3) := by
  cases a <;> cases b <;> cases c <;> first | decide +kernel | contradiction

def blockDegree : Colour → A7 | .A => Sharp.D | .B => Sharp.t | .C => Sharp.m | .I => Sharp.dI
def blockScore (a b c : Colour) := blockDegree a+blockDegree b+blockDegree c
theorem tight_and_neither (a b c : Colour) (ab : permitted a b=true) (bc : permitted b c=true)
    (ca : permitted c a=true) :
    (types a b c=(1,1,1,0) ∧ blockScore a b c=Sharp.y) ∨
    (types a b c=(1,0,0,2) ∧ blockScore a b c=Sharp.y) ∨
    (types a b c=(0,0,0,3) ∧ blockScore a b c=A7.smul 3 Sharp.dI) := by
  cases a <;> cases b <;> cases c <;> first | contradiction | decide +kernel

section SharpCap
variable {K X : Type} [Lean.Grind.CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

theorem sharp_B1b (φ : A7.Realization K) (ord : RootOrder φ) (L : WingBill K X)
    (x y v : Vertex X) (pair : L.WQ (A7.realize φ Sharp.f) x y ≠ 0)
    (over : φ.y < A7.realize φ (blockScore (colour x) (colour y) (colour v))) :
    L.WQ (A7.realize φ Sharp.f) v x * L.WQ (A7.realize φ Sharp.f) v y=0 := by
  let W := L.WQ (A7.realize φ Sharp.f)
  have sym (x y : Vertex X) : W x y=W y x := by
    cases x <;> cases y <;> first | rfl | apply L.symmetry
  by_cases a : W v x=0
  · change W v x*W v y=0; rw [a]; grind only
  by_cases b : W v y=0
  · change W v x*W v y=0; rw [b]; grind only
  have yv : W y v ≠ 0 := by rw [sym y v]; exact b
  have tri := tight_and_neither _ _ _ (occupied_colour pair) (occupied_colour yv) (occupied_colour a)
  have gap := positive_at_root φ ord (a := Sharp.y-A7.smul 3 Sharp.dI-A7.scalar (67/1000))
    (by decide +kernel)
  have small := ord.strict (show (0:Rat)<67/1000 by decide +kernel)
  simp only [A7.realize_sub,A7.realize_scalar] at gap; rw [φ.c0] at small
  have root : A7.realize φ Sharp.y=φ.y := A7.realize_root φ
  rcases tri with h | h | h <;> rw [h.2] at over <;> grind only
end SharpCap

def zeroOverlapRoleMass (k : Role) : A7 :=
  match k with | .mixed => Sharp.b | .wing true => Sharp.Q | _ => 0
theorem sharp_role_partition :
    zeroOverlapRoleMass .mixed+zeroOverlapRoleMass (.wing true)=Sharp.s ∧
    zeroOverlapRoleMass (.wing false)=0 ∧ zeroOverlapRoleMass (.center true)=0 ∧
    zeroOverlapRoleMass (.center false)=0 ∧ zeroOverlapRoleMass .high=0 ∧
    zeroOverlapRoleMass .low=0 ∧ Sharp.Q*(Sharp.dI-Sharp.dI)=0 := by decide +kernel

end Controls


end Erdos1033.B1
