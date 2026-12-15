import Leaf4MarkedDataToLPRows
import MainStripBandAssembler
import Erdos1033.EndToEndBridgeV3

/-! Physical (unscaled) coordinates. The strict choices below assign ties;
the LP models themselves use closed faces. `blind` is ordinary mass, not
price-weighted mass. Nonfork zero columns are placeholders, not zero laws. -/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.MarkedBranch

open Lean.Grind Leaf4RawBills MarkedToLP MainStripBandAssembler
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def K (p : State F) := p.A*p.g-2*p.d*p.s
def H₀ (p : State F) := p.T*p.a/p.A
def floorH (p : State F) := p.c-p.N+H₀ p-K p
def eta (p : State F) := p.A*K p/p.T

def fork : MainRole → Bool
  | .once | .empty | .center => true
  | _ => false

def cheap (r : MainRole) := r != .noncheap

def hits (r : MainRole) (o : MiddleOrder) : F :=
  if r = .once then 1 else if o = .high then 2 else 3

noncomputable def orientation (p : State F) := MiddleOrder.ofBool (high p)

/-- Physical preimages, not the relaxed inequalities. `blind` is the measure
of tops with zero ordinary J-contact, measured over all ordinary typical tops. -/
def StrictRole (p : State F) (blind n : F) : MainRole → Prop
  | .noncheap => p.α+p.b ≤ p.Q
  | .noforkcheap => p.Q < p.α+p.b ∧ 0 < blind
  | .smallH => p.Q < p.α+p.b ∧ blind=0 ∧ p.T*p.a ≤ 2*p.A*K p
  | .once => p.Q < p.α+p.b ∧ blind=0 ∧ 2*p.A*K p < p.T*p.a ∧
      p.A*(p.D+p.m) < 2*floorH p
  | .empty => p.Q < p.α+p.b ∧ blind=0 ∧ 2*p.A*K p < p.T*p.a ∧
      2*floorH p ≤ p.A*(p.D+p.m) ∧ n=0
  | .center => p.Q < p.α+p.b ∧ blind=0 ∧ 2*p.A*K p < p.T*p.a ∧
      2*floorH p ≤ p.A*(p.D+p.m) ∧ 0<n

def StrictOrder (p : State F) : MiddleOrder → Prop
  | .high => p.β < 3*p.t
  | .low => 3*p.t ≤ p.β

theorem order_exact (p : State F) (o : MiddleOrder) :
    StrictOrder p o ↔ o = orientation p := by
  unfold orientation high
  by_cases h : p.β < 3*p.t <;> cases o <;>
    simp only [h,decide_true,decide_false,MiddleOrder.ofBool,StrictOrder] <;> grind only

theorem twelve_way_dispatch (p : State F) {blind n : F} (hb : 0 ≤ blind) (hn : 0 ≤ n) :
    ∃ o r, StrictOrder p o ∧ StrictRole p blind n r ∧
      ∀ o' r', StrictOrder p o' → StrictRole p blind n r' → o'=o ∧ r'=r := by
  have ex : ∃ r, StrictRole p blind n r := by
    by_cases q : p.α+p.b ≤ p.Q
    · exact ⟨.noncheap,q⟩
    have q' : p.Q < p.α+p.b := Std.not_le.mp q
    by_cases b : 0 < blind
    · exact ⟨.noforkcheap,q',b⟩
    have z : blind=0 := by grind only
    by_cases k : p.T*p.a ≤ 2*p.A*K p
    · exact ⟨.smallH,q',z,k⟩
    have k' := Std.not_le.mp k
    by_cases f : p.A*(p.D+p.m) < 2*floorH p
    · exact ⟨.once,q',z,k',f⟩
    have f' := Std.not_lt.mp f
    by_cases t : n=0
    · exact ⟨.empty,q',z,k',f',t⟩
    · exact ⟨.center,q',z,k',f',by grind only⟩
  obtain ⟨r,hr⟩ := ex
  refine ⟨orientation p,r,(order_exact p _).2 rfl,hr,?_⟩
  intro o' r' ho ht
  refine ⟨(order_exact p _).1 ho,?_⟩
  cases r <;> cases r' <;> simp only [StrictRole] at hr ht <;> grind only

private theorem mulNN {a b : F} (h : 0 ≤ a) (j : 0 ≤ b) : 0 ≤ a*b :=
  OrderedRing.mul_nonneg h j

private theorem smul {a b c : F} (ab : a ≤ b) (hc : 0 ≤ c) : c*a ≤ c*b :=
  OrderedRing.mul_le_mul_of_nonneg_left ab hc

private theorem divCancel (a : F) {b : F} (hb : 0 < b) : a/b*b=a := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (show b ≠ 0 by grind only),
    Semiring.mul_one]

variable {X I : Type} {p : State F} {obs : Observables X F} {mark : I → Mark X}
  {μ : TestIntegral X F} {ν : TestIntegral I F} {n φ pq pn paid : F}

omit [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem uniqueTest {Y : Type} {τ : TestIntegral Y F} {f g : Y → F} {u v : F}
    (h : τ.has f u) (k : τ.has g v) (eq : ∀ i, f i=g i) : u=v :=
  Std.le_antisymm (τ.mono h k (fun i => (eq i) ▸ Std.le_refl _))
    (τ.mono k h (fun i => (eq i) ▸ Std.le_refl _))

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem rename {Y : Type} {τ : TestIntegral Y F} {f g : Y → F} {u v : F}
    (h : τ.has f u) (eq : ∀ i, f i=g i) (uv : u=v) : τ.has g v :=
  (funext eq) ▸ uv ▸ h

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem constT {Y : Type} {τ : TestIntegral Y F} (one : τ.has (fun _ => 1) 1) (k : F) :
    τ.has (fun _ => k) k := by simpa only [Semiring.mul_one] using τ.times k one

/-- The high branch cannot contain a flat atom, even at positive flat mass
on the *other* side of the equality face. -/
theorem high_means_no_flat (g : GraphonTests p obs mark μ ν n φ pq pn paid)
    (hi : StrictOrder p .high) : φ=0 := by
  apply uniqueTest g.flat g.zero
  intro i
  have ht := (g.marks i).tight
  have hs := (g.marks i).support
  cases e : (mark i).kind <;> simp only [e,Kind.φ] at hs ⊢
  dsimp [Mark.total] at ht
  dsimp [StrictOrder] at hi
  grind only

/-- The once case rules out the actual centered mass, not just its column.
The floor is a local bound on each centered wing (closed section transfer). -/
theorem once_means_no_centers (g : GraphonTests p obs mark μ ν n φ pq pn paid)
    (hi : p.A*(p.D+p.m) < 2*floorH p)
    (floors : ∀ i, (mark i).kind=.center → floorH p ≤ p.A*obs.deg (mark i).j ∧
      floorH p ≤ p.A*obs.deg (mark i).l) : n=0 := by
  apply uniqueTest g.center g.zero
  intro i
  cases e : (mark i).kind <;> simp only [Kind.n]
  have s := (g.marks i).support
  rw [e] at s
  have h := floors i e
  have id := congrArg (p.A * ·) s.2.1
  grind only

/-- The closed LP guards alone cannot justify dividing by `T`. The strict
physical fork guard, together with the anchor payment, does. -/
theorem fork_signs (h : p.Interior) (k : 0 ≤ K p)
    (strict : 2*p.A*K p < p.T*p.a) :
    0 < p.T ∧ 0 ≤ eta p ∧ 2*eta p < p.a ∧ p.T*eta p=p.A*K p := by
  have ak := mulNN (Std.le_of_lt h.signs.1) k
  have tp : 0 < p.T := Std.not_le.mp fun le => by
    have z : p.T=0 := Std.le_antisymm le h.signs.2.2.1
    rw [z] at strict; grind only
  have id := divCancel (p.A*K p) tp
  dsimp [eta]
  refine ⟨tp,Std.not_lt.mp (fun neg => ?_),Std.not_le.mp (fun opp => ?_),by grind only⟩
  · have := OrderedRing.mul_lt_mul_of_pos_right neg tp; grind only
  · have := OrderedRing.mul_le_mul_of_nonneg_right opp (Std.le_of_lt tp); grind only

end Erdos1033.MarkedBranch

namespace Erdos1033.MarkedBranch
open Lean.Grind Leaf4RawBills MarkedToLP MainStripBandAssembler
variable {F : Type} [Field F]

/-- The extra primitive columns of 3051 on one candidate, in physical units.
The middle and fork guards below decide which ones exist in the actual model. -/
structure Inputs (F : Type) where
  ah : F
  aj : F
  pq : F
  low : F
  adj : F
  u_pr : F
  n : F
  phi : F
  lh : F
  lj : F
  hp : F
  jp : F
  pn : F
  used : F
  extra_e : F
  R_act : F
  O_act : F
  xc : F
  xu : F
  rate : F

namespace Formula
-- RNNN labels count explicit ge arguments before conditional and loop expansion.
def r001 (w : F) (w_min_f : F) (s : F) : F := (w-(w_min_f*s))
def r002 (w_over_s_max : F) (s : F) (w : F) : F := ((w_over_s_max*s)-w)
def r003 (s : F) (w : F) : F := ((s/2)-w)
def r004 (gg : F) (s : F) : F := (gg-((7/100)*s))
def r005 (s : F) (gg : F) : F := (((111/100)*s)-gg)
def r006 (x : F) (s : F) : F := (x-((7/200)*s))
def r007 (s : F) (x : F) : F := (((111/200)*s)-x)
def r008 (b : F) (s : F) : F := (b-((7/100)*s))
def r009 (Q : F) : F := Q
def r010 (K : F) : F := K
def r011 (e : F) : F := e
def r012 (dt : F) : F := dt
def r013 (F0 : F) : F := F0
def r014 (M : F) : F := M
def r015 (Nl : F) : F := Nl
def r016 (Z : F) : F := Z
def r017 (V : F) : F := V
def r018 (V0 : F) : F := V0
def r019 (high : Bool) (t : F) (y : F) : F := (if high then ((3*t)-y) else (y-(3*t)))
def r020 (a : F) (alpha : F) : F := (a-alpha)
def r021 (b : F) (e : F) : F := (b-e)
def r022 (ga : F) : F := ga
def r023 (A : F) (s : F) (q : F) (ga : F) : F := ((A*(1-((3*s)/q)))-ga)
def r024 (E : F) : F := E
def r025 (M : F) (ga : F) (A : F) (half : F) (m : F) (s : F) (y : F) : F := (((M*ga)-(A*(half-m)))+(s*(y-(3*m))))
def r026 (C : F) (b : F) (e : F) : F := ((C-b)-e)
def r027 (b : F) (C : F) (e : F) (high : Bool) (s : F) (a : F) : F := ((b*(C-b))-(e*(if high then s else a)))
def r028 (b : F) (C : F) (e : F) (Q : F) : F := ((b*((C-b)-e))-(Q*e))
def r029 (b : F) (C : F) (e : F) (Q : F) (alpha : F) : F := ((b*((C-b)-e))-(Q*(alpha-Q)))
def r030 (b : F) (psi : F) (e : F) : F := ((b*psi)-e)
def r031 (b : F) (ah : F) (alpha : F) (Q : F) : F := (((b*ah)-alpha)+Q)
def r032 (C : F) (b : F) (e : F) (Q : F) (ah : F) (high : Bool) (w : F) (aj : F) : F := ((((C-b)-e)-(Q*ah))-(if high then (w*aj) else 0))
def r033 (ga : F) (low : F) : F := (ga-low)
def r034 (low : F) (ga : F) (A : F) (H0 : F) (T : F) (w : F) (Nl : F) (Z : F) (q : F) : F := ((low-ga)-((A*(((H0+((2*T)*w))-Nl)+Z))/q))
def r035 (low : F) (ga : F) (A : F) (D : F) (ell : F) (ah : F) (cheap : Bool) (a : F) (b : F) : F := (((low-ga)+(A*((1-D)-(ell*(1-ah)))))-(if cheap then a else b))
def r036 (D : F) (h0 : F) (w : F) (ell : F) (ah : F) : F := ((((1-D)-h0)-(4*w))-(ell*(1-ah)))
def r037 (ell : F) (h0 : F) (bh : F) (Q : F) : F := ((((1-ell)-h0)-bh)-(4*Q))
def r038 (F0 : F) (Q : F) (pq : F) : F := ((F0*Q)-pq)
def r039 (a : F) (s : F) (alpha : F) (w : F) (b : F) (F0 : F) (pq : F) : F := (((a*((s-alpha)+w))-(b*F0))-pq)
def r040 (V : F) (T : F) (F0 : F) (Q : F) (pq : F) : F := (V-(T*((F0*Q)-pq)))
def r041 (V0 : F) (dt : F) (q : F) (low : F) (A : F) (T : F) (bh : F) (Q : F) (F0 : F) (pq : F) : F := ((V0-(dt*(((q*low)/A)+(T*(bh+(2*Q))))))-(T*((F0*Q)-pq)))
def r042 (A : F) (V : F) (q : F) (F0 : F) (E : F) (T : F) (Q : F) (w : F) (pq : F) : F := ((((2*A)*V)+((q*F0)*E))-(T*((F0*((2*Q)+w))-pq)))
def r043 (A : F) (V : F) (F0 : F) (q : F) (Eall : F) (T : F) (s : F) : F := ((A*V)+(F0*((q*Eall)-(T*s))))
def r044 (A : F) (V : F) (q : F) (M : F) (E : F) (T : F) (F0 : F) (Q : F) (w : F) : F := (((A*V)+((q*M)*E))-(T*((F0*Q)+(M*w))))
def r045 (A : F) (V : F) (F0 : F) (q : F) (Eall : F) (T : F) (s : F) (a : F) (alpha : F) (w : F) : F := ((((2*A)*V)+(F0*((q*Eall)-(T*(s+a)))))+((T*a)*((s-alpha)+w)))
def r046 (A : F) (V : F) (T : F) (F0 : F) (Q : F) (q : F) (E : F) (pq : F) : F := (((((2*A)*V)-(((2*T)*F0)*Q))+((q*F0)*E))+(T*pq))
def r047 (A : F) (V : F) (T : F) (F0 : F) (Q : F) (q : F) (pq : F) : F := (((((2*A)*V)-(((2*T)*F0)*Q))+((q*F0)*((2*T)*Q)))+(T*pq))
def r048 (V : F) (x : F) (A : F) (ds : F) (gg : F) (Z : F) : F := (V-((((2*x)*((A*x)-ds))+(gg*Z))-ds))
def r049 (x : F) (A : F) (ds : F) (gg : F) (Z : F) (V : F) : F := (((((2*x)*((A*x)-ds))+(gg*Z))-ds)-V)
def r050 (Eall : F) (ealt : F) : F := (Eall-ealt)
def r051 (ealt : F) (Eall : F) : F := (ealt-Eall)
def r052 (low : F) (ga : F) (a : F) (A : F) (D : F) (w : F) (alpha : F) (q : F) : F := (((low-ga)-a)+(A*(((1-D)-(4*w))-((a-alpha)/q))))
def r053 (T : F) (Q : F) (w : F) (E : F) : F := ((((2*T)*Q)+((3*T)*w))-E)
def r054 (q : F) (S_mom : F) (dt : F) (low : F) (F0 : F) (E : F) (T : F) (w : F) (pq : F) : F := ((((2*q)*(S_mom-(dt*low)))-((q*F0)*(E-((3*T)*w))))+(T*pq))
def r055 (A : F) (V0 : F) (q : F) (M : F) (E : F) (dt : F) (low : F) (T : F) (b : F) (Q : F) (w : F) : F := (((((A*V0)+((q*M)*E))-((q*dt)*low))-((T*dt)*b))-((T*(M+dt))*(Q+w)))
def r056 (A : F) (V0 : F) (q : F) (M : F) (dt : F) (E : F) (low : F) (T : F) (b : F) (Q : F) (pq : F) (w : F) : F := ((((((2*A)*V0)+((q*(M+dt))*E))-(((2*q)*dt)*low))-(((2*T)*dt)*b))-(T*((((2*(M+dt))*Q)-pq)+((M+(3*dt))*w))))
def r057 (Q : F) (alpha : F) (b : F) : F := ((Q-alpha)-b)
def r058 (alpha : F) (b : F) (Q : F) : F := ((alpha+b)-Q)
def r059 (Q : F) (alpha : F) : F := (Q-alpha)
def r060 (Nl : F) (Z : F) (H0 : F) (T : F) (bh : F) (w : F) : F := ((((Nl-Z)-H0)-(T*bh))-((2*T)*w))
def r061 (D : F) (h0 : F) (bh : F) (w : F) : F := ((((1-D)-h0)-bh)-(4*w))
def r062 (q : F) (low : F) (ga : F) (A : F) (H0 : F) (T : F) (bh : F) (w : F) (Nl : F) (Z : F) : F := ((q*(low-ga))-(A*((((H0+(T*bh))+((2*T)*w))-Nl)+Z)))
def r063 (A : F) (V : F) (T : F) (dt : F) (b : F) (F0 : F) (Q : F) (pq : F) : F := (((A*V)-((T*dt)*b))-((A*T)*((F0*Q)-pq)))
def r064 (A : F) (V : F) (F0 : F) (q : F) (Eall : F) (T : F) (s : F) (dt : F) (b : F) : F := (((A*V)+(F0*((q*Eall)-(T*s))))-((T*dt)*b))
def r065 (A : F) (V : F) (q : F) (F0 : F) (E : F) (T : F) (dt : F) (b : F) (Q : F) (w : F) (pq : F) : F := ((((2*A)*V)+((q*F0)*E))-(T*((((2*dt)*b)+(F0*((2*Q)+w)))-pq)))
def r066 (alpha : F) (b : F) (Q : F) : F := ((alpha+b)-Q)
def r067 (A : F) (K : F) (T : F) (a : F) : F := (((2*A)*K)-(T*a))
def r068 (alpha : F) (b : F) (Q : F) : F := ((alpha+b)-Q)
def r069 (T : F) (a : F) (A : F) (K : F) : F := ((T*a)-((2*A)*K))
def r070 (Nl : F) (c : F) (A : F) (y : F) (HB : F) (missing : F) (JB : F) : F := (((((3*Nl)-(3*c))+(A*y))-(2*HB))-(missing*JB))
def r071 (y : F) (h0 : F) (missing : F) (fork : Bool) (B : F) (b : F) (A : F) : F := (((3-y)-(2*h0))-((missing*(if fork then B else b))/A))
def r072 (s : F) (c : F) (h0 : F) (a : F) (missing : F) (q : F) (fork : Bool) (B : F) (b : F) (A : F) : F := ((((3*(1-(3*s)))-(3*c))-(2*(h0-a)))-(((missing*q)*(if fork then B else b))/A))
def r073 (s : F) (c : F) (y : F) (a : F) (missing : F) (fork : Bool) (B : F) (b : F) : F := (((((9*s)+(3*c))-y)-(2*a))-(missing*(if fork then B else b)))
def r074 (jmix : F) : F := jmix
def r075 (b : F) (Q : F) (adj : F) : F := ((b*Q)-adj)
def r076 (T : F) (b : F) (jmix : F) (a : F) (A : F) (K : F) (adj : F) : F := (((T*b)*jmix)-(((T*a)-(A*K))*adj))
def r077 (jmix : F) (adj : F) (w : F) (Q : F) (pq : F) : F := ((((2*jmix)+adj)+((3*w)*Q))-pq)
def r078 (a : F) (Q : F) (jmix : F) (pq : F) (adj : F) (w : F) : F := (((a+Q)*jmix)-(a*((pq-adj)-((3*w)*Q))))
def r079 (T : F) (u_pr : F) : F := (T-u_pr)
def r080 (V0 : F) (u_pr : F) (s : F) (b : F) (x : F) (d : F) : F := (V0-((u_pr*(s-b))*((3*x)+d)))
def r081 (T : F) (s : F) (qual : F) (qq_ratio : F) (A : F) (q : F) (Eall : F) : F := (((T*s)+(qual*((2*qq_ratio)-A)))-(q*Eall))
def r082 (T : F) (s : F) (qual : F) (qq_ratio : F) (A : F) (q : F) (w : F) (Eall : F) : F := ((((T*s)+(qual*(qq_ratio-A)))+((q*T)*w))-(q*Eall))
def r083 (T : F) (eta : F) (A : F) (K : F) : F := ((T*eta)-(A*K))
def r084 (A : F) (K : F) (T : F) (eta : F) : F := ((A*K)-(T*eta))
def r085 (a : F) (eta : F) : F := (a-(2*eta))
def r086 (w : F) (n : F) : F := (w-n)
def r087 (de : F) (phi : F) : F := (de-phi)
def r088 (Nl : F) (Zt : F) (JB : F) (T : F) (Q : F) (bridge_extra : F) : F := ((((Nl-Zt)-JB)-((2*T)*Q))-bridge_extra)
def r089 (t : F) (B : F) (A : F) (ell : F) (aj : F) (Q : F) (eta : F) (missed : F) (q : F) : F := ((((((1-t)-(B/A))-(ell*(1-aj)))-(4*Q))+(2*eta))-(missed/q))
def r090 (s : F) (t : F) (c : F) (B : F) (Q : F) (eta : F) (missed : F) : F := ((((((3*s)-(t-c))-B)-(2*Q))+eta)-missed)
def r091 (qlower : F) : F := qlower
def r092 (qord : F) : F := qord
def r093 (qpaid : F) : F := qpaid
def r094 (Q : F) (qlower : F) (A : F) (pq : F) : F := ((Q*qlower)-(A*pq))
def r095 (Q : F) (qord : F) (pq : F) : F := ((Q*qord)-pq)
def r096 (Q : F) (qpaid : F) (pq : F) : F := ((Q*qpaid)-pq)
def r097 (once : Bool) (raw_floor : F) (A : F) (D : F) (m : F) : F := (if once then ((2*raw_floor)-(A*(D+m))) else ((A*(D+m))-(2*raw_floor)))
def r098 (A : F) (D : F) (m : F) (c : F) (Nl : F) (H0 : F) (K : F) : F := (((A*(D+m))-(2*((c-Nl)+H0)))+K)
def r099 (D : F) (m : F) (h0 : F) (eta : F) (A : F) : F := ((((2-D)-m)-(2*h0))+(eta/A))
def r100 (s : F) (D : F) (m : F) (c : F) (a : F) (eta : F) : F := ((((((6*s)-D)-m)+(2*c))-(2*a))+eta)
def r101 (b : F) (psi : F) (e : F) (missed : F) : F := (((b*psi)-e)-missed)
def r102 (lh : F) (psi : F) : F := (lh-psi)
def r103 (lj : F) (psi : F) : F := (lj-psi)
def r104 (ah : F) (lh : F) : F := (ah-lh)
def r105 (aj : F) (lj : F) : F := (aj-lj)
def r106 (b : F) (lh : F) (alpha : F) (Q : F) (phi : F) : F := ((((b*lh)-alpha)+Q)-phi)
def r107 (b : F) (lj : F) (jrow : F) (eta : F) : F := (((b*lj)-jrow)+eta)
def r108 (b : F) (lj : F) (jrow : F) (Q : F) : F := (((b*lj)-jrow)+Q)
def r109 (C : F) (b : F) (e : F) (Q : F) (ah : F) (w : F) (phi : F) (aj : F) : F := ((((C-b)-e)-(Q*ah))-((w-phi)*aj))
def r110 (hp : F) (a : F) (lh : F) : F := (hp-(a*lh))
def r111 (jp : F) (B : F) (lj : F) : F := (jp-(B*lj))
def r112 (C : F) (hp : F) (jp : F) : F := ((C-hp)-jp)
def r113 (a : F) (hp : F) : F := (a-hp)
def r114 (B : F) (jp : F) : F := (B-jp)
def r115 (B : F) (hp : F) (a : F) (jp : F) (eta : F) (psi : F) : F := ((((B*hp)+(a*jp))+(eta*a))-((a*B)*(1+psi)))
def r116 (B : F) (hp : F) (a : F) (jp : F) (eta : F) (psi : F) : F := ((((B*hp)+(a*jp))+(eta*B))-((a*B)*(1+psi)))
def r117 (b : F) (pf : F) (e : F) (missed : F) : F := (((b*pf)-e)-missed)
def r118 (e : F) (missed : F) (b : F) (pf : F) : F := ((e+missed)-(b*pf))
def r119 (psi : F) (pf : F) : F := (psi-pf)
def r120 (B : F) (hp : F) (a : F) (jp : F) (pf : F) : F := (((B*hp)+(a*jp))-((a*B)*(1+pf)))
def r121 (C : F) (b : F) (e : F) (missed : F) (Q : F) (lh : F) (n : F) (lj : F) : F := (((((C-b)-e)-missed)-(Q*lh))-(n*lj))
def r122 (base_pq : F) (upper_w : F) (b : F) (n : F) (lj : F) (pq : F) : F := (((base_pq+upper_w)-((b*n)*lj))-pq)
def r123 (base_pq : F) (upper_w : F) (w : F) (y : F) (c : F) (n : F) (phi : F) (pq : F) : F := (((((base_pq+(2*upper_w))-(w*(y-(3*c))))+(((3*w)-n)*((3*w)-n)))+((2*n)*((2*w)+phi)))-pq)
def r124 (M : F) (n : F) (pn : F) : F := ((M*n)-pn)
def r125 (R_res : F) : F := R_res
def r126 (a : F) (s : F) (alpha : F) (w : F) (b : F) (F0 : F) (n : F) (eta : F) (lj : F) (de : F) (R_res : F) (both : F) : F := (((((a*((s-alpha)+w))-(b*F0))+(n*(((3*eta)-(b*lj))+(3*de))))+R_res)-both)
def r127 (b : F) (C : F) (a : F) (alpha : F) (Q : F) (phi : F) (B : F) (jrow : F) (eta : F) (de : F) (n : F) (both : F) : F := ((((((b*C)-(a*((alpha-Q)+phi)))-(B*(jrow-eta)))+((eta+(3*de))*(Q+n)))+((2*Q)*n))-both)
def r128 (V : F) (T : F) (F0 : F) (Q : F) (M : F) (n : F) (both : F) (phi : F) : F := ((V-(T*(((F0*Q)+(M*n))-both)))-(((3*T)*F0)*phi))
def r129 (A : F) (V : F) (q : F) (F0 : F) (E : F) (T : F) (Q : F) (w : F) (phi : F) (pq : F) : F := ((((2*A)*V)+((q*F0)*E))-(T*((F0*(((2*Q)+w)+(2*phi)))-pq)))
def r130 (A : F) (V : F) (F0 : F) (q : F) (Eall : F) (T : F) (s : F) (phi : F) : F := ((A*V)+(F0*((q*Eall)-(T*(s+(2*phi))))))
def r131 (A : F) (V : F) (q : F) (M : F) (E : F) (T : F) (F0 : F) (Q : F) (w : F) (dt : F) (phi : F) : F := (((A*V)+((q*M)*E))-(T*(((F0*Q)+(M*w))+(dt*phi))))
def r132 (low : F) (ga : F) (A : F) (H0 : F) (T : F) (w : F) (phi : F) (Nl : F) (Z : F) (q : F) : F := ((low-ga)-((A*(((H0+(T*((2*w)+phi)))-Nl)+Z))/q))
def r133 (T : F) (Q : F) (w : F) (de : F) (E : F) : F := ((((2*T)*(Q+w))+(T*de))-E)
def r134 (A : F) (V0 : F) (q : F) (M : F) (dt : F) (E : F) (low : F) (T : F) (b : F) (Q : F) (pq : F) (w : F) (F0 : F) (phi : F) : F := ((((((2*A)*V0)+((q*(M+dt))*E))-(((2*q)*dt)*low))-(((2*T)*dt)*b))-(T*(((((2*(M+dt))*Q)-pq)+((M+(3*dt))*w))+(F0*phi))))
def r135 (M : F) (A : F) (V0 : F) (q : F) (dt : F) (E : F) (low : F) (T : F) (b : F) (Q : F) (n : F) (phi : F) (pq : F) (nonflat : F) (F0 : F) (pn : F) : F := ((M*((((((2*A)*V0)+((q*(M+dt))*E))-(((2*q)*dt)*low))-(((2*T)*dt)*b))-(T*((((2*(M+dt))*((Q+n)+phi))-pq)+((M+(3*dt))*nonflat)))))+((T*F0)*pn))
def r136 (twice : F) (T : F) (pn : F) : F := (twice+(T*pn))
def r137 (M : F) (twice : F) (T : F) (F0 : F) (pn : F) : F := ((M*twice)+((T*F0)*pn))
def r138 (n : F) (A : F) (D : F) (m : F) (raw_floor : F) (pn : F) : F := ((n*((A*(D+m))-(2*raw_floor)))-(A*pn))
def r139 (n : F) (h0 : F) (eta : F) (A : F) (D : F) (m : F) (pn : F) : F := ((n*(((2*((1-h0)+(eta/A)))-D)-m))-pn)
def r140 (n : F) (c : F) (s : F) (a : F) (eta : F) (D : F) (m : F) (pn : F) : F := ((n*(((2*(((c+(3*s))-a)+eta))-D)-m))-pn)
def r141 (rj : F) : F := rj
def r142 (n : F) (rj : F) (B : F) (pn : F) (pm : F) (b : F) (rb : F) : F := (((4*n)*rj)-(B*((pn-((2*n)*pm))-((2*b)*rb))))
def r143 (used : F) (E : F) (T : F) (de : F) : F := ((used-E)+((3*T)*de))
def r144 (extra_e : F) (used : F) (T : F) (Q : F) : F := ((extra_e-used)+((2*T)*Q))
def r145 (q : F) (S_mom : F) (dt : F) (low : F) (F0 : F) (used : F) (extra_e : F) (T : F) (both : F) : F := ((((2*q)*(S_mom-(dt*low)))-(q*((F0*used)+(dt*extra_e))))+(T*both))
def r146 (A : F) (V : F) (T : F) (F0 : F) (phi : F) (Q : F) (M : F) (n : F) (q : F) (E : F) (dt : F) (both : F) : F := (((((2*A)*(V-(((3*T)*F0)*phi)))-((2*T)*((F0*Q)+(M*n))))+(q*((F0*E)+(dt*E))))+(T*both))
def r147 (A : F) (V : F) (T : F) (F0 : F) (phi : F) (Q : F) (M : F) (n : F) (q : F) (E : F) (dt : F) (both : F) : F := (((((2*A)*(V-(((3*T)*F0)*phi)))-((2*T)*((F0*Q)+(M*n))))+(q*((F0*E)+(dt*((2*T)*n)))))+(T*both))
def r148 (A : F) (V0 : F) (q : F) (dt : F) (low : F) (T : F) (B : F) (M : F) (Q : F) (n : F) (both : F) : F := ((((A*V0)-((q*dt)*low))-((dt*T)*B))-((A*T)*((((M+dt)*Q)+(M*n))-both)))
def r149 (R_act : F) (a : F) (B : F) : F := (R_act-(a+B))
def r150 (s : F) (b : F) (Q : F) (R_act : F) : F := ((((3*s)-b)-(2*Q))-R_act)
def r151 (T : F) (s : F) (R_act : F) (q : F) (Eall : F) : F := ((T*((3*s)-R_act))-(q*Eall))
def r152 (A : F) (O_act : F) (R_act : F) : F := ((A*O_act)-R_act)
def r153 (T : F) (O_act : F) (Eall : F) : F := ((T*(1-O_act))-Eall)
def r154 (s : F) (nu_act : F) : F := ((1-(3*s))-nu_act)
def r155 (Nl : F) (L_act : F) : F := (Nl-L_act)
def r156 (anchor_m : F) (K : F) (T : F) (missed : F) (x0 : F) (whole : F) : F := ((anchor_m*K)-((T*missed)*((anchor_m+x0)-whole)))
def r157 (num_j : F) (T : F) (den_j : F) : F := (num_j-(T*den_j))
def r158 (num_j : F) (q : F) (missed : F) (A : F) (den_j : F) : F := ((num_j-((q*q)*missed))+(A*den_j))
def r159 (K : F) (anchor_m : F) (targ : F) : F := ((K*anchor_m)-targ)
def r160 (rp : F) (targ : F) : F := (rp-targ)
def r161 (T : F) (K : F) (anchor_m : F) (den_j : F) (num_j : F) (rp : F) : F := ((((T*K)*anchor_m)*den_j)-(num_j*rp))
def r162 (j2 : F) (z : F) (T : F) (missed : F) (K : F) (q : F) (den_j : F) : F := ((j2-((2*z)*((T*missed)-K)))+(((z*z)*q)*den_j))
def r163 (j3 : F) (missed : F) (q : F) (z : F) (den_j : F) : F := ((j3+missed)-(q*(((2*z)*missed)-((z*z)*den_j))))
def r164 (T : F) (Q : F) (w : F) (de : F) (E : F) (A : F) (j2 : F) (j3 : F) : F := (((((2*T)*(Q+w))+(T*de))-E)-(A*(j2+j3)))
def r165 (q : F) (low : F) (ga : F) (A : F) (j2 : F) (H0 : F) (T : F) (w : F) (phi : F) (Nl : F) (Z : F) : F := ((q*((low-ga)-(A*j2)))-(A*(((H0+(T*((2*w)+phi)))-Nl)+Z)))
def r166 (T : F) (n : F) (A : F) (xc : F) : F := ((T*n)-(A*xc))
def r167 (T : F) (nonflat : F) (A : F) (xu : F) : F := ((T*nonflat)-(A*xu))
def r168 (c : F) (xc : F) (n : F) (q : F) (m : F) (D : F) (pn : F) : F := ((((2*c)*xc)-(n*((q*(m+D))-(2*c))))+(q*pn))
def r169 (A : F) (c : F) (xc : F) (n : F) (q : F) (raw_floor : F) : F := (((A*c)*xc)-(n*((q*raw_floor)-(A*c))))
def r170 (q : F) (c : F) (xu : F) (nonflat : F) (T : F) (C : F) (s : F) (R_act : F) (Eall : F) (K : F) : F := ((((q*c)*xu)-(nonflat*((T*((C-(3*s))+R_act))+(q*Eall))))+(K*R_act))
def r171 (A : F) (V : F) (q : F) (F0 : F) (E : F) (T : F) (Q : F) (w : F) (phi : F) (pq : F) (M : F) (xc : F) (xu : F) : F := (((((2*A)*V)+((q*F0)*E))-(T*((F0*(((2*Q)+w)+(2*phi)))-pq)))-((A*((2*M)-F0))*(xc+xu)))
def r172 (A : F) (V : F) (F0 : F) (q : F) (Eall : F) (T : F) (s : F) (phi : F) (dt : F) (xc : F) (xu : F) : F := (((A*V)+(F0*((q*Eall)-(T*(s+(2*phi))))))-((A*dt)*(xc+xu)))
def r173 (A : F) (V0 : F) (q : F) (M : F) (dt : F) (E : F) (low : F) (T : F) (b : F) (Q : F) (pq : F) (w : F) (F0 : F) (phi : F) (xc : F) (xu : F) : F := (((((((2*A)*V0)+((q*(M+dt))*E))-(((2*q)*dt)*low))-(((2*T)*dt)*b))-(T*(((((2*(M+dt))*Q)-pq)+((M+(3*dt))*w))+(F0*phi))))-((A*F0)*(xc+xu)))
def r174 (V : F) (booked : F) (T : F) (F0 : F) (Q : F) (pq : F) : F := ((V-booked)-(T*((F0*Q)-pq)))
def r175 (V : F) (booked : F) : F := (V-booked)
def r176 (A : F) (V : F) (booked : F) (T : F) (F0 : F) (Q : F) (q : F) (E : F) (pq : F) : F := (((((2*A)*(V-booked))-(((2*T)*F0)*Q))+((q*F0)*E))+(T*pq))
def r177 (A : F) (V : F) (booked : F) (T : F) (F0 : F) (Q : F) (q : F) (pq : F) : F := (((((2*A)*(V-booked))-(((2*T)*F0)*Q))+((q*F0)*((2*T)*Q)))+(T*pq))
end Formula

variable [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

open Classical in
noncomputable def larger (a b : F) := if a ≤ b then b else a

/-- Ordered source rows, including loop multiplicities. Only main-strip bands
with positive w and the Leaf 4 guard Q > 0 are in the scope of this list. -/
noncomputable def emitted (p : State F) (k : Band) (o : MiddleOrder) (r : MainRole) (v : Inputs F) : List (Nat × F) := Id.run do
  let high := o.toBool
  let once := r == .once
  let cheap := MarkedBranch.cheap r
  let fork := MarkedBranch.fork r
  let w_min_f := if k=.b0 then (3/500 : F) else 1/100
  let w_over_s_max := (1/100 : F)
  let d := p.d
  let s := p.s
  let q := p.q
  let gg := p.g
  let x := p.x
  let b := p.b
  let w := p.w
  let ah := v.ah
  let aj := v.aj
  let pq := v.pq
  let low := v.low
  let A := p.A
  let T := p.T
  let y := p.β
  let a := p.a
  let Q := p.Q
  let ds := d*s
  let D := p.D
  let t := p.t
  let m := p.m
  let c := p.c
  let C := m-c
  let alpha := p.α
  let F0 := p.F
  let M := p.M
  let dt := p.k
  let e := p.e
  let K := MarkedBranch.K p
  let Z := p.Z
  let Nl := p.N
  let V0 := p.V₀
  let V := p.V
  let ga := p.Γ
  let Eall := p.Eall
  let ell := b/q
  let E := p.E
  let half := (1/2 : F)
  let S_mom := A*x+M*Eall-s*(3*x+d)
  let H0 := (if cheap then T*a else T*b)/A
  let bh := b/A
  let h0 := if cheap then a/A else bh+Q/q
  let psi := ah+aj-1
  let ealt := (1+half)*s+ds+q*gg+q*d-A/2
  let n := if r=.center then v.n else 0*w
  let de := w-n
  let phi := if fork && !high then v.phi else 0*w
  let B := b+n
  let hits := MarkedBranch.hits r o
  let HB := H0
  let JB := T*(if fork then B else b)/A
  let missing := 3-hits
  let jmix := b*(a+hits*w-F0)-a*(alpha-Q)
  let adj := v.adj
  let u_pr := v.u_pr
  let qual := (s-b)*u_pr
  let qq_ratio := q*q/(A+u_pr)
  let eta := MarkedBranch.eta p
  let nonflat := de-phi
  let missed := if once then de else nonflat
  let Zt := c-A*t
  let bridge_extra := if once then 2*T*w else 0
  let qlower := A*(t+m)-2*(c-Nl+JB-K)
  let qord := 2*(1-B/A+eta/A)-t-m
  let qpaid := 2*(c+3*s-B+eta)-t-m
  let raw_floor := c-Nl+H0-K
  let lh := v.lh
  let lj := v.lj
  let jrow := if once then t-c-a-w else t-c-a-2*w-phi
  let hp := v.hp
  let jp := v.jp
  let pf := (e+missed)/b
  let upper_w := a*(w-phi)+b*(2*w+phi)+Q*(2*w+de+eta)
  let base_pq := a*(2*a-D+c)-b*F0
  let pn := v.pn
  let both := pq+pn
  let R_res := b*(C-hp)-B*(jrow-eta)
  let twice := 2*A*V+q*F0*E-T*(2*F0*(Q+n)-pq+F0*(de+2*phi))
  let pm := pos (c+eta+B+2*Q+3*de+n-(D+m)/2)
  let rb := C-hp-jp
  let used := v.used
  let extra_e := v.extra_e
  let R_act := v.R_act
  let O_act := v.O_act
  let nu_act := O_act-R_act
  let L_act := q*O_act-R_act
  let den_j := A*missed+K
  let num_j := larger (T*den_j) (q*q*missed-A*den_j)
  let j2 := (pos (T*missed-K))*(pos (T*missed-K))/(q*den_j)
  let j3 := pos (q*missed*missed/den_j-missed)
  let xc := v.xc
  let xu := v.xu
  let booked := n*v.rate+3*T*F0*phi
  let mut rows : List (Nat × F) := []
  rows := (1, Formula.r001 w w_min_f s) :: rows
  if k=.b0 then
    rows := (2, Formula.r002 w_over_s_max s w) :: rows
  rows := (3, Formula.r003 s w) :: rows
  rows := (4, Formula.r004 gg s) :: rows
  rows := (5, Formula.r005 s gg) :: rows
  rows := (6, Formula.r006 x s) :: rows
  rows := (7, Formula.r007 s x) :: rows
  rows := (8, Formula.r008 b s) :: rows
  rows := (9, Formula.r009 Q) :: rows
  rows := (10, Formula.r010 K) :: rows
  rows := (11, Formula.r011 e) :: rows
  rows := (12, Formula.r012 dt) :: rows
  rows := (13, Formula.r013 F0) :: rows
  rows := (14, Formula.r014 M) :: rows
  rows := (15, Formula.r015 Nl) :: rows
  rows := (16, Formula.r016 Z) :: rows
  rows := (17, Formula.r017 V) :: rows
  rows := (18, Formula.r018 V0) :: rows
  rows := (19, Formula.r019 high t y) :: rows
  rows := (20, Formula.r020 a alpha) :: rows
  rows := (21, Formula.r021 b e) :: rows
  rows := (22, Formula.r022 ga) :: rows
  rows := (23, Formula.r023 A s q ga) :: rows
  rows := (24, Formula.r024 E) :: rows
  rows := (25, Formula.r025 M ga A half m s y) :: rows
  rows := (26, Formula.r026 C b e) :: rows
  rows := (27, Formula.r027 b C e high s a) :: rows
  rows := (28, Formula.r028 b C e Q) :: rows
  rows := (29, Formula.r029 b C e Q alpha) :: rows
  rows := (30, Formula.r030 b psi e) :: rows
  rows := (31, Formula.r031 b ah alpha Q) :: rows
  rows := (32, Formula.r032 C b e Q ah high w aj) :: rows
  rows := (33, Formula.r033 ga low) :: rows
  rows := (34, Formula.r034 low ga A H0 T w Nl Z q) :: rows
  rows := (35, Formula.r035 low ga A D ell ah cheap a b) :: rows
  rows := (36, Formula.r036 D h0 w ell ah) :: rows
  rows := (37, Formula.r037 ell h0 bh Q) :: rows
  rows := (38, Formula.r038 F0 Q pq) :: rows
  rows := (39, Formula.r039 a s alpha w b F0 pq) :: rows
  rows := (40, Formula.r040 V T F0 Q pq) :: rows
  rows := (41, Formula.r041 V0 dt q low A T bh Q F0 pq) :: rows
  rows := (42, Formula.r042 A V q F0 E T Q w pq) :: rows
  rows := (43, Formula.r043 A V F0 q Eall T s) :: rows
  rows := (44, Formula.r044 A V q M E T F0 Q w) :: rows
  rows := (45, Formula.r045 A V F0 q Eall T s a alpha w) :: rows
  rows := (46, Formula.r046 A V T F0 Q q E pq) :: rows
  rows := (47, Formula.r047 A V T F0 Q q pq) :: rows
  rows := (48, Formula.r048 V x A ds gg Z) :: rows
  rows := (49, Formula.r049 x A ds gg Z V) :: rows
  rows := (50, Formula.r050 Eall ealt) :: rows
  rows := (51, Formula.r051 ealt Eall) :: rows
  if cheap then
    rows := (52, Formula.r052 low ga a A D w alpha q) :: rows
    rows := (53, Formula.r053 T Q w E) :: rows
    rows := (54, Formula.r054 q S_mom dt low F0 E T w pq) :: rows
    rows := (55, Formula.r055 A V0 q M E dt low T b Q w) :: rows
    rows := (56, Formula.r056 A V0 q M dt E low T b Q pq w) :: rows
  if r=.noncheap then
    rows := (57, Formula.r057 Q alpha b) :: rows
  if r=.noforkcheap then
    rows := (58, Formula.r058 alpha b Q) :: rows
    rows := (59, Formula.r059 Q alpha) :: rows
    rows := (60, Formula.r060 Nl Z H0 T bh w) :: rows
    rows := (61, Formula.r061 D h0 bh w) :: rows
    rows := (62, Formula.r062 q low ga A H0 T bh w Nl Z) :: rows
    rows := (63, Formula.r063 A V T dt b F0 Q pq) :: rows
    rows := (64, Formula.r064 A V F0 q Eall T s dt b) :: rows
    rows := (65, Formula.r065 A V q F0 E T dt b Q w pq) :: rows
  if r=.smallH then
    rows := (66, Formula.r066 alpha b Q) :: rows
    rows := (67, Formula.r067 A K T a) :: rows
  if fork then
    rows := (68, Formula.r068 alpha b Q) :: rows
    rows := (69, Formula.r069 T a A K) :: rows
  rows := (70, Formula.r070 Nl c A y HB missing JB) :: rows
  rows := (71, Formula.r071 y h0 missing fork B b A) :: rows
  rows := (72, Formula.r072 s c h0 a missing q fork B b A) :: rows
  rows := (73, Formula.r073 s c y a missing fork B b) :: rows
  rows := (74, Formula.r074 jmix) :: rows
  if cheap then
    rows := (75, Formula.r075 b Q adj) :: rows
    rows := (76, Formula.r076 T b jmix a A K adj) :: rows
    rows := (77, Formula.r077 jmix adj w Q pq) :: rows
    rows := (78, Formula.r078 a Q jmix pq adj w) :: rows
  rows := (79, Formula.r079 T u_pr) :: rows
  rows := (80, Formula.r080 V0 u_pr s b x d) :: rows
  rows := (81, Formula.r081 T s qual qq_ratio A q Eall) :: rows
  if cheap then
    rows := (82, Formula.r082 T s qual qq_ratio A q w Eall) :: rows
  if fork then
    rows := (83, Formula.r083 T eta A K) :: rows
    rows := (84, Formula.r084 A K T eta) :: rows
    rows := (85, Formula.r085 a eta) :: rows
    rows := (86, Formula.r086 w n) :: rows
    rows := (87, Formula.r087 de phi) :: rows
    rows := (88, Formula.r088 Nl Zt JB T Q bridge_extra) :: rows
    rows := (89, Formula.r089 t B A ell aj Q eta missed q) :: rows
    rows := (90, Formula.r090 s t c B Q eta missed) :: rows
    rows := (91, Formula.r091 qlower) :: rows
    rows := (92, Formula.r092 qord) :: rows
    rows := (93, Formula.r093 qpaid) :: rows
    rows := (94, Formula.r094 Q qlower A pq) :: rows
    rows := (95, Formula.r095 Q qord pq) :: rows
    rows := (96, Formula.r096 Q qpaid pq) :: rows
    rows := (97, Formula.r097 once raw_floor A D m) :: rows
  if r=.center then
    rows := (98, Formula.r098 A D m c Nl H0 K) :: rows
    rows := (99, Formula.r099 D m h0 eta A) :: rows
    rows := (100, Formula.r100 s D m c a eta) :: rows
  if fork then
    rows := (101, Formula.r101 b psi e missed) :: rows
    rows := (102, Formula.r102 lh psi) :: rows
    rows := (103, Formula.r103 lj psi) :: rows
    rows := (104, Formula.r104 ah lh) :: rows
    rows := (105, Formula.r105 aj lj) :: rows
    rows := (106, Formula.r106 b lh alpha Q phi) :: rows
    rows := (107, Formula.r107 b lj jrow eta) :: rows
    rows := (108, Formula.r108 b lj jrow Q) :: rows
    rows := (109, Formula.r109 C b e Q ah w phi aj) :: rows
    rows := (110, Formula.r110 hp a lh) :: rows
    rows := (111, Formula.r111 jp B lj) :: rows
    rows := (112, Formula.r112 C hp jp) :: rows
    rows := (113, Formula.r113 a hp) :: rows
    rows := (114, Formula.r114 B jp) :: rows
    rows := (115, Formula.r115 B hp a jp eta psi) :: rows
    rows := (116, Formula.r116 B hp a jp eta psi) :: rows
    rows := (117, Formula.r117 b pf e missed) :: rows
    rows := (118, Formula.r118 e missed b pf) :: rows
    rows := (119, Formula.r119 psi pf) :: rows
    rows := (120, Formula.r120 B hp a jp pf) :: rows
    rows := (121, Formula.r121 C b e missed Q lh n lj) :: rows
    rows := (122, Formula.r122 base_pq upper_w b n lj pq) :: rows
    rows := (123, Formula.r123 base_pq upper_w w y c n phi pq) :: rows
    rows := (124, Formula.r124 M n pn) :: rows
    rows := (125, Formula.r125 R_res) :: rows
    rows := (126, Formula.r126 a s alpha w b F0 n eta lj de R_res both) :: rows
    rows := (127, Formula.r127 b C a alpha Q phi B jrow eta de n both) :: rows
    rows := (128, Formula.r128 V T F0 Q M n both phi) :: rows
    rows := (129, Formula.r129 A V q F0 E T Q w phi pq) :: rows
    rows := (130, Formula.r130 A V F0 q Eall T s phi) :: rows
    rows := (131, Formula.r131 A V q M E T F0 Q w dt phi) :: rows
    rows := (132, Formula.r132 low ga A H0 T w phi Nl Z q) :: rows
    rows := (133, Formula.r133 T Q w de E) :: rows
    rows := (134, Formula.r134 A V0 q M dt E low T b Q pq w F0 phi) :: rows
    rows := (135, Formula.r135 M A V0 q dt E low T b Q n phi pq nonflat F0 pn) :: rows
    rows := (136, Formula.r136 twice T pn) :: rows
    rows := (137, Formula.r137 M twice T F0 pn) :: rows
    rows := (138, Formula.r138 n A D m raw_floor pn) :: rows
    rows := (139, Formula.r139 n h0 eta A D m pn) :: rows
    rows := (140, Formula.r140 n c s a eta D m pn) :: rows
  if r=.center then
    for miss in [eta,Q] do
      let rj := b*jp-B*(jrow-miss)
      rows := (141, Formula.r141 rj) :: rows
      rows := (142, Formula.r142 n rj B pn pm b rb) :: rows
  if fork then
    rows := (143, Formula.r143 used E T de) :: rows
    rows := (144, Formula.r144 extra_e used T Q) :: rows
    rows := (145, Formula.r145 q S_mom dt low F0 used extra_e T both) :: rows
    rows := (146, Formula.r146 A V T F0 phi Q M n q E dt both) :: rows
    rows := (147, Formula.r147 A V T F0 phi Q M n q E dt both) :: rows
    rows := (148, Formula.r148 A V0 q dt low T B M Q n both) :: rows
    rows := (149, Formula.r149 R_act a B) :: rows
    rows := (150, Formula.r150 s b Q R_act) :: rows
    rows := (151, Formula.r151 T s R_act q Eall) :: rows
    rows := (152, Formula.r152 A O_act R_act) :: rows
    rows := (153, Formula.r153 T O_act Eall) :: rows
    rows := (154, Formula.r154 s nu_act) :: rows
    rows := (155, Formula.r155 Nl L_act) :: rows
  if fork then
    for (anchor_m,x0,whole) in [(L_act,Z,Nl),(O_act,m,1),(R_act,C,3*s)] do
      rows := (156, Formula.r156 anchor_m K T missed x0 whole) :: rows
  if fork then
    rows := (157, Formula.r157 num_j T den_j) :: rows
    rows := (158, Formula.r158 num_j q missed A den_j) :: rows
  if fork then
    for (anchor_m,diff,xi) in [(nu_act,c-1+3*s,A),(R_act,C-3*s,q),(O_act,m-1,1)] do
      let targ := T*missed*(diff+anchor_m)+xi*(missed*Eall-c*K)
      let rp := pos targ
      rows := (159, Formula.r159 K anchor_m targ) :: rows
      rows := (160, Formula.r160 rp targ) :: rows
      rows := (161, Formula.r161 T K anchor_m den_j num_j rp) :: rows
  if fork then
    for z in [1/2,1,3/2,2] do
      rows := (162, Formula.r162 j2 z T missed K q den_j) :: rows
  if fork then
    for z in [1,2,3,4] do
      rows := (163, Formula.r163 j3 missed q z den_j) :: rows
  if fork then
    rows := (164, Formula.r164 T Q w de E A j2 j3) :: rows
    rows := (165, Formula.r165 q low ga A j2 H0 T w phi Nl Z) :: rows
    rows := (166, Formula.r166 T n A xc) :: rows
    rows := (167, Formula.r167 T nonflat A xu) :: rows
    rows := (168, Formula.r168 c xc n q m D pn) :: rows
    rows := (169, Formula.r169 A c xc n q raw_floor) :: rows
    rows := (170, Formula.r170 q c xu nonflat T C s R_act Eall K) :: rows
    rows := (171, Formula.r171 A V q F0 E T Q w phi pq M xc xu) :: rows
    rows := (172, Formula.r172 A V F0 q Eall T s phi dt xc xu) :: rows
    rows := (173, Formula.r173 A V0 q M dt E low T b Q pq w F0 phi xc xu) :: rows
  if r=.center then
    rows := (174, Formula.r174 V booked T F0 Q pq) :: rows
    rows := (175, Formula.r175 V booked) :: rows
    rows := (176, Formula.r176 A V booked T F0 Q q E pq) :: rows
    rows := (177, Formula.r177 A V booked T F0 Q q pq) :: rows
  return rows.reverse

end Erdos1033.MarkedBranch

namespace Erdos1033.MarkedBranch.Example
open Lean.Grind Leaf4RawBills MarkedToLP MasterGlue

inductive Site where | H | J | L | I | Z deriving DecidableEq
open Site

def weight : Site → Rat
  | .H => 115447/270182
  | .J => 22027514385770946568233607/89225618311390000000000000
  | .L => 3232516/45613625
  | .I => 11374423534549904018276741/44612809155695000000000000
  | .Z => 552520721365395212911/89225618311390000000000000

def price : Site → Rat
  | .H => 135091/500000
  | .J => 4614771820823378515840000/22027514385770946568233607
  | .L => 364909/500000
  | .I => 334474008021862518480000/669083737326464942251573
  | .Z => 0

def edge : Site → Site → Rat
  | .H,.J | .J,.H | .H,.I | .I,.H | .J,.L | .L,.J | .L,.Z | .Z,.L => 1
  | .H,.L | .L,.H => 728175797639/1671672560000
  | .J,.Z | .Z,.J => 549271919772853266393/552520721365395212911
  | .I,.Z | .Z,.I => 10395258490833645268499454843271900582764257847/12569209392850082575611626916326210426028406102
  | .I,.I => 19429591821278536252001785250202261401277504736301/129377510743322731570158652339762294299767261581081
  | _,_ => 0

def avg (f : Site → Rat) := weight H*f H+weight J*f J+weight L*f L+weight Site.I*f Site.I+weight Z*f Z
def deg (i : Site) := avg (edge i)
def size : Rat := 115447/1000000
def mixedMass : Rat := 808129/15625000

private theorem sumWeight : weight H+weight J+weight L+weight Site.I+weight Z=1 := by decide +kernel
private theorem avgMono {f g : Site → Rat} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  have a (i : Site) : weight i*f i ≤ weight i*g i :=
    smul (h i) (by cases i <;> decide +kernel)
  have := a H; have := a J; have := a L; have := a Site.I; have := a Z; dsimp [avg]; grind only

def mean : Mean Site Rat where
  val := avg
  typical _ := True
  integrable _ := True
  affine := by
    intro f g h a b k _ _ eq
    refine ⟨trivial,?_⟩
    dsimp [avg]; rw [eq H trivial,eq J trivial,eq L trivial,eq Site.I trivial,eq Z trivial]
    have := congrArg (· * k) sumWeight
    grind only

def profile : MasterGlue.Profile Rat where
  β := 14638779/10000000
  s := size
  m := deg L
  D := deg H
  u := mixedMass
  q_m := size-mixedMass
  w := 0
  r := 0
  star := ⟨Site,mean,price,edge L,price L,(· = price)⟩
  degree := deg
  entry := edge
  aePair f := ∀ i j, f i j
  measurableCut _ := True
  capacity₀ _ := 0
  capacity₁ _ := 0

theorem positiveGraphon :
    (∀ i, 0<weight i) ∧ avg (fun _ => 1)=1 ∧ avg deg=1/2 ∧
    (∀ i j, edge i j=edge j i ∧ 0≤edge i j ∧ edge i j≤1) ∧
    ∀ i j k, 0<edge i j → 0<edge j k → 0<edge k i → deg i+deg j+deg k≤profile.β := by
  refine ⟨by intro i; cases i <;> decide +kernel,by decide +kernel,by decide +kernel,
    by intro i j; cases i <;> cases j <;> decide +kernel,?_⟩
  intro i j k; cases i <;> cases j <;> cases k <;> decide +kernel

theorem selected : Selected profile ∧ Leaf4 profile ∧ TopScore profile.β := by
  have si : StarInputs profile.star profile.m profile.c profile.s := by
    refine ⟨rfl,?_,trivial,trivial,trivial,by decide +kernel,by decide +kernel,by decide +kernel⟩
    intro i _; cases i <;> decide +kernel
  refine ⟨⟨si,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩,
    ?_,by unfold TopScore; decide +kernel⟩
  · intro eq; exact False.elim ((by decide +kernel : profile.t≠profile.D) eq)
  · intro _; decide +kernel
  · intro _ _ bad; exact (by decide +kernel : ¬0<profile.r) bad
  · intros; decide +kernel
  · constructor <;> first | (unfold MasterGlue.Interior; decide +kernel) | decide +kernel

theorem positive : PositiveMean profile :=
  fun _ _ _ _ h => avgMono (fun i => h i trivial)

abbrev Ω := Typical profile
def atSite (i : Site) : Ω := ⟨i,trivial⟩
abbrev P := state profile
def bridge (i : Ω) : Prop := i.val=J
abbrev O := observed profile (atSite H) bridge
abbrev Tμ := starTests profile positive
def marks : Bool → Mark Ω
  | false => ⟨.mixed,atSite H,atSite J,atSite L⟩
  | true => ⟨.wing,atSite H,atSite Site.I,atSite Site.I⟩

def markedMoment : Moment Bool Rat :=
  Moment.atoms [(false,⟨mixedMass,by decide +kernel⟩),(true,⟨size-mixedMass,by decide +kernel⟩)]
abbrev Tν := markedMoment.asTests
def value (f : Ω → Rat) := avg fun i => f (atSite i)
private theorem test (f : Ω → Rat) : Tμ.has f (value f) :=
  ⟨fun i => f (atSite i),trivial,rfl,fun _ => rfl⟩
private theorem massH : weight H*price H=size := by decide +kernel
private theorem massJ : weight J*price J=mixedMass := by decide +kernel
private theorem massL : weight L*price L=mixedMass := by decide +kernel
private theorem massI : weight Site.I*price Site.I=2*(size-mixedMass) := by decide +kernel

theorem paidMarginal : PaidMarginal O marks Tμ Tν := by
  intro f v h
  have eq := uniqueTest (test _) h (fun _ => rfl)
  rw [← eq]
  change mixedMass*(f (atSite H)+f (atSite J)+f (atSite L))+
    ((size-mixedMass)*(f (atSite H)+f (atSite Site.I)+f (atSite Site.I))+0) =
    weight H*(price H*f (atSite H))+weight J*(price J*f (atSite J))+
    weight L*(price L*f (atSite L))+weight Site.I*(price Site.I*f (atSite Site.I))+weight Z*(0*f (atSite Z))
  rw [← Semiring.mul_assoc, massH, ← Semiring.mul_assoc, massJ, ← Semiring.mul_assoc, massL,
    ← Semiring.mul_assoc, massI]
  grind only

noncomputable def pay := value (fun i => O.price i*(O.v P i*O.r P i))
private theorem vertex : VertexLaws P O := by
  refine ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals rintro ⟨i,⟨⟩⟩; cases i <;> first | decide +kernel |
    (intro e _; first | rfl | exact False.elim ((by decide +kernel : ¬_) e))

private theorem markLaws (i : Bool) : MarkLaws P O (marks i) := by
  cases i <;> constructor
  all_goals first | (unfold PairCap; decide +kernel) | decide +kernel |
    (dsimp only [marks]; exact ⟨by decide +kernel,rfl,by decide +kernel⟩) |
    (dsimp only [marks]; decide +kernel)

theorem graphonTests : GraphonTests P O marks Tμ Tν 0 0 0 0 pay := by
  apply selectedGraphonTests selected.1 selected.2.1 vertex markLaws paidMarginal
  · exact rename (test _) (fun _ => rfl) (by decide +kernel)
  · exact rename (test _) (fun _ => rfl) (by decide +kernel)
  · exact rename (test _) (fun _ => rfl) (by decide +kernel)
  · exact rename (test _) (fun _ => rfl) (by decide +kernel)
  · exact test _
  all_goals change markedMoment.val _=_; decide +kernel

private def isL : Site → Bool | .L => true | _ => false
private theorem decideAs (s : Prop) (d : Decidable s) (b : Bool) (h : s ↔ b=true) :
    @decide s d=b := by cases b <;> cases d <;> simp_all
private theorem bottomAt (i : Site) : bottom profile (atSite i)=isL i := by
  unfold bottom; apply decideAs; cases i <;> decide +kernel
private theorem hi : high P=true := by
  simp only [high,show P.β<3*P.t by decide +kernel,decide_true]

private theorem full {Y : Type} {τ : TestIntegral Y Rat} : NullComplement τ (fun _ => True) := by
  intro f v h; exact rename h (fun i => by simp [masked]) rfl

abbrev W := kernel profile
private theorem bottomTest (f : Ω → Rat) :
    Tμ.has (onBottom (bottom profile) f) (avg fun i => if isL i then f (atSite i) else 0) :=
  rename (test _) (fun _ => rfl) (by unfold value; simp only [onBottom,bottomAt])

theorem approaching : ApproachingProbes P O marks Tμ Tν W (bottom profile) (edge H L) 1 := by
  intro δ dpos
  refine ⟨atSite H,atSite J,edge H L,1,pay,0,0,0,0,graphonTests,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by grind only,?_,?_,?_,fun _ => True,full,?_,?_⟩
  · exact rename (bottomTest _) (fun _ => rfl) (by decide +kernel)
  · exact rename (bottomTest _) (fun _ => rfl) (by decide +kernel)
  · exact rename (test _) (fun _ => rfl) (by decide +kernel)
  · rintro ⟨i,⟨⟩⟩ _; change bottom profile (atSite i)=false → _
    intro hb; have e := (bottomAt i).symm.trans hb
    cases i <;> first | decide +kernel | contradiction
  · refine ⟨fun _ => True,full,?_⟩
    intro i _
    have base : (edge H L+1)*(marks i).kind.b+(edge H L)*(marks i).kind.Q+
        (1:Rat)*(marks i).kind.w ≤ (marks i).total
        (fun k => O.bottom k+offGap (bottom profile) (W (atSite H)) (W (atSite J)) k) := by
      cases i <;> simp only [marks,Mark.total,offGap,bottomAt,isL,ite_true,Bool.false_eq_true,ite_false]
      all_goals decide +kernel
    simp only [hi,ite_true]
    exact Std.le_trans (show _-δ ≤ _ from by grind only) base

private def mw (b : Bool) : Rat := if b then size-mixedMass else mixedMass
private def prodMoment : Moment (Bool × Bool) Rat :=
  Moment.atoms [((false,false),⟨mw false*mw false,by decide +kernel⟩),
    ((false,true),⟨mw false*mw true,by decide +kernel⟩),
    ((true,false),⟨mw true*mw false,by decide +kernel⟩),
    ((true,true),⟨mw true*mw true,by decide +kernel⟩)]
private def ix (b : Bool) : TopIx marks := ⟨b,by cases b <;> decide +kernel⟩
private theorem tie (b : Bool) : tied P O (marks b)=b := by
  unfold tied; apply decideAs; cases b <;> decide +kernel

theorem products : ProductTests P O marks Tν W := by
  let Δ := fun i : Ω => 1-W (atSite H) i
  let sTT := markedMoment.val (fun i => signedTest O P (marks i))
  let mid := prodMoment.val (fun k => if k.1 && k.2 then edge Site.I Site.I else 0)
  refine ⟨Bool × Bool,Empty,prodMoment.asTests,(Moment.atoms ([] : List (Empty × {x : Rat // 0≤x}))).asTests,
    fun k => ix k.1,fun k => ix k.2,Empty.elim,Empty.elim,Δ,sTT,0,mid,0,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,fun k => nomatch k⟩
  · rintro ⟨i,⟨⟩⟩; cases i <;> decide +kernel
  · change sTT=sTT+0; grind only
  · change prodMoment.val _=sTT; decide +kernel
  · change prodMoment.val _=2*P.a*P.a; decide +kernel
  · change prodMoment.val _=mid
    apply congrArg prodMoment.val; funext k; rcases k with ⟨a,b⟩
    cases a <;> cases b <;> simp only [ix,tie] <;> rfl
  · change prodMoment.val _=mid
    apply congrArg prodMoment.val; funext k; rcases k with ⟨a,b⟩
    cases a <;> cases b <;> simp only [ix,tie] <;> rfl
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> simp only [ix,tie] <;> decide +kernel
  · change (0 : Rat)=P.a*P.w; decide +kernel
  all_goals rfl

private def low : Rat := weight J*(P.A-price J)

/-- Region-positive control outside the forbidden strip: actual occupied H–J–L and
H–I–I triangles, nonconstant rows, positive complete vertex measure and Q,b>0.
No paid-row stationarity on the extra site Z is claimed. -/
theorem nonvacuous :
    Selected profile ∧ Leaf4 profile ∧ TopScore profile.β ∧ PositiveMean profile ∧
    GraphonTests P O marks Tμ Tν 0 0 0 0 pay ∧ PaidMarginal O marks Tμ Tν ∧
    ApproachingProbes P O marks Tμ Tν W (bottom profile) (edge H L) 1 ∧
    ProductTests P O marks Tν W ∧ UniversalRows P true (edge H L) 1 0 low ∧
    (7/100)*P.s ≤ P.b ∧ 0<P.b ∧ 0<P.Q ∧ P.w=0 := by
  refine ⟨selected.1,selected.2.1,selected.2.2,positive,graphonTests,paidMarginal,
    approaching,products,?_,by decide +kernel,by decide +kernel,by decide +kernel,rfl⟩
  unfold UniversalRows charged; rw [hi]; decide +kernel

end Erdos1033.MarkedBranch.Example

namespace Erdos1033.MarkedBranch
open Lean.Grind Leaf4RawBills MarkedToLP MainStripBandAssembler Formula
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]
variable {X I : Type} {p : State F} {o : Observables X F} {mark : I → Mark X}
  {μ : TestIntegral X F} {ν : TestIntegral I F} {n φ pq pn paid : F}

noncomputable def indicator {Y : Type} (s : Y → Prop) : Y → F := masked s (fun _ => 1)

private theorem ind_sign {Y : Type} (s : Y → Prop) (i : Y) :
    0 ≤ indicator (F := F) s i := by unfold indicator masked; split <;> grind only

private theorem positive_set {Y : Type} {τ : TestIntegral Y F} {s : Y → Prop} {u : F}
    (zero : τ.has (fun _ => 0) 0) (h : τ.has (indicator s) u) (posU : 0 < u) : ∃ i, s i := by
  apply Classical.byContradiction; intro neg
  have eq := uniqueTest h zero (fun i => by
    have k : ¬s i := fun hs => neg ⟨i,hs⟩
    simp only [indicator,masked,k,ite_false])
  grind only

def JBlind (p : State F) (o : Observables X F) (jMass : X → F) (h : X) :=
  o.deg h=p.D ∧ jMass h=0

/-- Dispatch on the measured blind set. A blind top may have price zero.
Its actual marked paid row counts at most one mixed, two wing, and one
neither slot. This derives the extra nofork guard Q ≥ α. -/
theorem measured_dispatch (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (W : X → X → F) (J : X → Prop) (jMass : X → F)
    (_contact : ∀ h, μ.has (masked J (W h)) (jMass h))
    {blind : F} (hb : μ.has (indicator (JBlind p o jMass)) blind)
    (row : ∀ h, JBlind p o jMass h → ν.has (fun i => (mark i).total (W h)) (p.D-p.c))
    (slots : ∀ h, JBlind p o jMass h → ∀ i,
      (mark i).total (W h) ≤ (if (mark i).kind=.wing then 2 else 1)) :
    ∃ ord r, StrictOrder p ord ∧ StrictRole p blind n r ∧
      (∀ ord' r', StrictOrder p ord' → StrictRole p blind n r' → ord'=ord ∧ r'=r) ∧
      (r=.noforkcheap → p.α ≤ p.Q) ∧ (ord=.high → φ=0) := by
  have zero := constT g.one (0:F)
  have bn := μ.mono zero hb (ind_sign _)
  obtain ⟨ord,r,ho,hr,uniq⟩ := twelve_way_dispatch p bn (markedAuxiliaryBounds g).1
  refine ⟨ord,r,ho,hr,uniq,?_,fun a => high_means_no_flat g (a ▸ ho)⟩
  intro eq; subst r
  obtain ⟨h,hh⟩ := positive_set zero hb hr.2
  have cap := ν.mono (row h hh) (ν.plus (ν.plus g.mixed (ν.times 2 g.wing)) g.neither)
    (fun i => by
      have s := slots h hh i
      cases e : (mark i).kind <;> simp only [e,Kind.b,Kind.Q,Kind.w,ite_true,ite_false,
        reduceCtorEq] at s ⊢ <;> grind only)
  dsimp only [State.α,State.Q] at cap ⊢; grind only

theorem closed_role_guards {r : MainRole} {blind n : F}
    (h : StrictRole p blind n r) (blindRow : r=.noforkcheap → p.α ≤ p.Q) :
    match r with
    | .noncheap => 0 ≤ r057 p.Q p.α p.b
    | .noforkcheap => 0 ≤ r058 p.α p.b p.Q ∧ 0 ≤ r059 p.Q p.α
    | .smallH => 0 ≤ r066 p.α p.b p.Q ∧ 0 ≤ r067 p.A (K p) p.T p.a
    | r => 0 ≤ r068 p.α p.b p.Q ∧ 0 ≤ r069 p.T p.a p.A (K p) ∧
        0 ≤ r097 (r == .once) (floorH p) p.A p.D p.m := by
  cases r <;> dsimp only [StrictRole] at h <;> dsimp only [r057,r058,r059,r066,r067,r068,r069,r097]
  all_goals first | (apply And.intro <;> first | exact sub_nonneg.mpr (blindRow rfl) | grind only) |
    grind only

omit [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem wing_aggregate (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {A U : F} (each : ∀ i, (mark i).kind=.wing → A*(mark i).Δ o.deg ≤ U) :
    A*pq ≤ U*p.Q :=
  ν.mono (ν.times A g.wingSpread) (ν.times U g.wing) (fun i => by
    cases e : (mark i).kind <;> simp only [Kind.Q,Semiring.one_mul,Semiring.mul_one,
      Semiring.zero_mul,Semiring.mul_zero] <;> first | exact each i e | exact Std.le_refl _)

omit [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem center_aggregate (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {A U : F} (each : ∀ i, (mark i).kind=.center → A*(mark i).Δ o.deg ≤ U) :
    A*pn ≤ U*n :=
  ν.mono (ν.times A g.centerSpread) (ν.times U g.center) (fun i => by
    cases e : (mark i).kind <;> simp only [Kind.n,Semiring.one_mul,Semiring.mul_one,
      Semiring.zero_mul,Semiring.mul_zero] <;> first | exact each i e | exact Std.le_refl _)

/-- Rows on the two individual wing sections; the three unweighted rows
require Q>0. The weighted conclusions below do not. -/
theorem wing_widths (g : GraphonTests p o mark μ ν n φ pq pn paid)
    {B JB η : F}
    (sec : ∀ i, (mark i).kind=.wing →
      p.c-p.A*o.deg (mark i).l ≤ p.N-JB+K p ∧
      o.deg (mark i).j ≤ 1-B/p.A+η/p.A ∧ o.deg (mark i).j-p.c ≤ 3*p.s-B+η) :
    let l := p.A*(p.t+p.m)-2*(p.c-p.N+JB-K p)
    let u := 2*(1-B/p.A+η/p.A)-p.t-p.m
    let v := 2*(p.c+3*p.s-B+η)-p.t-p.m
    (0<p.Q → 0 ≤ r091 l ∧ 0 ≤ r092 u ∧ 0 ≤ r093 v) ∧
      0 ≤ r094 p.Q l p.A pq ∧ 0 ≤ r095 p.Q u pq ∧ 0 ≤ r096 p.Q v pq := by
  dsimp only [r091,r092,r093,r094,r095,r096]
  have sum (i) (hi : (mark i).kind=.wing) := (show
    o.deg (mark i).j+o.deg (mark i).l=p.m+p.t from by
    have s := (g.marks i).support; rw [hi] at s; exact s.1)
  have a := wing_aggregate g (A := p.A) (U := p.A*(p.t+p.m)-2*(p.c-p.N+JB-K p))
    (fun i h => by have := (sec i h).1; have := congrArg (p.A * ·) (sum i h); dsimp [Mark.Δ]; grind only)
  have b := wing_aggregate g (A := 1) (U := 2*(1-B/p.A+η/p.A)-p.t-p.m)
    (fun i h => by have := (sec i h).2.1; have := sum i h; dsimp [Mark.Δ]; grind only)
  have c := wing_aggregate g (A := 1) (U := 2*(p.c+3*p.s-B+η)-p.t-p.m)
    (fun i h => by have := (sec i h).2.2; have := sum i h; dsimp [Mark.Δ]; grind only)
  have pos := (wingRows g).2.1
  have ap := mulNN (Std.le_of_lt g.vertex.interior.signs.1) pos
  have cancel {u : F} (q : 0<p.Q) (hu : 0 ≤ u*p.Q) : 0 ≤ u :=
    Std.not_lt.mp fun n => by have := OrderedRing.mul_lt_mul_of_pos_right n q; grind only
  exact ⟨fun q => ⟨cancel q (by grind only),cancel q (by grind only),cancel q (by grind only)⟩,
    by grind only,by grind only,by grind only⟩

theorem centered_widths (g : GraphonTests p o mark μ ν n φ pq pn paid) {h₀ η : F}
    (sec : ∀ i, (mark i).kind=.center →
      p.c-p.A*o.deg (mark i).l ≤ p.N-H₀ p+K p ∧
      o.deg (mark i).j ≤ 1-h₀+η/p.A ∧ o.deg (mark i).j-p.c ≤ 3*p.s-p.a+η) :
    0 ≤ r138 n p.A p.D p.m (floorH p) pn ∧
    0 ≤ r139 n h₀ η p.A p.D p.m pn ∧ 0 ≤ r140 n p.c p.s p.a η p.D p.m pn := by
  have sum (i) (hi : (mark i).kind=.center) :=
    (show o.deg (mark i).j+o.deg (mark i).l=p.m+p.D from by
      have s := (g.marks i).support; rw [hi] at s; exact s.2.1)
  have a := center_aggregate g (A := p.A) (U := p.A*(p.D+p.m)-2*floorH p)
    (fun i h => by have := (sec i h).1; have := congrArg (p.A * ·) (sum i h)
                   dsimp [floorH,Mark.Δ]; grind only)
  have b := center_aggregate g (A := 1) (U := 2*(1-h₀+η/p.A)-p.D-p.m)
    (fun i h => by have := (sec i h).2.1; have := sum i h; dsimp [Mark.Δ]; grind only)
  have c := center_aggregate g (A := 1) (U := 2*(p.c+3*p.s-p.a+η)-p.D-p.m)
    (fun i h => by have := (sec i h).2.2; have := sum i h; dsimp [Mark.Δ]; grind only)
  dsimp [r138,r139,r140]; grind only

theorem centered_one_cap (g : GraphonTests p o mark μ ν n φ pq pn paid) (cn : 0<n)
    {h₀ η : F}
    (sec : ∀ i, (mark i).kind=.center →
      let u := o.deg (mark i).j; let v := o.deg (mark i).l
      (p.c-p.A*u)+(p.c-p.A*v) ≤ 2*(p.N-H₀ p)+K p ∧
      u+v ≤ 2*(1-h₀)+η/p.A ∧ (u-p.c)+(v-p.c) ≤ 2*(3*p.s-p.a)+η) :
    0 ≤ r098 p.A p.D p.m p.c p.N (H₀ p) (K p) ∧
    0 ≤ r099 p.D p.m h₀ η p.A ∧ 0 ≤ r100 p.s p.D p.m p.c p.a η := by
  have existsMark : ∃ i, (mark i).kind=.center := by
    apply Classical.byContradiction; intro neg
    have eq := uniqueTest g.center g.zero (fun i => by
      have nope : (mark i).kind≠.center := fun e => neg ⟨i,e⟩
      cases e : (mark i).kind <;> first | rfl | exact False.elim (nope e))
    grind only
  obtain ⟨i,hi⟩ := existsMark
  have s := (g.marks i).support; rw [hi] at s
  have h := sec i hi; have hA := congrArg (p.A * ·) s.2.1
  dsimp [r098,r099,r100] at *; grind only

private theorem sqNN (z : F) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact mulNN h h
  · have := mulNN (show 0 ≤ -z by grind only) (show 0 ≤ -z by grind only); grind only

private theorem pair_excess (v : VertexLaws p o) {i j : X} (pair : o.price i+o.price j ≤ 1) :
    o.G p i+o.G p j ≤ 2*p.T := by
  have sg := v.interior.signs
  have half := v.interior.half
  have one (k : X) : o.G p k ≤ 2*p.T := by
    have x := priceIdentities sg.1 (show p.A+p.q=1 by dsimp [State.A]; grind only)
      (show p.A≤p.q by dsimp [State.A]; grind only) (v.price k).1 (v.price k).2
    have := mulNN (Std.le_of_lt sg.1) x.1
    have := OrderedRing.mul_le_mul_of_nonneg_right half x.2.1
    dsimp [Observables.G,State.T]; grind only
  by_cases ci : o.price i ≤ p.A
  · have eq : o.G p i=0 := by simp [Observables.G,excess,ci]
    rw [eq]; have := one j; grind only
  by_cases cj : o.price j ≤ p.A
  · have eq : o.G p j=0 := by simp [Observables.G,excess,cj]
    rw [eq]; have := one i; grind only
  have ip : 0<o.price i := by grind only
  have jp : 0<o.price j := by grind only
  have := sqNN (o.price i-o.price j)
  have := smul pair (show 0≤o.price i+o.price j by grind only)
  have := smul (show 4*(o.price i*o.price j) ≤ o.price i+o.price j by grind only) (Std.le_of_lt sg.1)
  have := congrArg (· * o.price j) (divCancel p.A ip)
  have := congrArg (· * o.price i) (divCancel p.A jp)
  have bal : p.T=1-2*p.A := by dsimp [State.T,State.A]; grind only
  simp only [Observables.G,excess,ite_eq_right ci,ite_eq_right cj,bal]
  apply Std.not_lt.mp; intro opp
  have := OrderedRing.mul_lt_mul_of_pos_right opp (OrderedRing.mul_pos ip jp); grind only

private theorem excess_measure (g : GraphonTests p o mark μ ν n φ pq pn paid) :
    μ.has (fun i => pos (o.price i-p.A)) p.Eall := by
  apply rename (μ.minus (μ.plus (μ.minus (μ.times p.A g.bottom) g.paidBottom) g.price)
    (constT g.one p.A))
  · intro i
    by_cases h : o.price i<p.A
    · rw [(g.filling i).1 h]; unfold pos; split <;> grind only
    by_cases h' : p.A<o.price i
    · rw [(g.filling i).2 h']; unfold pos; split <;> grind only
    rw [show o.price i=p.A by grind only]; unfold pos; split <;> grind only
  · dsimp [State.Eall,State.Γ,State.A]; grind only

private theorem kept_measure (g : GraphonTests p o mark μ ν n φ pq pn paid) :
    ν.has (fun i => (mark i).total (o.G p)-(p.T/p.q)*(mark i).kind.b) p.E := by
  have sg := g.vertex.interior.signs
  have h := g.excessMarginal p.Eall (rename (excess_measure g) (fun i =>
    (priceIdentities sg.1 (show p.A+p.q=1 by dsimp [State.A]; grind only)
      (show p.A≤p.q by have := g.vertex.interior.half; dsimp [State.A]; grind only)
      (g.vertex.price i).1 (g.vertex.price i).2).2.2.2.2.symm) rfl)
  exact rename (ν.minus h (ν.times (p.T/p.q) g.mixed)) (fun _ => rfl)
    (by dsimp [State.Eall,State.E]; simp only [Field.div_eq_mul_inv]; grind only)

private theorem prices_on_mark (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (pairs : PairPrices o mark) (tops : TopCheap p o mark true) (i : I) :
    let z := mark i
    let e := z.total (o.G p)-(p.T/p.q)*z.kind.b
    (z.kind=.mixed → e=0) ∧ (z.kind=.wing → e≤2*p.T) ∧
      (z.kind=.center → o.price z.i≤p.A → e≤2*p.T) ∧ (z.kind.w= (1:F) → e≤3*p.T) := by
  let z := mark i
  have pair := pairs i
  have ij := pair_excess g.vertex pair.1
  have il := pair_excess g.vertex pair.2.1
  have jl := pair_excess g.vertex pair.2.2
  have cheap0 {x : X} (hc : o.price x≤p.A) : o.G p x=0 := by simp [Observables.G,excess,hc]
  have sg := g.vertex.interior.signs
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro hm
    have s := (g.marks i).support; rw [hm] at s
    have eq := s.2.2
    have ji := pair.2.2; rw [eq] at ji
    have cj := cheap0 (show o.price (mark i).j≤p.A by dsimp [State.A]; grind only)
    have ci := cheap0 (tops i (Or.inl hm))
    have cl : o.G p (mark i).l=p.T/p.q := by
      dsimp [Observables.G]; rw [eq]; exact priceAtBottom sg.1 (by dsimp [State.A]; grind only)
        (by have := g.vertex.interior.half; dsimp [State.A]; grind only)
    simp only [Mark.total,hm,Kind.b,ci,cj,cl]; grind only
  · intro hw
    have ci := cheap0 (tops i (Or.inr ⟨rfl,hw⟩))
    simp only [Mark.total,hw,Kind.b,ci]; grind only
  · intro hc h
    simp only [Mark.total,hc,Kind.b,cheap0 h]; grind only
  · intro hw
    have no : (mark i).kind.b=(0:F) := by
      cases e : (mark i).kind <;> dsimp only [Kind.b]; try rfl
      rw [e] at hw; dsimp [Kind.w] at hw; grind only
    dsimp only [Mark.total]; rw [no]; grind only

theorem cheap_excess (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (pairs : PairPrices o mark) (tops : TopCheap p o mark true) :
    0 ≤ r053 p.T p.Q p.w p.E := by
  have bound := ν.mono (kept_measure g) (ν.plus (ν.times (2*p.T) g.wing)
    (ν.times (3*p.T) g.neither)) (fun i => by
      have h := prices_on_mark g pairs tops i
      cases e : (mark i).kind <;> dsimp only [Kind.Q,Kind.w,Kind.b]
      case mixed => have z := h.1 e; rw [e] at z; dsimp only [Kind.b] at z; grind only
      case wing => have z := h.2.1 e; rw [e] at z; dsimp only [Kind.b] at z; grind only
      all_goals have z := h.2.2.2 (by rw [e]; rfl); rw [e] at z; dsimp only [Kind.b] at z; grind only)
  dsimp [r053]; grind only

/-- `used` is the actual excess on the two pairs of wings; `second` is
the part on centered wings. Both are measured on the very same marks. -/
theorem fork_excess (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (pairs : PairPrices o mark) (tops : TopCheap p o mark true)
    (cCheap : ∀ i, (mark i).kind=.center → o.price (mark i).i≤p.A)
    {used second : F}
    (u : ν.has (fun i => if (mark i).kind=.wing ∨ (mark i).kind=.center then
      (mark i).total (o.G p) else 0) used)
    (v : ν.has (fun i => if (mark i).kind=.center then (mark i).total (o.G p) else 0) second) :
    0 ≤ r133 p.T p.Q p.w (p.w-n) p.E ∧ 0 ≤ r143 used p.E p.T (p.w-n) ∧
      0 ≤ r144 second used p.T p.Q := by
  have a := ν.mono (kept_measure g) (ν.plus u (ν.times (3*p.T) (ν.minus g.neither g.center))) (fun i => by
    have h := prices_on_mark g pairs tops i
    cases e : (mark i).kind <;> simp only [Kind.b,Kind.w,Kind.n,reduceCtorEq,true_or,
      or_true,or_self,ite_true,ite_false] <;> first |
      (have z := h.1 e; rw [e] at z; dsimp only [Kind.b] at z; grind only) | grind only |
      (have z := h.2.2.2 (by rw [e]; rfl); rw [e] at z; dsimp only [Kind.b] at z; grind only))
  have b := ν.mono u (ν.plus v (ν.times (2*p.T) g.wing)) (fun i => by
    have h := prices_on_mark g pairs tops i
    cases e : (mark i).kind <;> simp only [Kind.Q,reduceCtorEq,true_or,or_true,or_self,ite_true,ite_false]
    all_goals first | grind only | (have z := h.2.1 e; rw [e] at z; dsimp only [Kind.b] at z; grind only))
  have c := ν.mono v (ν.times (2*p.T) g.center) (fun i => by
    have h := prices_on_mark g pairs tops i
    cases e : (mark i).kind <;> simp only [Kind.n,reduceCtorEq,ite_true,ite_false]
    all_goals first | grind only |
      (have z := h.2.2.1 e (cCheap i e); rw [e] at z; dsimp only [Kind.b] at z; grind only))
  dsimp [r133,r143,r144]; grind only

theorem inherited_branch_rows (g : GraphonTests p o mark μ ν n φ pq pn paid) :
    let twice := 2*p.A*p.V+p.q*p.F*p.E-p.T*(2*p.F*(p.Q+n)-pq+p.F*(p.w-n+2*φ))
    0 ≤ r086 p.w n ∧ 0 ≤ r087 (p.w-n) φ ∧ 0 ≤ r124 p.M n pn ∧
    0 ≤ r129 p.A p.V p.q p.F p.E p.T p.Q p.w φ pq ∧
    0 ≤ r130 p.A p.V p.F p.q p.Eall p.T p.s φ ∧
    0 ≤ r131 p.A p.V p.q p.M p.E p.T p.F p.Q p.w p.k φ ∧
    0 ≤ r136 twice p.T pn ∧ 0 ≤ r137 p.M twice p.T p.F pn := by
  have h := markedAuxiliaryBounds g
  exact ⟨by dsimp [r086]; grind only,by dsimp [r087]; grind only,
    by dsimp [r124]; grind only,(halfClipRows g).1,(fullClipRows g).1,
    flatMRow g,(graphonBills g).2.1,(graphonBills g).2.2⟩

/-- On a fork, the observed anchor is the union of the top and the bridge
sets. The first two bounds count its actual triangle slots via B1a. -/
theorem anchor_measure_rows (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (S : X → Prop)
    (cheapS : ∀ i, S i → o.price i≤p.A)
    (roles : ∀ i, let z := mark i
      (z.kind=.mixed → S z.i ∧ S z.j ∧ ¬S z.l) ∧
      (z.kind=.wing → S z.i ∧ ¬S z.j ∧ ¬S z.l) ∧ (z.kind=.center → S z.i))
    {R O : F} (ord : μ.has (indicator S) O)
    (pay : μ.has (fun i => o.price i*indicator S i) R) :
    0 ≤ r149 R p.a (p.b+n) ∧ 0 ≤ r150 p.s p.b p.Q R ∧
    0 ≤ r151 p.T p.s R p.q p.Eall ∧ 0 ≤ r152 p.A O R ∧
    0 ≤ r153 p.T O p.Eall ∧ 0 ≤ r154 p.s (O-R) ∧ 0 ≤ r155 p.N (p.q*O-R) := by
  have markpay := marg _ _ pay
  have upper := ν.times 3 (ν.plus (ν.plus g.mixed g.wing) g.neither)
  have inside (i : X) : 0 ≤ (indicator S i:F) ∧ (indicator S i:F) ≤ 1 := by
    unfold indicator masked; split <;> grind only
  have caps (i : I) := roles i
  have lo := ν.mono (ν.plus (ν.plus (ν.times 2 g.mixed) g.wing) g.center) markpay (fun i => by
    obtain ⟨hb,hq,hn⟩ := caps i
    have := inside (mark i).i; have := inside (mark i).j; have := inside (mark i).l
    cases e : (mark i).kind <;> dsimp only [Kind.b,Kind.Q,Kind.n,Mark.total]
    case mixed => have ⟨a,b,c⟩ := hb e; simp [indicator,masked,a,b,c]; grind only
    case wing => have ⟨a,b,c⟩ := hq e; simp [indicator,masked,a,b,c]; grind only
    case center => have a := hn e; have id : (indicator S (mark i).i:F)=1 := by simp [indicator,masked,a]
                   grind only
    all_goals grind only)
  have hi := ν.mono markpay (ν.minus (ν.minus upper g.mixed) (ν.times 2 g.wing)) (fun i => by
    obtain ⟨hb,hq,_⟩ := caps i
    have := inside (mark i).i; have := inside (mark i).j; have := inside (mark i).l
    cases e : (mark i).kind <;> dsimp only [Kind.b,Kind.Q,Kind.w,Mark.total]
    case mixed => have ⟨a,b,c⟩ := hb e; simp [indicator,masked,a,b,c]; grind only
    case wing => have ⟨a,b,c⟩ := hq e; simp [indicator,masked,a,b,c]; grind only
    all_goals grind only)
  have sg := g.vertex.interior.signs
  have atP (i : X) := g.vertex.price i
  have ex := excess_measure g
  have al := μ.mono pay (μ.times p.A ord) (fun i => by
    unfold indicator masked; split <;> first | (next h => have := cheapS i h; grind only) | grind only)
  have od := μ.mono ex (μ.times p.T (μ.minus g.one ord)) (fun i => by
    have := atP i; by_cases h : S i
    · have := cheapS i h; simp only [indicator,masked,h,ite_true]; unfold pos; split <;> grind only
    · simp only [indicator,masked,h,ite_false]; unfold pos; split <;> dsimp [State.T,State.A] at * <;> grind only)
  have pd := μ.mono (μ.times p.q ex) (μ.times p.T (μ.minus g.price pay)) (fun i => by
    have pr := atP i
    have bound := smul pr.2 (Std.le_of_lt sg.1)
    by_cases h : S i
    · have := cheapS i h; simp only [indicator,masked,h,ite_true]; unfold pos; split <;> grind only
    · have := mulNN sg.2.2.1 pr.1
      simp only [indicator,masked,h,ite_false]; unfold pos; split <;> dsimp [State.T,State.A] at * <;> grind only)
  have nd := μ.mono (μ.minus ord pay) (μ.minus g.one g.price) (fun i => by
    have := atP i; have := g.vertex.interior.price; unfold indicator masked; split <;> grind only)
  have ld := μ.mono (μ.minus (μ.times p.q ord) pay) (μ.minus (constT g.one p.q) g.price) (fun i => by
    have := atP i; unfold indicator masked; split <;> grind only)
  dsimp only [r149,r150,r151,r152,r153,r154,r155,State.a,State.Q,State.N] at *
  grind only

/-- Weighted bottom spokes on disjoint submeasures of the same paid marginal.
The inputs are densities, local lower bounds, and their defining integrals. -/
theorem paid_spoke_rows (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (h j : X → F) {B lh lj hp jp : F}
    (cover : ∀ i, 0≤h i ∧ 0≤j i ∧ h i+j i≤o.price i)
    (floor : ∀ i, (0<h i → lh≤o.bottom i) ∧ (0<j i → lj≤o.bottom i))
    (mh : μ.has h p.a) (mj : μ.has j B)
    (ph : μ.has (fun i => h i*o.bottom i) hp) (pj : μ.has (fun i => j i*o.bottom i) jp) :
    0≤r110 hp p.a lh ∧ 0≤r111 jp B lj ∧ 0≤r112 (p.m-p.c) hp jp ∧
    0≤r113 p.a hp ∧ 0≤r114 B jp := by
  have lower {mass f l : F} (w : X → F) (wm : μ.has w mass)
      (wf : μ.has (fun i => w i*o.bottom i) f) (wn : ∀ i, 0≤w i)
      (fl : ∀ i, 0<w i → l≤o.bottom i) : l*mass≤f :=
    μ.mono (μ.times l wm) wf (fun i => by
      by_cases pos : 0<w i
      · have := smul (fl i pos) (wn i); grind only
      · have := wn i; rw [show w i=0 by grind only]; grind only)
  have up {mass f : F} (w : X → F) (wm : μ.has w mass)
      (wf : μ.has (fun i => w i*o.bottom i) f) (wn : ∀ i, 0≤w i) : f≤mass :=
    μ.mono wf wm (fun i => by have := smul (g.vertex.bottom i).2 (wn i); grind only)
  have a := lower h mh ph (fun i => (cover i).1) (fun i => (floor i).1)
  have b := lower j mj pj (fun i => (cover i).2.1) (fun i => (floor i).2)
  have c := up h mh ph (fun i => (cover i).1)
  have d := up j mj pj (fun i => (cover i).2.1)
  have e := μ.mono (μ.plus ph pj) g.paidBottom (fun i => by
    have := smul (cover i).2.2 (g.vertex.bottom i).1; grind only)
  dsimp [r110,r111,r112,r113,r114]; grind only

theorem shared_fraction {b ψ e miss : F} (posB : 0<b) (e0 : 0≤e) (m0 : 0≤miss)
    (cap : e+miss≤b*ψ) :
    let pf := (e+miss)/b
    0≤pf ∧ 0≤r117 b pf e miss ∧ 0≤r118 e miss b pf ∧ 0≤r119 ψ pf := by
  dsimp only [r117,r118,r119]
  have eq := divCancel (e+miss) posB
  refine ⟨Std.not_lt.mp (fun h => ?_),by grind only,by grind only,?_⟩
  · have := OrderedRing.mul_lt_mul_of_pos_right h posB; grind only
  · apply Std.not_lt.mp; intro h
    have lt : ψ<(e+miss)/b := by grind only
    have := OrderedRing.mul_lt_mul_of_pos_right lt posB; grind only

/-- Weighted quadratic tangents without division by zero: at l=K=0 both
physical perspective costs are zero. Valid for every nonnegative tangent. -/
theorem perspective_tangents {A q T l K₁ z : F} (ap : 0<A) (qp : 0<q)
    (lp : 0≤l) (kp : 0≤K₁) (zp : 0≤z) :
    let d := A*l+K₁; let h := T*l-K₁
    let j₂ := pos h*pos h/(q*d); let j₃ := pos (q*l*l/d-l)
    0≤r162 j₂ z T l K₁ q d ∧ 0≤r163 j₃ l q z d := by
  dsimp only [r162,r163]
  let d := A*l+K₁
  let h := T*l-K₁
  change 0 ≤ pos h*pos h/(q*d)-2*z*h+z*z*q*d ∧
    0 ≤ pos (q*l*l/d-l)+l-q*(2*z*l-z*z*d)
  have d0 : 0≤d := by have := mulNN (Std.le_of_lt ap) lp; dsimp [d]; grind only
  by_cases dp : 0<d
  · have qd := OrderedRing.mul_pos qp dp
    have hu : h≤pos h := by unfold pos; split <;> grind only
    have za := smul hu zp
    have j₂ := divCancel (pos h*pos h) qd
    have s₂ := sqNN (pos h-z*(q*d))
    have s₃ := smul (sqNN (l-z*d)) (Std.le_of_lt qp)
    have up : q*l*l/d-l≤pos (q*l*l/d-l) := by unfold pos; split <;> grind only
    have j₃ := divCancel (q*l*l) dp
    have pos3 := OrderedRing.mul_le_mul_of_nonneg_right up (Std.le_of_lt dp)
    refine ⟨?_,?_⟩
    · apply Std.not_lt.mp; intro neg
      have := OrderedRing.mul_lt_mul_of_pos_right neg qd
      have := OrderedRing.mul_le_mul_of_nonneg_right za (Std.le_of_lt qd)
      grind only
    · apply Std.not_lt.mp; intro neg
      have := OrderedRing.mul_lt_mul_of_pos_right neg dp
      grind only
  · have dz : d=0 := by grind only
    have lz : l=0 := by
      apply Std.le_antisymm _ lp; apply Std.not_lt.mp; intro v
      have := OrderedRing.mul_pos ap v; dsimp only [d] at dz; grind only
    have kz : K₁=0 := by dsimp only [d] at dz; rw [lz] at dz; grind only
    rw [dz]; dsimp only [h]; rw [lz,kz]
    simp only [Semiring.mul_zero,Semiring.zero_mul,AddCommGroup.sub_self,Field.div_eq_mul_inv,
      Semiring.add_zero]
    unfold pos; split <;> grind only

theorem jensen_primitives (T A q l K₁ target : F) :
    let d := A*l+K₁; let num := larger (T*d) (q*q*l-A*d)
    0 ≤ r157 num T d ∧ 0 ≤ r158 num q l A d ∧ 0 ≤ r160 (pos target) target := by
  dsimp only [r157,r158,r160]; unfold larger pos; split <;> split <;> grind only

/-- Fractional occupied pairs, with actual directional miss functions and
the four defining product/disintegration tests. No missing-pair sum is
assumed bounded by a scalar LP row. -/
theorem paired_spoke_rows {H J : Type} (ht : TestIntegral H F) (jt : TestIntegral J F)
    (pt : TestIntegral (H×J) F) (f : H → F) (g : J → F)
    (W : H → J → F) (dh : H → F) (dj : J → F) {a B b ψ η pf hp jp : F}
    (bp : 0<b) (bB : b≤B) (small : 2*η≤a)
    (oneH : ht.has (fun _ => 1) a) (oneJ : jt.has (fun _ => 1) B)
    (oneP : pt.has (fun _ => 1) (a*B))
    (bounds : ∀ i j, 0≤W i j ∧ W i j≤1)
    (hd : ∀ i, 0≤dh i ∧ dh i≤η) (jd : ∀ j, 0≤dj j ∧ dj j≤η)
    (_mh : ∀ i, jt.has (fun j => 1-W i j) (dh i))
    (_mj : ∀ j, ht.has (fun i => 1-W i j) (dj j))
    (fh : pt.has (fun k => f k.1) (B*hp)) (fj : pt.has (fun k => g k.2) (a*jp))
    {miss ih ij : F}
    (mp : pt.has (fun k => 1-W k.1 k.2) miss) (atH : ht.has dh miss) (atJ : jt.has dj miss)
    (wh : pt.has (fun k => W k.1 k.2*dh k.1) ih)
    (wj : pt.has (fun k => W k.1 k.2*dj k.2) ij)
    (fubH : ht.has (fun i => (B-dh i)*dh i) ih)
    (fubJ : jt.has (fun j => (a-dj j)*dj j) ij)
    (baseline : ∀ i j, ψ≤f i+g j) (pfle : pf≤ψ)
    (occupied : ∀ i j, 0<W i j → 1+ψ≤f i+g j ∧ dh i+dj j≤b*(f i+g j-1-pf)) :
    0≤r115 B hp a jp η ψ ∧ 0≤r116 B hp a jp η ψ ∧ 0≤r120 B hp a jp pf := by
  have capH := ht.mono atH (ht.times η oneH) (fun i => by have := (hd i).2; grind only)
  have capJ := jt.mono atJ (jt.times η oneJ) (fun j => by have := (jd j).2; grind only)
  have m0 := ht.mono (ht.times 0 oneH) atH (fun i => by have := (hd i).1; grind only)
  have first := pt.mono (pt.plus (pt.times ψ oneP) (pt.minus oneP mp)) (pt.plus fh fj) (fun k => by
    rcases k with ⟨i,j⟩
    have := bounds i j; have := baseline i j
    by_cases w : 0<W i j <;> first | (have := (occupied i j w).1; grind only) | grind only)
  have surplus := pt.mono (pt.minus (pt.plus wh wj) (pt.times b mp))
    (pt.times b (pt.minus (pt.minus (pt.plus fh fj) oneP) (pt.times pf oneP))) (fun k => by
    rcases k with ⟨i,j⟩
    change W i j*dh i+W i j*dj j-b*(1-W i j)≤b*(f i+g j-1-pf*1)
    have w := bounds i j
    have h := hd i; have d := jd j
    have loss := mulNN (Std.le_of_lt bp) (show 0≤1-W i j by grind only)
    by_cases posW : 0<W i j
    · have h₁ := (occupied i j posW).2
      have h₂ := smul w.2 (show 0≤dh i+dj j by grind only); grind only
    · have z : W i j=0 := by grind only
      have sum := smul (show pf≤f i+g j from Std.le_trans pfle (baseline i j)) (Std.le_of_lt bp)
      rw [z]; grind only)
  have hab := ht.mono (ht.times (B-η) atH) fubH (fun i => by
    have := smul (hd i).2 (hd i).1; grind only)
  have jab := jt.mono (jt.times (a-η) atJ) fubJ (fun j => by
    have := smul (jd j).2 (jd j).1; grind only)
  have bm := smul (show b≤B+a-2*η by grind only) (show 0≤miss by grind only)
  dsimp only [r115,r116,r120]
  refine ⟨by grind only,by grind only,?_⟩
  apply Std.not_lt.mp; intro opp
  have := OrderedRing.mul_lt_mul_of_pos_left opp bp
  grind only

theorem cheap_from_bottom_contact (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (W : X → X → F) (L : X → Prop) (lMass : X → F)
    (_contact : ∀ h, μ.has (masked L (W h)) (lMass h))
    (hitsL : ∀ h, 0<lMass h → o.price h≤p.A) (nonneg : ∀ h, 0≤lMass h)
    (expansion : ∀ h, o.deg h=p.D → ν.has (fun i => (mark i).total (W h)) (p.D-p.c))
    (slots : ∀ h, o.deg h=p.D → lMass h=0 → ∀ i,
      (mark i).total (W h)≤2*(mark i).kind.Q+(mark i).kind.w)
    (bounds : p.Q<p.α+p.b) :
    ∀ h, o.deg h=p.D → 0<lMass h ∧ o.price h≤p.A := by
  intro h top
  have hp : 0<lMass h := Std.not_le.mp (fun neg => by
    have z := Std.le_antisymm neg (nonneg h)
    have := ν.mono (expansion h top) (ν.plus (ν.times 2 g.wing) g.neither) (slots h top z)
    dsimp [State.Q,State.α] at *; grind only)
  exact ⟨hp,hitsL h hp⟩

/-- In the once branch two positive incidences force two lower floors
on a pair whose degree sum is at most D+m. Includes fractional entries. -/
theorem once_single_hit (h : p.Interior) (guard : p.A*(p.D+p.m)<2*floorH p)
    (a b c d₁ d₂ d₃ : F)
    (entries : 0≤a ∧ a≤1 ∧ 0≤b ∧ b≤1 ∧ 0≤c ∧ c≤1)
    (floor : (0<a → floorH p≤p.A*d₁) ∧ (0<b → floorH p≤p.A*d₂) ∧
      (0<c → floorH p≤p.A*d₃))
    (cap : (0<a → 0<b → d₁+d₂≤p.D+p.m) ∧ (0<a → 0<c → d₁+d₃≤p.D+p.m) ∧
      (0<b → 0<c → d₂+d₃≤p.D+p.m)) :
    Single a b c ∧ a+b+c≤1 := by
  have ban {u v : F} (xu : floorH p≤p.A*u) (xv : floorH p≤p.A*v) (pair : u+v≤p.D+p.m) : False := by
    have := smul pair (Std.le_of_lt h.signs.1); grind only
  by_cases a₀ : 0<a <;> by_cases b₀ : 0<b <;> by_cases c₀ : 0<c
  all_goals first | exact False.elim (ban (floor.1 a₀) (floor.2.1 b₀) (cap.1 a₀ b₀)) |
    exact False.elim (ban (floor.1 a₀) (floor.2.2 c₀) (cap.2.1 a₀ c₀)) |
    exact False.elim (ban (floor.2.1 b₀) (floor.2.2 c₀) (cap.2.2 b₀ c₀)) |
    (unfold Single; grind only)

private theorem product_support {u v b h s t x : F} (un : 0≤u) (vn : 0≤v)
    (bn : 0≤b) (hn : 0≤h) (sn : 0≤s) (tn : 0≤t)
    (us : b+s*x≤u) (vt : h+t*x≤v) :
    b*h+(b*t+h*s)*x≤u*v := by
  have a := smul us hn; have c := smul vt bn
  by_cases xp : 0≤x
  · have := mulNN sn xp; have := mulNN tn xp
    have := mulNN (show 0≤u-b by grind only) (show 0≤v-h by grind only); grind only
  · have sx := mulNN sn (show 0≤-x by grind only)
    have tx := mulNN tn (show 0≤-x by grind only)
    by_cases ub : u≤b
    · by_cases vh : v≤h
      · have := mulNN (show 0≤b-u by grind only) (show 0≤h-v by grind only); grind only
      · have := smul (show h≤v by grind only) un
        have := mulNN bn tx; grind only
    · have := smul (show b≤u by grind only) vn
      have := mulNN hn sx; grind only

/-- In the nonconstant arm the harmonic lower bound has an affine
support at K/l. The remainder is a square, so the support is global. -/
private theorem reciprocal_support {A q l K₁ r B : F} (ap : 0<A) (rn : 0≤r)
    (dp : 0<A*l+K₁) (be : q*q/(A+r)-A≤B) :
    (q*q*l-A*(A*l+K₁))+(q*q*l/(A*l+K₁))*(K₁-l*r) ≤ (A*l+K₁)*B := by
  let d := A*l+K₁
  have ar : 0<A+r := by grind only
  have c₁ := divCancel (q*q) ar
  have c₂ := divCancel (q*q*l) dp
  have hyp := OrderedRing.mul_le_mul_of_nonneg_right be (Std.le_of_lt ar)
  have dw : 0<d*d := OrderedRing.mul_pos dp dp
  have hb := OrderedRing.mul_le_mul_of_nonneg_right hyp (Std.le_of_lt dw)
  have s := mulNN (sqNN q) (sqNN (K₁-l*r))
  apply Std.not_lt.mp; intro fail
  have contra := OrderedRing.mul_lt_mul_of_pos_right fail (OrderedRing.mul_pos ar dp)
  have eq := congrArg (· * ((A+r)*(K₁-l*r))) c₂
  have eq' := congrArg (· * (d*d)) c₁
  dsimp only [d] at *; grind only

/-- Coupled Jensen bound from a single missed-family measure. `cost` is
the integrated B(r)I term (after Fubini). The argument integrates one
affine support for the product, rather than multiplying two unrelated
average bounds. It also covers l=0 and K=0. -/
theorem coupled_jensen {Y : Type} (ν : TestIntegral Y F) (r B I : Y → F)
    {A q T l K₁ S offset ξ c E rbar cost : F} (ap : 0<A) (tp : 0≤T)
    (ln : 0≤l) (kn : 0≤K₁) (sn : 0≤S) (xn : 0≤ξ) (cn : 0≤c)
    (one : ν.has (fun _ => 1) l) (rv : ν.has r rbar) (kcap : rbar≤K₁)
    (observed : ν.has (fun i => B i*I i) cost) (acap : cost≤K₁*S)
    (sections : ∀ i, 0≤r i ∧ 0≤I i ∧ T≤B i ∧ q*q/(A+r i)-A≤B i ∧
      T*offset+ξ*(E-c*r i)≤T*I i) :
    let d := A*l+K₁; let num := larger (T*d) (q*q*l-A*d)
    let target := T*l*offset+ξ*(l*E-c*K₁)
    0≤r161 T K₁ S d num (pos target) := by
  let d := A*l+K₁; let target := T*l*offset+ξ*(l*E-c*K₁)
  have dn : 0≤d := by have := mulNN (Std.le_of_lt ap) ln; dsimp [d]; grind only
  have td := mulNN tp dn; have ks := mulNN kn sn; have tk := mulNN tp ks
  have lhs := mulNN tk dn; have xc := mulNN xn cn
  have goal0 : 0≤T*K₁*S*d := by grind only
  change 0 ≤ T*K₁*S*d-larger (T*d) (q*q*l-A*d)*pos target
  by_cases tpos : 0≤target
  · rw [show pos target=target by simp [pos,tpos]]
    by_cases lpos : 0<l
    · have dp : 0<d := by have := OrderedRing.mul_pos ap lpos; dsimp [d]; grind only
      have budget := smul acap tp
      have upper := smul budget dn
      let n := larger (T*d) (q*q*l-A*d)
      have num0 : 0≤n := by dsimp [n,larger]; split <;> grind only
      have tang : ∃ s : F, 0≤s ∧ ∀ i, n+s*(K₁-l*r i)≤d*B i := by
        by_cases arm : T*d≤q*q*l-A*d
        · have rd : 0≤q*q*l/d := Std.not_lt.mp (fun h => by
            have := OrderedRing.mul_lt_mul_of_pos_right h dp
            have := divCancel (q*q*l) dp; have := mulNN (sqNN q) ln; grind only)
          refine ⟨q*q*l/d,rd,?_⟩
          intro i; simp only [n,larger,arm,ite_true]
          exact reciprocal_support ap (sections i).1 dp (sections i).2.2.2.1
        · refine ⟨0,Std.le_refl _,?_⟩
          intro i; have := smul (sections i).2.2.1 dn
          simp only [n,larger,arm,ite_false]; grind only
      obtain ⟨s,s0,hb⟩ := tang
      let slope := n*(ξ*c)+target*s
      have slope0 : 0≤slope := by have := mulNN num0 xc; have := mulNN tpos s0; dsimp [slope]; grind only
      have integ := ν.mono (ν.plus (ν.times (n*target) one)
        (ν.times slope (ν.minus (ν.times K₁ one) (ν.times l rv))))
        (ν.times (d*l*T) observed) (fun i => by
          obtain ⟨_,ib,bi,_,inc⟩ := sections i
          have ui := mulNN dn (Std.le_trans tp bi); have vi := mulNN ln (mulNN tp ib)
          have h := smul inc ln
          have lt : target+ξ*c*(K₁-l*r i)≤l*(T*I i) := by dsimp [target]; grind only
          have z := product_support ui vi num0 tpos s0 xc (hb i) lt
          dsimp only [slope]; grind only)
      have saved := smul (smul kcap ln) slope0
      apply Std.not_lt.mp; intro bad
      have opp : T*K₁*S*d < n*target := by dsimp [n]; grind only
      have := OrderedRing.mul_lt_mul_of_pos_right opp lpos
      have := smul upper ln; grind only
    · have z : l=0 := by grind only
      have paid := mulNN xc kn
      have zero : target=0 := by dsimp [target] at tpos ⊢; rw [z] at tpos ⊢; grind only
      rw [zero]; grind only
  · simp only [pos,tpos,ite_false]; grind only

/-- Fubini with the same uncovered-slot family; a raw row and the price
improvement are local in the selected maximum-price slot. The linear
cost belongs to the whole anchor, not separately to each row. -/
theorem missed_anchor_rows {Y : Type} (ν : TestIntegral Y F) (I r : Y → F)
    {l T K₁ S x₀ total ξ c E ir rr : F}
    (tn : 0≤T) (xn : 0≤ξ) (cn : 0≤c)
    (one : ν.has (fun _ => 1) l) (ri : ν.has I ir) (rr' : ν.has r rr)
    (kcap : rr≤K₁) (acap : T*ir≤K₁*S)
    (ordinary : ∀ i, S+x₀-total≤I i)
    (price : ∀ i, T*(x₀-total+S)+ξ*(E-c*r i)≤T*I i) :
    0≤r156 S K₁ T l x₀ total ∧
    0≤r159 K₁ S (T*l*(x₀-total+S)+ξ*(l*E-c*K₁)) ∧
    0≤r170 ξ c rr l T x₀ (total/3) S E K₁ := by
  have raw := ν.mono (ν.times (S+x₀-total) one) ri
    (fun i => by have := ordinary i; grind only)
  have paid := ν.mono (ν.plus (ν.times (T*(x₀-total+S)) one)
    (ν.times ξ (ν.minus (ν.times E one) (ν.times c rr')))) (ν.times T ri)
    (fun i => by have := price i; grind only)
  have plain := smul raw tn; have rat := smul kcap (mulNN xn cn)
  have div := divCancel total (show 0<(3:F) by grind only)
  dsimp [r156,r159,r170]; grind only

private theorem rate_bounds (v : VertexLaws p o) (i : X) (cA : p.A*o.deg i≤p.c)
    (cp : o.price i*o.deg i≤p.c) :
    p.A*o.r p i≤p.T ∧ p.q*o.deg i-p.c≤p.c*o.r p i := by
  have sg := v.interior.signs
  have facts := priceIdentities sg.1 (show p.A+p.q=1 by dsimp [State.A]; grind only)
    (show p.A≤p.q by have := v.interior.half; dsimp [State.A]; grind only) (v.price i).1 (v.price i).2
  have qg := mulNN (Std.le_of_lt sg.2.1) facts.2.1
  refine ⟨by dsimp [Observables.r,State.T]; grind only,?_⟩
  have rate' {a : F} (ap : 0<a) (ac : a*o.deg i≤p.c) : p.q*o.deg i-p.c≤p.c*(p.q/a-1) := by
    have eq := divCancel p.q ap
    have qt : 0≤p.q/a := Std.not_lt.mp (fun h => by
      have := OrderedRing.mul_lt_mul_of_pos_right h ap; grind only)
    have ord := smul ac qt; have := congrArg (· * o.deg i) eq; grind only
  unfold Observables.r rate
  split
  · exact rate' sg.1 cA
  · next hi => exact rate' (by grind only) cp

/-- Choose either largest-price centered wing (ties are harmless).
The input bounds on a vertex are its ordinary row and neighbor-price
cap; the integrals define xc and xu, not their LP inequalities. -/
theorem least_ratio_rows (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (choice : I → X) {xc xu : F}
    (pick : ∀ i, (mark i).kind=.center → choice i=(mark i).j ∨ choice i=(mark i).l)
    (_slot : ∀ i, let z := mark i; choice i=z.i ∨ choice i=z.j ∨ choice i=z.l)
    (_isMax : ∀ i, let z := mark i; let cp := clippedPrice p o
      cp z.i≤cp (choice i) ∧ cp z.j≤cp (choice i) ∧ cp z.l≤cp (choice i))
    (raw : ∀ i, p.A*o.deg i≤p.c ∧ o.price i*o.deg i≤p.c)
    (floor : ∀ i, (mark i).kind=.center → floorH p≤p.A*o.deg (mark i).l)
    (mc : ν.has (fun i => (mark i).kind.n*o.r p (choice i)) xc)
    (mu : ν.has (fun i => ((mark i).kind.w-(mark i).kind.n-(mark i).kind.φ)*o.r p (choice i)) xu) :
    0≤r166 p.T n p.A xc ∧ 0≤r167 p.T (p.w-n-φ) p.A xu ∧
    0≤r168 p.c xc n p.q p.m p.D pn ∧ 0≤r169 p.A p.c xc n p.q (floorH p) := by
  have sg := g.vertex.interior.signs
  have h (i : I) := rate_bounds g.vertex (choice i) (raw _).1 (raw _).2
  have a := ν.mono (ν.times p.A mc) (ν.times p.T g.center) (fun i => by
    have z := (h i).1; cases (mark i).kind <;> dsimp only [Kind.n] <;> grind only)
  have b := ν.mono (ν.times p.A mu) (ν.times p.T (ν.minus (ν.minus g.neither g.center) g.flat)) (fun i => by
    have z := (h i).1; cases (mark i).kind <;> dsimp only [Kind.n,Kind.w,Kind.φ] <;> grind only)
  have floor' (i : I) (ci : (mark i).kind=.center) :
      p.q*o.deg (mark i).l-p.c≤p.c*o.r p (choice i) := by
    have z := (h i).2; have sup := (g.marks i).support; rw [ci] at sup
    have ge : o.deg (mark i).l≤o.deg (choice i) := by
      rcases pick i ci with e|e <;> rw [e] <;> first | exact sup.2.2.1 | exact Std.le_refl _
    have := smul ge (Std.le_of_lt sg.2.1); grind only
  have c := ν.mono (ν.minus (ν.times (p.q*(p.m+p.D)-2*p.c) g.center) (ν.times p.q g.centerSpread))
      (ν.times (2*p.c) mc) (fun i => by
    cases e : (mark i).kind <;> dsimp only [Kind.n]
    case center =>
      have h := floor' i e; have s := (g.marks i).support; rw [e] at s
      have z := congrArg (p.q * ·) s.2.1; dsimp only [Mark.Δ]; grind only
    all_goals grind only)
  have d := ν.mono (ν.times (p.q*floorH p-p.A*p.c) g.center) (ν.times (p.A*p.c) mc) (fun i => by
    cases e : (mark i).kind <;> dsimp only [Kind.n]
    case center =>
      have cap := smul (floor' i e) (Std.le_of_lt sg.1)
      have bot := smul (floor i e) (Std.le_of_lt sg.2.1); grind only
    all_goals grind only)
  dsimp only [r166,r167,r168,r169]; grind only

theorem strict_dispatch_real (p : State Real1033) {blind n : Real1033} (hb : 0≤blind) (hn : 0≤n) :
    ∃ o r, StrictOrder p o ∧ StrictRole p blind n r ∧
      ∀ o' r', StrictOrder p o' → StrictRole p blind n r' → o'=o ∧ r'=r :=
  twelve_way_dispatch p hb hn

theorem strict_dispatch_rat (p : State Rat) {blind n : Rat} (hb : 0≤blind) (hn : 0≤n) :
    ∃ o r, StrictOrder p o ∧ StrictRole p blind n r ∧
      ∀ o' r', StrictOrder p o' → StrictRole p blind n r' → o'=o ∧ r'=r :=
  twelve_way_dispatch p hb hn

theorem neither_exists (g : GraphonTests p o mark μ ν n φ pq pn paid) (hp : 0<p.w) :
    ∃ i, (mark i).kind.w=(1:F) := by
  apply Classical.byContradiction; intro no
  have zero := uniqueTest g.neither g.zero (fun i => by
    cases e : (mark i).kind <;> first | rfl | exact False.elim (no ⟨i,by rw [e]; rfl⟩))
  grind only

private theorem triangle_misses {Y : Type} (μ : TestIntegral Y F)
    (f d : Y → F) (H J : Y → Prop) {hits total sent h j : F}
    (disj : ∀ i, H i → ¬J i)
    (density : ∀ i, 0≤d i) (upper : ∀ i, f i≤3)
    (ht : ∀ i, H i → f i≤1) (jt : ∀ i, J i → f i≤hits)
    (all : μ.has d total) (part : μ.has (fun i => d i*f i) sent)
    (top : μ.has (fun i => d i*indicator H i) h) (bridge : μ.has (fun i => d i*indicator J i) j) :
    2*h+(3-hits)*j≤3*total-sent :=
  μ.mono (μ.plus (μ.times 2 top) (μ.times (3-hits) bridge)) (μ.minus (μ.times 3 all) part) (fun i => by
    by_cases hi : H i
    · have ji := disj i hi; have := smul (ht i hi) (density i)
      simp only [indicator,masked,hi,ji,ite_true,ite_false]; grind only
    by_cases ji : J i
    · have := smul (jt i ji) (density i); simp only [indicator,masked,hi,ji,ite_true,ite_false]; grind only
    · have := smul (upper i) (density i); simp only [indicator,masked,hi,ji,ite_false]; grind only)

/-- Positive-w support with four distinct ordinary densities. Measures of
the anchor sets are raw integrals; local section and packing bounds are
specified before looking at any three-slot triangle. -/
theorem support_window_rows (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (wpos : 0<p.w) (W : X → X → F) {hits B h₀ HB JB : F} (hmax : hits≤3)
    (H J : X → Prop) (disj : ∀ i, H i → ¬J i)
    (unit : ∀ x y, W x y≤1)
    (localH : ∀ i, (mark i).kind.w=(1:F) → ∀ x, H x → (mark i).total (W x)≤1)
    (localJ : ∀ i, (mark i).kind.w=(1:F) → ∀ x, J x → (mark i).total (W x)≤hits)
    (ord : ∀ k, μ.has (fun i => W i k) (o.deg k))
    (pay : ∀ k, μ.has (fun i => o.price i*W i k) (o.deg k-p.c))
    {oh oj rh rj : F} (mh : μ.has (indicator H) oh) (mj : μ.has (indicator J) oj)
    (ph : μ.has (fun i => o.price i*indicator H i) rh)
    (pj : μ.has (fun i => o.price i*indicator J i) rj)
    (reserveH : HB≤p.q*oh-rh ∧ h₀≤oh ∧ h₀-p.a≤oh-rh ∧ p.a≤rh)
    (reserveJ : JB≤p.q*oj-rj ∧ B/p.A≤oj ∧ (p.q*B)/p.A≤oj-rj ∧ B≤rj) :
    0≤r070 p.N p.c p.A p.β HB (3-hits) JB ∧
    0≤r071 p.β h₀ (3-hits) true B p.b p.A ∧
    0≤r072 p.s p.c h₀ p.a (3-hits) p.q true B p.b p.A ∧
    0≤r073 p.s p.c p.β p.a (3-hits) true B p.b := by
  obtain ⟨k,wk⟩ := neither_exists g wpos
  let z := mark k
  let f := fun i => z.total (W i)
  have tight := (g.marks k).tight
  have om : μ.has f p.β := rename (μ.plus (μ.plus (ord z.i) (ord z.j)) (ord z.l))
    (fun _ => rfl) tight
  have pm : μ.has (fun i => o.price i*f i) (p.β-3*p.c) :=
    rename (μ.plus (μ.plus (pay z.i) (pay z.j)) (pay z.l))
      (fun i => by dsimp [f,Mark.total]; grind only)
      (by dsimp only [Mark.total] at tight; dsimp only [z]; grind only)
  have up (i : X) : f i≤3 := by
    have := unit i z.i; have := unit i z.j; have := unit i z.l; dsimp [f,Mark.total]; grind only
  have res (s : F) (hi : ∀ i, o.price i≤s) :
      2*(s*oh-rh)+(3-hits)*(s*oj-rj)≤3*(s-3*p.s)-(s*p.β-(p.β-3*p.c)) := by
    apply triangle_misses μ f (fun i => s-o.price i) H J disj (fun i => by have := hi i; grind only)
      up (localH k wk) (localJ k wk) (μ.minus (constT g.one s) g.price)
    · exact rename (μ.minus (μ.times s om) pm) (fun _ => by grind only) rfl
    · exact rename (μ.minus (μ.times s mh) ph) (fun _ => by grind only) rfl
    · exact rename (μ.minus (μ.times s mj) pj) (fun _ => by grind only) rfl
  have ll := res p.q (fun i => (g.vertex.price i).2)
  have ow := res 1 (fun i => Std.le_trans (g.vertex.price i).2 (Std.le_of_lt g.vertex.interior.price))
  have oo := triangle_misses μ f (fun _ => 1) H J disj (fun _ => by grind only) up
    (localH k wk) (localJ k wk) g.one (rename om (fun _ => by grind only) rfl)
    (rename mh (fun _ => by grind only) rfl) (rename mj (fun _ => by grind only) rfl)
  have pp := triangle_misses μ f o.price H J disj (fun i => (g.vertex.price i).1) up
    (localH k wk) (localJ k wk) g.price pm ph pj
  have non : 0≤3-hits := by grind only
  have := smul reserveJ.1 non; have := smul reserveJ.2.1 non
  have := smul reserveJ.2.2.1 non; have := smul reserveJ.2.2.2 non
  dsimp only [r070,r071,r072,r073,State.N,State.A]
  simp only [Field.div_eq_mul_inv] at *; dsimp only [State.A] at *; grind only

private theorem price_facts (v : VertexLaws p o) (i : X) :
    0≤o.r p i ∧ 0≤o.G p i ∧ p.A*o.r p i+p.q*o.G p i=p.T ∧
      o.price i*o.r p i≤p.q-o.price i :=
  let z := priceIdentities v.interior.signs.1 (show p.A+p.q=1 by dsimp [State.A]; grind only)
    (show p.A≤p.q by have := v.interior.half; dsimp [State.A]; grind only) (v.price i).1 (v.price i).2
  ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩

private theorem paid_le_V (g : GraphonTests p o mark μ ν n φ pq pn paid) : paid≤p.V := by
  have raw := μ.minus (μ.times p.D (μ.minus (constT g.one p.q) g.price))
    (μ.minus (μ.times p.q g.degree) g.paidDegree)
  have ht := μ.minus (μ.times p.q g.top) g.paidTop
  have test : μ.has (fun i => (p.q-o.price i)*o.v p i) p.V :=
    rename (μ.minus raw (μ.times p.k ht)) (fun _ => by dsimp [Observables.v]; grind only)
      (by dsimp [State.V,State.V₀,State.D,State.N,State.Z,State.A,State.β]; grind only)
  exact μ.mono g.reducedPrice test (fun i => by
    have := smul (price_facts g.vertex i).2.2.2 (reducedRange g.vertex i).1; grind only)

private theorem pair_rate (v : VertexLaws p o) {i j : X} (pair : o.price i+o.price j≤1) :
    2*p.T≤o.r p i+o.r p j := by
  have a := (price_facts v i).2.2.1; have b := (price_facts v j).2.2.1
  have eq := pair_excess v pair
  have z := smul eq (Std.le_of_lt v.interior.signs.2.1)
  apply Std.not_lt.mp; intro neg
  have := OrderedRing.mul_lt_mul_of_pos_left neg v.interior.signs.1
  dsimp only [State.A] at *; grind only

private theorem wing_book {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (hw : z.kind=.wing) (pair : o.price z.j+o.price z.l≤1) :
    let c := z.total (fun i => o.v p i*o.r p i); let G := z.total (o.G p)
    p.T*(p.F-z.Δ o.deg)≤c ∧
    2*p.T*p.F-p.T*z.Δ o.deg≤2*p.A*c+p.q*p.F*G ∧
    2*p.T*p.F-p.T*z.Δ o.deg≤2*p.A*c+p.q*p.F*(2*p.T) := by
  let u := p.t-o.deg z.j; let l := p.t-o.deg z.l; let w := z.Δ o.deg
  have sup := s.support; rw [hw] at sup
  have un : 0≤u := by dsimp [u]; grind only
  have le : u≤l := by dsimp [u,l]; grind only
  have wid : l-u=w := by dsimp [u,l,w,Mark.Δ]; grind only
  have sum : u+l=p.F := by dsimp [u,l,State.F]; grind only
  have j := price_facts v z.j; have k := price_facts v z.l; have i := price_facts v z.i
  have sg := v.interior.signs
  have rj := OrderedRing.mul_le_mul_of_nonneg_right (reducedRange v z.j).2.2 j.1
  have rl := OrderedRing.mul_le_mul_of_nonneg_right (reducedRange v z.l).2.2 k.1
  have ri := mulNN (reducedRange v z.i).1 i.1
  let cost := z.total (fun i => o.v p i*o.r p i)
  have floor : u*o.r p z.j+l*o.r p z.l≤cost := by dsimp [u,l,cost,Mark.total]; grind only
  have roots := smul (pair_rate v pair) un
  have diff := smul le k.1
  have twice : 2*u=p.F-w := by grind only
  have t := congrArg (p.T * ·) twice
  have gc := smul floor (show 0≤2*p.A by grind only)
  have qg := mulNN (Std.le_of_lt sg.2.1) j.2.1
  have ak := mulNN (Std.le_of_lt sg.1) k.1
  have qw := smul (show p.q*o.G p z.l≤p.T by grind only) (show 0≤w by grind only)
  have gw := mulNN qg (show 0≤w by grind only)
  have ju := congrArg ((2*u)*·) j.2.2.1; have kl := congrArg ((2*l)*·) k.2.2.1
  have sumt := congrArg ((2*p.T)*·) sum
  have dwj := congrArg ((p.q*o.G p z.j)*·) (show p.F=2*u+w by grind only)
  have dwk := congrArg ((p.q*o.G p z.l)*·) (show p.F=2*l-w by grind only)
  have spare : 2*p.T*p.F-p.T*w≤2*p.A*cost+p.q*p.F*(o.G p z.j+o.G p z.l) := by grind only
  have qf := mulNN (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.1)
  have ext := mulNN qf i.2.1
  have cap := smul (pair_excess v pair) qf
  change p.T*(p.F-w)≤cost ∧ _ ∧ _
  refine ⟨by grind only,?_,?_⟩
  · change _≤2*p.A*cost+p.q*p.F*z.total (o.G p)
    dsimp only [Mark.total]; grind only
  · change _≤2*p.A*cost+p.q*p.F*(2*p.T); grind only

/-- Every booked payment is debited on centered or flat marks; none is
debited on a wing. `rate` needs a local centered lower bound; the numerical
box algorithm that supplies such a rate is a separate assertion. -/
theorem booked_rows (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    {rate : F} (center : ∀ i, (mark i).kind=.center →
      rate≤(mark i).total (fun j => o.v p j*o.r p j)) :
    let bk := n*rate+3*p.T*p.F*φ
    0≤r174 p.V bk p.T p.F p.Q pq ∧ 0≤r175 p.V bk ∧
    0≤r176 p.A p.V bk p.T p.F p.Q p.q p.E pq ∧
    0≤r177 p.A p.V bk p.T p.F p.Q p.q pq := by
  let cost := fun i => o.v p i*o.r p i
  let book := fun i => rate*(mark i).kind.n+3*p.T*p.F*(mark i).kind.φ
  let e := fun i => (mark i).total (o.G p)-(p.T/p.q)*(mark i).kind.b
  have sg := g.vertex.interior.signs
  have nn (i : X) := mulNN (reducedRange g.vertex i).1 (price_facts g.vertex i).1
  have qf := mulNN (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.1)
  have bk := ν.plus (ν.times rate g.center) (ν.times (3*p.T*p.F) g.flat)
  have rem := ν.minus g.reducedMarginal bk
  have base (i : I) : book i≤(mark i).total cost := by
    let z := mark i
    have ci := nn z.i; have cj := nn z.j; have cl := nn z.l
    dsimp only [book]; cases h : (mark i).kind <;> dsimp only [Kind.n,Kind.φ]
    case center => have := center i h; dsimp only [cost]; grind only
    case flat =>
      have flats := (flatTrianglePayment g.vertex (g.marks i) h).1
      have fi := smul flats.1 (price_facts g.vertex z.i).1
      have fj := smul flats.2.1 (price_facts g.vertex z.j).1
      have fl := smul flats.2.2 (price_facts g.vertex z.l).1
      have u := pair_rate g.vertex (pairs i).1; have v := pair_rate g.vertex (pairs i).2.1
      have w := pair_rate g.vertex (pairs i).2.2
      have t := smul (show 3*p.T≤o.r p z.i+o.r p z.j+o.r p z.l by dsimp only [z]; grind only)
        (Std.le_of_lt sg.2.2.2.1)
      dsimp only [Mark.total,cost,z] at *; grind only
    all_goals dsimp only [Mark.total,cost,z] at *; grind only
  have e0 (i : I) : 0≤e i := by
    let z := mark i
    have a := (price_facts g.vertex z.i).2.1; have b := (price_facts g.vertex z.j).2.1
    have c := (price_facts g.vertex z.l).2.1
    dsimp only [e,Mark.total]; cases h : (mark i).kind <;> dsimp only [Kind.b]
    case mixed =>
      have s := (g.marks i).support; rw [h] at s
      have eq : o.G p z.l=p.T/p.q := by
        dsimp only [z,Observables.G]; rw [s.2.2]; exact priceAtBottom sg.1 (by dsimp [State.A]; grind only)
          (by have := g.vertex.interior.half; dsimp [State.A]; grind only)
      dsimp only [z] at *; grind only
    all_goals dsimp only [z] at *; grind only
  have point (i : I) : let z := mark i; let k := (z.kind.Q:F)
      let r := z.total cost-book i
      p.T*(p.F*k-k*z.Δ o.deg)≤r ∧
      2*p.T*p.F*k-p.T*(k*z.Δ o.deg)≤2*p.A*r+p.q*p.F*e i ∧
      2*p.T*p.F*k-p.T*(k*z.Δ o.deg)≤2*p.A*r+p.q*p.F*(2*p.T*k) := by
    have b := base i
    by_cases hw : (mark i).kind=.wing
    · have h := wing_book g.vertex (g.marks i) hw (pairs i).2.2
      dsimp only [book,e,cost]; rw [hw]; dsimp only [Kind.Q,Kind.b,Kind.n,Kind.φ]; grind only
    · have z : ((mark i).kind.Q:F)=0 := by cases h : (mark i).kind <;> first | rfl | contradiction
      have scaled := smul b (show 0≤2*p.A by grind only)
      have ex := mulNN qf (e0 i); dsimp only; rw [z]; grind only
  have a := ν.mono (ν.times p.T (ν.minus (ν.times p.F g.wing) g.wingSpread)) rem (fun i => (point i).1)
  have z := ν.mono bk g.reducedMarginal base
  have left := ν.minus (ν.times (2*p.T*p.F) g.wing) (ν.times p.T g.wingSpread)
  have right := ν.times (2*p.A) rem
  have c := ν.mono left (ν.plus right (ν.times (p.q*p.F) (kept_measure g))) (fun i => (point i).2.1)
  have d := ν.mono left (ν.plus right (ν.times (p.q*p.F) (ν.times (2*p.T) g.wing))) (fun i => (point i).2.2)
  have v := paid_le_V g; have v' := smul v (show 0≤2*p.A by grind only)
  dsimp only [r174,r175,r176,r177]; grind only

private theorem limit_le {a b : F} (h : ∀ δ : F, 0<δ → a≤b+δ) : a≤b := by
  apply Std.not_lt.mp; intro neg
  have z := divCancel (a-b) (show (0:F)<2 by grind only)
  have := h ((a-b)/2) (by grind only); grind only

/-- No completeness of F is used: the two essential infima and the probe
values come with approximants. Local bridge and top spoke budgets pass to
the infima. Ties in the lower floors are permitted. -/
theorem spoke_infima {H J : Type} (f : H → F) (g : J → F)
    {ψ lh lj ah aj b α Q φ jrow η : F} (bp : 0<b)
    (floors : (∀ i, lh≤f i) ∧ (∀ j, lj≤g j))
    (sharp : ∀ δ : F, 0<δ → (∃ i, f i≤lh+δ) ∧ (∃ j, g j≤lj+δ))
    (probe : ∀ δ : F, 0<δ → ∃ i j, f i≤ah+δ ∧ g j≤aj+δ)
    (partners : (∀ i, ∃ j, 1+ψ≤f i+g j) ∧ (∀ j, ∃ i, 1+ψ≤f i+g j))
    (box : (∀ i, f i≤1) ∧ (∀ j, g j≤1))
    (topRow : ∀ i, α-Q+φ≤b*f i)
    (bridgeRow : ∀ j, jrow-η≤b*g j ∧ jrow-Q≤b*g j) :
    0≤r102 lh ψ ∧ 0≤r103 lj ψ ∧ 0≤r104 ah lh ∧ 0≤r105 aj lj ∧
    0≤r106 b lh α Q φ ∧ 0≤r107 b lj jrow η ∧ 0≤r108 b lj jrow Q := by
  have ih : ψ≤lh := limit_le (fun δ hp => by
    obtain ⟨i,hi⟩ := (sharp δ hp).1; obtain ⟨j,hj⟩ := partners.1 i; have := box.2 j; grind only)
  have ij : ψ≤lj := limit_le (fun δ hp => by
    obtain ⟨j,hj⟩ := (sharp δ hp).2; obtain ⟨i,hi⟩ := partners.2 j; have := box.1 i; grind only)
  have ph : lh≤ah := limit_le (fun δ hp => by obtain ⟨i,j,k,_⟩ := probe δ hp; have := floors.1 i; grind only)
  have pj : lj≤aj := limit_le (fun δ hp => by obtain ⟨i,j,_,k⟩ := probe δ hp; have := floors.2 j; grind only)
  have approx {Y : Type} {v : Y → F} {l a : F}
      (near : ∀ δ : F, 0<δ → ∃ i, v i≤l+δ) (row : ∀ i, a≤b*v i) : a≤b*l :=
    limit_le (fun δ hp => by
      have e := divCancel δ bp
      have pos : 0<δ/b := Std.not_le.mp (fun h => by
        have := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt bp); grind only)
      obtain ⟨i,z⟩ := near (δ/b) pos; have := row i
      have := smul z (Std.le_of_lt bp); grind only)
  have h := approx (fun δ hp => (sharp δ hp).1) topRow
  have j := approx (fun δ hp => (sharp δ hp).2) (fun i => (bridgeRow i).1)
  have k := approx (fun δ hp => (sharp δ hp).2) (fun i => (bridgeRow i).2)
  dsimp only [r102,r103,r104,r105,r106,r107,r108]; grind only

theorem booked_spokes (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) {lh lj ψ missed : F}
    (mix : ∀ i, (mark i).kind=.mixed → 1+ψ≤o.bottom (mark i).i+o.bottom (mark i).j)
    (wing : ∀ i, (mark i).kind=.wing → lh≤o.bottom (mark i).i)
    (center : ∀ i, (mark i).kind=.center → lj≤o.bottom (mark i).i)
    (gap : p.e+missed≤p.b*ψ) :
    0≤r121 (p.m-p.c) p.b p.e missed p.Q lh n lj := by
  have meas := marg o.bottom _ g.paidBottom
  have paid := ν.mono (ν.plus (ν.plus (ν.times (1+ψ) g.mixed) (ν.times lh g.wing))
    (ν.times lj g.center)) meas (fun i => by
      have a := (g.vertex.bottom (mark i).i).1; have b := (g.vertex.bottom (mark i).j).1
      have c := (g.vertex.bottom (mark i).l).1
      cases z : (mark i).kind <;> dsimp only [Kind.b,Kind.Q,Kind.n,Mark.total]
      case mixed => have := mix i z; grind only
      case wing => have := wing i z; grind only
      case center => have := center i z; grind only
      all_goals grind only)
  dsimp only [r121]; grind only

/-- Only the measured, occupied gap is compared with the missed-family
count. Finite-error probes allow a limit over any ordered field. -/
theorem uncovered_spoke_gap {Y : Type} (ν : TestIntegral Y F)
    (miss : Y → F) {b ψ e m : F} (bp : 0≤b) (mm : ν.has miss m)
    (near : ∀ δ : F, 0<δ → ∃ gap : Y → F, ∃ f : F, f≤ψ+δ ∧
      ν.has gap (b*f-e) ∧ ∀ i, miss i≤gap i) : 0≤r101 b ψ e m := by
  have h : m+e≤b*ψ := by
    by_cases hz : b=0
    · obtain ⟨gap,u,_,h,le⟩ := near 1 (by grind only)
      have := ν.mono mm h le; rw [hz] at *; grind only
    · have bpos : 0<b := by grind only
      apply limit_le; intro δ dpos
      have e' := divCancel δ bpos
      have dp : 0<δ/b := Std.not_le.mp (fun k => by
        have := OrderedRing.mul_le_mul_of_nonneg_right k bp; grind only)
      obtain ⟨gap,u,hu,h,le⟩ := near (δ/b) dp
      have := ν.mono mm h le; have := smul hu bp; grind only
  dsimp only [r101]; grind only

/-- Concave price envelope on the nonmixed measure. The three incoming
quantities are the actual largest-slot excess and its two opposing slots.
In cheap models the last slot is absent on wings and costs at most qT on
neither triangles. The support line for u/(A+u) is proved, not assumed. -/
theorem largest_price_jensen {Y : Type} (μ : TestIntegral Y F) (u g₁ g₂ g₃ w : Y → F)
    {a q T s b up Eall Erem ww : F} (ap : 0<a) (mass : 0<s-b)
    (one : μ.has (fun _ => 1) (s-b)) (mean : μ.has u ((s-b)*up)) (mw : μ.has w ww)
    (ex : μ.has (fun i => g₁ i+g₂ i+g₃ i) Erem) (mix : Erem+T*b=q*Eall)
    (cost : ∀ i, 0≤u i ∧ u i≤T ∧ g₁ i≤T-a*u i ∧
      g₂ i≤q*q*u i/(a+u i) ∧ g₃ i≤q*q*u i/(a+u i)) :
    0≤r079 T up ∧ 0≤r081 T s ((s-b)*up) (q*q/(a+up)) a q Eall ∧
    ((∀ i, g₃ i≤q*T*w i) → 0≤r082 T s ((s-b)*up) (q*q/(a+up)) a q ww Eall) := by
  have l := μ.mono (μ.times 0 one) mean (fun i => by have := (cost i).1; grind only)
  have h := μ.mono mean (μ.times T one) (fun i => by have := (cost i).2.1; grind only)
  have upn : 0≤up := Std.not_lt.mp fun n => by have := OrderedRing.mul_lt_mul_of_pos_left n mass; grind only
  have upto : up≤T := Std.not_lt.mp fun n => by have := OrderedRing.mul_lt_mul_of_pos_left n mass; grind only
  let d := a+up; let ratio := q*q/d
  let slope := a*q*q/(d*d)
  have dp : 0<d := by dsimp [d]; grind only
  have tangent (i : Y) : q*q*u i/(a+u i)≤ratio*up+slope*(u i-up) := by
    have ui := (cost i).1; have de : 0<a+u i := by grind only
    have ce := divCancel (q*q*u i) de; have ce' := divCancel (q*q) dp
    have ce'' := divCancel (a*q*q) (OrderedRing.mul_pos dp dp)
    have v := mulNN (mulNN (Std.le_of_lt ap) (sqNN q)) (sqNN (u i-up))
    apply Std.not_lt.mp; intro fail
    have z := OrderedRing.mul_lt_mul_of_pos_right fail (OrderedRing.mul_pos de (OrderedRing.mul_pos dp dp))
    have e₁ := congrArg (· *(d*d)) ce
    have e₂ := congrArg (· *(up*(a+u i)*d)) ce'
    have e₃ := congrArg (· *((u i-up)*(a+u i))) ce''
    dsimp only [d,ratio,slope] at *; grind only
  have bound := μ.plus (μ.times (ratio*up-slope*up) one) (μ.times slope mean)
  have top := μ.minus (μ.times T one) (μ.times a mean)
  have all := μ.mono ex (μ.plus top (μ.times 2 bound)) (fun i => by
    have := cost i; have := tangent i; grind only)
  refine ⟨by dsimp only [r079]; grind only,by dsimp only [r081]; dsimp only [ratio,d] at *; grind only,?_⟩
  intro cheap
  have ch := μ.mono ex (μ.plus (μ.plus top bound) (μ.times (q*T) mw)) (fun i => by
    have := cost i; have := tangent i; have := cheap i; grind only)
  dsimp only [r082]; dsimp only [ratio,d] at *; grind only

theorem largest_price_moment (g : GraphonTests p o mark μ ν n φ pq pn paid)
    (marg : PaidMarginal o mark μ ν) (u : I → F) {up actual : F}
    (measured : ν.has u ((p.s-p.b)*up))
    (_mixed : ∀ i, (mark i).kind=.mixed → u i=0)
    (minRate : ∀ i, let z := mark i
      u i≤o.r p z.i ∧ u i≤o.r p z.j ∧ u i≤o.r p z.l)
    (test : μ.has (fun i => o.price i*((p.D-o.deg i)*o.r p i)) actual) :
    0≤r080 p.V₀ up p.s p.b p.x p.d := by
  let cost := fun i => (p.D-o.deg i)*o.r p i
  have raw : μ.has (fun i => (p.q-o.price i)*(p.D-o.deg i)) p.V₀ :=
    rename (μ.minus (μ.times p.D (μ.minus (constT g.one p.q) g.price))
      (μ.minus (μ.times p.q g.degree) g.paidDegree)) (fun _ => by grind only)
      (by dsimp [State.V₀,State.D,State.N,State.β]; grind only)
  have budget := μ.mono test raw (fun i => by
    have := smul (price_facts g.vertex i).2.2.2 (show 0≤p.D-o.deg i by have := (g.vertex.degree i).2; grind only)
    grind only)
  have pay := ν.mono (ν.times (3*p.x+p.d) measured) (marg cost _ test) (fun i => by
    let z := mark i
    have atSlot (k : X) (h : u i≤o.r p k) := smul h (show 0≤p.D-o.deg k by have := (g.vertex.degree k).2; grind only)
    have h := minRate i; have a := atSlot z.i h.1; have b := atSlot z.j h.2.1; have c := atSlot z.l h.2.2
    have e := congrArg (u i * ·) (g.marks i).tight
    dsimp only [cost,Mark.total,z,State.D,State.β] at *; grind only)
  dsimp only [r080]; grind only

/-- In both repeated R141 rows the same paid bridge floor is used. R125
adds only the off-anchor remainder, which is nonnegative by disjointness. -/
theorem residual_spokes {b B C hp jp lj jrow η Q : F} (bn : 0≤b) (bB : 0≤B)
    (disj : hp+jp≤C) (floor : B*lj≤jp)
    (hη : jrow-η≤b*lj) (hQ : jrow-Q≤b*lj) :
    0≤r125 (b*(C-hp)-B*(jrow-η)) ∧
      0≤r141 (b*jp-B*(jrow-η)) ∧ 0≤r141 (b*jp-B*(jrow-Q)) := by
  have h := smul floor bn; have i := smul hη bB; have j := smul hQ bB; have k := smul disj bn
  dsimp only [r125,r141]; grind only

/-- Exact cancellation in the joint expansion. The inputs describe three
disjoint accounts (top, bridge, and the rest) and the separate five blocks
of the signed wing incidence. No single combined spread ceiling is input. -/
theorem joint_incidence {a b B C hp jp α Q φ jrow η n de pq pn : F}
    {mp mm np nm hTop hBridge hBottom hSquare hUnc : F}
    (top : mp+mm≤b*hp-a*(α-Q+φ)) (bridge : np+nm≤b*jp-B*(jrow-η))
    (split : pq+pn=hTop+hBridge+hBottom+hSquare+hUnc)
    (t : hTop≤mm-mp+η*n) (j : hBridge≤η*Q+nm-np)
    (l : hBottom≤b*(C-hp-jp)) (square : hSquare≤2*mp+2*np+2*Q*n)
    (unc : hUnc≤3*de*(Q+n)) :
    0≤r127 b C a α Q φ B jrow η de n (pq+pn) := by
  dsimp only [r127]; grind only

/-- Mixed-root rows: `db`, `dh`, `mp`, `mm` are missing incidences on
distinct product marginals. The top and bridge expansions retain the
bridge self-incidence `jj` (J need not be independent here). -/
theorem mixed_root_rows {a b Q w F₀ α t m c hits T A K₁ pq : F}
    {dh db mp mm hp jp jj adj other : F}
    (ap : 0<a) (bn : 0≤b) (qn : 0≤Q) (tn : 0≤T) (qa : Q≤a)
    (defs : F₀=t-m)
    (non : 0≤mp ∧ 0≤mm) (disj : hp+jp≤m-c)
    (top : a*(α-Q)+dh+db+mp+mm≤b*hp)
    (bridge : b*(t-c-a-hits*w)+dh+db-jj-adj-other≤b*jp)
    (selfCap : jj≤2*dh) (jointCap : adj≤db ∧ other≤db) :
    let mix := b*(a+hits*w-F₀)-a*(α-Q)
    0≤r074 mix ∧
      ((∃ (Y : Type) (μ : TestIntegral Y F) (W : Y → F),
        μ.has (fun _ => 1) (b*Q) ∧ μ.has W adj ∧ ∀ i, W i≤1) → (T*a-A*K₁)*adj≤T*b*mp →
        (∃ square : F, a*square≤2*Q*mp ∧
         pq≤mm-mp+adj+b*(m-c-hp-jp)+square+3*w*Q) →
        0≤r075 b Q adj ∧ 0≤r076 T b mix a A K₁ adj ∧
        0≤r077 mix adj w Q pq ∧ 0≤r078 a Q mix pq adj w) := by
  have an := Std.le_of_lt ap
  have spent := smul disj bn
  let mix := b*(a+hits*w-F₀)-a*(α-Q)
  have key : mp+mm+b*(m-c-hp-jp)≤mix := by dsimp [mix]; rw [defs]; grind only
  have mix0 : 0≤mix := by grind only
  refine ⟨mix0,?_⟩
  intro measured raw sq
  obtain ⟨Y,μ,W,one,meas,unit⟩ := measured
  have adjCap := μ.mono meas one unit
  obtain ⟨square,sc,spread⟩ := sq
  have mult := smul (show mp≤mix by grind only) (mulNN tn bn)
  have qx := mulNN qn mix0
  have ax := mulNN an mix0
  have sqCap := smul qa (show 0≤2*mp by grind only)
  have all := smul spread an
  have k := smul key an
  -- The LP has Q>0. If the top mass vanished the square cap would
  -- impose no restriction at all, so the positive-mass guard is needed.
  change 0≤r075 b Q adj ∧ 0≤r076 T b mix a A K₁ adj ∧
    0≤r077 mix adj w Q pq ∧ 0≤r078 a Q mix pq adj w
  dsimp only [r075,r076,r077,r078]
  refine ⟨by grind only,by grind only,?_,by grind only⟩
  apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_left neg ap; grind only

theorem dictionary (p : State F) :
    let y := (1:F)+1/2-p.d; let ys := ((1:F)+1/2)*p.s-p.d*p.s
    (p.β=y ∧ p.D=1/2+p.x ∧ p.t=1/2+p.g-p.x ∧ p.m=1/2-p.d-p.g) ∧
    (p.c=1/2-ys ∧ p.m-p.c=ys-p.d-p.g ∧ p.α=p.x+ys-p.s) ∧
    (p.F=p.d+2*p.g-p.x ∧ p.M=p.d+p.g+p.x ∧ p.k=2*p.x-p.g) ∧
    (p.Z=p.q/2-ys-p.A*p.x ∧ p.N=p.q-3*p.s ∧ p.V₀=p.N*p.x-p.d*p.s ∧ p.V=p.V₀-p.k*p.Z) ∧
    (p.Γ=p.c-p.q*p.m ∧ p.Eall=3*p.s-p.A+p.Γ ∧ p.E=p.Eall-p.T*(p.b/p.q)) := by
  dsimp only [State.β,State.D,State.t,State.m,State.c,State.α,State.F,State.M,State.k,
    State.Z,State.A,State.N,State.V₀,State.V,State.Γ,State.Eall,State.E]
  simp only [Field.div_eq_mul_inv]; grind only
end Erdos1033.MarkedBranch

namespace Erdos1033.MarkedBranch.Example
open Lean.Grind Leaf4RawBills MarkedToLP MainStripBandAssembler Site

theorem measuredR008 : 0≤K P ∧ P.e≤P.b ∧ (7/100)*P.s≤P.b := by
  apply selectedMarkedR008 selected.1 selected.2.1 selected.2.2 graphonTests paidMarginal
    _ _ (atSite J) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => True) full
  · rintro ⟨i,⟨⟩⟩ _ hi
    have e := (bottomAt i).symm.trans hi
    cases i <;> first | rfl | contradiction
  · exact ⟨rename (test _) (fun _ => rfl) (by decide +kernel),
      rename (test _) (fun _ => rfl) (by decide +kernel)⟩
  · rintro ⟨i,⟨⟩⟩ _; cases i <;> decide +kernel
  · rintro ⟨i,⟨⟩⟩ _; cases i <;> decide +kernel
  · intro i; cases i <;> simp only [marks,bottomAt,isL] <;> decide +kernel
  · exact ⟨_,test _⟩

theorem high_once_control :
    let mJ := fun i : Ω => weight J*W i (atSite J)
    (∀ i, Tμ.has (masked bridge (W i)) (mJ i)) ∧
    Tμ.has (indicator (JBlind P O mJ)) 0 ∧ StrictOrder P .high ∧ StrictRole P 0 0 .once := by
  intro mJ
  have hit (i : Site) : ¬JBlind P O mJ (atSite i) := by
    cases i <;> unfold JBlind <;> dsimp only [mJ] <;> decide +kernel
  refine ⟨?_,?_,by dsimp [StrictOrder]; decide +kernel,by dsimp [StrictRole]; decide +kernel⟩
  · intro i
    change Tμ.has _ (weight J*W i (atSite J))
    apply rename (test _) (fun _ => rfl)
    change avg (fun j => masked bridge (W i) (atSite j))=_
    simp only [avg,masked,bridge,atSite,reduceCtorEq,ite_false]
    grind only
  · apply rename (test _) (fun _ => rfl)
    unfold value avg
    simp only [indicator,masked,hit,ite_false]; grind only

end Erdos1033.MarkedBranch.Example
