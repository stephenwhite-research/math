import Erdos1033.Leaf4MiddleShortRemainder

/-! The finite slot marginals and the two budget identities below are specialized
from `Leaf4MiddleShortAll41`. Keeping the bridge's missed-top payment on both sides
gives the mixed incidence bill without assuming bridge independence. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 60000

noncomputable section
namespace Erdos1033.Band0MixedBudget

open Classical Lean.Grind FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT
open StepKKTToLeaf4MiddleShort StepKKTToLeaf4MiddleShort.StepKKTMiddleShortContext
open Leaf4MiddleShortRemainder
open Leaf4RawBills (Moment)

private abbrev M (X : Type) := Moment X R
private abbrev V (k : Nat) := Fin k

private def point {X : Type} (x : X) : M X where
  val f := f x
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h x

private def plus {X : Type} (u v : M X) : M X where
  val f := u.val f+v.val f
  add f g := by rw [u.add,v.add]; grind only
  scale a f := by rw [u.scale,v.scale]; grind only
  mono h := OrderedAdd.add_le_add (u.mono h) (v.mono h)

private def average {X : Type} (x y : X) : M X where
  val f := (f x+f y)/2
  add _ _ := by grind only
  scale _ _ := by grind only
  mono h := by have := h x; have := h y; grind only

private def bindM {X Y : Type} (m : M X) (k : X → M Y) : M Y where
  val f := m.val (fun i => (k i).val f)
  add f g := by simp only [Moment.add]
  scale a f := by simp only [Moment.scale]
  mono h := m.mono fun i => (k i).mono h

private def onSet {X : Type} (u : M X) (p : X → Prop) : M X where
  val f := u.val (fun i => if p i then f i else 0)
  add f g := by rw [← u.add]; congr 1; funext i; split <;> grind only
  scale a f := by rw [← u.scale]; congr 1; funext i; split <;> grind only
  mono h := u.mono fun i => by split <;> grind only

private def on {X : Type} (m : M X) (P : X → Prop) : Prop :=
  ∀ {f g : X → R}, (∀ x, P x → f x≤g x) → m.val f≤m.val g

private theorem monoEq {X : Type} {m : M X} {P : X → Prop} (h : on m P)
    {f g : X → R} (e : ∀ x, P x → f x=g x) : m.val f=m.val g :=
  Std.le_antisymm (h fun i a => Std.le_of_eq (e i a)) (h fun i a => Std.le_of_eq (e i a).symm)

private theorem linSum {X : Type} (m : M X) {n : Nat} (f : Fin n → X → R) :
    m.val (fun x => fsum (fun i => f i x))=fsum (fun i => m.val (f i)) := by
  unfold fsum
  generalize List.finRange n=l
  induction l with
  | nil => change m.val (fun _ => 0)=0; rw [m.constVal,Semiring.zero_mul]
  | cons i l ih =>
    change m.val (fun x => f i x+_)=m.val (f i)+_
    rw [m.add,ih]

private theorem mSwap {k : Nat} (a b : M (V k)) (f : V k → V k → R) :
    a.val (fun x => b.val (f x))=b.val (fun y => a.val (fun x => f x y)) := by
  let δ (v i : V k) : R := if v=i then 1 else 0
  have basis (m : M (V k)) (g : V k → R) :
      m.val g=fsum (fun i => m.val (δ i)*g i) := by
    calc
      _ = m.val (fun x => fsum (fun i => g i*δ i x)) := by
        apply congrArg m.val; funext x
        calc
          _ = fsum (fun i => if x=i then g x else 0) := (fsum_indicator x (g x)).symm
          _ = _ := by
            apply fsum_congr; intro i; by_cases h : x=i
            · subst i; simp only [δ,ite_true,Semiring.mul_one]
            · simp only [δ,h,Ne.symm h,ite_false,Semiring.mul_zero]
      _ = _ := by rw [linSum]; apply fsum_congr; intro i; rw [m.scale,CommSemiring.mul_comm]
  rw [show (fun x => b.val (f x))=(fun x => fsum (fun i => b.val (δ i)*f x i)) from
      funext fun x => basis b (f x),linSum]
  simp only [Moment.scale]
  exact (basis b _).symm

private theorem bound {X : Type} (m : M X) {P : X → Prop} (s : on m P)
    {f : X → R} {c : R} (h : ∀ i, P i → f i≤c) : m.val f≤c*m.mass := by
  simpa only [m.constVal] using s h

variable {K : Nat} (C : StepKKTMiddleShortContext K)

private abbrev supp := SupportIndexedMarkLawsAndMoments.PosSupp C.w
private abbrev sm := SupportIndexedMarkLawsAndMoments.posSuppMoment C.w

private def grp (P : Triple K → Prop) := onSet (sm C) (fun z => P z.val)
private theorem grpOn (P : Triple K → Prop) : on (grp C P) (fun z => P z.val) := by
  intro f g h
  change (sm C).val (fun z => if P z.val then f z else 0)≤(sm C).val (fun z => if P z.val then g z else 0)
  apply (sm C).mono; intro z
  by_cases a : P z.val <;> simp only [a,ite_true,ite_false,Std.le_refl] <;> exact h z a

private theorem raw (f : Triple K → R) : (sm C).val (fun z => f z.val)=tripleIntegral C.wt f :=
  (SupportIndexedMarkLawsAndMoments.posSuppIntegral_lift C.wt_nonneg f).1

private theorem massGrp (P : Triple K → Prop) :
    (grp C P).mass=tripleIntegral C.wt (C.indT P) := raw C (C.indT P)

private def rot (P : V K → Prop) (z : Triple K) : Triple K :=
  if P z.1 then z else if P z.2.1 then (z.2.1,z.2.2,z.1) else (z.2.2,z.1,z.2.1)

private theorem rotated (P : V K → Prop) (z : supp C) :
    let r := rot P z.val
    (∀ f : V K → R, slots z.val f = f r.1+f r.2.1+f r.2.2) ∧
      Occupied C.W r ∧ C.d r.1+C.d r.2.1+C.d r.2.2=C.β := by
  obtain ⟨⟨x,y,z⟩,h⟩ := z
  have o := C.wt_pos_occ h; have s := C.wt_pos_sum h
  dsimp only [slots] at s
  dsimp only [rot]; split
  · exact ⟨fun _ => rfl,o,s⟩
  · split
    · exact ⟨fun _ => by dsimp only [slots]; grind only,⟨o.2.1,o.2.2,o.1⟩,by grind only⟩
    · exact ⟨fun _ => by dsimp only [slots]; grind only,⟨o.2.2,o.1,o.2.1⟩,by grind only⟩

private theorem rootProp (P : V K → Prop) (z : Triple K) (h : P z.1 ∨ P z.2.1 ∨ P z.2.2) :
    P (rot P z).1 := by unfold rot; split <;> first | assumption | (split <;> grind only)

private def side (high : Bool) (x y : V K) : M (V K) :=
  if C.d x=C.d y then average x y
  else if C.d y<C.d x then point (if high then x else y) else point (if high then y else x)

private def pair (cen high : Bool) : M (V K) :=
  bindM (grp C (if cen then C.isW_cen else C.isQ)) fun z =>
    let r := rot (if cen then C.isB else C.isH) z.val
    side C high r.2.1 r.2.2

private def root (P : Triple K → Prop) (p : V K → Prop) : M (V K) :=
  bindM (grp C P) fun z => point (rot p z.val).1
private abbrev H := plus (root C C.isU C.isH) (root C C.isQ C.isH)
private abbrev B := root C C.isU C.isB
private abbrev L := root C C.isU C.isL
private abbrev J := plus (B C) (root C C.isW_cen C.isB)
private def debris (P : Triple K → Prop) : M (V K) :=
  bindM (grp C P) fun z => plus (plus (point z.val.1) (point z.val.2.1)) (point z.val.2.2)

private theorem sideProps (x y : V K) (f : V K → R) :
    (side C true x y).val f+(side C false x y).val f=f x+f y ∧
    (side C true x y).val C.d-(side C false x y).val C.d=absR (C.d x-C.d y) := by
  unfold side; split
  · dsimp only [average]; unfold absR; split <;> grind only
  · split <;> dsimp only [point,ite_true,Bool.false_eq_true,ite_false] <;> unfold absR <;> split <;> grind only

private theorem sideOne (h : Bool) (x y : V K) : (side C h x y).val (fun _ => 1)=1 := by
  unfold side; split <;> first | (change (1+1:R)/2=1; grind only) | (split <;> rfl)

private theorem pairMass (s h : Bool) : (pair C s h).mass=if s then C.w_c else C.Q := by
  unfold Moment.mass pair bindM
  simp only [sideOne]
  cases s <;> exact massGrp C _

private theorem rootMass (P : Triple K → Prop) (p : V K → Prop) :
    (root C P p).mass=tripleIntegral C.wt (C.indT P) := massGrp C P

private theorem dMass (P : Triple K → Prop) :
    (debris C P).mass=3*tripleIntegral C.wt (C.indT P) := by
  change (grp C P).val (fun _ => 1+1+1)=_
  rw [Moment.constVal,massGrp]; grind only

private theorem rootOn (P : Triple K → Prop) (p : V K → Prop)
    (s : ∀ z : supp C, P z.val → p z.val.1 ∨ p z.val.2.1 ∨ p z.val.2.2) :
    on (root C P p) p := fun h => grpOn C P fun z hz => h _ (rootProp p z.val (s z hz))

private theorem uHas (z : supp C) (m : C.isU z.val) :
    (C.isH z.val.1 ∨ C.isH z.val.2.1 ∨ C.isH z.val.2.2) ∧
    (C.isB z.val.1 ∨ C.isB z.val.2.1 ∨ C.isB z.val.2.2) := by
  rcases C.isU_slots z.property m with ⟨_,⟨a,b⟩|⟨a,b⟩⟩|⟨_,⟨a,b⟩|⟨a,b⟩⟩|⟨_,⟨a,b⟩|⟨a,b⟩⟩ <;> grind only

private theorem hOn : on (H C) C.isH := fun e => OrderedAdd.add_le_add
  (rootOn C _ _ (fun z h => (uHas C z h).1) e) (rootOn C _ _ (fun _ h => h.2) e)
private theorem bOn : on (B C) C.isB := rootOn C _ _ fun z h => (uHas C z h).2
private theorem jOn : on (J C) C.isB := fun e => OrderedAdd.add_le_add
  (bOn C e) (rootOn C _ _ (fun _ h => h.2) e)

private theorem hMass : (H C).mass=C.a := by change (root C _ _).mass+(root C _ _).mass=_; rw [rootMass,rootMass]; rfl
private theorem jMass : (J C).mass=C.b+C.w_c := by change (root C _ _).mass+(root C _ _).mass=_; rw [rootMass,rootMass]; rfl
private theorem mixedSplit (z : supp C) (h : C.isU z.val) (f : V K → R) :
    slots z.val f=f (rot C.isH z.val).1+f (rot C.isB z.val).1+f (rot C.isL z.val).1 := by
  have hb {x} (a : C.isH x) : ¬C.isB x := fun b => by
    have := b.1; have := C.t_lt_D; change C.d x=C.D at a; grind only
  have hl {x} (a : C.isH x) : ¬C.isL x := by
    have := C.t_lt_D; have := C.m_lt_t; unfold isL isH at *; grind only
  have bl {x} (a : C.isB x) : ¬C.isL x := by
    have := a.1; have := C.m_lt_t; unfold isL; grind only
  have bh {x} (a : C.isB x) : ¬C.isH x := fun b => hb b a
  have lh {x} (a : C.isL x) : ¬C.isH x := fun b => hl b a
  have lb {x} (a : C.isL x) : ¬C.isB x := fun b => bl b a
  rcases C.isU_slots z.property h with ⟨l,⟨t,b⟩|⟨b,t⟩⟩|⟨l,⟨t,b⟩|⟨b,t⟩⟩|⟨l,⟨t,b⟩|⟨b,t⟩⟩
  all_goals simp only [rot,slots,l,t,b,lb l,lh l,hb t,hl t,bl b,bh b,ite_true,ite_false] <;> grind only

private abbrev U := pair C false true
private abbrev Vq := pair C false false
private abbrev N := debris C C.isW
private abbrev P (f : V K → R) := mean C.μ (fun i => C.p i*f i)

private theorem qSplit (f : V K → R) : P C f=
    (H C).val f+(B C).val f+(L C).val f+(U C).val f+(Vq C).val f+(N C).val f := by
  rw [show P C f=tripleIntegral C.wt (fun τ => slots τ f) from C.pi_integral f,← raw]
  dsimp only [H,B,L,U,Vq,N,plus,root,pair,bindM,debris,point,grp,onSet,ite_false,Bool.false_eq_true]
  simp only [← Moment.add]
  apply congrArg (sm C).val; funext z
  by_cases u : C.isU z.val
  · have nq : ¬C.isQ z.val := fun a => a.1 u
    have nw : ¬C.isW z.val := fun a => a.1 u
    simp only [u,nq,nw,ite_true,ite_false]
    have := mixedSplit C z u f; grind only
  · by_cases q : C.isQ z.val
    · have nw : ¬C.isW z.val := fun a => a.2 q
      simp only [u,q,nw,ite_true,ite_false]
      have a := (rotated C C.isH z).1 f
      have b := (sideProps C (rot C.isH z.val).2.1 (rot C.isH z.val).2.2 f).1
      grind only
    · have w : C.isW z.val := ⟨u,q⟩
      simp only [u,q,w,ite_true,ite_false,slots]; grind only

private def filt (p : V K → Prop) (f : V K → R) (x : V K) := if p x then f x else 0

private theorem hPaid (f : V K → R) : (H C).val f=P C (filt C.isH f) := by
  rw [show P C _=tripleIntegral C.wt _ from C.pi_integral _,← raw]
  dsimp only [H,root,grp,bindM,onSet,plus,point]
  rw [← Moment.add]; apply congrArg (sm C).val; funext z
  by_cases u : C.isU z.val
  · have nq : ¬C.isQ z.val := fun a => a.1 u
    have t := rootProp _ _ (uHas C z u).1
    have b := rootProp _ _ (uHas C z u).2
    have l := rootProp _ _ u
    have nb : ¬C.isH (rot C.isB z.val).1 := by
      have := b.1; have := C.t_lt_D; unfold isH; grind only
    have nl : ¬C.isH (rot C.isL z.val).1 := by
      have := C.m_lt_t; have := C.t_lt_D; change C.d _=C.m at l; unfold isH; grind only
    rw [mixedSplit C z u]
    simp only [u,nq,ite_true,ite_false,filt,t,nb,nl]; grind only
  · by_cases q : C.isQ z.val
    · rcases C.isQ_slots z.property q with ⟨t,a,b,_⟩|⟨t,a,b,_⟩|⟨t,a,b,_⟩
      all_goals simp only [u,q,ite_false,ite_true,slots,rot,t,a,b,filt]; grind only
    · have h : ¬(C.isH z.val.1 ∨ C.isH z.val.2.1 ∨ C.isH z.val.2.2) := fun h => q ⟨u,h⟩
      have x : ¬C.isH z.val.1 := fun e => h (.inl e)
      have y : ¬C.isH z.val.2.1 := fun e => h (.inr (.inl e))
      have v : ¬C.isH z.val.2.2 := fun e => h (.inr (.inr e))
      simp only [u,q,ite_false,slots,filt,x,y,v]; grind only

private theorem lPaid (f : V K → R) : (L C).val f=P C (filt C.isL f) := by
  rw [show P C _=tripleIntegral C.wt _ from C.pi_integral _,← raw]
  dsimp only [L,root,grp,bindM,onSet,point]
  apply congrArg (sm C).val; funext z
  by_cases u : C.isU z.val
  · have t := rootProp _ _ (uHas C z u).1
    have b := rootProp _ _ (uHas C z u).2
    have l := rootProp _ _ u
    have nt : ¬C.isL (rot C.isH z.val).1 := by
      have := C.t_lt_D; have := C.m_lt_t; change C.d _=C.D at t; unfold isL; grind only
    have nb : ¬C.isL (rot C.isB z.val).1 := by
      have := b.1; have := C.m_lt_t; unfold isL; grind only
    rw [mixedSplit C z u]
    simp only [u,ite_true,ite_false,filt,l,nt,nb]; grind only
  · have x : ¬C.isL z.val.1 := fun e => u (.inl e)
    have y : ¬C.isL z.val.2.1 := fun e => u (.inr (.inl e))
    have v : ¬C.isL z.val.2.2 := fun e => u (.inr (.inr e))
    simp only [u,ite_false,slots,filt,x,y,v]; grind only

private theorem bottomRow (v : V K) : (L C).val (C.W v)=C.L_pi v := by
  rw [lPaid]; apply congrArg (mean C.μ); funext x
  by_cases h : C.isL x <;> simp only [filt,indV,h,ite_true,ite_false] <;> grind only

private theorem paidRow (i : V K) : P C (C.W i)=C.d i-C.c := by
  rw [← C.paid_row i]; apply congrArg (mean C.μ); funext x; grind only

private def cross (a b : M (V K)) := a.val (fun i => b.val (C.W i))
private theorem swap (a b : M (V K)) : cross C a b=cross C b a := by
  unfold cross; rw [mSwap]
  apply congrArg b.val; funext j; apply congrArg a.val; funext i; exact C.symW i j

private theorem crossNN (a b : M (V K)) : 0≤cross C a b :=
  a.nonneg fun i => b.nonneg (C.W_nonneg i)

private theorem rowCap (a : M (V K)) (v : V K) : a.val (C.W v)≤a.mass := by
  change _≤a.val (fun _ => 1)
  exact a.mono (C.W_le_one v)

private theorem crossBottom (a : M (V K)) : cross C a (L C)=a.val C.L_pi :=
  congrArg a.val (funext (bottomRow C))

private theorem qRow (v : V K) : C.d v=C.c+(H C).val (C.W v)+(B C).val (C.W v)+
    (L C).val (C.W v)+(U C).val (C.W v)+(Vq C).val (C.W v)+(N C).val (C.W v) := by
  have e := qSplit C (C.W v); rw [paidRow] at e; grind only

private theorem qMarg (a : M (V K)) : a.val C.d=C.c*a.mass+cross C a (H C)+cross C a (B C)+
    cross C a (L C)+cross C a (U C)+cross C a (Vq C)+cross C a (N C) := by
  rw [funext (qRow C)]; simp only [Moment.add,Moment.constVal,cross]

private def miss (a : M (V K)) (x : V K) := a.mass-a.val (C.W x)
private theorem missNN (a : M (V K)) (x : V K) : 0≤miss C a x := by have := rowCap C a x; unfold miss; grind only
private theorem missVal (a b : M (V K)) : a.val (miss C b)=b.mass*a.mass-cross C a b := by
  unfold miss cross; rw [a.sub,a.constVal]

private theorem complement (a : M (V K)) (v : V K) :
    a.val (fun i => 1-C.W v i)=miss C a v := by rw [a.sub,a.constVal]; unfold miss; grind only

private theorem hSquare : cross C (H C) (H C)=0 := by
  have z (x : V K) (hx : C.isH x) : (H C).val (C.W x)=0 := by
    have e := monoEq (hOn C) (f:=C.W x) (g:=fun _ => 0) fun _ hy => C.W_top_top_zero hx hy
    rw [Moment.constVal,Semiring.zero_mul] at e; exact e
  have e := monoEq (hOn C) (f:=fun x => (H C).val (C.W x)) (g:=fun _ => 0) z
  rw [Moment.constVal,Semiring.zero_mul] at e; exact e

private theorem debrisRow (P : Triple K → Prop) (i : V K) (v : R)
    (h : ∀ z : supp C, P z.val → slots z.val (C.W i)≤v) :
    (debris C P).val (C.W i)≤v*tripleIntegral C.wt (C.indT P) := by
  rw [← massGrp C P]
  exact bound (grp C P) (grpOn C P) h

private theorem topRowBudget :
    (U C).val (miss C (H C))+(Vq C).val (miss C (H C))+(B C).val (miss C (H C))≤
      (H C).val C.L_pi-C.a*(C.α_phys-C.Q) := by
  have r := qMarg C (H C)
  have d := monoEq (hOn C) (f:=C.d) (g:=fun _ => C.D) fun _ h => h
  rw [Moment.constVal,hMass] at d
  have w := bound (H C) (hOn C) (f:=fun i => (N C).val (C.W i)) (c:=C.wM) fun i hi => by
    have e := debrisRow C C.isW i 1 fun z hz => C.top_slot_W_le hi z.property hz
    change _≤1*C.wM at e; grind only
  change cross C (H C) (N C)≤_ at w
  rw [hMass] at w
  rw [d,hMass,hSquare,crossBottom] at r
  rw [missVal,missVal,missVal,hMass,pairMass,pairMass,rootMass,
    swap C (U C) (H C),swap C (Vq C) (H C),swap C (B C) (H C)]
  change C.a*C.Q-cross C (H C) (U C)+(C.a*C.Q-cross C (H C) (Vq C))+
    (C.a*C.b-cross C (H C) (B C))≤_
  have s : C.b+C.Q+C.wM=C.s := C.mass_partition
  unfold α_phys; rw [← s]; grind only

private theorem bottomBudgetQ :
    (H C).val C.L_pi+(B C).val C.L_pi+(U C).val C.L_pi≤C.b*C.C_phys := by
  have e := qSplit C C.L_pi; rw [show P C C.L_pi=_ from C.mean_pi_L_pi] at e
  have := (L C).nonneg C.L_pi_nonneg; have := (Vq C).nonneg C.L_pi_nonneg
  have := (N C).nonneg C.L_pi_nonneg; grind only

private theorem fromBridge (j : Fin K) (bj : C.isB j) :
    C.t-C.c-C.a-3*C.wM≤C.L_pi j+miss C (H C) j := by
  let low := filt C.isL (C.W j)
  let missing := filt C.isH (fun i => 1-C.W j i)
  have lin (f : Fin K → R) :
      (sm C).val (fun z => slots z.val f)=P C f :=
    (raw C _).trans (C.pi_integral f).symm
  have ind (P : Fin K → Prop) (f : Fin K → R) (i : Fin K) :
      C.indV P i*f i=filt P f i := by
    by_cases h : P i <;> simp only [indV,filt,h,ite_false,ite_true,Semiring.one_mul,Semiring.zero_mul]
  have pt (z : supp C) : slots z.val (C.W j)≤
      ((1+2*C.indT C.isW z.val)+slots z.val low)+slots z.val missing := by
    obtain ⟨⟨x,y,z⟩,hp⟩ := z
    have nn (v : Fin K) : 0≤low v ∧ 0≤missing v := by
      have := C.W_nonneg j v; have := C.W_le_one j v
      dsimp only [low,missing,filt]; repeat' split <;> grind only
    have nx := nn x; have ny := nn y; have nz := nn z
    change slots (x,y,z) (C.W j)≤1+2*C.indT C.isW (x,y,z)+slots (x,y,z) low+slots (x,y,z) missing
    by_cases mu : C.isU (x,y,z)
    · have h := C.bridge_slot_U_le bj.1 hp mu
      simp only [ind] at h; change _≤1+slots (x,y,z) low at h
      rw [show C.indT C.isW (x,y,z)=0 from ite_eq_right (fun k => k.1 mu)]
      dsimp only [slots] at h ⊢; grind only
    · by_cases qu : C.isQ (x,y,z)
      · have h := C.bridge_slot_Q_le_miss bj.1 hp qu
        rw [show (fun v => C.indV C.isH v*(1-C.W j v))=missing from
          funext (ind C.isH (fun i => 1-C.W j i))] at h
        rw [show C.indT C.isW (x,y,z)=0 from ite_eq_right (fun k => k.2 qu)]
        dsimp only [slots] at h ⊢; grind only
      · rw [show C.indT C.isW (x,y,z)=1 from ite_eq_left ⟨mu,qu⟩]
        have := C.W_le_one j x; have := C.W_le_one j y; have := C.W_le_one j z
        dsimp only [slots]; grind only
  have le := (sm C).mono pt
  rw [lin,paidRow,bj.1,(sm C).add,(sm C).add,(sm C).add,(sm C).scale] at le
  have one : (sm C).val (fun _ => 1)=C.s := (raw C _).trans C.total_wt
  have wm : (sm C).val (fun z => C.indT C.isW z.val)=C.wM := raw C _
  have lp : P C low=C.L_pi j := (lPaid C _).symm.trans (bottomRow C j)
  have hp : P C missing=miss C (H C) j := (hPaid C _).symm.trans (complement C _ _)
  rw [one,wm,lin,lin,lp,hp] at le
  have pa := C.mass_partition
  change C.b+C.Q+C.wM=C.s at pa
  change C.t-C.c-(C.b+C.Q)-3*C.wM≤_; grind only

/-- In the low order the three-slot debris allowance pays the full mixed bill. -/
theorem low_mixed : 0≤C.b*(C.a+3*C.wM-(C.t-C.m))-C.a*(C.α_phys-C.Q) := by
  have bridge := bOn C (f:=fun _ => C.t-C.c-C.a-3*C.wM)
    (g:=fun j => C.L_pi j+miss C (H C) j) (fromBridge C)
  rw [Moment.constVal,rootMass,Moment.add] at bridge
  change (C.t-C.c-C.a-3*C.wM)*C.b≤(B C).val C.L_pi+(B C).val (miss C (H C)) at bridge
  have top := topRowBudget C
  have bot := bottomBudgetQ C
  have lp := (U C).nonneg C.L_pi_nonneg
  have up := (U C).nonneg (missNN C (H C))
  have lo := (Vq C).nonneg (missNN C (H C))
  change _≤C.b*(C.m-C.c) at bot
  grind only

end Erdos1033.Band0MixedBudget

