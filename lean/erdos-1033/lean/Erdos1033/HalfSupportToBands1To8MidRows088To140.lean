import Erdos1033.HalfSupportToBands1To8Closure
import Erdos1033.HalfSupportToBands1To8StructuralSections

/-! Physical shared fork rows in the eight upper bands. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
namespace Erdos1033.HalfSupportToBands1To8MidRows088To140
open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppMoment posSupp_tight)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula MarkedBranch.Remaining
open MainStripBandAssembler AllNineBandsUnifiedStripRefutation Leaf4Bands1To8
local notation "R" => Real1033
open SupportIndexedMarkLawsAndMoments (posSuppIntegral_lift)
private def allowance : MiddleOrder → R | .high => 2 | .low => 3

namespace Mixed
/- Finite slot marginals, Fubini, and the degree-tie square are specialized
from Leaf4MiddleShortAll41. The mixed-bridge inequality retains its
own missed-top debit, rather than paying it a second time. -/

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

private theorem hMass : (H C).mass=C.a := by change (root C _ _).mass+(root C _ _).mass=_; rw [rootMass,rootMass]; rfl

private abbrev fam (s : Bool) := if s then C.isW_cen else C.isQ
private abbrev anchorClass (s : Bool) := if s then C.isB else C.isH
private abbrev anchorDeg (s : Bool) := if s then C.t else C.D
private abbrev rWing (s : Bool) (z : supp C) := rot (anchorClass C s) z.val
private abbrev targetSum (s : Bool) := C.β-anchorDeg C s

private theorem wingGeom (s : Bool) (z : supp C) (h : fam C s z.val) :
    let r := rWing C s z
    anchorClass C s r.1 ∧ C.d r.1=anchorDeg C s ∧
      C.d r.2.1+C.d r.2.2=targetSum C s ∧ C.m<C.d r.2.1 ∧ C.m<C.d r.2.2 ∧ Occupied C.W r := by
  have rootP : anchorClass C s (rWing C s z).1 := by
    cases s <;> exact rootProp _ _ h.2
  have deg : C.d (rWing C s z).1=anchorDeg C s := by cases s <;> first | exact rootP | exact rootP.1
  have nu : ¬C.isU z.val := by cases s <;> first | exact h.1 | exact h.1.1
  have allgt : C.m<C.d z.val.1 ∧ C.m<C.d z.val.2.1 ∧ C.m<C.d z.val.2.2 := by
    have := C.hm_le z.val.1; have := C.hm_le z.val.2.1; have := C.hm_le z.val.2.2
    unfold isU isL at nu; grind only
  have gt : C.m<C.d (rWing C s z).2.1 ∧ C.m<C.d (rWing C s z).2.2 := by
    unfold rWing rot; split <;> first | exact ⟨allgt.2.1,allgt.2.2⟩ | (split <;> grind only)
  obtain ⟨_,occ,sm⟩ := rotated C (anchorClass C s) z
  change C.d (rWing C s z).1+C.d (rWing C s z).2.1+C.d (rWing C s z).2.2=C.β at sm
  exact ⟨rootP,deg,by dsimp only [targetSum]; grind only,gt.1,gt.2,occ⟩

private theorem sideBound (h : Bool) (x y : V K) {f g : V K → R}
    (a : f x≤g x) (b : f y≤g y) : (side C h x y).val f≤(side C h x y).val g := by
  unfold side; split
  · change (f x+f y)/2≤(g x+g y)/2; grind only
  · cases h <;> split <;> first | exact a | exact b

private theorem upperOn (s : Bool) :
    on (pair C s true) (fun x => targetSum C s≤2*C.d x) := by
  intro f g h
  dsimp only [pair,bindM]
  apply grpOn C (fam C s); intro z hz
  obtain ⟨_,_,sum,_,_,_⟩ := wingGeom C s z hz
  let x := (rWing C s z).2.1; let y := (rWing C s z).2.2
  change C.d x+C.d y=_ at sum
  change (side C true x y).val f≤(side C true x y).val g
  unfold side; split
  · next eq =>
    have := h x (by grind only); have := h y (by grind only)
    change (f x+f y)/2≤(g x+g y)/2; grind only
  · split <;> first | exact h x (by grind only) | exact h y (by grind only)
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

private theorem crossCap (a b : M (V K)) : cross C a b≤b.mass*a.mass := by
  unfold cross
  simpa only [Moment.constVal] using a.mono (fun i => rowCap C b i)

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

private theorem disjoint {a : M (V K)} {v : R} (ha : on a (fun x => C.d x=v))
    {x y : V K} (deg : C.β<C.d x+C.d y+v) (edge : 0<C.W x y) :
    a.mass≤miss C a x+miss C a y := by
  have p := ha (f:=fun i => C.W x i+C.W y i) (g:=fun _ => 1) fun i hi =>
    (SupportIndexedMarkLawsAndMoments.unconditional_exterior_disjoint
      C.feas.1 C.feas.2.1 C.feas.2.2 (by change C.β<C.d x+C.d y+C.d i; rw [hi]; exact deg) edge).2
  rw [a.add] at p
  change _≤a.mass at p; unfold miss; grind only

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

private theorem topMissEq (j : Fin K) :
    miss C (H C) j=mean C.μ (fun i => C.indV C.isH i*C.p i*(1-C.W j i)) := by
  rw [← complement,hPaid]
  apply congrArg (mean C.μ); funext i
  unfold filt indV; split <;> grind only

private theorem missedPrice (cheap : ∀ i, C.isH i → C.p i≤C.A) {j : Fin K} (bj : C.isB j) :
    C.T*miss C (H C) j≤C.A*C.eLam := by
  have h := OrderedRing.mul_le_mul_of_nonneg_left (C.bridge_miss_lambda_H_le bj) (Std.le_of_lt C.A_pos)
  have scale (c : R) (f : Fin K → R) : mean C.μ (fun i => c*f i)=c*mean C.μ f :=
    (vertMoment C.hp).scale c f
  rw [topMissEq,← scale]
  rw [← scale] at h
  refine Std.le_trans ?_ h; apply (vertMoment C.hp).mono; intro i
  by_cases hi : C.isH i
  · have c := OrderedRing.mul_le_mul_of_nonneg_left (cheap _ hi) (Std.le_of_lt C.q_pos)
    have p : C.T*C.p i≤C.A*(C.q-C.p i) := by dsimp only [StepKKTMiddleShortContext.T,StepKKTMiddleShortContext.A] at *; grind only
    have u := OrderedRing.mul_le_mul_of_nonneg_right p (show 0≤1-C.W j i by have := C.W_le_one j i; grind only)
    simp only [indV,hi,ite_true,Semiring.one_mul]; grind only
  · simp only [indV,hi,ite_false,Semiring.zero_mul,Semiring.mul_zero]; exact Std.le_refl _

private theorem mixedRaw (cheap : ∀ i, C.isH i → C.p i≤C.A) :
    (C.T*C.a-C.A*C.eLam)*cross C (B C) (U C)≤C.T*C.b*(U C).val (miss C (H C)) := by
  let c := C.T*C.a-C.A*C.eLam
  have tn : 0≤C.T := C.T_nonneg
  have point (j x : Fin K) (bj : C.isB j) (xu : targetSum C false≤2*C.d x) :
      c*C.W j x≤C.T*miss C (H C) x := by
    have nn := OrderedRing.mul_nonneg tn (missNN C (H C) x)
    by_cases edge : 0<C.W j x
    · have ad : C.β<C.d j+C.d x+C.D := by
        have eq := C.Dtm_eq_β; have mid := bj.1; have mt := C.m_lt_t
        change C.β-C.D≤2*C.d x at xu; grind only
      have ds := disjoint C (a:=H C) (v:=C.D) (fun f => hOn C f) ad edge
      rw [hMass] at ds
      have both := OrderedRing.mul_le_mul_of_nonneg_left ds tn
      have jm := missedPrice C cheap bj
      have bound : c≤C.T*miss C (H C) x := by dsimp only [c]; grind only
      by_cases pos : 0≤c
      · have := OrderedRing.mul_le_mul_of_nonneg_left (C.W_le_one j x) pos; grind only
      · have := OrderedRing.mul_nonneg (show 0≤-c by grind only) (C.W_nonneg j x); grind only
    · have zz := Std.le_antisymm (Std.not_lt.mp edge) (C.W_nonneg j x); rw [zz,Semiring.mul_zero]; exact nn
  have upper (j : Fin K) (bj : C.isB j) :=
    upperOn C false (f:=fun x => c*C.W j x) (g:=fun x => C.T*miss C (H C) x) (fun x hx => point j x bj hx)
  have res := bOn C (f:=fun j => (U C).val (fun x => c*C.W j x))
    (g:=fun _ => (U C).val (fun x => C.T*miss C (H C) x)) upper
  simp only [Moment.scale,Moment.constVal,rootMass] at res
  change c*cross C (B C) (U C)≤C.T*((U C).val (miss C (H C))*C.b) at res
  change c*cross C (B C) (U C)≤_; grind only

private theorem bridgeBudget (o : MiddleOrder) (high : o=.high → C.β<3*C.t) (j : Fin K) (bj : C.isB j) :
    C.t-C.c-C.a-allowance o*C.wM≤C.L_pi j+miss C (H C) j := by
  cases o with
  | low => exact fromBridge C j bj
  | high =>
    have s := C.bridge_floor_with_missed_top (high rfl) bj
    rw [C.gB_phys_eq,← topMissEq] at s
    have m := C.mass_partition
    change C.b+C.Q+C.wM=C.s at m
    change C.t-C.c-(C.b+C.Q)-2*C.wM≤_; grind only

private theorem fromBridgeOnce (cap : ∀ (i : Fin K), C.isB i → ∀ u : supp C, C.isW u.val → slots u.val (C.W i)≤1) (j : Fin K) (bj : C.isB j) :
    C.t-C.c-C.a-1*C.wM≤C.L_pi j+miss C (H C) j := by
  let low := filt C.isL (C.W j)
  let missing := filt C.isH (fun i => 1-C.W j i)
  have lin (f : Fin K → R) :
      (sm C).val (fun z => slots z.val f)=P C f :=
    (raw C _).trans (C.pi_integral f).symm
  have ind (P : Fin K → Prop) (f : Fin K → R) (i : Fin K) :
      C.indV P i*f i=filt P f i := by
    by_cases h : P i <;> simp only [indV,filt,h,ite_false,ite_true,Semiring.one_mul,Semiring.zero_mul]
  have pt (z : supp C) : slots z.val (C.W j)≤
      ((1+0*C.indT C.isW z.val)+slots z.val low)+slots z.val missing := by
    obtain ⟨⟨x,y,z⟩,hp⟩ := z
    have nn (v : Fin K) : 0≤low v ∧ 0≤missing v := by
      have := C.W_nonneg j v; have := C.W_le_one j v
      dsimp only [low,missing,filt]; repeat' split <;> grind only
    have nx := nn x; have ny := nn y; have nz := nn z
    change slots (x,y,z) (C.W j)≤1+0*C.indT C.isW (x,y,z)+slots (x,y,z) low+slots (x,y,z) missing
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
        have lim := cap j bj ⟨(x,y,z),hp⟩ ⟨mu,qu⟩
        change slots (x,y,z) (C.W j)≤1 at lim
        dsimp only [slots] at lim ⊢; grind only
  have le := (sm C).mono pt
  rw [lin,paidRow,bj.1,(sm C).add,(sm C).add,(sm C).add,(sm C).scale] at le
  have one : (sm C).val (fun _ => 1)=C.s := (raw C _).trans C.total_wt
  have wm : (sm C).val (fun z => C.indT C.isW z.val)=C.wM := raw C _
  have lp : P C low=C.L_pi j := (lPaid C _).symm.trans (bottomRow C j)
  have hp : P C missing=miss C (H C) j := (hPaid C _).symm.trans (complement C _ _)
  rw [one,wm,lin,lin,lp,hp] at le
  have pa := C.mass_partition
  change C.b+C.Q+C.wM=C.s at pa
  change C.t-C.c-(C.b+C.Q)-1*C.wM≤_; grind only


private theorem measuredContact (m : R)
    (budget : ∀ j, C.isB j → C.t-C.c-C.a-m*C.wM≤C.L_pi j+miss C (H C) j)
    (cheap : ∀ i, C.isH i → C.p i≤C.A) :
    0≤r076 C.T C.b (C.b*(C.a+m*C.wM-(C.t-C.m))-C.a*(C.α_phys-C.Q))
      C.a C.A C.eLam (cross C (B C) (U C)) := by
  let mix := C.b*(C.a+m*C.wM-(C.t-C.m))-C.a*(C.α_phys-C.Q)
  let mp := (U C).val (miss C (H C)); let mm := (Vq C).val (miss C (H C))
  let lb := (U C).val C.L_pi; let adj := cross C (B C) (U C)
  have j := bOn C (f:=fun _ => C.t-C.c-C.a-m*C.wM)
    (g:=fun j => C.L_pi j+miss C (H C) j) budget
  rw [Moment.constVal,rootMass,Moment.add] at j
  change (C.t-C.c-C.a-m*C.wM)*C.b≤(B C).val C.L_pi+(B C).val (miss C (H C)) at j
  have top := topRowBudget C; have bot := bottomBudgetQ C
  change mp+mm+_≤_ at top
  change (H C).val C.L_pi+(B C).val C.L_pi+lb≤C.b*(C.m-C.c) at bot
  have key : mp+mm+lb≤mix := by dsimp only [mix]; grind only
  have hn : 0≤mp := (U C).nonneg (missNN C (H C))
  have ln : 0≤mm := (Vq C).nonneg (missNN C (H C))
  have bn : 0≤lb := (U C).nonneg C.L_pi_nonneg
  have mx : 0≤mix := by grind only
  have raw := mixedRaw C cheap
  have tn := OrderedRing.mul_nonneg C.T_nonneg C.b_nonneg
  have mj := OrderedRing.mul_le_mul_of_nonneg_left (show mp≤mix by grind only) tn
  change (C.T*C.a-C.A*C.eLam)*adj≤C.T*C.b*mp at raw

  dsimp only [r076]; change 0≤C.T*C.b*mix-(C.T*C.a-C.A*C.eLam)*adj; grind only

end Mixed
variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)}
variable (T : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "pr" => price μ w
local notation "m₀" => minDeg k μ W
local notation "D₀" => maxDeg k μ W
local notation "t₀" => (β-m₀-D₀)
local notation "q₀" => pr (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0
local notation "Sat" => BottomSaturated T
local notation "Z" => mark5 (w := w) k μ W t₀
local notation "Vμ" => vertMoment T.pos
local notation "ν" => posSuppMoment w
local notation "sp" => spoke μ W w m₀
local notation "J" => Bridge dg W D₀ t₀
local notation "Cen" => centerMass T
local notation "Flat" => flatMass T
private def strictSide (p : State R) := 2*p.A*K p<p.T*p.a
private def cheapSide (p : State R) := p.Q<p.α+p.b
local notation "Strict" => strictSide S
local notation "Cheap" => cheapSide S
local notation "Guard" => StrictRole S (blindMass T) Cen

private theorem mulL {x y c : R} (h : x≤y) (hc : 0≤c) : c*x≤c*y := OrderedRing.mul_le_mul_of_nonneg_left h hc
private theorem mulR {x y c : R} (h : x≤y) (hc : 0≤c) : x*c≤y*c := OrderedRing.mul_le_mul_of_nonneg_right h hc
private theorem nn {x y : R} (hx : 0≤x) (hy : 0≤y) : 0≤x*y := OrderedRing.mul_nonneg hx hy

private def activeN (p : State R) (v : Inputs R) (r : MainRole) := if r=.center then v.n else 0*p.w
private def activeFlat (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :=
  if fork r && !o.toBool then v.phi else 0*p.w

private theorem forkFacts {r : MainRole} (fr : fork r=true) (guard : Guard r) :
    Cheap ∧ blindMass T=0 ∧ Strict ∧ (r=.once → (S).A*((S).D+(S).m)<2*floorH S) := by
  cases r <;> first | contradiction | exact ⟨guard.1,guard.2.1,guard.2.2.1,fun _ => guard.2.2.2⟩ |
    exact ⟨guard.1,guard.2.1,guard.2.2.1,fun e => by contradiction⟩

private theorem modes (leaf : Leaf) (sat : Sat) (a : ProbePair T) {r : MainRole} {o : MiddleOrder}
    (fr : fork r=true) (guard : Guard r) (ord : StrictOrder S o) :
    activeN S (physicalInputs T a) r=Cen ∧ activeFlat S (physicalInputs T a) o r=Flat := by
  have f := forkFacts T fr guard
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat f.2.2.1
  constructor
  · by_cases c : r=.center
    · simp only [activeN,c,ite_true]; rfl
    · have z : Cen=0 := by
        cases r <;> first | contradiction | exact guard.2.2.2.2 | exact once_no_centers T leaf sat q guard.1 guard.2.2.2
      simp only [activeN,c,ite_false,Semiring.zero_mul,z]
  · cases o with
    | low => simp only [activeFlat,fr,MiddleOrder.toBool]; rfl
    | high =>
      have z := high_means_no_flat (finiteGraphonTests T leaf sat a.top) ord
      rw [(finiteRoleMasses T leaf).2] at z
      simp only [activeFlat,fr,MiddleOrder.toBool,z,Semiring.zero_mul]; rfl

private theorem contactOf {r : MainRole} (fr : fork r=true) (guard : Guard r) :
    ∀ h, dg h=D₀ → ∃ j, dg j=t₀ ∧ 0<W h j := by
  intro h hd
  obtain ⟨j,br,e⟩ := zeroBlind_neighbors T (forkFacts T fr guard).2.1 hd
  exact ⟨j,br.1,e⟩

private theorem sortDegrees (u v : Fin n) :
    dg (HalfSupportToBands1To8StructuralSections.sortPair dg u v).1 =
      dg (sortPair dg u v).1 ∧
    dg (HalfSupportToBands1To8StructuralSections.sortPair dg u v).2 =
      dg (sortPair dg u v).2 := by
  unfold HalfSupportToBands1To8StructuralSections.sortPair sortPair
  split <;> split <;> dsimp only <;> grind only

private theorem markAgree (u : PosSupp w) :
    let z := HalfSupportToBands1To8StructuralSections.mark5 k μ W t₀ u.val
    z.kind=(Z u).kind ∧ z.i=(Z u).i ∧ dg z.j=dg (Z u).j ∧ dg z.l=dg (Z u).l ∧
    (z.kind=.mixed → z.j=(Z u).j) := by
  obtain ⟨⟨a,b,c⟩,hw⟩ := u
  have ab := sortDegrees (μ := μ) (W := W) a b
  have ac := sortDegrees (μ := μ) (W := W) a c
  have bc := sortDegrees (μ := μ) (W := W) b c
  dsimp only
  unfold HalfSupportToBands1To8StructuralSections.mark5 mark5
  dsimp only
  split <;> grind only

private theorem wingEq : HalfSupportToBands1To8StructuralSections.wingSpread T=(sample T).PQ dg := by
  apply congrArg (ν).val; funext u
  obtain ⟨ek,_,ej,el,_⟩ := markAgree T u
  change _ * (_ - _) = _ * (_ - _)
  rw [ek,ej,el]; rfl

private theorem centerBridge (leaf : Leaf) (u : PosSupp w) (hc : (Z u).kind=.center) : J (Z u).i := by
  have raw := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.2.1.mp hc
  have ex := raw.2
  change AnySlot u.val J at ex
  unfold mark5
  simp only [raw.1.1,false_and,ite_false,ex,ite_true]
  unfold AnySlot at ex
  split <;> first | assumption | split <;> grind only

private theorem basics (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) :
    let p := S; let v := physicalInputs T a; let once := r==.once
    let n₁ := Cen; let φ := Flat; let l := keptMass p n₁ φ once
    let up := upperW p.a p.b p.Q p.w φ (p.w-n₁) (eta p)
    0≤r088 p.N (p.c-p.A*p.t) (p.T*(p.b+n₁)/p.A) p.T p.Q (if once then 2*p.T*p.w else 0) ∧
    0≤r089 p.t (p.b+n₁) p.A (p.b/p.q) v.aj p.Q (eta p) l p.q ∧
    0≤r090 p.s p.t p.c (p.b+n₁) p.Q (eta p) l ∧
    0≤r097 once (floorH p) p.A p.D p.m ∧
    0≤r109 (p.m-p.c) p.b p.e p.Q v.ah p.w φ v.aj ∧
    0≤r122 (basePQ p) up p.b n₁ v.lj v.pq ∧
    0≤r123 (basePQ p) up p.w p.β p.c n₁ φ v.pq ∧
    0≤r128 p.V p.T p.F p.Q p.M n₁ (v.pq+v.pn) φ ∧
    0≤r133 p.T p.Q p.w (p.w-n₁) p.E := by
  dsimp only
  obtain ⟨ch,_,strict,oc⟩ := forkFacts T fr guard
  have once : (r==.once)=true → (S).A*((S).D+(S).m)<2*floorH S := fun e => oc (beq_iff_eq.mp e)
  have br : J a.j := ⟨a.mid,a.h,a.top,a.hit⟩
  have h97 : 0≤r097 (r==.once) (floorH S) (S).A (S).D (S).m := by
    cases r <;> first | contradiction |
      (have z := guard.2.2.2.1; change 0≤(S).A*((S).D+(S).m)-2*floorH S; grind only) |
      (have z := guard.2.2.2; change 0≤2*floorH S-(S).A*((S).D+(S).m); grind only)
  have g := finiteGraphonTests T leaf sat a.top
  have cc (u : PosSupp w) (ce : (Z u).kind=.center) :
      (observations T a.h).price (Z u).i≤(S).A := physical_bridge_cheap T leaf sat (centerBridge T leaf u ce)
  have c128 := row128 g (finitePairPrices T a.h) cc
  have c133 := (fork_excess g (finitePairPrices T a.h) (finiteTopCheap T leaf sat a.top true (fun _ => ch))
    cc rfl rfl).1
  rw [(finiteRoleMasses T leaf).1,(finiteRoleMasses T leaf).2] at c128
  rw [(finiteRoleMasses T leaf).1] at c133
  have c122 := HalfSupportToBands1To8StructuralSections.physical_row122 T leaf sat ch (contactOf T fr guard) strict a.top a.leastJ
  have c123 := HalfSupportToBands1To8StructuralSections.physical_row123 T leaf sat ch (contactOf T fr guard) strict
  rw [wingEq T] at c122 c123
  exact ⟨HalfSupportToBands1To8StructuralSections.physical_row088 T leaf sat ch strict _ once,
    HalfSupportToBands1To8StructuralSections.physical_row089 T leaf sat ch strict _ once br,
    HalfSupportToBands1To8StructuralSections.physical_row090 T leaf sat ch strict _ once,h97,
    HalfSupportToBands1To8StructuralSections.physical_row109 T leaf sat ch strict a.top a.mid a.hit a.sumMin,
    c122,c123,c128,c133⟩

private theorem topZero (leaf : Leaf) {h : Fin n} (hd : dg h=D₀) (i : Fin n) (hi : t₀<dg i) : W h i=0 := by
  have small := Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  have feas : FeasibleStep n μ β W := ⟨T.symm,T.box,T.cap⟩
  have cmp := faceKKT_opposite_unconditional k T.pos one feas T.face T.mass_pos T.density_ge small
  exact highMiss_at_any_maxDeg k T.pos one feas hd (by grind only) i hi

private theorem positions (leaf : Leaf) (sat : Sat) (u : PosSupp w) :
    let z := Z u
    (z.kind=.mixed → dg z.i=D₀ ∧ J z.j ∧ dg z.l=m₀) ∧
    (z.kind=.wing → dg z.i=D₀ ∧ m₀<dg z.j ∧ m₀<dg z.l) ∧
    (z.kind=.center → J z.i ∧ m₀<dg z.j ∧ m₀<dg z.l) := by
  let z := Z u
  have s := finiteMarkLaws T leaf sat (h := topAnchor k μ W) rfl u
  have tight : dg z.i+dg z.j+dg z.l=β :=
    ((mark5_perm k μ W t₀ u).total_eq dg).trans (posSupp_tight T.face u).2
  obtain ⟨_,de,te,me,_,_,_,_,_⟩ := faceState_coords k μ one W β w
  have out (nb : ¬hasBot k μ W u.val) : m₀<dg z.j ∧ m₀<dg z.l := by
    have per := mark5_perm k μ W t₀ u
    dsimp only [SupportIndexedMarkLawsAndMoments.IsSlotPerm] at per
    have raw : ¬(dg u.val.1=m₀ ∨ dg u.val.2.1=m₀ ∨ dg u.val.2.2=m₀) := nb
    have ll : m₀≤dg z.l := argMin_le k dg _
    have lj : m₀≤dg z.j := argMin_le k dg _
    dsimp only [z] at *; grind only
  have marks := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
  refine ⟨fun mx => ?_,fun wi => ?_,fun ce => ⟨centerBridge T leaf u ce,out ((marks.2.2.1.mp ce).1.2)⟩⟩
  · have sup := s.support; rw [mx] at sup
    have i : dg z.i=D₀ := sup.1.trans de
    have j : J z.j := sup.2.1
    have je := j.1
    exact ⟨i,j,by change dg z.l=m₀; grind only⟩
  · have sup := s.support; rw [wi] at sup
    have pair : dg z.j+dg z.l=m₀+t₀ := sup.1.trans (by rw [me,te])
    exact ⟨by change dg z.i=D₀; grind only,out (marks.2.1.mp wi).2⟩

private theorem pushKindMass (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    (ν).val (fun u => (Z u).kind.b+(Z u).kind.Q)=(S).a ∧
    (ν).val (fun u => (Z u).kind.b+(Z u).kind.n)=(S).b+Cen := by
  have m := finiteMarking T leaf sat a.top
  have b : (ν).val (fun u => (Z u).kind.b)=(S).b := m.mixed
  have Q : (ν).val (fun u => (Z u).kind.Q)=(S).Q := wingMass m
  rw [(ν).add,(ν).add,b,Q]
  exact ⟨by dsimp only [State.a,State.Q]; grind only,congrArg (_+·) (finiteRoleMasses T leaf).1⟩

private def mask (P : Fin n → Prop) (i : Fin n) : R := if P i then 1 else 0
private def activeCost (P : Fin n → Prop) := (Vμ).val fun i => pr i*mask P i

private theorem classCosts (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    (S).a≤activeCost T (fun i => dg i=D₀) ∧ (S).b+Cen≤activeCost T J := by
  let H := fun i => dg i=D₀
  have box (P : Fin n → Prop) (x : Fin n) : 0≤mask P x := by unfold mask; split <;> grind only
  have M := finiteMarking T leaf sat a.top
  have ms := pushKindMass T leaf sat a
  have general (P : Fin n → Prop) (f : PosSupp w → R) (pf : ∀ u, f u≤(Z u).total (mask P)) :
      (ν).val f≤activeCost T P := by
    exact Std.le_trans ((ν).mono pf) (Std.le_of_eq (M.marginal (mask P)))
  refine ⟨ms.1 ▸ general H _ (fun u => ?_),ms.2 ▸ general J _ (fun u => ?_)⟩
  · have pos := positions T leaf sat u
    have hi := box H (Z u).i; have hj := box H (Z u).j; have hl := box H (Z u).l
    cases e : (Z u).kind with
    | mixed =>
      have h : H (Z u).i := (pos.1 e).1
      simp only [Kind.b,Kind.Q,Mark.total,mask,h,ite_true]; unfold mask at hj hl; grind only
    | wing =>
      have h : H (Z u).i := (pos.2.1 e).1
      simp only [Kind.b,Kind.Q,Mark.total,mask,h,ite_true]; unfold mask at hj hl; grind only
    | flat | center | ordinary => dsimp only [Kind.b,Kind.Q,Mark.total]; grind only
  · have pos := positions T leaf sat u
    have hi := box J (Z u).i; have hj := box J (Z u).j; have hl := box J (Z u).l
    cases e : (Z u).kind with
    | mixed =>
      have j := (pos.1 e).2.1
      simp only [Kind.b,Kind.n,Mark.total,mask,j,ite_true]; unfold mask at hi hl; grind only
    | center =>
      have i := (pos.2.2 e).1
      simp only [Kind.b,Kind.n,Mark.total,mask,i,ite_true]; unfold mask at hj hl; grind only
    | flat | wing | ordinary => dsimp only [Kind.b,Kind.n,Mark.total]; grind only

private theorem cancelDiv (x : R) {y : R} (hy : 0<y) : x/y*y=x := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt hy)),Semiring.mul_one]

private theorem exteriorDisjoint {h j x : Fin n} (hd : dg h=D₀) (jd : dg j=t₀)
    (hj : 0<W h j) (out : m₀<dg x) : W h x+W j x≤1 :=
  (SupportIndexedMarkLawsAndMoments.unconditional_off_bottom_disjoint T.symm T.box T.cap
    (show D₀+t₀+m₀=β by grind only) hd jd out hj).2

include T in
private theorem noCommon {u v i : Fin n} (edge : 0<W u v) (bad : β<dg u+dg v+dg i) :
    W u i+W v i≤1 := by
  have bu := T.box u i; have bv := T.box v i
  by_cases a : 0<W u i
  · by_cases b : 0<W v i
    · have h := T.cap (u,v,i) ⟨edge,b,T.symm u i ▸ a⟩
      change dg u+dg v+dg i≤β at h; grind only
    · grind only
  · grind only

private theorem classWidth (leaf : Leaf) (sat : Sat) (a : ProbePair T) (strict : Strict)
    (P : Fin n → Prop) {m : R} (cost : m≤activeCost T P)
    (cheap : ∀ i, P i → pr i≤(S).A) {h j x : Fin n}
    (hd : dg h=D₀) (jd : dg j=t₀) (hj : 0<W h j)
    (cap : ∀ i, P i → W x i≤1-W h i-W j i) :
    (S).c-(S).A*dg x≤(S).N-(S).T*m/(S).A+K S ∧
    dg x≤1-m/(S).A+eta S/(S).A ∧ dg x-(S).c≤3*(S).s-m+eta S := by
  let lam := fun i => q₀-pr i
  let gap := fun i => 1-W h i-W j i
  let loss := fun i => 1-W x i
  let cst := fun i => pr i*mask P i
  let g := finiteGraphonTests T leaf sat a.top
  have sign := fork_signs g.vertex.interior (HalfSupportToBands1To8StructuralSections.K_nonneg T leaf sat) strict
  have ap := g.vertex.interior.signs.1
  have atn := Std.le_of_lt ap
  have tn := Std.le_of_lt sign.1
  have qn := Std.le_of_lt g.vertex.interior.signs.2.1
  have lpos (i) : 0≤lam i := by have := HalfSupportToBand0.ceiling_of_bottom T leaf sat i; dsimp only [lam]; grind only
  have gapnn (i) : 0≤lam i*gap i := by
    by_cases atbot : dg i=m₀
    · dsimp only [lam]; rw [sat i atbot]; grind only
    · have lower : m₀≤dg i := argMin_le k dg i
      have d := exteriorDisjoint T hd jd hj (show m₀<dg i by grind only)
      exact nn (lpos i) (by dsimp only [gap]; grind only)
  have price (i) : (S).T*cst i ≤ (S).A*(lam i*loss i+lam i*gap i) ∧
      (S).T*cst i ≤ (S).T*((S).A*loss i)+(S).A*(lam i*gap i) ∧
      (S).T*cst i ≤ (S).T*(pr i*loss i)+(S).A*(lam i*gap i) := by
    have wh := T.box x i
    have lnn : 0≤loss i := by dsimp only [loss]; grind only
    have pn := (T.face.prices i).1
    by_cases ii : P i
    · have c := cheap i ii; have hd' := cap i ii
      have wl : W x i≤gap i := hd'
      have small := mulL c qn
      have tr : (S).T*pr i≤(S).A*lam i := by
        change q₀*pr i≤q₀*(1-q₀) at small
        change (2*q₀-1)*pr i≤(1-q₀)*(q₀-pr i); grind only
      have sc := mulR tr wh.1
      have fill := mulL (mulL wl (lpos i)) atn
      have df := mulL (show 1≤loss i+gap i by dsimp only [loss]; grind only) (nn atn (lpos i))
      have ch := mulL (mulR c lnn) tn
      simp only [cst,mask,ii,ite_true,Semiring.mul_one]
      dsimp only [loss] at *; grind only
    · have dl := nn atn (nn (lpos i) lnn)
      have gl := nn atn (gapnn i)
      have al := nn tn (nn atn lnn)
      have pl := nn tn (nn pn lnn)
      simp only [cst,mask,ii,ite_false,Semiring.mul_zero]; grind only
  have h₁ := (Vμ).mono fun i => (price i).1
  have h₂ := (Vμ).mono fun i => (price i).2.1
  have h₃ := (Vμ).mono fun i => (price i).2.2
  have gp : (Vμ).val (fun i => lam i*gap i)=K S := HalfSupportToBand0.deficit_gap T hd jd
  have g1 : (Vμ).mass=1 := KKTToSection.vertexMoment_mass μ T.pos one
  have lost : (Vμ).val loss=1-dg x := by
    dsimp only [loss]; rw [(Vμ).sub,(Vμ).constVal,g1,Semiring.mul_one]; rfl
  have prl : (Vμ).val (fun i => pr i*loss i)=3*(S).s-(dg x-(S).c) := by
    rw [show (fun i => pr i*loss i)=fun i => pr i-pr i*W x i from funext fun _ => by dsimp only [loss]; grind only,
      (Vμ).sub,show (Vμ).val pr=3*(S).s from g.price]
    rw [(faceState_coords k μ one W β w).2.2.2.2.2.1]
    exact congrArg (3*(S).s-·) (HalfSupportToBands1To8StructuralSections.paid_row_eq T x)
  have dl : (Vμ).val (fun i => lam i*loss i)=(S).N-((S).c-(S).A*dg x) := by
    rw [show (fun i => lam i*loss i)=fun i => q₀*loss i-pr i*loss i from funext fun _ => by dsimp only [lam]; grind only,
      (Vμ).sub,(Vμ).scale,lost,prl]
    change q₀*(1-dg x)-(3*(S).s-(dg x-(S).c))=q₀-3*(S).s-((S).c-(1-q₀)*dg x); grind only
  simp only [Moment.scale,Moment.add,gp,dl,lost,prl] at h₁ h₂ h₃
  have cm : (S).T*m≤(S).T*(Vμ).val cst := mulL cost tn
  have s₁ := cancelDiv ((S).T*m) ap
  have s₂ := cancelDiv m ap
  have s₃ := cancelDiv (eta S) ap
  have e := sign.2.2.2
  refine ⟨?_,?_,?_⟩ <;> apply Std.not_lt.mp <;> intro opposite
  · have := OrderedRing.mul_lt_mul_of_pos_right opposite ap; grind only
  · have neg := OrderedRing.mul_lt_mul_of_pos_right opposite ap
    have := OrderedRing.mul_lt_mul_of_pos_right neg sign.1
    have id := congrArg (· *(S).T) s₂
    have ie := congrArg (· *(S).T) s₃
    grind only
  · have := OrderedRing.mul_lt_mul_of_pos_right opposite sign.1; grind only

private theorem widthRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) :
    let p := S; let n₁ := Cen; let v := physicalInputs T a
    let B := p.b+n₁
    let low := p.A*(p.t+p.m)-2*(p.c-p.N+p.T*B/p.A-K p)
    let ord := 2*(1-B/p.A+eta p/p.A)-p.t-p.m
    let paid := 2*(p.c+3*p.s-B+eta p)-p.t-p.m
    0≤r091 low ∧ 0≤r092 ord ∧ 0≤r093 paid ∧ 0≤r094 p.Q low p.A v.pq ∧
      0≤r095 p.Q ord v.pq ∧ 0≤r096 p.Q paid v.pq ∧
      0≤r138 n₁ p.A p.D p.m (floorH p) v.pn ∧
      0≤r139 n₁ (p.a/p.A) (eta p) p.A p.D p.m v.pn ∧
      0≤r140 n₁ p.c p.s p.a (eta p) p.D p.m v.pn := by
  let g := finiteGraphonTests T leaf sat a.top
  have f := forkFacts T fr guard
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat f.2.2.1
  have cost := classCosts T leaf sat a
  let width m (x : Fin n) := (S).c-(S).A*dg x≤(S).N-(S).T*m/(S).A+K S ∧
    dg x≤1-m/(S).A+eta S/(S).A ∧ dg x-(S).c≤3*(S).s-m+eta S
  have wing {h x : Fin n} (hd : dg h=D₀) (xm : m₀<dg x) (hx : 0<W h x) : width ((S).b+Cen) x := by
    obtain ⟨j,br,hj⟩ := zeroBlind_neighbors T f.2.1 hd
    apply classWidth T leaf sat a f.2.2.1 J cost.2 (fun _ => physical_bridge_cheap T leaf sat)
      (h := h) (j := j) (x := x) hd br.1 hj
    intro i ij
    rw [HalfSupportToBand0.bridge_independent T leaf q sat f.1 f.2.2.1 br ij]
    have d := ij.1
    have cap := noCommon T (i := i) hx (by grind only)
    grind only
  have center {j x : Fin n} (br : J j) (xm : m₀<dg x) (jx : 0<W j x) : width (S).a x := by
    obtain ⟨jd,h,hd,hj⟩ := br
    apply classWidth T leaf sat a f.2.2.1 (fun i => dg i=D₀) cost.1
      (fun _ => HalfSupportToBand0.cheap_on_top T leaf sat f.1) (h := h) (j := j) (x := x) hd jd hj
    intro i it
    have td : t₀<D₀ := leaf.2.1.interior.2
    rw [topZero T leaf hd i (by rw [it]; exact td)]
    have cap := noCommon T (i := i) jx (by grind only)
    grind only
  have wr := wing_widths g (B := (S).b+Cen) (η := eta S) (JB := (S).T*((S).b+Cen)/(S).A) (fun u wi => by
    obtain ⟨hd,mj,ml⟩ := (positions T leaf sat u).2.1 wi
    have edge := mark5_edges T t₀ u
    exact ⟨(wing hd ml (T.symm .. ▸ edge.2.2)).1,(wing hd mj edge.1).2⟩)
  have cr := centered_widths g (h₀ := (S).a/(S).A) (η := eta S) (fun u ce => by
    obtain ⟨br,mj,ml⟩ := (positions T leaf sat u).2.2 ce
    have edge := mark5_edges T t₀ u
    exact ⟨(center br ml (T.symm .. ▸ edge.2.2)).1,(center br mj edge.1).2⟩)
  rw [(finiteRoleMasses T leaf).1] at cr
  have Qp : 0<(S).Q := by
    have eq := (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.1
    change 0<(MarkedToLP.state _).Q; rw [eq]; exact leaf.2.1.topOnly
  obtain ⟨a1,a2,a3⟩ := wr.1 Qp
  exact ⟨a1,a2,a3,wr.2.1,wr.2.2.1,wr.2.2.2,cr⟩

private theorem measuredSpokes (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    let p := S; let v := physicalInputs T a; let B := p.b+Cen
    0≤r110 v.hp p.a v.lh ∧ 0≤r111 v.jp B v.lj ∧ 0≤r112 (p.m-p.c) v.hp v.jp ∧
      0≤r113 p.a v.hp ∧ 0≤r114 B v.jp := by
  let g := finiteGraphonTests T leaf sat a.top
  let H : PosSupp w → R := fun u => (Z u).kind.b+(Z u).kind.Q
  let B : PosSupp w → R := fun u => (Z u).kind.b+(Z u).kind.n
  let ph := fun u : PosSupp w => H u*sp (Z u).i
  let pj := fun u : PosSupp w => (Z u).kind.b*sp (Z u).j+(Z u).kind.n*sp (Z u).i
  have localB (u : PosSupp w) : sp a.hmin*H u≤ph u ∧ sp a.jmin*B u≤pj u ∧
      ph u+pj u≤(Z u).total sp ∧ ph u≤H u ∧ pj u≤B u := by
    have pos := positions T leaf sat u
    have bound (i : Fin n) : 0≤sp i ∧ sp i≤1 := g.vertex.bottom i
    have bi := bound (Z u).i; have bj := bound (Z u).j; have bl := bound (Z u).l
    dsimp only [ph,pj,H,B,Mark.total]
    cases e : (Z u).kind with
    | mixed =>
      have hh := a.leastH _ (pos.1 e).1; have hj := a.leastJ _ (pos.1 e).2.1
      dsimp only [Kind.b,Kind.Q,Kind.n]; grind only
    | wing =>
      have hh := a.leastH _ (pos.2.1 e).1
      dsimp only [Kind.b,Kind.Q,Kind.n]; grind only
    | center =>
      have hj := a.leastJ _ (pos.2.2 e).1
      dsimp only [Kind.b,Kind.Q,Kind.n]; grind only
    | flat | ordinary => dsimp only [Kind.b,Kind.Q,Kind.n]; grind only
  obtain ⟨hm,bm⟩ := pushKindMass T leaf sat a
  change (ν).val H=_ at hm; change (ν).val B=_ at bm
  have ll := (ν).mono fun u => (localB u).1
  have lj := (ν).mono fun u => (localB u).2.1
  have dis := (ν).mono fun u => (localB u).2.2.1
  have up := (ν).mono fun u => (localB u).2.2.2.1
  have uj := (ν).mono fun u => (localB u).2.2.2.2
  have pay : (ν).val (fun u => (Z u).total sp)=(S).m-(S).c :=
    ((finiteMarking T leaf sat a.top).marginal sp).trans g.paidBottom
  rw [(ν).scale,hm] at ll; rw [(ν).scale,bm] at lj; rw [(ν).add,pay] at dis
  rw [hm] at up; rw [bm] at uj
  change 0≤(ν).val ph-(S).a*sp a.hmin ∧ 0≤(ν).val pj-((S).b+Cen)*sp a.jmin ∧
    0≤(S).m-(S).c-(ν).val ph-(ν).val pj ∧ 0≤(S).a-(ν).val ph ∧ 0≤(S).b+Cen-(ν).val pj
  grind only

private theorem fractionRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) :
    let p := S; let v := physicalInputs T a; let m := keptMass p Cen Flat (r==.once)
    let f := (p.e+m)/p.b
    0≤r117 p.b f p.e m ∧ 0≤r118 p.e m p.b f ∧ 0≤r119 (v.ah+v.aj-1) f := by
  have strict := (forkFacts T fr guard).2.2.1
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat strict
  have br : J a.j := ⟨a.mid,a.h,a.top,a.hit⟩
  let m := keptMass S Cen Flat (r==.once)
  have eq : m=roleMass w (Missed k μ W t₀ (r==.once)) := by
    rw [missed_mass T]
    change (if r==.once then (S).w-Cen else (S).w-Cen-Flat)=(S).w-Cen-(if r==.once then 0 else Flat)
    split <;> grind only
  have mn : 0≤m := by
    rw [eq]; apply (ν).nonneg; intro u; unfold flag; split <;> grind only
  have e : 0≤(S).e := (finiteUniversalRows T leaf sat q a r guard).2.2.2.2.2.2.2.2.1
  have b : 0<(S).b := (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.2
  have cap := (a.booked _ (physicalOnceFlat T leaf sat q br guard)).1
  rw [←eq] at cap
  exact (shared_fraction (ψ := sp a.h+sp a.j-1) b e mn (by dsimp only [r101] at cap; grind only)).2

local notation "sZ" => HalfSupportToBands1To8StructuralSections.symmMark5 k μ W t₀ w
local notation "sN" => HalfSupportToBands1To8StructuralSections.symmMoment w

private def bridgeFloor (p : State R) (flat : R) (once : Bool) :=
  if once then p.t-p.c-p.a-p.w else p.t-p.c-p.a-2*p.w-flat

private theorem bottomAccount (leaf : Leaf) (a : ProbePair T) (j : Fin n) :
    (sN).val (fun u => (sZ u).kind.b*W j (sZ u).l)=(S).b*sp j := by
  let bot := HalfSupportToBands1To8.onBottom dg m₀ (W j)
  have roles := HalfSupportToBands1To8StructuralSections.finiteSymmBottomRoles T leaf
  have point (u : PosSupp w × Bool) : (sZ u).kind.b*W j (sZ u).l=(sZ u).total bot := by
    obtain ⟨i,u₂,l⟩ := roles u
    change decide (dg (sZ u).i=m₀)=false at i
    change decide (dg (sZ u).j=m₀)=false at u₂
    change ((decide (dg (sZ u).l=m₀))=true ↔ (sZ u).kind=.mixed) at l
    have ni := _root_.of_decide_eq_false i; have nj := _root_.of_decide_eq_false u₂
    simp only [Mark.total,bot,HalfSupportToBands1To8.onBottom,ni,nj,ite_false]
    by_cases mx : (sZ u).kind=.mixed
    · have h := _root_.of_decide_eq_true (l.mpr mx); simp only [mx,Kind.b,h,ite_true]; grind only
    · have h : ¬ dg (sZ u).l=m₀ := fun eq => mx (l.mp (decide_eq_true eq))
      simp only [h,ite_false]; cases e : (sZ u).kind <;> dsimp only [Kind.b] <;> grind only
  have bm := bottomMass_leaf T leaf
  have co : bottomMass μ W w m₀=(S).b := bm.1.trans (faceState_coords k μ one W β w).2.2.2.2.2.2.2.1.symm
  have bp : 0<bottomMass μ W w m₀ := bm.1 ▸ bm.2
  rw [funext point,←co]
  calc
    _ = (Vμ).val (fun x => pr x*bot x) := HalfSupportToBands1To8StructuralSections.finiteSymmPaidMarginal T a.h bot _ rfl
    _ = paidTest μ w bot := fsum_congr fun _ => by grind only
    _ = _ := by unfold spoke; rw [← Semiring.mul_assoc,Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt bp)),Semiring.one_mul]

private theorem bridgeBounds (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) {j : Fin n} (br : J j) :
    let c := bridgeFloor S Flat (r==.once)
    c-eta S≤(S).b*sp j ∧ c-(S).Q≤(S).b*sp j := by
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  obtain ⟨ch,_,strict,oc⟩ := forkFacts T fr guard
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat strict
  let once := r==.once
  have roles := HalfSupportToBands1To8StructuralSections.finiteBridgeRoles T leaf sat ch strict once
    (fun e => oc (beq_iff_eq.mp e)) (h := a.h) br
  let lost := fun u : PosSupp w × Bool => (sZ u).kind.Q*(1-W j (sZ u).i)
  let hit := fun u : PosSupp w × Bool => (sZ u).kind.w*(sZ u).total (W j)
  have bc : (sN).val (fun u => (sZ u).kind.b)=(S).b := g.mixed
  have qc : (sN).val (fun u => (sZ u).kind.Q)=(S).Q := g.wing
  have wc : (sN).val (fun u => (sZ u).kind.w)=(S).w := g.neither
  have nc : (sN).val (fun u => (sZ u).kind.n)=Cen := g.center
  have row : (sN).val (fun u => (sZ u).total (W j))=(S).t-(S).c := by
    have c := faceState_coords k μ one W β w
    rw [c.2.2.1,c.2.2.2.2.2.1]
    exact ((HalfSupportToBands1To8StructuralSections.finiteSymmPaidMarginal T a.h (W j) _ rfl).trans
      (HalfSupportToBands1To8StructuralSections.paid_row_eq T j)).trans (congrArg (· - _) br.1)
  have count (u : PosSupp w × Bool) : (sZ u).total (W j)≤
      (sZ u).kind.b*W j (sZ u).l+((sZ u).kind.b+(sZ u).kind.Q)+lost u+hit u := by
    have bi := T.box j (sZ u).i; have bj := T.box j (sZ u).j; have bl := T.box j (sZ u).l
    dsimp only [lost,hit,Mark.total]
    cases e : (sZ u).kind with
    | mixed =>
      have ze := (roles.2.1 u e).1
      dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
    | wing =>
      have geo := HalfSupportToBands1To8StructuralSections.bridge_wing_geometry T leaf br u e
      dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
    | center | ordinary | flat => dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
  have sum := (sN).mono count
  rw [row,(sN).add,(sN).add,(sN).add,(sN).add,bc,qc,bottomAccount T leaf a] at sum
  have la : (sN).val lost≤eta S := HalfSupportToBands1To8StructuralSections.wing_lost_le_eta T leaf q sat ch br
  have lq : (sN).val lost≤(S).Q := by
    rw [←qc]; apply (sN).mono; intro u; have b := T.box j (sZ u).i
    dsimp only [lost]; cases (sZ u).kind <;> dsimp only [Kind.Q] <;> grind only
  have eq : (S).b+(S).Q=(S).a := by dsimp only [State.a,State.Q]; grind only
  rw [eq] at sum
  change bridgeFloor S Flat once-_≤_ ∧ bridgeFloor S Flat once-_≤_
  unfold bridgeFloor; split
  · rename_i isOnce
    have cen : Cen=0 := once_no_centers T leaf sat q ch (oc (beq_iff_eq.mp isOnce))
    have pt (u : PosSupp w × Bool) : hit u≤(sZ u).kind.w+2*(sZ u).kind.n := by
      have b := roles.1 (sZ u).i; have c := roles.1 (sZ u).j; have d := roles.1 (sZ u).l
      dsimp only [hit]
      cases e : (sZ u).kind with
      | ordinary | flat =>
        have h := roles.2.2.2.2 isOnce u (by first | exact Or.inl e | exact Or.inr e)
        dsimp only [Kind.w,Kind.n]; grind only
      | center | mixed | wing => dsimp only [Mark.total,Kind.w,Kind.n]; grind only
    have h := (sN).mono pt; rw [(sN).add,(sN).scale,wc,nc,cen] at h; grind only
  · have h : (sN).val hit≤2*(S).w+Flat :=
      HalfSupportToBands1To8StructuralSections.bridge_hit_le T leaf sat ch strict br
    grind only

private theorem bridgeRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) :
    let p := S; let v := physicalInputs T a; let j := bridgeFloor p Flat (r==.once)
    0≤r107 p.b v.lj j (eta p) ∧ 0≤r108 p.b v.lj j p.Q ∧
      0≤r125 (p.b*(p.m-p.c-v.hp)-(p.b+Cen)*(j-eta p)) := by
  let v := physicalInputs T a
  let j := bridgeFloor S Flat (r==.once)
  have t := bridgeBounds T leaf sat a r fr guard a.bridgeMin
  change j-eta S≤(S).b*v.lj ∧ j-(S).Q≤(S).b*v.lj at t
  have rows := measuredSpokes T leaf sat a
  have floor : ((S).b+Cen)*v.lj≤v.jp := by have := rows.2.1; change 0≤v.jp-((S).b+Cen)*v.lj at this; grind only
  have dis : v.hp+v.jp≤(S).m-(S).c := by have := rows.2.2.1; change 0≤(S).m-(S).c-v.hp-v.jp at this; grind only
  have b := (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.2
  change 0<(S).b at b
  have n₀ : 0≤Cen := by apply (ν).nonneg; intro u; unfold flag; split <;> grind only
  have res := residual_spokes (Std.le_of_lt b) (show 0≤(S).b+Cen by grind only) dis floor t.1 t.2
  exact ⟨by change 0≤(S).b*v.lj-j+eta S; grind only,
    by change 0≤(S).b*v.lj-j+(S).Q; grind only,res.1⟩
open StepKKTToLeaf4MiddleShort (StepKKTMiddleShortContext)
private def spreadContext (leaf : Leaf) (sat : Sat) : StepKKTMiddleShortContext n where
  hK := k
  μ := μ
  hp := T.pos
  one := one
  W := W
  β := β
  feas := ⟨T.symm,T.box,T.cap⟩
  A_mask := AdmissibleZero μ W β
  w := w
  face := T.face
  rows i := (T.equal_row_cost i).trans (ExtremalPriceCeilingAndBottomLaws.equalRowCost_value T)
  half_le := T.density_ge
  β_lt := Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  hs := T.mass_pos
  m := m₀
  D := D₀
  q := q₀
  hD_ge := le_argMax k dg
  hm_le := argMin_le k dg
  botAnchor := botAnchor k μ W
  hbot_deg := rfl
  hbot_price := rfl
  hD_attained := ⟨topAnchor k μ W,rfl⟩
  hord := by
    have mt : m₀<t₀ := leaf.2.1.interior.1
    have td : t₀<D₀ := leaf.2.1.interior.2
    grind only
  hq_bounds := ⟨(finiteGraphonTests T leaf sat (h := topAnchor k μ W) rfl).vertex.interior.half,ExtremalPriceCeilingAndBottomLaws.price_lt_one T _⟩
  hp_le := fun i => ((price_ceiling_and_bottom T leaf sat).1 i).2
  hL_sat := sat
  hbot_mixed := by
    intro i j l pos di
    let u : PosSupp w := ⟨(i,j,l),pos⟩
    have top := no_bottom_outside_mixed T leaf u (Or.inl di)
    change dg i=D₀ ∨ dg j=D₀ ∨ dg l=D₀ at top
    have e : dg i+dg j+dg l=β := (posSupp_tight T.face u).2
    have md : m₀<D₀ := Std.lt_trans leaf.2.1.interior.1 leaf.2.1.interior.2
    grind only
private def midPick {m : Nat} (d : Fin m → R) (t : R) (z : Triple m) :=
  if d z.1=t then z.1 else if d z.2.1=t then z.2.1 else z.2.2

private def higher {m : Nat} (d : Fin m → R) (W : Kernel m R) (j x y : Fin m) :=
  if d x<d y then W j y else if d y<d x then W j x else (W j x+W j y)/2

private def wingRow {m : Nat} (P : Fin m → Prop) (d : Fin m → R) (W : Kernel m R) (j : Fin m) (z : Triple m) :=
  if P z.1 then higher d W j z.2.1 z.2.2 else if P z.2.1 then higher d W j z.1 z.2.2 else higher d W j z.1 z.2.1

private theorem mixedMiddle {m : Nat} (C : StepKKTMiddleShortContext m) (u : PosSupp C.w) (hu : C.isU u.val) :
    (Mixed.rot C.isB u.val).1=midPick C.d C.t u.val := by
  have dTop {x} (h : C.isH x) : C.d x≠C.t := by have := C.t_lt_D; change C.d x=C.D at h; grind only
  have dBot {x} (h : C.isL x) : C.d x≠C.t := by have := C.m_lt_t; change C.d x=C.m at h; grind only
  have nTop {x} (h : C.isH x) : ¬C.isB x := fun e => dTop h e.1
  have nBot {x} (h : C.isL x) : ¬C.isB x := fun e => dBot h e.1
  rcases C.isU_slots u.property hu with ⟨l,⟨t,b⟩|⟨b,t⟩⟩|⟨l,⟨t,b⟩|⟨b,t⟩⟩|⟨l,⟨t,b⟩|⟨b,t⟩⟩
  all_goals simp only [Mixed.rot,midPick,b,b.1,dTop t,dBot l,nTop t,nBot l,ite_true,ite_false]

private theorem higher_flip {m : Nat} (C : StepKKTMiddleShortContext m) (j x y : Fin m) :
    higher C.d C.W j x y=higher C.d C.W j y x := by
  unfold higher; repeat' split <;> first | rfl | grind only

private theorem sideMeasured {m : Nat} (C : StepKKTMiddleShortContext m) (j x y : Fin m) :
    (Mixed.side C true x y).val (C.W j)=higher C.d C.W j x y := by
  dsimp only [Mixed.side,higher]
  repeat' split
  all_goals dsimp only [Mixed.point,Mixed.average,ite_true] <;> grind only

private theorem wingMeasured {m : Nat} (C : StepKKTMiddleShortContext m) (j : Fin m) (z : Triple m) :
    (Mixed.side C true (Mixed.rot C.isH z).2.1 (Mixed.rot C.isH z).2.2).val (C.W j)=
      wingRow C.isH C.d C.W j z := by
  rw [sideMeasured]
  by_cases t : C.isH z.1
  · simp only [Mixed.rot,wingRow,t,ite_true]
  · by_cases s : C.isH z.2.1
    · simp only [Mixed.rot,wingRow,t,s,ite_true,ite_false]; exact higher_flip C ..
    · simp only [Mixed.rot,wingRow,t,s,ite_false]

/-- Rotate the mixed atom to its unique middle vertex and project its partner
against the higher wing endpoint. On ties the two oriented averages agree. -/
private theorem contactMeasured (leaf : Leaf) (sat : Sat) :
    let C := spreadContext T leaf sat
    Mixed.cross C (Mixed.B C) (Mixed.U C)=HalfSupportToBand0.mixedWingContact T := by
  let C := spreadContext T leaf sat
  have te : C.t=t₀ := by change β-D₀-m₀=t₀; grind only
  change (ν).val (fun u => if C.isU u.val then (ν).val (fun z => if C.isQ z.val then
    (Mixed.side C true (Mixed.rot C.isH z.val).2.1 (Mixed.rot C.isH z.val).2.2).val
      (C.W (Mixed.rot C.isB u.val).1) else 0) else 0)=
    (ν).val (fun u => if hasTop k μ W u.val ∧ hasBot k μ W u.val then (ν).val (fun z =>
      if hasTop k μ W z.val ∧ ¬hasBot k μ W z.val then
        wingRow C.isH C.d C.W (midPick C.d t₀ u.val) z.val else 0) else 0)
  apply congrArg (ν).val; funext u
  by_cases hu : C.isU u.val
  · have mx : hasTop k μ W u.val ∧ hasBot k μ W u.val := ⟨no_bottom_outside_mixed T leaf u hu,hu⟩
    simp only [hu,mx,ite_true]
    have em := mixedMiddle C u hu; rw [te] at em
    rw [em]; apply congrArg (ν).val; funext z
    by_cases wz : C.isQ z.val
    · have wg : hasTop k μ W z.val ∧ ¬hasBot k μ W z.val := ⟨wz.2,wz.1⟩
      simp only [wz,wg,ite_true]; exact wingMeasured C _ _
    · have nw : ¬(hasTop k μ W z.val ∧ ¬hasBot k μ W z.val) := fun s => wz ⟨s.2,s.1⟩
      simp only [wz,nw,ite_false]
  · have nx : ¬(hasTop k μ W u.val ∧ hasBot k μ W u.val) := fun s => hu s.2
    simp only [hu,nx,ite_false]


private theorem contactRow (leaf : Leaf) (sat : Sat) (a : ProbePair T) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o) (guard : Guard r) :
    let p := S; let v := physicalInputs T a
    0≤r076 p.T p.b (p.b*(p.a+hits r o*p.w-p.F)-p.a*(p.α-p.Q)) p.a p.A (K p) v.adj := by
  have f := forkFacts T fr guard
  have ch := f.1
  let C := spreadContext T leaf sat
  have hD : dg (topAnchor k μ W)=D₀ := rfl
  have M := finiteMarking T leaf sat hD
  have bMeas (u : PosSupp w) : (Z u).kind.b=C.indT C.isU u.val := by
    have bt := no_bottom_outside_mixed T leaf u
    have mx := (mark5_kinds k μ W t₀ u bt).1
    by_cases bot : hasBot k μ W u.val
    · rw [mx.mpr ⟨bt bot,bot⟩]; exact (ite_eq_left bot).symm
    · have nb : ¬(Z u).kind=.mixed := fun e => bot (mx.mp e).2
      rw [show C.indT C.isU u.val=0 from ite_eq_right bot]
      cases e : (Z u).kind <;> first | rfl | exact False.elim (nb e)
  have qMeas (u : PosSupp w) : (Z u).kind.Q=C.indT C.isQ u.val := by
    have wing := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.1
    have eq : C.isQ u.val ↔ hasTop k μ W u.val ∧ ¬hasBot k μ W u.val := by
      change (¬hasBot k μ W u.val ∧ hasTop k μ W u.val) ↔ _; exact and_comm
    by_cases wq : hasTop k μ W u.val ∧ ¬hasBot k μ W u.val
    · rw [wing.mpr wq]; exact (ite_eq_left (eq.mpr wq)).symm
    · have nw : ¬(Z u).kind=.wing := fun e => wq (wing.mp e)
      rw [show C.indT C.isQ u.val=0 from ite_eq_right (fun h => wq (eq.mp h))]
      cases e : (Z u).kind <;> first | rfl | exact False.elim (nw e)
  have lift (f : Triple n → R) := (posSuppIntegral_lift (fun u => (T.face.table u).1) f).1
  have bEq : C.b=(S).b := (lift (C.indT C.isU)).symm.trans ((congrArg (ν).val (funext bMeas)).symm.trans M.mixed)
  have qEq : C.Q=(S).Q := (lift (C.indT C.isQ)).symm.trans ((congrArg (ν).val (funext qMeas)).symm.trans (wingMass M))
  have hh : C.ρ=1/2 := by change density μ W=1/2; have eq := ExtremalPriceCeilingAndBottomLaws.equalRowCost_value T; grind only
  obtain ⟨_,de,te,me,se,ce,_,_,_⟩ := faceState_coords k μ one W β w
  have aEq : C.a=(S).a := by change C.b+C.Q=_; rw [bEq,qEq]; dsimp only [State.a,State.Q]; grind only
  have tEq : C.t=(S).t := by rw [te]; change β-D₀-m₀=t₀; grind only
  have cEq : C.c=(S).c := by rw [ce]; change C.ρ-β*totalMarkedMass w=_; rw [hh]
  have al : C.α_phys=(S).α := by change D₀-C.c-C.s=(S).D-(S).c-(S).s; rw [cEq,de,se]; rfl
  have part : C.b+C.Q+C.wM=C.s := C.mass_partition
  rw [bEq,qEq,show C.s=(S).s from se.symm] at part
  have wEq : C.wM=(S).w := by dsimp only [State.Q] at part; grind only
  have co : Mixed.cross C (Mixed.B C) (Mixed.U C)=(physicalInputs T a).adj := contactMeasured T leaf sat
  have be : (S).β=β := (faceState_coords k μ one W β w).1
  have ee : C.eLam=K S := by
    have delta : C.dg=(S).g := by
      change D₀+C.t-2*C.ρ=_; rw [← de,tEq,hh]; dsimp only [State.D,State.t]; grind only
    have ue : C.u=(S).d := by change 3/2-β=_; change 3/2-(S).d=β at be; grind only
    have eta : C.η=0 := by change C.ρ-1/2=0; rw [hh]; grind only
    rw [StepKKTMiddleShortContext.eLam,delta,ue,eta,show C.A=(S).A from rfl,show C.s=(S).s from se.symm]
    dsimp only [K]; grind only
  have high : o=.high → C.β<3*C.t := by
    rintro rfl; rw [tEq]; change (S).β<3*(S).t at ord; rw [be] at ord; exact ord
  have cheap (i) (hi : C.isH i) : C.p i≤C.A := HalfSupportToBand0.cheap_on_top T leaf sat ch hi

  have budget (j) (jb : C.isB j) : C.t-C.c-C.a-hits r o*C.wM≤C.L_pi j+Mixed.miss C (Mixed.H C) j := by
    by_cases oc : r=.once
    · subst r
      apply Mixed.fromBridgeOnce C _ j jb
      intro i ib u nb
      have ib' : J i := ⟨ib.1.trans (tEq.trans (faceState_coords k μ one W β w).2.2.1),ib.2⟩
      have ord1 := f.2.2.2 rfl
      have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat f.2.2.1
      let x := u.val.1; let y := u.val.2.1; let z := u.val.2.2
      have mn (i : Fin n) (nb : dg i≠m₀) : m₀<dg i := by
        have h : m₀≤dg i := argMin_le k dg i; grind only
      have mx : m₀<dg x := mn x (fun e => nb.1 (Or.inl e))
      have my : m₀<dg y := mn y (fun e => nb.1 (Or.inr (Or.inl e)))
      have mz : m₀<dg z := mn z (fun e => nb.1 (Or.inr (Or.inr e)))
      have edges := (posSupp_tight T.face u).1
      have xy := HalfSupportToBand0.once_no_two T leaf q sat ch ord1 ib' mx my edges.1
      have yz := HalfSupportToBand0.once_no_two T leaf q sat ch ord1 ib' my mz edges.2.1
      have zx := HalfSupportToBand0.once_no_two T leaf q sat ch ord1 ib' mz mx edges.2.2
      have bx := T.box i x; have by' := T.box i y; have bz := T.box i z
      change W i x+W i y+W i z≤1
      by_cases hx : 0<W i x <;> by_cases hy : 0<W i y <;> by_cases hz : 0<W i z <;> grind only
    · have eq : hits r o=allowance o := by cases o <;> simp [hits,oc,allowance]
      rw [eq]; exact Mixed.bridgeBudget C o high j jb
  have result := Mixed.measuredContact C (hits r o) budget cheap
  rw [co,bEq,qEq,aEq,wEq,tEq,show C.m=(S).m from me.symm,al,show C.T=(S).T from rfl,
    show C.A=(S).A from rfl,ee] at result
  exact result

private def anchorEval (j : Bool) (z : Mark (Fin n)) (f : Fin n → R) :=
  if j then z.kind.b*f z.j+z.kind.n*f z.i else (z.kind.b+z.kind.Q)*f z.i

private theorem anchorPack (z : Mark (Fin n)) (f : Fin n → R) (fn : ∀ i, 0≤f i) :
    anchorEval false z f+anchorEval true z f≤z.total f := by
  have i := fn z.i; have j := fn z.j; have l := fn z.l
  dsimp only [anchorEval,Mark.total,ite_true,ite_false,Bool.false_eq_true]
  cases z.kind <;> dsimp only [Kind.b,Kind.n,Kind.Q] <;> grind only

private def anchorMeasure (j : Bool) : Moment (Fin n) R where
  val f := (ν).val fun u => anchorEval j (Z u) f
  add f g := by rw [←(ν).add]; apply congrArg (ν).val; funext u; unfold anchorEval; split <;> grind only
  scale c f := by rw [←(ν).scale]; apply congrArg (ν).val; funext u; unfold anchorEval; split <;> grind only
  mono h := by
    apply (ν).mono; intro u; have i := h (Z u).i; have k' := h (Z u).j
    unfold anchorEval; cases j <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
      cases (Z u).kind <;> dsimp only [Kind.b,Kind.Q,Kind.n] <;> grind only

local notation "Hd" => anchorMeasure T false
local notation "Jd" => anchorMeasure T true

private theorem anchorLaws (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    Mixed.on Hd (fun i => dg i=D₀) ∧ Mixed.on Jd J ∧ (Hd).mass=(S).a ∧ (Jd).mass=(S).b+Cen ∧
      (Hd).val sp=(physicalInputs T a).hp ∧ (Jd).val sp=(physicalInputs T a).jp := by
  obtain ⟨hm,bm⟩ := pushKindMass T leaf sat a
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩
  · intro f g h; dsimp only [anchorMeasure]; apply (ν).mono; intro u
    have pos := positions T leaf sat u
    change ((Z u).kind.b+(Z u).kind.Q)*f (Z u).i≤((Z u).kind.b+(Z u).kind.Q)*g (Z u).i
    cases e : (Z u).kind with
    | mixed => have := h _ (pos.1 e).1; dsimp only [Kind.b,Kind.Q]; grind only
    | wing => have := h _ (pos.2.1 e).1; dsimp only [Kind.b,Kind.Q]; grind only
    | ordinary | flat | center => dsimp only [Kind.b,Kind.Q]; grind only
  · intro f g h; dsimp only [anchorMeasure]; apply (ν).mono; intro u
    have pos := positions T leaf sat u
    change (Z u).kind.b*f (Z u).j+(Z u).kind.n*f (Z u).i≤(Z u).kind.b*g (Z u).j+(Z u).kind.n*g (Z u).i
    cases e : (Z u).kind with
    | mixed => have := h _ (pos.1 e).2.1; dsimp only [Kind.b,Kind.n]; grind only
    | center => have := h _ (pos.2.2 e).1; dsimp only [Kind.b,Kind.n]; grind only
    | ordinary | flat | wing => dsimp only [Kind.b,Kind.n]; grind only
  · simpa only [Moment.mass,anchorMeasure,anchorEval,ite_false,Bool.false_eq_true,Semiring.mul_one] using hm
  · simpa only [Moment.mass,anchorMeasure,anchorEval,ite_true,Semiring.mul_one] using bm

private theorem anchorMiss (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) {h j : Fin n} (hd : dg h=D₀) (jb : J j) (edge : 0<W h j) :
    (Hd).val (fun x => 1-W j x)+(Jd).val (fun x => 1-W h x)≤eta S := by
  let g := finiteGraphonTests T leaf sat a.top
  obtain ⟨cheap,_,strict,_⟩ := forkFacts T fr guard
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat strict
  have sg := fork_signs g.vertex.interior (HalfSupportToBands1To8StructuralSections.K_nonneg T leaf sat) strict
  let gap (x) := 1-W h x-W j x
  let cls (x) := dg x=D₀ ∨ J x
  let sel (x) := if cls x then gap x else 0
  have atH {x} (top : dg x=D₀) : sel x=1-W j x := by
    have ht := topZero T leaf hd x (Std.lt_of_lt_of_le (show t₀<D₀ from leaf.2.1.interior.2) (Std.le_of_eq top.symm))
    simp only [sel,show cls x from Or.inl top,ite_true,gap,ht]; grind only
  have atJ {x} (br : J x) : sel x=1-W h x := by
    have jt := HalfSupportToBand0.bridge_independent T leaf q sat cheap strict jb br
    simp only [sel,show cls x from Or.inr br,ite_true,gap,jt]; grind only
  have sn (x) : 0≤sel x := by
    by_cases c : cls x
    · rcases c with t|b
      · rw [atH t]; have := T.box j x; grind only
      · rw [atJ b]; have := T.box h x; grind only
    · simp only [sel,c,ite_false]; exact Std.le_refl _
  have on := anchorLaws T leaf sat a
  have he := Mixed.monoEq on.1 (fun _ x => (atH x).symm)
  have je := Mixed.monoEq on.2.1 (fun _ x => (atJ x).symm)
  rw [he,je]
  have marg := finiteMarking T leaf sat a.top
  have slice : (Hd).val sel+(Jd).val sel≤(Vμ).val (fun x => pr x*sel x) := by
    dsimp only [anchorMeasure]
    rw [←(ν).add]
    apply Std.le_trans _ (Std.le_of_eq (marg.marginal sel)); apply (ν).mono; intro u
    exact anchorPack (Z u) sel sn
  have cmp (x) : (S).T*(pr x*sel x)≤(S).A*((q₀-pr x)*gap x) := by
    have price := HalfSupportToBand0.ceiling_of_bottom T leaf sat x
    by_cases c : cls x
    · have low : pr x≤(S).A := c.elim (HalfSupportToBand0.cheap_on_top T leaf sat cheap)
          (physical_bridge_cheap T leaf sat)
      have h := mulL low (show 0≤q₀ from Std.le_of_lt g.vertex.interior.signs.2.1)
      have k' : (S).T*pr x≤(S).A*(q₀-pr x) := by
        change q₀*pr x≤q₀*(1-q₀) at h; change (2*q₀-1)*pr x≤(1-q₀)*(q₀-pr x); grind only
      have s := sn x; simp only [sel,c,ite_true] at s ⊢
      have := mulR k' s; grind only
    · simp only [sel,c,ite_false,Semiring.mul_zero]
      by_cases bot : dg x=m₀
      · rw [sat x bot]; grind only
      · have lb : m₀≤dg x := argMin_le k dg _
        have dis := exteriorDisjoint T hd jb.1 edge (show m₀<dg x by grind only)
        exact nn (Std.le_of_lt g.vertex.interior.signs.1) (nn (by grind only) (by dsimp only [gap]; grind only))
  have v := (Vμ).mono cmp
  have kg : (Vμ).val (fun x => (q₀-pr x)*gap x)=K S := HalfSupportToBand0.deficit_gap T hd jb.1
  rw [(Vμ).scale,(Vμ).scale,kg,←sg.2.2.2] at v
  have b := mulL slice (Std.le_of_lt sg.1)
  exact Std.not_lt.mp (fun bad => by have := OrderedRing.mul_lt_mul_of_pos_left bad sg.1; grind only)

private theorem pairRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) :
    let p := S; let v := physicalInputs T a; let B := p.b+Cen; let ψ := v.ah+v.aj-1
    0≤r115 B v.hp p.a v.jp (eta p) ψ ∧ 0≤r116 B v.hp p.a v.jp (eta p) ψ := by
  let v := physicalInputs T a
  let B := (S).b+Cen
  let ψ := sp a.h+sp a.j-1
  obtain ⟨oh,oj,hm,jm,hp,jp⟩ := anchorLaws T leaf sat a
  change (Jd).mass=B at jm; change (Hd).val sp=v.hp at hp; change (Jd).val sp=v.jp at jp
  have lh (h) (hd : dg h=D₀) : B-eta S≤(Jd).val (W h) := by
    obtain ⟨j,bj,e⟩ := zeroBlind_neighbors T (forkFacts T fr guard).2.1 hd
    have k' := anchorMiss T leaf sat a r fr guard hd bj e
    have nn' := (Hd).nonneg (fun x => show 0≤1-W j x by have := T.box j x; grind only)
    rw [(Jd).sub,(Jd).constVal,jm] at k'; grind only
  have lj (j) (jb : J j) : (S).a-eta S≤(Hd).val (W j) := by
    obtain ⟨_,h,hd,e⟩ := jb
    have k' := anchorMiss T leaf sat a r fr guard hd (show J j from ⟨by assumption,h,hd,e⟩) e
    have nn' := (Jd).nonneg (fun x => show 0≤1-W h x by have := T.box h x; grind only)
    rw [(Hd).sub,(Hd).constVal,hm] at k'; grind only
  have lb := oh lh; have lb' := oj lj
  let cr := (Hd).val (fun h => (Jd).val (W h))
  have swap : cr=(Jd).val (fun j => (Hd).val (W j)) := by
    dsimp only [cr]; rw [Mixed.mSwap]
    exact congrArg (Jd).val (funext fun j => congrArg (Hd).val (funext fun h => T.symm h j))
  rw [(Hd).constVal,hm] at lb; rw [(Jd).constVal,jm,←swap] at lb'
  change (B-eta S)*(S).a≤cr at lb
  have vertex := (finiteGraphonTests T leaf sat a.top).vertex
  have pt (h j) (hd : dg h=D₀) (jb : J j) : ψ+W h j≤sp h+sp j := by
    have w := T.box h j
    by_cases e : 0<W h j
    · have := a.sumMin h j hd jb.1 e; dsimp only [ψ]; grind only
    · obtain ⟨j',b',hit⟩ := zeroBlind_neighbors T (forkFacts T fr guard).2.1 hd
      have m := a.sumMin h j' hd b'.1 hit
      have f : sp j'≤1 := (vertex.bottom j').2; have z : 0≤sp j := (vertex.bottom j).1
      dsimp only [ψ]; grind only
  have localH (h) (hd : dg h=D₀) : ψ*B+(Jd).val (W h)≤B*sp h+v.jp := by
    have l := oj (fun j jb => pt h j hd jb)
    rw [(Jd).add,(Jd).add,(Jd).constVal,(Jd).constVal,jm,jp] at l; grind only
  have l := oh localH
  rw [(Hd).add,(Hd).add,(Hd).constVal,(Hd).scale,(Hd).constVal,hm,hp] at l
  change ψ*B*(S).a+cr≤B*v.hp+v.jp*(S).a at l
  change 0≤r115 B v.hp (S).a v.jp (eta S) ψ ∧ 0≤r116 B v.hp (S).a v.jp (eta S) ψ
  dsimp only [r115,r116]; grind only
set_option maxHeartbeats 90000
include T in
private theorem oppositeDegree
   {a b d z : Fin n} (ab : 0 < W a b)
   (tight : degree μ W a + degree μ W b + degree μ W d = β)
   (za : 0 < W z a) (zb : 0 < W z b) : degree μ W z ≤ degree μ W d := by
 have bound := T.cap (z,a,b) ⟨za,ab,by rw [T.symm b z]; exact zb⟩
 unfold slots at bound; grind only

/-- An exterior tight triangle with no top loses at least two of its three
slots at any top probe. The argument counts slots, including repetitions. -/
private theorem noTop_pairs {h : Fin n}
   (hd : degree μ W h = maxDeg T.nonempty μ W) (u : PosSupp w)
   (nt : ¬ hasTop T.nonempty μ W u.1) :
   (0 < W h u.1.1 → ¬ 0 < W h u.1.2.1) ∧
   (0 < W h u.1.2.1 → ¬ 0 < W h u.1.2.2) ∧
   (0 < W h u.1.2.2 → ¬ 0 < W h u.1.1) := by
 obtain ⟨occ,e⟩ := SupportIndexedMarkLawsAndMoments.posSupp_tight T.face u
 unfold slots at e
 have z (i) : degree μ W i ≤ maxDeg T.nonempty μ W := le_argMax T.nonempty (degree μ W) i
 have one' := oppositeDegree T (z := h) occ.1 e
 have two := oppositeDegree T (z := h) (d := u.1.1) occ.2.1 (by grind only)
 have three := oppositeDegree T (z := h) (d := u.1.2.1) occ.2.2 (by grind only)
 have x := z u.1.1; have y := z u.1.2.1; have l := z u.1.2.2
 unfold hasTop at nt; grind only

include T in
private theorem topMiss {D t : R} {h : Fin n}
   (hd : degree μ W h = D) (high : ∀ i, t < degree μ W i → W h i = 0)
   {i : Fin n} (notJ : ¬ Bridge (degree μ W) W D t i)
   (di : t ≤ degree μ W i) : W h i = 0 := by
 by_cases eq : degree μ W i = t
 · apply Std.le_antisymm _ (T.box h i).1
   exact Std.not_lt.mp (fun hp => notJ ⟨eq,h,hd,hp⟩)
 · exact high i (by grind only)
private theorem uncovered {t : R} {h j : Fin n}
   (hd : degree μ W h = maxDeg T.nonempty μ W) (jd : degree μ W j = t)
   (high : ∀ i, t < degree μ W i → W h i = 0) {once : Bool}
   (exc : OnceFlat T.nonempty μ W w t j once) (u : PosSupp w)
   (miss : Missed T.nonempty μ W t once u.1) :
   AnySlot u.1 (fun i => ¬ 0 < W h i ∧ ¬ 0 < W j i) := by
 obtain ⟨occ,e⟩ := SupportIndexedMarkLawsAndMoments.posSupp_tight T.face u
 obtain ⟨ex,nJ,rule⟩ := miss
 obtain ⟨h12,h23,h31⟩ := noTop_pairs T hd u ex.1
 unfold slots at e
 have j12 := oppositeDegree T (z := j) occ.1 e
 have j23 := oppositeDegree T (z := j) (d := u.1.1) occ.2.1 (by grind only)
 have j31 := oppositeDegree T (z := j) (d := u.1.2.1) occ.2.2 (by grind only)
 rw [jd] at j12 j23 j31
 have noThree : ¬ AllSlots u.1 (fun i => 0 < W j i) := by
   intro all
   have ge : AllSlots u.1 (fun i => t ≤ degree μ W i) :=
     ⟨j23 all.2.1 all.2.2,j31 all.2.2 all.1,j12 all.1 all.2.1⟩
   rcases rule with yes | no
   · exact exc yes u ⟨ex,nJ,ge⟩ all
   · exact no ge
 have z1 := topMiss T hd high (i := u.1.1) (fun b => nJ (Or.inl b))
 have z2 := topMiss T hd high (i := u.1.2.1) (fun b => nJ (Or.inr (Or.inl b)))
 have z3 := topMiss T hd high (i := u.1.2.2) (fun b => nJ (Or.inr (Or.inr b)))
 have f1 (x : 0 < W j u.1.2.1) (y : 0 < W j u.1.2.2) : ¬ 0 < W h u.1.1 := by
   rw [z1 (j23 x y)]; exact Std.lt_irrefl
 have f2 (x : 0 < W j u.1.2.2) (y : 0 < W j u.1.1) : ¬ 0 < W h u.1.2.1 := by
   rw [z2 (j31 x y)]; exact Std.lt_irrefl
 have f3 (x : 0 < W j u.1.1) (y : 0 < W j u.1.2.1) : ¬ 0 < W h u.1.2.2 := by
   rw [z3 (j12 x y)]; exact Std.lt_irrefl
 unfold AnySlot; unfold AllSlots at noThree
 by_cases a : 0 < W h u.1.1 <;> by_cases b : 0 < W h u.1.2.1 <;>
   by_cases d : 0 < W h u.1.2.2 <;> grind only


private theorem pairCharge (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) {h j : Fin n} (hd : dg h=D₀) (jb : J j) (edge : 0<W h j) :
    (Hd).val (fun x => 1-W j x)+(Jd).val (fun x => 1-W h x)+keptMass S Cen Flat (r==.once)≤
      (S).b*(sp h+sp j-1)-(S).e := by
  let g := exteriorGap μ W m₀ h j
  let m := keptMass S Cen Flat (r==.once)
  let skip := Missed k μ W t₀ (r==.once)
  have f := forkFacts T fr guard
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat f.2.2.1
  have gn (x) : 0≤g x := by
    by_cases bot : dg x=m₀
    · simp only [g,exteriorGap,bot,ite_true]; exact Std.le_refl _
    · have mn : m₀≤dg x := argMin_le k dg _
      have d := exteriorDisjoint T hd jb.1 edge (show m₀<dg x by grind only)
      simp only [g,exteriorGap,bot,ite_false]; grind only
  have th {x} (top : dg x=D₀) : g x=1-W j x := by
    have v := leaf.2.1.interior
    have m' : m₀<D₀ := Std.lt_trans v.1 v.2
    have z := topZero T leaf hd x (Std.lt_of_lt_of_le (show t₀<D₀ from v.2) (Std.le_of_eq top.symm))
    simp only [g,exteriorGap,show dg x≠m₀ by grind only,ite_false,z]; grind only
  have tj {x} (br : J x) : g x=1-W h x := by
    have lm : m₀<t₀ := leaf.2.1.interior.1
    have t := br.1
    have z := HalfSupportToBand0.bridge_independent T leaf q sat f.1 f.2.2.1 jb br
    simp only [g,exteriorGap,show dg x≠m₀ by grind only,ite_false,z]; grind only
  obtain ⟨oh,oj,_⟩ := anchorLaws T leaf sat a
  rw [Mixed.monoEq oh (fun _ x => (th x).symm),Mixed.monoEq oj (fun _ x => (tj x).symm)]
  have mass : keptMass S Cen Flat (r==.once)=roleMass w skip := by
    dsimp only [skip]; rw [missed_mass T]
    change (if r==.once then (S).w-Cen else (S).w-Cen-Flat)=(S).w-Cen-(if r==.once then 0 else Flat)
    split <;> grind only
  have pt (u : PosSupp w) : anchorEval false (Z u) g+anchorEval true (Z u) g+flag (skip u.val)≤(Z u).total g := by
    have a1 := gn (Z u).i; have b1 := gn (Z u).j; have c1 := gn (Z u).l
    by_cases pay : skip u.val
    · have hole := uncovered T hd jb.1 (topZero T leaf hd) (physicalOnceFlat T leaf sat q jb guard) u pay
      have noTop := pay.1.1; have noBot := pay.1.2; have noJ := pay.2.1
      have kinds := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
      have noM : (Z u).kind≠.mixed := fun e => noTop ((kinds.1.mp e).1)
      have noW : (Z u).kind≠.wing := fun e => noTop ((kinds.2.1.mp e).1)
      have noC : (Z u).kind≠.center := fun e => noJ ((kinds.2.2.1.mp e).2)
      have agg : 1≤(Z u).total g := by
        rw [(mark5_perm k μ W t₀ u).total_eq]
        have unit (i) (ne : dg i≠m₀) (e : ¬0<W h i ∧ ¬0<W j i) : g i=1 := by
          have x := T.box h i; have y := T.box j i
          simp only [g,exteriorGap,ne,ite_false]; grind only
        have x := gn u.val.1; have y := gn u.val.2.1; have z := gn u.val.2.2
        rcases hole with hh|hh|hh
        · have := unit _ (fun e => noBot (.inl e)) hh; dsimp only [slots]; grind only
        · have := unit _ (fun e => noBot (.inr (.inl e))) hh; dsimp only [slots]; grind only
        · have := unit _ (fun e => noBot (.inr (.inr e))) hh; dsimp only [slots]; grind only
      simp only [flag,pay,ite_true,anchorEval,ite_false,Bool.false_eq_true]
      cases e : (Z u).kind <;> dsimp only [Kind.b,Kind.Q,Kind.n] <;> grind only
    · simp only [flag,pay,ite_false,Semiring.add_zero]; exact anchorPack (Z u) g gn
  have sum := (ν).mono pt
  rw [(ν).add,(ν).add] at sum
  rw [mass]
  apply Std.le_trans sum
  have m := finiteMarking T leaf sat a.top
  have be := (faceState_coords k μ one W β w).2.2.2.2.2.2.2.1
  have surplus : (S).e=D₀+t₀-2*(1/2-β*totalMarkedMass w)-3*totalMarkedMass w := by
    dsimp [faceState,MarkedToLP.state,State.e,faceBotProfile,MasterGlue.Profile.t]; grind only
  have bm := bottomMass_leaf T leaf
  have bp : 0<bottomMass μ W w m₀ := bm.1 ▸ bm.2
  have gs : (ν).val (fun u => (Z u).total g)=paidTest μ w g :=
    (m.marginal g).trans (fsum_congr fun x => (Semiring.mul_assoc (μ x) (pr x) (g x)).symm)
  rw [gs,gap_paid T bp h j,bm.1,←be,hd,jb.1,←surplus]
  exact Std.le_refl _

private def pairMoment (h j : Moment (Fin n) R) : Moment (Fin n × Fin n) R where
  val f := h.val fun x => j.val fun y => f (x,y)
  add f g := by simp only [Moment.add]
  scale c f := by simp only [Moment.scale]
  mono hfg := h.mono fun x => j.mono fun y => hfg (x,y)

private theorem totalPair {H B : Moment (Fin n) R} (f g : Fin n → R) (u : Fin n → Fin n → R)
    {a b J₁ ψ η pf hp jp : R}
    (hm : H.mass=a) (jm : B.mass=J₁) (ph : H.val f=hp) (pj : B.val g=jp)
    (bp : 0<b) (bJ : b≤J₁) (small : 2*η≤a)
    (box : ∀ i j, 0≤u i j ∧ u i j≤1)
    (hc : ∀ i, B.val (fun j => 1-u i j)≤η) (jc : ∀ j, H.val (fun i => 1-u i j)≤η)
    (base : ∀ i j, ψ≤f i+g j) (le : pf≤ψ)
    (paid : ∀ i j, 0<u i j → 1+ψ≤f i+g j ∧
      B.val (fun y => 1-u i y)+H.val (fun x => 1-u x j)≤b*(f i+g j-1-pf)) :
    0≤r120 J₁ hp a jp pf := by
  let dh i := B.val (fun j => 1-u i j)
  let dj j := H.val (fun i => 1-u i j)
  let pm := pairMoment H B
  have hs (i) : 0≤dh i ∧ dh i≤η := ⟨B.nonneg (fun j => by have := box i j; grind only),hc _⟩
  have js (j) : 0≤dj j ∧ dj j≤η := ⟨H.nonneg (fun i => by have := box i j; grind only),jc _⟩
  have scaleRight (meas : Moment (Fin n) R) (fac : R) (v : Fin n → R) : meas.val (fun i => v i*fac)=fac*meas.val v :=
    (congrArg meas.val (funext fun i => CommSemiring.mul_comm (v i) fac)).trans (meas.scale _ _)
  have F : pm.val (fun xy => f xy.1)=J₁*hp := by
    change H.val (fun i => B.val (fun _ => f i))=_
    simp only [Moment.constVal,jm,scaleRight,ph]
  have G : pm.val (fun xy => g xy.2)=a*jp := by
    change H.val (fun _ => B.val g)=_; rw [pj,H.constVal,hm,CommSemiring.mul_comm]
  have D : B.val dj=H.val dh := (Mixed.mSwap H B (fun i j => 1-u i j)).symm
  have U (i) : B.val (u i)=J₁-dh i := by dsimp only [dh]; rw [B.sub,B.constVal,jm]; grind only
  have V (j) : H.val (fun i => u i j)=a-dj j := by dsimp only [dj]; rw [H.sub,H.constVal,hm]; grind only
  have I : H.val (fun i => (J₁-dh i)*dh i)=pm.val (fun xy => u xy.1 xy.2*dh xy.1) := by
    apply congrArg H.val; funext i
    change (J₁-dh i)*dh i=B.val (fun j => u i j*dh i)
    rw [scaleRight B (dh i) (u i),U,CommSemiring.mul_comm]
  have E : B.val (fun j => (a-dj j)*dj j)=pm.val (fun xy => u xy.1 xy.2*dj xy.2) := by
    change _=H.val (fun i => B.val (fun j => u i j*dj j))
    rw [Mixed.mSwap]; apply congrArg B.val; funext j; rw [scaleRight,V,CommSemiring.mul_comm]
  have one : pm.mass=a*J₁ := by
    change H.val (fun _ => B.mass)=_; rw [jm,H.constVal,hm,CommSemiring.mul_comm]
  exact (paired_spoke_rows H.asTests B.asTests pm.asTests f g u dh dj bp bJ small
    hm jm one box hs js (fun _ => rfl) (fun _ => rfl) F G rfl rfl D rfl rfl I E base le paid).2.2

private theorem pairFraction (leaf : Leaf) (sat : Sat) (a : ProbePair T) (r : MainRole)
    (fr : fork r=true) (guard : Guard r) :
    let p := S; let v := physicalInputs T a
    0≤r120 (p.b+Cen) v.hp p.a v.jp ((p.e+keptMass p Cen Flat (r==.once))/p.b) := by
  let g := finiteGraphonTests T leaf sat a.top
  let H (i : Fin n) := if dg i=D₀ then i else a.h
  let B (i : Fin n) := if J i then i else a.j
  let u (i j : Fin n) : R := W (H i) (B j)
  let f (i : Fin n) : R := sp (H i)
  let s (j : Fin n) : R := sp (B j)
  let ψ := sp a.h+sp a.j-1
  let l := keptMass S Cen Flat (r==.once)
  let v := physicalInputs T a
  let pf := ((S).e+l)/(S).b
  have hr (i) : dg (H i)=D₀ := by unfold H; split <;> first | assumption | exact a.top
  have br (j) : J (B j) := by
    unfold B; split <;> first | assumption | exact ⟨a.mid,a.h,a.top,a.hit⟩
  obtain ⟨oh,oj,hm,jm,hp,jp⟩ := anchorLaws T leaf sat a
  have eH (F : Fin n → R) : (Hd).val (fun i => F (H i))=(Hd).val F :=
    Mixed.monoEq (f := fun i => F (H i)) (g := F) oh (fun i hi => by simp only [H,hi,ite_true])
  have eJ (F : Fin n → R) : (Jd).val (fun i => F (B i))=(Jd).val F :=
    Mixed.monoEq (f := fun i => F (B i)) (g := F) oj (fun i hi => by simp only [B,hi,ite_true])
  have dh (i) : (Jd).val (fun j => 1-u i j)=(Jd).val (fun j => 1-W (H i) j) := eJ (fun j => 1-W (H i) j)
  have dj (j) : (Hd).val (fun i => 1-u i j)=(Hd).val (fun i => 1-W (B j) i) := by
    dsimp only [u]; rw [eH (fun i => 1-W i (B j))]
    exact congrArg (Hd).val (funext fun i => congrArg (1-·) (T.symm _ _))
  have bp : 0<(S).b := (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.2
  have small := fork_signs g.vertex.interior (HalfSupportToBands1To8StructuralSections.K_nonneg T leaf sat)
    (forkFacts T fr guard).2.2.1
  have cn : 0≤Cen := by apply (ν).nonneg; intro i; unfold flag; split <;> grind only
  have pfle := (fractionRows T leaf sat a r fr guard).2.2
  change 0≤ψ-pf at pfle
  change 0≤r120 ((S).b+Cen) v.hp (S).a v.jp pf
  refine totalPair (H := Hd) (B := Jd) (a := (S).a) (b := (S).b) (J₁ := (S).b+Cen)
    (ψ := ψ) (η := eta S) (pf := pf) (hp := v.hp) (jp := v.jp) f s u hm jm
    ((eH sp).trans hp) ((eJ sp).trans jp) bp (by grind only) (Std.le_of_lt small.2.2.1)
    (fun i j => T.box (H i) (B j)) ?_ ?_ ?_ (by grind only) ?_
  · intro i; rw [dh]
    obtain ⟨j,jb,e⟩ := zeroBlind_neighbors T (forkFacts T fr guard).2.1 (hr i)
    have c := anchorMiss T leaf sat a r fr guard (hr i) jb e
    have nn' := (Hd).nonneg (fun x => show 0≤1-W j x by have := T.box j x; grind only)
    grind only
  · intro j; rw [dj]
    obtain ⟨_,h,ht,e⟩ := br j
    have c := anchorMiss T leaf sat a r fr guard ht (br j) e
    have nn' := (Jd).nonneg (fun x => show 0≤1-W h x by have := T.box h x; grind only)
    grind only
  · intro i j
    obtain ⟨j',b',hit⟩ := zeroBlind_neighbors T (forkFacts T fr guard).2.1 (hr i)
    have m := a.sumMin _ _ (hr i) b'.1 hit
    have f' : sp j'≤1 := (g.vertex.bottom j').2; have z : 0≤sp (B j) := (g.vertex.bottom _).1
    dsimp only [ψ,f,s]; grind only
  · intro i j e
    have h := a.sumMin _ _ (hr i) (br j).1 e
    have pg := pairCharge T leaf sat a r fr guard (hr i) (br j) e
    have pfid := cancelDiv ((S).e+l) bp
    change pf*(S).b=(S).e+l at pfid
    change _+_+l≤(S).b*(f i+s j-1)-(S).e at pg
    rw [dh,dj]
    exact ⟨by change 1+(sp a.h+sp a.j-1)≤sp (H i)+sp (B j); grind only,by grind only⟩

private def takeGaps {α : Type} (gaps : List Nat) (ls : List α) : List α :=
  gaps.foldr (fun g (next : List α → List α) ys => match ys.drop g with
    | [] => []
    | x::xs => x::next xs) (fun _ => []) ls

/-- Take a row, advance past it, and skip the specified number of rows before the next one. -/
def midSlice (ls : List (Nat × R)) (r : MainRole) :=
  takeGaps [63,11,0,0,0,0,0,0,0,0,0,offset101 r+6-85,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,2,4,4,0,0] ls

private def midBills (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) (n₁ φ : R) :=
  let once := r==.once; let B := p.b+n₁
  let l := keptMass p n₁ φ once; let ψ := v.ah+v.aj-1; let pf := (p.e+l)/p.b
  let low := p.A*(p.t+p.m)-2*(p.c-p.N+p.T*B/p.A-K p)
  let ord := 2*(1-B/p.A+eta p/p.A)-p.t-p.m
  let pd := 2*(p.c+3*p.s-B+eta p)-p.t-p.m
  let j := bridgeFloor p φ once; let res := p.b*(p.m-p.c-v.hp)-B*(j-eta p)
  let up := upperW p.a p.b p.Q p.w φ (p.w-n₁) (eta p)
  [(76,r076 p.T p.b (p.b*(p.a+hits r o*p.w-p.F)-p.a*(p.α-p.Q)) p.a p.A (K p) v.adj),
   (88,r088 p.N (p.c-p.A*p.t) (p.T*B/p.A) p.T p.Q (if once then 2*p.T*p.w else 0)),
   (89,r089 p.t B p.A (p.b/p.q) v.aj p.Q (eta p) l p.q),
   (90,r090 p.s p.t p.c B p.Q (eta p) l),
   (91,r091 low),
   (92,r092 ord),
   (93,r093 pd),
   (94,r094 p.Q low p.A v.pq),
   (95,r095 p.Q ord v.pq),
   (96,r096 p.Q pd v.pq),
   (97,r097 once (floorH p) p.A p.D p.m),
   (107,r107 p.b v.lj j (eta p)),
   (108,r108 p.b v.lj j p.Q),
   (109,r109 (p.m-p.c) p.b p.e p.Q v.ah p.w φ v.aj),
   (110,r110 v.hp p.a v.lh),
   (111,r111 v.jp B v.lj),
   (112,r112 (p.m-p.c) v.hp v.jp),
   (113,r113 p.a v.hp),
   (114,r114 B v.jp),
   (115,r115 B v.hp p.a v.jp (eta p) ψ),
   (116,r116 B v.hp p.a v.jp (eta p) ψ),
   (117,r117 p.b pf p.e l),
   (118,r118 p.e l p.b pf),
   (119,r119 ψ pf),
   (120,r120 B v.hp p.a v.jp pf),
   (122,r122 (basePQ p) up p.b n₁ v.lj v.pq),
   (123,r123 (basePQ p) up p.w p.β p.c n₁ φ v.pq),
   (125,r125 res),
   (128,r128 p.V p.T p.F p.Q p.M n₁ (v.pq+v.pn) φ),
   (133,r133 p.T p.Q p.w (p.w-n₁) p.E),
   (138,r138 n₁ p.A p.D p.m (floorH p) v.pn),
   (139,r139 n₁ (p.a/p.A) (eta p) p.A p.D p.m v.pn),
   (140,r140 n₁ p.c p.s p.a (eta p) p.D p.m v.pn)]


private theorem positions_empty_low (p : State R) (v : Inputs R) :
    midSlice (emitted p .b1 .low .empty v) .empty=midBills p v .low .empty
      (activeN p v .empty) (activeFlat p v .low .empty) := rfl

private theorem positions_empty_high (p : State R) (v : Inputs R) :
    midSlice (emitted p .b1 .high .empty v) .empty=midBills p v .high .empty
      (activeN p v .empty) (activeFlat p v .high .empty) := rfl

private theorem positions_once_low (p : State R) (v : Inputs R) :
    midSlice (emitted p .b1 .low .once v) .once=midBills p v .low .once
      (activeN p v .once) (activeFlat p v .low .once) := rfl

private theorem positions_once_high (p : State R) (v : Inputs R) :
    midSlice (emitted p .b1 .high .once v) .once=midBills p v .high .once
      (activeN p v .once) (activeFlat p v .high .once) := rfl

private theorem positions_center_low (p : State R) (v : Inputs R) :
    midSlice (emitted p .b1 .low .center v) .center=midBills p v .low .center
      (activeN p v .center) (activeFlat p v .low .center) := rfl

private theorem positions_center_high (p : State R) (v : Inputs R) :
    midSlice (emitted p .b1 .high .center v) .center=midBills p v .high .center
      (activeN p v .center) (activeFlat p v .high .center) := rfl

private theorem midLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    midSlice (emitted p (physicalBand b) o r v) r=midBills p v o r (activeN p v r) (activeFlat p v o r) := by
  rw [sameEmitted]
  cases r with
  | noncheap | noforkcheap | smallH => contradiction
  | empty => cases o with
    | low => exact positions_empty_low p v
    | high => exact positions_empty_high p v
  | once => cases o with
    | low => exact positions_once_low p v
    | high => exact positions_once_high p v
  | center => cases o with
    | low => exact positions_center_low p v
    | high => exact positions_center_high p v


/-- Every position is identified by its native row tag, including the shift after the three center-only rows. -/
theorem midTags (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    (midSlice (emitted p (physicalBand b) o r v) r).map Prod.fst=
      [76,88,89,90,91,92,93,94,95,96,97,107,108,109,110,111,112,113,114,115,116,117,118,119,120,122,123,125,128,133,138,139,140] := by
  rw [midLayout p v b o r fr]; rfl

/-- All signs use the same physical primitives, minimizing probes, and native strict role and order. -/
theorem emittedMidRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o) (guard : Guard r) :
    ∀ z∈midSlice (emitted S (physicalBand b) o r (physicalInputs T a)) r, 0≤z.2 := by
  have ms := modes T leaf sat a fr guard ord
  rw [midLayout _ _ _ _ _ fr,ms.1,ms.2]
  obtain ⟨h88,h89,h90,h97,h109,h122,h123,h128,h133⟩ := basics T leaf sat a r fr guard
  obtain ⟨h91,h92,h93,h94,h95,h96,h138,h139,h140⟩ := widthRows T leaf sat a r fr guard
  obtain ⟨h110,h111,h112,h113,h114⟩ := measuredSpokes T leaf sat a
  obtain ⟨h117,h118,h119⟩ := fractionRows T leaf sat a r fr guard
  obtain ⟨h107,h108,h125⟩ := bridgeRows T leaf sat a r fr guard
  have h76 := contactRow T leaf sat a o r fr ord guard
  obtain ⟨h115,h116⟩ := pairRows T leaf sat a r fr guard
  have h120 := pairFraction T leaf sat a r fr guard
  intro z hz
  simp only [midBills,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz|hz <;> rw [hz]
  · exact h76
  · exact h88
  · exact h89
  · exact h90
  · exact h91
  · exact h92
  · exact h93
  · exact h94
  · exact h95
  · exact h96
  · exact h97
  · exact h107
  · exact h108
  · exact h109
  · exact h110
  · exact h111
  · exact h112
  · exact h113
  · exact h114
  · exact h115
  · exact h116
  · exact h117
  · exact h118
  · exact h119
  · exact h120
  · exact h122
  · exact h123
  · exact h125
  · exact h128
  · exact h133
  · exact h138
  · exact h139
  · exact h140

/-- In the empty and once roles R126 needs no two-center interaction: the center spread is zero. -/
theorem emittedNoncenter126 (leaf : Leaf) (sat : Sat) (a : ProbePair T) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (which : r=.empty ∨ r=.once) (ord : StrictOrder S o) (guard : Guard r) :
    ∃ c : R, (emitted S (physicalBand b) o r (physicalInputs T a))[offset101 r+25]?=some (126,c) ∧ 0≤c := by
  let v := physicalInputs T a
  let p := S
  let n' := activeN p v r; let φ := activeFlat p v o r
  let j := bridgeFloor p φ (r==.once)
  let res := p.b*(p.m-p.c-v.hp)-(p.b+n')*(j-eta p)
  let bill := r126 p.a p.s p.α p.w p.b p.F n' (eta p) v.lj (p.w-n') res (v.pq+v.pn)
  have fr : fork r=true := by rcases which with e|e <;> subst r <;> rfl
  have ms := modes T leaf sat a fr guard ord
  have zero : n'=0 := by rcases which with e|e <;> subst r <;> exact Semiring.zero_mul _
  have mass : Cen=0 := ms.1.symm.trans zero
  have g := finiteGraphonTests T leaf sat a.top
  obtain ⟨_,_,_,pn,cap⟩ := markedAuxiliaryBounds g
  rw [(finiteRoleMasses T leaf).1,mass,Semiring.mul_zero] at cap
  have noSpread : v.pn=0 := Std.le_antisymm cap pn
  have spread : v.pq≤p.a*(p.s-p.α+p.w)-p.b*p.F := physical_product_spread T leaf sat
  have re := (bridgeRows T leaf sat a r fr guard).2.2
  have re' : 0≤res := by dsimp only [res,j,n',φ]; rw [ms.1,ms.2]; exact re
  refine ⟨bill,?_,?_⟩
  · rw [sameEmitted]; rcases which with e|e <;> subst r <;> cases o <;> rfl
  · dsimp only [bill,r126]; rw [zero,noSpread]; grind only
end Erdos1033.HalfSupportToBands1To8MidRows088To140
