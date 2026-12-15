import Erdos1033.HalfSupportToBands1To8Closure
import Erdos1033.HalfSupportToBands1To8StructuralSections

/-! Physical fork rows for all eight upper bands on the original minimizing probes.
The role-specific blocks are selected by `extraSlice`; the separate
shared-row module already handles R126 and R127. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

set_option quotPrecheck false
set_option linter.unusedSimpArgs false
noncomputable section

namespace Erdos1033.HalfSupportToBands1To8ExtraAndR126R127

open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost
open StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppMoment posSuppIntegral_lift posSupp_tight)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete HalfSupportToBands1To8Closure
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula MarkedBranch.Remaining
open MainStripBandAssembler AllNineBandsUnifiedStripRefutation Leaf4Bands1To8

local notation "R" => Real1033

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

private def mid (s : Bool) (f : V K → R) (x : V K) := if targetSum C s=2*C.d x then f x else 0

private theorem tied (s : Bool) (f : V K → R) :
    (pair C s true).val (mid C s f)=(pair C s false).val (mid C s f) := by
  dsimp only [pair,bindM]
  apply monoEq (grpOn C (fam C s)); intro z hz
  let x := (rWing C s z).2.1; let y := (rWing C s z).2.2
  have sm : C.d x+C.d y=targetSum C s := (wingGeom C s z hz).2.2.1
  change (side C true x y).val _=(side C false x y).val _
  unfold side; split
  · rfl
  · next ne =>
    have nx : targetSum C s≠2*C.d x := by grind only
    have ny : targetSum C s≠2*C.d y := by grind only
    split <;> simp only [point,mid,nx,ny,ite_false,ite_true,Bool.false_eq_true]

private theorem wingSpread (s : Bool) : (pair C s true).val C.d-(pair C s false).val C.d=
    if s then C.P_W else C.P_Q := by
  dsimp only [pair,bindM]
  rw [← Moment.sub]
  have e := monoEq (grpOn C (fam C s)) (f:=fun z =>
      (side C true (rWing C s z).2.1 (rWing C s z).2.2).val C.d-
      (side C false (rWing C s z).2.1 (rWing C s z).2.2).val C.d)
    (g:=fun z => absR (C.d (rWing C s z).2.1-C.d (rWing C s z).2.2))
    (fun z _ => (sideProps C _ _ C.d).2)
  rw [e]
  have w (p : V K → Prop) (z : Triple K) :
      absR (C.d (rot p z).2.1-C.d (rot p z).2.2) =
        if p z.1 then absR (C.d z.2.1-C.d z.2.2) else if p z.2.1 then absR (C.d z.2.2-C.d z.1)
        else absR (C.d z.1-C.d z.2.1) := by unfold rot; split <;> first | rfl | (split <;> rfl)
  cases s <;> simp only [grp,onSet,ite_true,Bool.false_eq_true,ite_false,fam,anchorClass,rWing,P_Q,P_W]
  all_goals
    rw [← raw]; apply congrArg (sm C).val; funext z
    split <;> rename_i h
    · simp only [indT,h,ite_true,Semiring.one_mul]; exact w _ _
    · simp only [indT,h,ite_false,Semiring.zero_mul]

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

/-- In both applications the anchor mass dominates the pair mass. This lets
two upper misses pay the upper square; the common midpoint square cancels. -/
private theorem square (s : Bool) (a : M (V K)) (anchor : on a (fun i => C.d i=anchorDeg C s))
    (ap : 0<a.mass) (mass : (pair C s true).mass≤a.mass) :
    cross C (pair C s true) (pair C s true)-cross C (pair C s false) (pair C s false)≤
      2*(pair C s true).val (miss C a) := by
  let u := pair C s true; let l := pair C s false
  let f (x y : V K) := mid C s (fun v => mid C s (C.W v) y) x
  have tieSquare : u.val (fun x => u.val (f x))=l.val (fun x => l.val (f x)) := by
    have inside (m : M (V K)) (x : V K) : m.val (f x)=mid C s (fun v => m.val (mid C s (C.W v))) x := by
      by_cases h : targetSum C s=2*C.d x
      · simp only [f,mid,ite_eq_left h]; rfl
      · simp only [f,mid,h,ite_false,Moment.constVal,Semiring.zero_mul]
    simp only [inside]
    rw [tied]; apply congrArg l.val; funext x
    unfold mid; split <;> first | exact tied C s (C.W x) | rfl
  have sub (x y : V K) : 0≤f x y ∧ f x y≤C.W x y := by
    unfold f mid; split <;> first | (split <;> have := C.W_nonneg x y <;> grind only) |
      (have := C.W_nonneg x y; grind only)
  have lower := l.mono (f:=fun x => l.val (f x)) (g:=fun x => l.val (C.W x))
    (fun x => l.mono fun y => (sub x y).2)
  have pw {x y : V K} (hx : targetSum C s≤2*C.d x) (hy : targetSum C s≤2*C.d y) :
      a.mass*(C.W x y-f x y)≤miss C a x+miss C a y := by
    have x0 := missNN C a x; have y0 := missNN C a y
    by_cases sm : targetSum C s=C.d x+C.d y
    · have tx : targetSum C s=2*C.d x := by grind only
      have ty : targetSum C s=2*C.d y := by grind only
      simp only [f,mid,ite_eq_left tx,ite_eq_left ty]; grind only
    · have ds : C.β<C.d x+C.d y+anchorDeg C s := by unfold targetSum at *; grind only
      have mul := OrderedRing.mul_le_mul_of_nonneg_left (C.W_le_one x y) (Std.le_of_lt ap)
      have n := OrderedRing.mul_nonneg (Std.le_of_lt ap) (sub x y).1
      by_cases e : 0<C.W x y
      · have := disjoint C anchor ds e; grind only
      · have := C.W_nonneg x y
        have zero : C.W x y=0 := by grind only
        rw [zero]; grind only
  have upp := upperOn C s (f:=fun x => u.val (fun y => a.mass*(C.W x y-f x y)))
    (g:=fun x => u.val (fun y => miss C a x+miss C a y)) fun x hx => upperOn C s fun y hy => pw hx hy
  simp only [Moment.scale,Moment.sub,Moment.add,Moment.constVal] at upp
  have comm : u.val (fun x => miss C a x*u.mass)=u.mass*u.val (miss C a) := by
    simpa only [CommSemiring.mul_comm (u.mass)] using u.scale u.mass (miss C a)
  rw [comm] at upp
  change _≤cross C l l at lower
  change a.mass*(cross C u u-u.val (fun x => u.val (f x)))≤_ at upp
  have m := OrderedRing.mul_le_mul_of_nonneg_right mass (u.nonneg (missNN C a))
  rw [← tieSquare] at lower
  have ml := OrderedRing.mul_le_mul_of_nonneg_left lower (Std.le_of_lt ap)
  apply Std.not_lt.mp; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_left bad ap
  change a.mass*(2*u.val (miss C a))<a.mass*(cross C u u-cross C l l) at this
  grind only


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


/-- One bridge hit suffices on an exterior mark; the actual mixed-to-wing contact is retained. -/
private theorem onceWingBounds
    (budget : ∀ j, C.isB j → C.t-C.c-C.a-1*C.wM≤C.L_pi j+miss C (H C) j) :
    let adj := cross C (B C) (U C)
    let mix := C.b*(C.a+1*C.wM-(C.t-C.m))-C.a*(C.α_phys-C.Q)
    0≤r077 mix adj C.wM C.Q C.P_Q ∧ 0≤r078 C.a C.Q mix C.P_Q adj C.wM := by
  let mix := C.b*(C.a+1*C.wM-(C.t-C.m))-C.a*(C.α_phys-C.Q)
  let mp := (U C).val (miss C (H C)); let mm := (Vq C).val (miss C (H C))
  let lb := (U C).val C.L_pi; let adj := cross C (B C) (U C)
  have j := bOn C (f:=fun _ => C.t-C.c-C.a-1*C.wM)
    (g:=fun j => C.L_pi j+miss C (H C) j) budget
  rw [Moment.constVal,rootMass,Moment.add] at j
  change (C.t-C.c-C.a-1*C.wM)*C.b≤(B C).val C.L_pi+(B C).val (miss C (H C)) at j
  have top := topRowBudget C; have bot := bottomBudgetQ C
  change mp+mm+_≤_ at top
  change (H C).val C.L_pi+(B C).val C.L_pi+lb≤C.b*(C.m-C.c) at bot
  have key : mp+mm+lb≤mix := by dsimp only [mix]; grind only
  have hn : 0≤mp := (U C).nonneg (missNN C (H C))
  have ln : 0≤mm := (Vq C).nonneg (missNN C (H C))
  have bn : 0≤lb := (U C).nonneg C.L_pi_nonneg
  have mx : 0≤mix := by grind only
  have u := qMarg C (U C); have v := qMarg C (Vq C); have p := wingSpread C false
  change (U C).val C.d-(Vq C).val C.d=C.P_Q at p
  have mass : (U C).mass=C.Q := pairMass C false true
  have vl : (Vq C).mass=C.Q := pairMass C false false
  have sq := square C false (H C) (fun h => hOn C h) (hMass C ▸ C.a_pos) (by
    rw [mass,hMass]; unfold a; have := C.b_nonneg; grind only)
  change cross C (U C) (U C)-cross C (Vq C) (Vq C)≤2*mp at sq
  have cost := crossCap C (U C) (N C)
  rw [mass,dMass] at cost; change _≤3*C.wM*C.Q at cost
  have vn := crossNN C (Vq C) (N C); have vb := crossNN C (Vq C) (B C)
  have vlow := crossNN C (Vq C) (L C)
  rw [mass,crossBottom,swap C (U C) (Vq C),swap C (U C) (B C)] at u
  rw [vl] at v
  have m₁ := missVal C (U C) (H C); rw [mass,hMass] at m₁
  have m₂ := missVal C (Vq C) (H C); rw [vl,hMass] at m₂
  change mp=_ at m₁; change mm=_ at m₂
  have spread : C.P_Q≤mix+adj+3*C.wM*C.Q := by dsimp only [adj,lb] at *; grind only
  have e := OrderedRing.mul_le_mul_of_nonneg_left spread (Std.le_of_lt C.a_pos)
  have qx := OrderedRing.mul_nonneg C.Q_nonneg mx
  dsimp only [r077,r078]; exact ⟨by grind only,by grind only⟩

end Mixed

private theorem mulNN {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

private theorem mulL {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc

private theorem mulR {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  OrderedRing.mul_le_mul_of_nonneg_right h hc

private theorem divCancel (x : R) {y : R} (hy : 0 < y) : x / y * y = x := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt hy)), Semiring.mul_one]

private def plusM {X : Type} (u v : Moment X R) : Moment X R where
  val f := u.val f + v.val f
  add f g := by rw [u.add, v.add]; grind only
  scale a f := by rw [u.scale, v.scale]; grind only
  mono h := OrderedAdd.add_le_add (u.mono h) (v.mono h)

private def project {X Y : Type} (σ : Moment X R) (d : X → R) (pos : ∀ i, 0 ≤ d i)
    (slot : X → Y) : Moment Y R where
  val f := σ.val (fun i => d i * f (slot i))
  add f g := by rw [← σ.add]; exact congrArg σ.val (funext fun _ => by grind only)
  scale c f := by rw [← σ.scale]; exact congrArg σ.val (funext fun _ => by grind only)
  mono h := σ.mono fun i => mulL (h (slot i)) (pos i)

private theorem projectOn {X Y : Type} {σ : Moment X R} {d : X → R} {pos : ∀ i, 0 ≤ d i}
    {slot : X → Y} {P : Y → Prop} (on : ∀ i, 0 < d i → P (slot i))
    {f g : Y → R} (agree : ∀ y, P y → f y ≤ g y) :
    (project σ d pos slot).val f ≤ (project σ d pos slot).val g := by
  apply σ.mono; intro i
  by_cases h : 0 < d i
  · exact mulL (agree _ (on i h)) (pos i)
  · have eq : d i = 0 := by have := pos i; grind only
    rw [eq, Semiring.zero_mul, Semiring.zero_mul]; exact Std.le_refl _

private def subMoment {X : Type} (σ : Moment X R) (P : X → Prop) : Moment (Subtype P) R where
  val f := σ.val (fun u => if h : P u then f ⟨u, h⟩ else 0)
  add f g := by rw [← σ.add]; congr 1; funext u; split <;> grind only
  scale c f := by rw [← σ.scale]; congr 1; funext u; split <;> grind only
  mono h := σ.mono fun u => by split <;> first | exact h _ | exact Std.le_refl _

private def prodMoment {X Y : Type} (m : Moment X R) (n : Moment Y R) : Moment (X × Y) R where
  val f := m.val (fun x => n.val (fun y => f (x, y)))
  add f g := by rw [← m.add]; exact congrArg m.val (funext fun _ => n.add ..)
  scale c f := by rw [← m.scale]; exact congrArg m.val (funext fun _ => n.scale ..)
  mono h := m.mono fun x => n.mono fun y => h (x, y)

private theorem momentSum {X : Type} {n : Nat} (σ : Moment X R) (f : Fin n → X → R) :
    σ.val (fun x => fsum (fun i => f i x)) = fsum (fun i => σ.val (f i)) := by
  unfold fsum; generalize List.finRange n = l
  induction l with
  | nil => change σ.val (fun _ => 0) = 0; rw [σ.constVal, Semiring.zero_mul]
  | cons i l ih => change σ.val (fun x => f i x + _) = σ.val (f i) + _; rw [σ.add, ih]

private theorem crossSwap {n : Nat} {W : Kernel n R} (a b : Moment (Fin n) R)
    (sym : ∀ i j, W i j = W j i) :
    a.val (fun i => b.val (W i)) = b.val (fun i => a.val (W i)) := by
  let δ (v i : Fin n) : R := if i = v then 1 else 0
  have basis (m : Moment (Fin n) R) (g : Fin n → R) :
      m.val g = fsum (fun i => m.val (δ i) * g i) := by
    calc
      _ = m.val (fun x => fsum (fun i => g i * δ i x)) := by
        apply congrArg m.val; funext x
        exact (fsum_indicator_mul x g).symm.trans (fsum_congr fun _ => CommSemiring.mul_comm _ _)
      _ = _ := by rw [momentSum]; apply fsum_congr; intro i; rw [m.scale, CommSemiring.mul_comm]
  rw [funext (fun x => basis b (W x)), momentSum]
  simp only [Moment.scale]
  rw [basis b (fun i => a.val (W i))]
  apply fsum_congr; intro i
  rw [show (fun x => W x i) = W i from funext (fun x => sym x i)]

section PhysicalSetup

variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)}
  (T : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w))

local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "pr" => price μ w
local notation "m₀" => minDeg k μ W
local notation "D₀" => maxDeg k μ W
local notation "t₀" => (β - m₀ - D₀)
local notation "q₀" => pr (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0
local notation "Z" => mark5 (w := w) k μ W t₀
local notation "Vμ" => vertMoment T.pos
local notation "ν" => posSuppMoment w
local notation "Sat" => BottomSaturated T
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
private theorem width_at (leaf : Leaf) (sat : Sat) (u : PosSupp w) :
    let C := spreadContext T leaf sat
    (Z u).kind.Q*(Z u).Δ dg=C.indT C.isQ u.val*C.qWingDiff u.val := by
  let C := spreadContext T leaf sat
  have wing := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.1
  have isQ : C.isQ u.val ↔ hasTop k μ W u.val ∧ ¬hasBot k μ W u.val := by
    change (¬hasBot k μ W u.val ∧ hasTop k μ W u.val) ↔ _; exact and_comm
  change _=C.indT C.isQ u.val*C.qWingDiff u.val
  by_cases qv : hasTop k μ W u.val ∧ ¬hasBot k μ W u.val
  · have kw := wing.mpr qv
    have nm : ¬(hasTop k μ W u.val ∧ hasBot k μ W u.val) := fun h => qv.2 h.2
    rw [kw,show C.indT C.isQ u.val=1 from ite_eq_left (isQ.mpr qv)]
    simp only [Kind.Q,Semiring.one_mul,mark5,qv.1,ite_true,sortPair,Mark.Δ,
      StepKKTMiddleShortContext.qWingDiff,StepKKTToLeaf4MiddleShort.absR]
    dsimp only [StepKKTMiddleShortContext.isH,StepKKTMiddleShortContext.d,C,spreadContext]
    repeat' split
    all_goals dsimp only; grind only
  · have nk := fun e => qv (wing.mp e)
    rw [show C.indT C.isQ u.val=0 from ite_eq_right (fun h => qv (isQ.mp h)),Semiring.zero_mul]
    cases e : (Z u).kind <;> first | exact False.elim (nk e) | exact Semiring.zero_mul _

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

theorem onceSpreadRows (leaf : Leaf) (sat : Sat) (a : ProbePair T)
    (o : MiddleOrder) (guard : StrictRole S (blindMass T) (centerMass T) .once) :
    let v := physicalInputs T a
    let j := (S).b * ((S).a + hits .once o * (S).w - (S).F) - (S).a * ((S).α - (S).Q)
    0 ≤ r077 j v.adj (S).w (S).Q v.pq ∧ 0 ≤ r078 (S).a (S).Q j v.pq v.adj (S).w := by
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
  have pd : C.P_Q=(sample T).PQ dg :=
    (lift (fun u => C.indT C.isQ u*C.qWingDiff u)).symm.trans
      (congrArg (ν).val (funext (width_at T leaf sat))).symm
  have co : Mixed.cross C (Mixed.B C) (Mixed.U C)=(physicalInputs T a).adj := contactMeasured T leaf sat
  have budget (j) (jb : C.isB j) : C.t-C.c-C.a-1*C.wM≤C.L_pi j+Mixed.miss C (Mixed.H C) j := by
    apply Mixed.fromBridgeOnce C _ j jb
    intro i ib u nb
    have ib' : Bridge dg W D₀ t₀ i := ⟨ib.1.trans (tEq.trans (faceState_coords k μ one W β w).2.2.1),ib.2⟩
    have ord1 := guard.2.2.2
    have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat guard.2.2.1
    let x := u.val.1; let y := u.val.2.1; let z := u.val.2.2
    have mn (i : Fin n) (nb : dg i≠m₀) : m₀<dg i := by
      have h : m₀≤dg i := argMin_le k dg i; grind only
    have mx : m₀<dg x := mn x (fun e => nb.1 (Or.inl e))
    have my : m₀<dg y := mn y (fun e => nb.1 (Or.inr (Or.inl e)))
    have mz : m₀<dg z := mn z (fun e => nb.1 (Or.inr (Or.inr e)))
    have edges := (posSupp_tight T.face u).1
    have xy := HalfSupportToBand0.once_no_two T leaf q sat guard.1 ord1 ib' mx my edges.1
    have yz := HalfSupportToBand0.once_no_two T leaf q sat guard.1 ord1 ib' my mz edges.2.1
    have zx := HalfSupportToBand0.once_no_two T leaf q sat guard.1 ord1 ib' mz mx edges.2.2
    have bx := T.box i x; have by' := T.box i y; have bz := T.box i z
    change W i x+W i y+W i z≤1
    by_cases hx : 0<W i x <;> by_cases hy : 0<W i y <;> by_cases hz : 0<W i z <;> grind only
  have paid := Mixed.onceWingBounds C budget
  dsimp only at paid
  rw [co,bEq,qEq,aEq,wEq,tEq,show C.m=(S).m from me.symm,al,pd] at paid
  exact paid

private def onceSpreadBlock (p : State R) (v : Inputs R) (o : MiddleOrder) : List (Nat × R) :=
  let j := p.b * (p.a + hits .once o * p.w - p.F) - p.a * (p.α - p.Q)
  [(77, r077 j v.adj p.w p.Q v.pq), (78, r078 p.a p.Q j v.pq v.adj p.w)]

private theorem onceSpreadLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) :
    ((emitted p (physicalBand b) o .once v).drop 64).take 2 = onceSpreadBlock p v o := by
  rw [sameEmitted]; cases o <;> rfl

/-- Emitted `R077` and `R078` on the `once` branch, both orders, all 8 bands. -/
theorem emittedOnceSpread (leaf : Leaf) (sat : Sat) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder)
    (guard : StrictRole S (blindMass T) (centerMass T) .once) :
    ∀ z ∈ ((emitted S (physicalBand b) o .once (physicalInputs T a)).drop 64).take 2, 0 ≤ z.2 := by
  rw [onceSpreadLayout]
  obtain ⟨h77, h78⟩ := onceSpreadRows T leaf sat a o guard
  intro z hz
  cases o <;> simp only [onceSpreadBlock, List.mem_cons, List.not_mem_nil, or_false] at hz <;>
    (rcases hz with hh | hh <;> rw [hh] <;> first | exact h77 | exact h78)

private abbrev isTop (i : Fin n) := dg i = D₀
private abbrev isJ (j : Fin n) := Bridge dg W D₀ t₀ j

private theorem vertMass : (Vμ).mass = 1 :=
  KKTToSection.vertexMoment_mass μ T.pos one

private theorem mixedMass (leaf : Leaf) (sat : Sat) :
    (ν).val (fun u => (Z u).kind.b) = (S).b :=
  (finiteMarking T leaf sat (h := topAnchor k μ W) rfl).mixed

private theorem neitherMass (leaf : Leaf) (sat : Sat) :
    (ν).val (fun u => (Z u).kind.w) = (S).w :=
  (finiteMarking T leaf sat (h := topAnchor k μ W) rfl).neither

private theorem wingMass (leaf : Leaf) (sat : Sat) :
    (ν).val (fun u => (Z u).kind.Q) = (S).Q := by
  have M := finiteMarking T leaf sat (h := topAnchor k μ W) rfl
  have hm : (ν).val (fun u => (Z u).kind.b) = (S).b := M.mixed
  have hn : (ν).val (fun u => (Z u).kind.w) = (S).w := M.neither
  have hs : (ν).val (fun _ => (1 : R)) = (S).s := M.mass
  have sum : (ν).val (fun u => (Z u).kind.b) + (ν).val (fun u => (Z u).kind.Q) +
      (ν).val (fun u => (Z u).kind.w) = (S).s := by
    rw [← (ν).add, ← (ν).add, ← hs]
    apply congrArg (ν).val; funext u
    cases (Z u).kind <;> dsimp only [Kind.b, Kind.Q, Kind.w] <;> grind only
  dsimp only [State.Q, State.a]; grind only

private theorem marginalPaid (leaf : Leaf) (sat : Sat) (f : Fin n → R) :
    (ν).val (fun u => (Z u).total f) = (Vμ).val (fun i => pr i * f i) :=
  (finiteMarking T leaf sat (h := topAnchor k μ W) rfl).marginal f

private theorem botMassPos (leaf : Leaf) : 0 < bottomMass μ W w m₀ := by
  obtain ⟨e, pos⟩ := bottomMass_leaf T leaf
  exact e ▸ pos

private theorem bottomNumerator (leaf : Leaf) (i : Fin n) :
    (Vμ).val (MarkedToLP.onBottom (bottomLevel T) (fun x => pr x * W i x)) = (S).b * spoke μ W w m₀ i := by
  have ⟨mb, _⟩ := bottomMass_leaf T leaf
  have bp := botMassPos T leaf
  have eq : mean μ (MarkedToLP.onBottom (bottomLevel T) (fun x => pr x * W i x)) =
      paidTest μ w (HalfSupportToBands1To8.onBottom dg m₀ (W i)) := by
    apply fsum_congr; intro x
    by_cases bot : dg x = m₀ <;>
      simp only [MarkedToLP.onBottom, bottomLevel, HalfSupportToBands1To8.onBottom, bot, decide_true,
        decide_false, Bool.false_eq_true, ite_true, ite_false] <;> grind only
  change mean μ _ = _
  rw [eq, show (S).b = bottomMass μ W w m₀ from mb.symm]
  unfold spoke; rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt bp)), Semiring.one_mul]

private theorem ofRawSlot {P : Fin n → Prop} (u : PosSupp w) :
    AnySlot u.val P ↔ P (Z u).i ∨ P (Z u).j ∨ P (Z u).l := by
  have e := mark5_perm k μ W t₀ u
  rcases e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    (rw [h1, h2, h3]; unfold AnySlot; grind only)

private theorem centerBridgeSlot (u : PosSupp w) (ce : (Z u).kind = .center) : isJ T (Z u).i := by
  dsimp only [mark5] at ce ⊢
  by_cases h1 : hasTop k μ W u.1 ∧ hasBot k μ W u.1
  · simp only [h1, ite_true] at ce; repeat' split at ce
    all_goals contradiction
  · simp only [h1, ite_false] at ce ⊢
    by_cases h2 : hasTop k μ W u.1
    · simp only [h2, ite_true] at ce; repeat' split at ce
      all_goals contradiction
    · simp only [h2, ite_false] at ce ⊢
      by_cases h3 : AnySlot u.1 (Bridge dg W D₀ t₀)
      · simp only [h3, ite_true] at ce ⊢
        by_cases b1 : isJ T u.1.1
        · simp only [b1, ite_true]
        · simp only [b1, ite_false]
          by_cases b2 : isJ T u.1.2.1
          · simp only [b2, ite_true]
          · simp only [b2, ite_false]
            rcases h3 with ha | hb | hc
            · exact False.elim (b1 ha)
            · exact False.elim (b2 hb)
            · exact hc
      · simp only [h3, ite_false] at ce; split at ce <;> contradiction

private theorem slotPositions (leaf : Leaf) (sat : Sat) (u : PosSupp w) :
    let z := Z u
    (z.kind = .mixed → dg z.i = D₀ ∧ isJ T z.j ∧ dg z.l = m₀) ∧
    (z.kind = .wing → dg z.i = D₀ ∧ dg z.j < t₀ ∧ dg z.l < t₀ ∧ dg z.l ≤ dg z.j ∧ dg z.j + dg z.l = m₀ + t₀) ∧
    (z.kind = .center → isJ T z.i ∧ m₀ < dg z.j ∧ m₀ < dg z.l ∧ dg z.l ≤ dg z.j ∧ dg z.j + dg z.l = D₀ + m₀) := by
  let z := Z u
  have M := finiteMarkLaws T leaf sat (h := topAnchor k μ W) rfl u
  have score : dg z.i + dg z.j + dg z.l = β :=
    ((mark5_perm k μ W t₀ u).total_eq dg).trans (posSupp_tight T.face u).2
  obtain ⟨_, de, te, me, _, _, _, _, _⟩ := faceState_coords k μ one W β w
  have ks := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
  refine ⟨?_, ?_, ?_⟩
  · intro mx
    have sup := M.support; rw [mx] at sup
    have a : dg z.i = D₀ := sup.1.trans de
    have b : isJ T z.j := sup.2.1
    have j : dg z.j = t₀ := b.1
    exact ⟨a, b, by change dg z.l = m₀; grind only⟩
  · intro wi
    have sup := M.support; rw [wi] at sup
    have pair : dg z.j + dg z.l = m₀ + t₀ := sup.1.trans (by rw [me, te])
    have nb := (ks.2.1.mp wi).2
    have nbot : ¬(dg z.i = m₀ ∨ dg z.j = m₀ ∨ dg z.l = m₀) :=
      fun h => nb ((ofRawSlot T (P := fun i => dg i = m₀) u).mpr h)
    have lj : m₀ ≤ dg z.j := argMin_le k dg z.j
    have ll : m₀ ≤ dg z.l := argMin_le k dg z.l
    exact ⟨by change dg z.i = D₀; grind only, by grind only, by grind only, sup.2.1, pair⟩
  · intro ce
    have sup := M.support; rw [ce] at sup
    have br : isJ T z.i := centerBridgeSlot T u ce
    have pair : dg z.j + dg z.l = D₀ + m₀ := by
      have s1 : dg z.j + dg z.l = (S).m + (S).D := sup.2.1
      rw [me, de] at s1; grind only
    have nb := (ks.2.2.1.mp ce).1.2
    have nbot : ¬(dg z.i = m₀ ∨ dg z.j = m₀ ∨ dg z.l = m₀) :=
      fun h => nb ((ofRawSlot T (P := fun i => dg i = m₀) u).mpr h)
    have lj : m₀ ≤ dg z.j := argMin_le k dg z.j
    have ll : m₀ ≤ dg z.l := argMin_le k dg z.l
    exact ⟨br, by grind only, by grind only, sup.2.2.1, pair⟩

private theorem top_top_zero (leaf : Leaf) (sat : Sat) {h i : Fin n}
    (hh : dg h = D₀) (hi : dg i = D₀) : W h i = 0 := by
  have g := finiteGraphonTests T leaf sat hh
  apply g.vertex.highMiss i
  change (S).t < dg i
  rw [(faceState_coords k μ one W β w).2.2.1, hi]
  exact leaf.2.1.interior.2

private theorem deficit_total : (Vμ).val (fun i => q₀ - pr i) = (S).N := by
  rw [(Vμ).sub, (Vμ).constVal, vertMass T]
  change q₀ * 1 - mean μ pr = q₀ - 3 * totalMarkedMass w
  rw [T.face.balance]; grind only

private theorem deficit_row (i : Fin n) :
    (Vμ).val (fun u => (q₀ - pr u) * W i u) = (S).c - (S).A * dg i := by
  rw [show (fun u => (q₀ - pr u) * W i u) = (fun u => q₀ * W i u - pr u * W i u) from
    funext fun _ => by grind only, (Vμ).sub, (Vμ).scale]
  have prw : (Vμ).val (fun u => pr u * W i u) = dg i - (1 / 2 - β * totalMarkedMass w) := paidRow T i
  rw [prw]
  have c := (faceState_coords k μ one W β w).2.2.2.2.2.1
  rw [c]; change q₀ * dg i - (dg i - (1 / 2 - β * totalMarkedMass w)) =
    (1 / 2 - β * totalMarkedMass w) - (1 - q₀) * dg i; grind only

private theorem gap_nn (leaf : Leaf) (sat : Sat) {h j : Fin n}
    (hd : dg h = D₀) (jd : dg j = t₀) (hj : 0 < W h j) (i : Fin n) :
    0 ≤ (q₀ - pr i) * (1 - W h i - W j i) := by
  by_cases bot : dg i = m₀
  · rw [sat i bot]; grind only
  · have leq : pr i ≤ q₀ := ((price_ceiling_and_bottom T leaf sat).1 i).2
    have mn : m₀ ≤ dg i := argMin_le k dg i
    have disj := (SupportIndexedMarkLawsAndMoments.unconditional_off_bottom_disjoint
      T.symm T.box T.cap (show D₀ + t₀ + m₀ = β by grind only) hd jd (i := i) (by grind only) hj).2
    exact mulNN (by grind only) (by grind only)

private theorem deficit_gap_val {h j : Fin n} (hd : dg h = D₀) (jd : dg j = t₀) :
    (Vμ).val (fun i => (q₀ - pr i) * (1 - W h i - W j i)) = K S :=
  HalfSupportToBand0.deficit_gap T hd jd

/-- Every bridge misses at most `eta / A` ordinary top mass and `eta` paid top mass. -/
private theorem bridge_top_miss (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀)
    (cheap : (S).Q < (S).α + (S).b) {j : Fin n} (br : isJ T j) :
    (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun u => 1 - W j u) i) ≤ eta S / (S).A ∧
    (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun u => pr u * (1 - W j u)) i) ≤ eta S := by
  obtain ⟨jd, h, hd, hj⟩ := br
  have ap : 0 < (S).A := by
    have := ExtremalPriceCeilingAndBottomLaws.price_lt_one T (botAnchor k μ W)
    change 0 < 1 - q₀; grind only
  have tp : 0 < (S).T := by change 0 < 2 * q₀ - 1; grind only
  have pt (i : Fin n) :
      (S).T * HalfSupportToBand0.topPart T (fun u => 1 - W j u) i ≤
        (q₀ - pr i) * (1 - W h i - W j i) := by
    by_cases top : dg i = D₀
    · have wh := top_top_zero T leaf sat hd top
      have pc := HalfSupportToBand0.cheap_on_top T leaf sat cheap top
      have lo : (S).T ≤ q₀ - pr i := by change 2 * q₀ - 1 ≤ q₀ - pr i; change pr i ≤ 1 - q₀ at pc; grind only
      have nn : 0 ≤ 1 - W j i := by have := (T.box j i).2; grind only
      simp only [HalfSupportToBand0.topPart, top, ite_true, wh]
      have := mulR lo nn; grind only
    · simp only [HalfSupportToBand0.topPart, top, ite_false, Semiring.mul_zero]
      exact gap_nn T leaf sat hd jd hj i
  have le := (Vμ).mono pt
  rw [(Vμ).scale, deficit_gap_val T hd jd] at le
  have etaEq : (S).T * eta S = (S).A * K S := by
    unfold eta; rw [CommSemiring.mul_comm, divCancel ((S).A * K S) tp]
  have ord : (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun u => 1 - W j u) i) ≤ eta S / (S).A := by
    have mA := mulL le (Std.le_of_lt ap)
    have h1 : (S).A * (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun u => 1 - W j u) i) ≤ eta S := by
      apply Std.not_lt.mp; intro bad
      have := OrderedRing.mul_lt_mul_of_pos_left bad tp; grind only
    have cA := divCancel (eta S) ap
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad ap; grind only
  have paid : (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun u => pr u * (1 - W j u)) i) ≤ eta S := by
    have pt2 (i : Fin n) :
        HalfSupportToBand0.topPart T (fun u => pr u * (1 - W j u)) i ≤
          (S).A * HalfSupportToBand0.topPart T (fun u => 1 - W j u) i := by
      by_cases top : dg i = D₀
      · have pc := HalfSupportToBand0.cheap_on_top T leaf sat cheap top
        have nn : 0 ≤ 1 - W j i := by have := (T.box j i).2; grind only
        simp only [HalfSupportToBand0.topPart, top, ite_true]
        exact mulR pc nn
      · simp only [HalfSupportToBand0.topPart, top, ite_false, Semiring.mul_zero]; exact Std.le_refl _
    have m2 := (Vμ).mono pt2
    rw [(Vμ).scale] at m2
    have m3 := mulL ord (Std.le_of_lt ap)
    have cA := divCancel (eta S) ap; grind only
  exact ⟨ord, paid⟩

private theorem topPaidMoment (leaf : Leaf) (sat : Sat) (f : Fin n → R) :
    (ν).val (fun u => ((Z u).kind.b + (Z u).kind.Q) * f (Z u).i) =
      (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun u => pr u * f u) i) := by
  have filt (u : PosSupp w) :
      ((Z u).kind.b + (Z u).kind.Q) * f (Z u).i =
        (Z u).total (fun i => HalfSupportToBand0.topPart T f i) := by
    have pos := slotPositions T leaf sat u
    have ks := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
    have mt : m₀ < t₀ := leaf.2.1.interior.1
    have td : t₀ < D₀ := leaf.2.1.interior.2
    have nt_eq (nt : ¬hasTop k μ W u.val) :
        (Z u).total (fun i => HalfSupportToBand0.topPart T f i) = 0 := by
      have nall : ¬(dg (Z u).i = D₀ ∨ dg (Z u).j = D₀ ∨ dg (Z u).l = D₀) :=
        fun h => nt ((ofRawSlot T (P := fun i => dg i = D₀) u).mpr h)
      have ni : dg (Z u).i ≠ D₀ := fun h => nall (.inl h)
      have nj : dg (Z u).j ≠ D₀ := fun h => nall (.inr (.inl h))
      have nl : dg (Z u).l ≠ D₀ := fun h => nall (.inr (.inr h))
      simp only [Mark.total, HalfSupportToBand0.topPart, ni, nj, nl, ite_false]; grind only
    cases e : (Z u).kind with
    | mixed =>
      obtain ⟨hi, hj, hl⟩ := pos.1 e
      have jn : dg (Z u).j ≠ D₀ := by have := hj.1; grind only
      have ln : dg (Z u).l ≠ D₀ := by grind only
      simp only [Kind.b, Kind.Q, Mark.total, HalfSupportToBand0.topPart, hi, jn, ln, ite_true, ite_false]
      grind only
    | wing =>
      obtain ⟨hi, hj, hl, _, _⟩ := pos.2.1 e
      have jn : dg (Z u).j ≠ D₀ := by grind only
      have ln : dg (Z u).l ≠ D₀ := by grind only
      simp only [Kind.b, Kind.Q, Mark.total, HalfSupportToBand0.topPart, hi, jn, ln, ite_true, ite_false]
      grind only
    | center => rw [nt_eq (ks.2.2.1.mp e).1.1]; simp only [Kind.b, Kind.Q]; grind only
    | flat => rw [nt_eq (ks.2.2.2.1.mp e).1.1]; simp only [Kind.b, Kind.Q]; grind only
    | ordinary => rw [nt_eq (ks.2.2.2.2.mp e).1.1]; simp only [Kind.b, Kind.Q]; grind only
  rw [congrArg (ν).val (funext filt), marginalPaid T leaf sat]
  apply congrArg (Vμ).val; funext i
  by_cases h : dg i = D₀ <;> simp only [HalfSupportToBand0.topPart, h, ite_true, ite_false] <;> grind only

private theorem bottomPaidMoment (leaf : Leaf) (sat : Sat) (i : Fin n) :
    (ν).val (fun u => (Z u).kind.b * W i (Z u).l) = (S).b * spoke μ W w m₀ i := by
  have filt (u : PosSupp w) :
      (Z u).kind.b * W i (Z u).l =
        (Z u).total (fun x => if dg x = m₀ then W i x else 0) := by
    have pos := slotPositions T leaf sat u
    have ks := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
    have mt : m₀ < t₀ := leaf.2.1.interior.1
    have td : t₀ < D₀ := leaf.2.1.interior.2
    have nb_eq (nb : ¬hasBot k μ W u.val) :
        (Z u).total (fun x => if dg x = m₀ then W i x else 0) = 0 := by
      have nall : ¬(dg (Z u).i = m₀ ∨ dg (Z u).j = m₀ ∨ dg (Z u).l = m₀) :=
        fun h => nb ((ofRawSlot T (P := fun x => dg x = m₀) u).mpr h)
      have ni : dg (Z u).i ≠ m₀ := fun h => nall (.inl h)
      have nj : dg (Z u).j ≠ m₀ := fun h => nall (.inr (.inl h))
      have nl : dg (Z u).l ≠ m₀ := fun h => nall (.inr (.inr h))
      simp only [Mark.total, ni, nj, nl, ite_false]; grind only
    cases e : (Z u).kind with
    | mixed =>
      obtain ⟨hi, hj, hl⟩ := pos.1 e
      have in' : dg (Z u).i ≠ m₀ := by grind only
      have jn : dg (Z u).j ≠ m₀ := by have := hj.1; grind only
      simp only [Kind.b, Mark.total, hl, in', jn, ite_true, ite_false]; grind only
    | wing => rw [nb_eq (ks.2.1.mp e).2]; simp only [Kind.b, Semiring.zero_mul]
    | center => rw [nb_eq (ks.2.2.1.mp e).1.2]; simp only [Kind.b, Semiring.zero_mul]
    | flat => rw [nb_eq (ks.2.2.2.1.mp e).1.2]; simp only [Kind.b, Semiring.zero_mul]
    | ordinary => rw [nb_eq (ks.2.2.2.2.mp e).1.2]; simp only [Kind.b, Semiring.zero_mul]
  rw [congrArg (ν).val (funext filt), marginalPaid T leaf sat, ← bottomNumerator T leaf i]
  apply congrArg (Vμ).val; funext x
  by_cases bot : dg x = m₀ <;>
    simp only [MarkedToLP.onBottom, bottomLevel, bot, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false] <;> grind only


/-- `R098`, `R099`, `R100` on the actual physical face assignment in the `center` branch. -/
theorem centerOneCapRows (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀) (a : ProbePair T)
    (guard : StrictRole S (blindMass T) (centerMass T) .center) :
    0 ≤ r098 (S).A (S).D (S).m (S).c (S).N (H₀ S) (K S) ∧
    0 ≤ r099 (S).D (S).m ((S).a / (S).A) (eta S) (S).A ∧
    0 ≤ r100 (S).s (S).D (S).m (S).c (S).a (eta S) := by
  let g := finiteGraphonTests T leaf sat a.top
  have cn : 0 < (sample T).n := by rw [(finiteRoleMasses T leaf).1]; exact guard.2.2.2.2
  have cheap : (S).Q < (S).α + (S).b := guard.1
  have ap : 0 < (S).A := g.vertex.interior.signs.1
  have td : t₀ < D₀ := leaf.2.1.interior.2
  have topPaidEq : (Vμ).val (HalfSupportToBand0.topPart T pr) = (S).a := by
    have eq := topPaidMoment T leaf sat (fun _ => 1)
    have am : (ν).val (fun u => ((Z u).kind.b + (Z u).kind.Q) * 1) = (S).a := by
      simp only [Semiring.mul_one]; rw [(ν).add, mixedMass T leaf sat, wingMass T leaf sat]
      dsimp only [State.a, State.Q]; grind only
    rw [am] at eq
    have e2 : (Vμ).val (HalfSupportToBand0.topPart T pr) =
        (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun u => pr u * 1) i) := by
      apply congrArg (Vμ).val; funext i
      by_cases h : dg i = D₀ <;> simp only [HalfSupportToBand0.topPart, h, ite_true, ite_false, Semiring.mul_one]
    rw [e2, ← eq]
  have topOrdLower : (S).a / (S).A ≤ (Vμ).val (HalfSupportToBand0.topPart T (fun _ => 1)) := by
    have pt (i : Fin n) : HalfSupportToBand0.topPart T pr i ≤ (S).A * HalfSupportToBand0.topPart T (fun _ => 1) i := by
      by_cases h : dg i = D₀
      · simp only [HalfSupportToBand0.topPart, h, ite_true, Semiring.mul_one]
        exact HalfSupportToBand0.cheap_on_top T leaf sat cheap h
      · simp only [HalfSupportToBand0.topPart, h, ite_false, Semiring.mul_zero]; exact Std.le_refl _
    have le := (Vμ).mono pt
    rw [(Vμ).scale, topPaidEq] at le
    have cA := divCancel (S).a ap
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad ap; grind only
  apply centered_one_cap g cn (h₀ := (S).a / (S).A) (η := eta S)
  intro u ce
  obtain ⟨br, mx, my, _, sumxy⟩ := (slotPositions T leaf sat u).2.2 ce
  have ⟨jd, h₀, hd₀, hj₀⟩ := br
  have E := mark5_edges T t₀ u
  let j := (Z u).i; let x := (Z u).j; let y := (Z u).l
  have topSum (i : Fin n) (top : dg i = D₀) : W x i + W y i ≤ 1 - W j i := by
    have bxi := T.box x i; have byi := T.box y i; have bji := T.box j i
    by_cases px : 0 < W x i
    · by_cases pj : 0 < W j i
      · have cap := T.cap (j, x, i) ⟨E.1, px, (T.symm ..) ▸ pj⟩
        change dg j + dg x + dg i ≤ β at cap; exfalso; grind only
      · by_cases py : 0 < W y i
        · have cap := T.cap (i, x, y) ⟨(T.symm ..) ▸ px, E.2.1, py⟩
          change dg i + dg x + dg y ≤ β at cap; exfalso; grind only
        · grind only
    · by_cases py : 0 < W y i
      · by_cases pj : 0 < W j i
        · have cap := T.cap (j, y, i) ⟨(T.symm ..) ▸ E.2.2, py, (T.symm ..) ▸ pj⟩
          change dg j + dg y + dg i ≤ β at cap; exfalso; grind only
        · grind only
      · grind only
  have miss := bridge_top_miss T leaf sat q cheap br
  have vm1 : (Vμ).mass = 1 := vertMass T
  refine ⟨?_, ?_, ?_⟩
  · -- Inequality 1: (c - A*dg x) + (c - A*dg y) ≤ 2*(N - H₀) + K
    let l (i : Fin n) := q₀ - pr i
    have lm (i : Fin n) : 0 ≤ l i := by have := ((price_ceiling_and_bottom T leaf sat).1 i).2; dsimp only [l]; grind only
    have pt (i : Fin n) :
        l i * W x i + l i * W y i ≤
          2 * (l i - HalfSupportToBand0.topPart T l i) + l i * (1 - W h₀ i - W j i) := by
      by_cases top : dg i = D₀
      · have wh := top_top_zero T leaf sat hd₀ top
        have ts := mulL (topSum i top) (lm i)
        simp only [HalfSupportToBand0.topPart, top, ite_true, wh]; grind only
      · have gn := gap_nn T leaf sat hd₀ jd hj₀ i
        have bx := mulL (T.box x i).2 (lm i)
        have by' := mulL (T.box y i).2 (lm i)
        simp only [HalfSupportToBand0.topPart, top, ite_false]; grind only
    have le := (Vμ).mono pt
    rw [(Vμ).add, (Vμ).add, (Vμ).scale, (Vμ).sub, deficit_row T x, deficit_row T y,
      deficit_total T, deficit_gap_val T hd₀ jd] at le
    have res : H₀ S ≤ (Vμ).val (HalfSupportToBand0.topPart T l) := HalfSupportToBand0.top_reserve T leaf q sat cheap
    change ((S).c - (S).A * dg x) + ((S).c - (S).A * dg y) ≤ _
    grind only
  · -- Inequality 2: dg x + dg y ≤ 2*(1 - a/A) + eta/A
    have pt (i : Fin n) :
        W x i + W y i ≤
          2 * (1 - HalfSupportToBand0.topPart T (fun _ => 1) i) +
          HalfSupportToBand0.topPart T (fun v => 1 - W j v) i := by
      by_cases top : dg i = D₀
      · simp only [HalfSupportToBand0.topPart, top, ite_true]; have := topSum i top; grind only
      · simp only [HalfSupportToBand0.topPart, top, ite_false]
        have := (T.box x i).2; have := (T.box y i).2; grind only
    have le := (Vμ).mono pt
    rw [(Vμ).add, (Vμ).add, (Vμ).scale, (Vμ).sub, (Vμ).constVal, vm1] at le
    change dg x + dg y ≤ 2 * (1 * 1 - (Vμ).val (HalfSupportToBand0.topPart T (fun _ => 1))) +
      (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun v => 1 - W j v) i) at le
    have m1 : (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun v => 1 - W j v) i) ≤ eta S / (S).A := miss.1
    change dg x + dg y ≤ 2 * (1 - (S).a / (S).A) + eta S / (S).A
    grind only
  · -- Inequality 3: (dg x - c) + (dg y - c) ≤ 2*(3*s - a) + eta
    have pt (i : Fin n) :
        pr i * W x i + pr i * W y i ≤
          2 * (pr i - HalfSupportToBand0.topPart T pr i) +
          HalfSupportToBand0.topPart T (fun v => pr v * (1 - W j v)) i := by
      have p0 : 0 ≤ pr i := (T.face.prices i).1
      by_cases top : dg i = D₀
      · simp only [HalfSupportToBand0.topPart, top, ite_true]
        have := mulL (topSum i top) p0; grind only
      · simp only [HalfSupportToBand0.topPart, top, ite_false]
        have := mulL (T.box x i).2 p0; have := mulL (T.box y i).2 p0; grind only
    have le := (Vμ).mono pt
    rw [(Vμ).add, (Vμ).add, (Vμ).scale, (Vμ).sub, topPaidEq] at le
    have ce := (faceState_coords k μ one W β w).2.2.2.2.2.1
    have rx : (Vμ).val (fun i => pr i * W x i) = dg x - (S).c := by rw [ce]; exact paidRow T x
    have ry : (Vμ).val (fun i => pr i * W y i) = dg y - (S).c := by rw [ce]; exact paidRow T y
    have bal : (Vμ).val pr = 3 * (S).s := T.face.balance
    have m2 : (Vμ).val (fun i => HalfSupportToBand0.topPart T (fun v => pr v * (1 - W j v)) i) ≤ eta S := miss.2
    rw [bal, rx, ry] at le
    change dg x - (S).c + (dg y - (S).c) ≤ 2 * (3 * (S).s - (S).a) + eta S
    grind only

private def centerOneCapBlock (p : State R) : List (Nat × R) :=
  [(98, r098 p.A p.D p.m p.c p.N (H₀ p) (K p)),
   (99, r099 p.D p.m (p.a / p.A) (eta p) p.A),
   (100, r100 p.s p.D p.m p.c p.a (eta p))]

private theorem centerOneCapLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) :
    ((emitted p (physicalBand b) o .center v).drop 85).take 3 = centerOneCapBlock p := by
  rw [sameEmitted]; cases o <;> rfl

/-- Emitted `R098`, `R099`, `R100` on the `center` branch, both orders, all 8 bands. -/
theorem emittedCenterOneCap (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder) (guard : StrictRole S (blindMass T) (centerMass T) .center) :
    ∀ z ∈ ((emitted S (physicalBand b) o .center (physicalInputs T a)).drop 85).take 3, 0 ≤ z.2 := by
  rw [centerOneCapLayout]
  obtain ⟨h98, h99, h100⟩ := centerOneCapRows T leaf sat q a guard
  intro z hz
  simp only [centerOneCapBlock, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with hh | hh | hh <;> rw [hh] <;> first | exact h98 | exact h99 | exact h100

/-! ### Center bridge rows — `R141` (×2) and `R142` (×2) (Both Orders) -/

set_option maxHeartbeats 2600000 in
/-- Both pairs `(R141, R142)` for `miss = eta` and `miss = Q` hold directly on the
actual physical face assignment in the `center` branch (both `low` and `high` orders). -/
theorem centerBridgeMissRows (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀) (a : ProbePair T)
    (guard : StrictRole S (blindMass T) (centerMass T) .center) :
    let v := physicalInputs T a
    let n₀ := (sample T).n
    let φ₀ := (sample T).φ
    let B := (S).b + n₀
    let jrow := (S).t - (S).c - (S).a - 2 * (S).w - φ₀
    let pm := centerPM S n₀ (eta S)
    let rb := (S).m - (S).c - v.hp - v.jp
    let rj₁ := (S).b * v.jp - B * (jrow - eta S)
    let rj₂ := (S).b * v.jp - B * (jrow - (S).Q)
    (0 ≤ r141 rj₁ ∧ 0 ≤ r142 n₀ rj₁ B v.pn pm (S).b rb) ∧
    (0 ≤ r141 rj₂ ∧ 0 ≤ r142 n₀ rj₂ B v.pn pm (S).b rb) := by
  let v := physicalInputs T a
  let g := finiteGraphonTests T leaf sat a.top
  let f := spoke μ W w m₀
  let n₀ := (sample T).n
  let φ₀ := (sample T).φ
  let B := (S).b + n₀
  let jrow := (S).t - (S).c - (S).a - 2 * (S).w - φ₀
  have cheap : (S).Q < (S).α + (S).b := guard.1
  have large : 2 * (S).A * K S < (S).T * (S).a := guard.2.2.1
  have bm : (ν).val (fun u => (Z u).kind.b) = (S).b := mixedMass T leaf sat
  have qm : (ν).val (fun u => (Z u).kind.Q) = (S).Q := wingMass T leaf sat
  have wm : (ν).val (fun u => (Z u).kind.w) = (S).w := neitherMass T leaf sat
  have nm : (ν).val (fun u => (Z u).kind.n) = n₀ := rfl
  have φm : (ν).val (fun u => (Z u).kind.φ) = φ₀ := rfl
  have bp (u : PosSupp w) : (0 : R) ≤ (Z u).kind.b := by cases (Z u).kind <;> dsimp only [Kind.b] <;> grind only
  have np (u : PosSupp w) : (0 : R) ≤ (Z u).kind.n := by cases (Z u).kind <;> dsimp only [Kind.n] <;> grind only
  let Jm : Moment (Fin n) R :=
    plusM (project (ν) (fun u => (Z u).kind.b) bp (fun u => (Z u).j))
          (project (ν) (fun u => (Z u).kind.n) np (fun u => (Z u).i))
  have jMass : Jm.mass = B := by
    change (ν).val (fun u => (Z u).kind.b * 1) + (ν).val (fun u => (Z u).kind.n * 1) = (S).b + n₀
    simp only [Semiring.mul_one]; rw [bm, nm]
  have jSpoke : Jm.val f = v.jp := by
    change (ν).val (fun u => (Z u).kind.b * f (Z u).j) + (ν).val (fun u => (Z u).kind.n * f (Z u).i) =
      (ν).val (fun u => (Z u).kind.b * f (Z u).j + (Z u).kind.n * f (Z u).i)
    rw [← (ν).add]
  have place := slotPositions T leaf sat
  have jOn (h1 : Fin n → R) (h2 : Fin n → R) (ok : ∀ j, isJ T j → h1 j ≤ h2 j) :
      Jm.val h1 ≤ Jm.val h2 := by
    apply OrderedAdd.add_le_add
    · apply projectOn (σ := ν) (pos := bp) _ ok
      intro u pos; have mx : (Z u).kind = .mixed := by cases e : (Z u).kind <;> simp only [e, Kind.b] at pos <;> grind only
      exact ((place u).1 mx).2.1
    · apply projectOn (σ := ν) (pos := np) _ ok
      intro u pos; have ce : (Z u).kind = .center := by cases e : (Z u).kind <;> simp only [e, Kind.n] at pos <;> grind only
      exact ((place u).2.2 ce).1
  let jHit (x : Fin n) : R := Jm.val (W x)
  have jCap (x : Fin n) : jHit x ≤ B := by
    have h : Jm.val (W x) ≤ Jm.mass := Jm.mono fun i => (T.box x i).2
    rwa [jMass] at h
  have jMiss (x : Fin n) : B - jHit x = Jm.val (fun j => 1 - W j x) := by
    rw [Jm.sub, Jm.constVal, jMass]; dsimp only [jHit]
    have s : Jm.val (fun j => W j x) = Jm.val (W x) := congrArg Jm.val (funext fun j => T.symm j x)
    rw [s]; grind only
  let P_Y (u : PosSupp w) : Prop := (Z u).kind = .center ∧ dg (Z u).l < dg (Z u).j
  let P_Z (u : PosSupp w) : Prop := (Z u).kind = .center
  let Y := Subtype P_Y
  let Zix := Subtype P_Z
  let σm : Moment Y R := subMoment (ν) P_Y
  let ζm : Moment Zix R := subMoment (ν) P_Z
  let τm : Moment (Y × Zix) R := prodMoment σm ζm
  let site (y : Y) : Fin n := (Z y.val).j
  let upper (z : Zix) : Fin n := (Z z.val).j
  have ζMass : ζm.mass = n₀ := by
    dsimp only [ζm, subMoment, Moment.mass]
    rw [← nm]
    apply congrArg (ν).val; funext u
    cases e : (Z u).kind <;> simp only [P_Z, e, Kind.n, reduceCtorEq, dite_true, dite_false]
  let nplus : R := ζm.val (fun z => B - jHit (upper z))
  let nminus : R := ζm.val (fun z => B - jHit (Z z.val).l)
  let strict : R := σm.mass
  let dStrict : R := σm.val (fun y => B - jHit (site y))
  have subrole : 0 ≤ nplus ∧ dStrict ≤ nplus ∧ 0 ≤ nminus := by
    have nn (x : Fin n) : 0 ≤ B - jHit x := by have := jCap x; grind only
    refine ⟨ζm.nonneg fun _ => nn _, ?_, ζm.nonneg fun _ => nn _⟩
    dsimp only [dStrict, nplus, σm, ζm, subMoment]
    apply (ν).mono; intro u
    by_cases hy : P_Y u
    · have hz : P_Z u := hy.1
      simp only [hy, hz, dite_true, site, upper]; exact Std.le_refl _
    · by_cases hz : P_Z u
      · simp only [hy, hz, dite_true, dite_false]; exact nn _
      · simp only [hy, hz, dite_false]; exact Std.le_refl _
  -- Fubini for nplus and nminus via finite moment swap
  let cPlus : Moment (Fin n) R := project (ν) (fun u => (Z u).kind.n) np (fun u => (Z u).j)
  let cMinus : Moment (Fin n) R := project (ν) (fun u => (Z u).kind.n) np (fun u => (Z u).l)
  have cPlusMass : cPlus.mass = n₀ := by
    change (ν).val (fun u => (Z u).kind.n * 1) = _; simpa only [Semiring.mul_one] using nm
  have cMinusMass : cMinus.mass = n₀ := cPlusMass
  have nplusEq : nplus = Jm.val (fun j => (ν).val (fun u => (Z u).kind.n * (1 - W j (Z u).j))) := by
    have e1 : nplus = cPlus.val (fun x => B - jHit x) := by
      dsimp only [nplus, ζm, subMoment, cPlus, project, upper]
      apply congrArg (ν).val; funext u
      cases e : (Z u).kind <;> simp only [P_Z, e, Kind.n, reduceCtorEq, dite_true, dite_false,
        Semiring.one_mul, Semiring.zero_mul]
    rw [e1, cPlus.sub, cPlus.constVal, cPlusMass]
    change B * n₀ - cPlus.val (fun x => Jm.val (W x)) = _
    rw [crossSwap cPlus Jm T.symm]
    have e2 : Jm.val (fun j => (ν).val (fun u => (Z u).kind.n * (1 - W j (Z u).j))) =
        Jm.val (fun j => n₀ - cPlus.val (W j)) := by
      apply congrArg Jm.val; funext j
      have h : (ν).val (fun u => (Z u).kind.n * (1 - W j (Z u).j)) =
          (ν).val (fun u => (Z u).kind.n - (Z u).kind.n * W j (Z u).j) :=
        congrArg (ν).val (funext fun _ => by grind only)
      rw [h, (ν).sub, nm]; rfl
    rw [e2, Jm.sub, Jm.constVal, jMass]; grind only
  have nminusEq : nminus = Jm.val (fun j => (ν).val (fun u => (Z u).kind.n * (1 - W j (Z u).l))) := by
    have e1 : nminus = cMinus.val (fun x => B - jHit x) := by
      dsimp only [nminus, ζm, subMoment, cMinus, project]
      apply congrArg (ν).val; funext u
      cases e : (Z u).kind <;> simp only [P_Z, e, Kind.n, reduceCtorEq, dite_true, dite_false,
        Semiring.one_mul, Semiring.zero_mul]
    rw [e1, cMinus.sub, cMinus.constVal, cMinusMass]
    change B * n₀ - cMinus.val (fun x => Jm.val (W x)) = _
    rw [crossSwap cMinus Jm T.symm]
    have e2 : Jm.val (fun j => (ν).val (fun u => (Z u).kind.n * (1 - W j (Z u).l))) =
        Jm.val (fun j => n₀ - cMinus.val (W j)) := by
      apply congrArg Jm.val; funext j
      have h : (ν).val (fun u => (Z u).kind.n * (1 - W j (Z u).l)) =
          (ν).val (fun u => (Z u).kind.n - (Z u).kind.n * W j (Z u).l) :=
        congrArg (ν).val (funext fun _ => by grind only)
      rw [h, (ν).sub, nm]; rfl
    rw [e2, Jm.sub, Jm.constVal, jMass]; grind only
  -- Bridge row inequality for every bridge j (using bridge_independent!)
  obtain ⟨_, de, te, me, _, ce, _, _, _⟩ := faceState_coords k μ one W β w
  have row (i : Fin n) : (ν).val (fun u => (Z u).total (W i)) = dg i - (S).c := by
    rw [ce]; exact (marginalPaid T leaf sat _).trans (paidRow T i)
  have bridgePt (j : Fin n) (bj : isJ T j) (u : PosSupp w) :
      (Z u).total (W j) ≤ ((Z u).kind.b + (Z u).kind.Q) + (Z u).kind.b * W j (Z u).l +
        (Z u).kind.Q * (1 - W j (Z u).i) + 2 * (Z u).kind.w + (Z u).kind.φ -
        (Z u).kind.n * (1 - W j (Z u).j) - (Z u).kind.n * (1 - W j (Z u).l) := by
    have tight : dg (Z u).i + dg (Z u).j + dg (Z u).l = β :=
      ((mark5_perm k μ W t₀ u).total_eq dg).trans (posSupp_tight T.face u).2
    have E := mark5_edges T t₀ u
    have b1 := T.box j (Z u).i; have b2 := T.box j (Z u).j; have b3 := T.box j (Z u).l
    have mid : dg j = t₀ := bj.1
    cases e : (Z u).kind with
    | mixed =>
      have bz := ((place u).1 e).2.1
      have w0 : W j (Z u).j = 0 := HalfSupportToBand0.bridge_independent T leaf q sat cheap large bj bz
      simp only [Kind.b, Kind.Q, Kind.w, Kind.φ, Kind.n, Mark.total, w0]; grind only
    | wing =>
      obtain ⟨_, hj, hl, _, _⟩ := (place u).2.1 e
      have out : 0 < W j (Z u).i → W j (Z u).j = 0 ∧ W j (Z u).l = 0 := fun hi' => by
        constructor
        · by_cases hj' : 0 < W j (Z u).j
          · have cap := T.cap (j, (Z u).i, (Z u).j) ⟨hi', E.1, (T.symm ..) ▸ hj'⟩
            change dg j + dg (Z u).i + dg (Z u).j ≤ β at cap; grind only
          · grind only
        · by_cases hl' : 0 < W j (Z u).l
          · have cap := T.cap (j, (Z u).l, (Z u).i) ⟨hl', E.2.2, (T.symm ..) ▸ hi'⟩
            change dg j + dg (Z u).l + dg (Z u).i ≤ β at cap; grind only
          · grind only
      simp only [Kind.b, Kind.Q, Kind.w, Kind.φ, Kind.n, Mark.total]
      by_cases hi' : 0 < W j (Z u).i <;> first | (have := out hi'; grind only) | grind only
    | center =>
      have bz := ((place u).2.2 e).1
      have w0 : W j (Z u).i = 0 := HalfSupportToBand0.bridge_independent T leaf q sat cheap large bj bz
      simp only [Kind.b, Kind.Q, Kind.w, Kind.φ, Kind.n, Mark.total, w0]; grind only
    | flat =>
      simp only [Kind.b, Kind.Q, Kind.w, Kind.φ, Kind.n, Mark.total]; grind only
    | ordinary =>
      have ks := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
      have nall : ¬AllSlots u.val (fun x => t₀ ≤ dg x) := (ks.2.2.2.2.mp e).2.2
      have ex : dg (Z u).i < t₀ ∨ dg (Z u).j < t₀ ∨ dg (Z u).l < t₀ := by
        have p := (ofRawSlot T (P := fun x => dg x < t₀) u).mp
        apply p; unfold AnySlot
        unfold AllSlots at nall; grind only
      have pair {x y r : Fin n} (xy : 0 < W x y) (s3 : dg x + dg y + dg r = β)
          (dr : dg r < t₀) (jx : 0 < W j x) (jy : 0 < W j y) : False := by
        have cap := T.cap (j, x, y) ⟨jx, xy, (T.symm ..) ▸ jy⟩
        change dg j + dg x + dg y ≤ β at cap; grind only
      have cap : (Z u).total (W j) ≤ 2 := by
        change W j (Z u).i + W j (Z u).j + W j (Z u).l ≤ 2
        rcases ex with di | dj | dl
        · by_cases x2 : 0 < W j (Z u).j <;> by_cases x3 : 0 < W j (Z u).l
          · exact False.elim (pair E.2.1 (by grind only) di x2 x3)
          all_goals grind only
        · by_cases x3 : 0 < W j (Z u).l <;> by_cases x1 : 0 < W j (Z u).i
          · exact False.elim (pair E.2.2 (by grind only) dj x3 x1)
          all_goals grind only
        · by_cases x1 : 0 < W j (Z u).i <;> by_cases x2 : 0 < W j (Z u).j
          · exact False.elim (pair E.1 tight dl x1 x2)
          all_goals grind only
      simp only [Kind.b, Kind.Q, Kind.w, Kind.φ, Kind.n]; grind only
  have jointOf (miss : R)
      (wCap : ∀ j, isJ T j → (ν).val (fun u => (Z u).kind.Q * (1 - W j (Z u).i)) ≤ miss) :
      nplus + nminus ≤ (S).b * v.jp - B * (jrow - miss) := by
    have perJ (j : Fin n) (bj : isJ T j) :
        (ν).val (fun u => (Z u).kind.n * (1 - W j (Z u).j)) +
        (ν).val (fun u => (Z u).kind.n * (1 - W j (Z u).l)) ≤
          (S).b * f j - (jrow - miss) := by
      have h := (ν).mono (bridgePt j bj)
      rw [row, (ν).sub, (ν).sub, (ν).add, (ν).add, (ν).add, (ν).add, (ν).add,
        (ν).scale, bm, qm, wm, φm, bottomPaidMoment T leaf sat j] at h
      have wc := wCap j bj
      have eq : dg j = t₀ := bj.1
      dsimp only [jrow, φ₀, State.a, State.Q] at h ⊢; rw [te]; grind only
    have int := jOn _ _ perJ
    rw [Jm.add, Jm.sub, Jm.scale, Jm.constVal, jSpoke, jMass, ← nplusEq, ← nminusEq] at int
    grind only
  have wCapEta (j : Fin n) (bj : isJ T j) :
      (ν).val (fun u => (Z u).kind.Q * (1 - W j (Z u).i)) ≤ eta S := by
    have le1 : (ν).val (fun u => (Z u).kind.Q * (1 - W j (Z u).i)) ≤
        (ν).val (fun u => ((Z u).kind.b + (Z u).kind.Q) * (1 - W j (Z u).i)) := by
      apply (ν).mono; intro u
      have nn : 0 ≤ 1 - W j (Z u).i := by have := (T.box j (Z u).i).2; grind only
      cases (Z u).kind <;> dsimp only [Kind.b, Kind.Q] <;> grind only
    rw [topPaidMoment T leaf sat (fun i => 1 - W j i)] at le1
    exact Std.le_trans le1 (bridge_top_miss T leaf sat q cheap bj).2
  have wCapQ (j : Fin n) (_ : isJ T j) :
      (ν).val (fun u => (Z u).kind.Q * (1 - W j (Z u).i)) ≤ (S).Q := by
    have le1 : (ν).val (fun u => (Z u).kind.Q * (1 - W j (Z u).i)) ≤ (ν).val (fun u => (Z u).kind.Q) := by
      apply (ν).mono; intro u
      have b1 := (T.box j (Z u).i).1
      cases (Z u).kind <;> dsimp only [Kind.Q] <;> grind only
    rwa [qm] at le1
  have jointEta := jointOf (eta S) wCapEta
  have jointQ := jointOf (S).Q wCapQ
  -- Verify remaining hypotheses of MarkedBranch.Remaining.row142
  have push : ∀ (h : Fin n → R) (val : R),
      (ν).asTests.has (fun u => strictUpper (observations T a.h) (Z u) h) val →
      σm.asTests.has (fun y => h (site y)) val := by
    intro h val hv
    change σm.val (fun y => h (site y)) = val
    rw [← hv]; dsimp only [σm, subMoment, site]
    apply congrArg (ν).val; funext u
    unfold strictUpper
    by_cases h1 : (Z u).kind = .center
    · by_cases h2 : dg (Z u).l < dg (Z u).j
      · simp only [P_Y, h1, h2, and_self, dite_true, ite_true, observations]
      · simp only [P_Y, h1, h2, and_false, dite_false, ite_false, observations]
    · simp only [P_Y, h1, false_and, dite_false, ite_false]
  let fStrict : R := σm.val (fun y => f (site y))
  have offAnchor : v.hp + v.jp + fStrict ≤ (S).m - (S).c := by
    have pt (u : PosSupp w) :
        ((Z u).kind.b + (Z u).kind.Q) * f (Z u).i +
        ((Z u).kind.b * f (Z u).j + (Z u).kind.n * f (Z u).i) +
        (if P_Y u then f (Z u).j else 0) ≤ (Z u).total f := by
      have bp' := botMassPos T leaf
      have f1 := spoke_nonneg T bp' (Z u).i
      have f2 := spoke_nonneg T bp' (Z u).j
      have f3 := spoke_nonneg T bp' (Z u).l
      dsimp only [P_Y]
      cases (Z u).kind <;> simp only [Kind.b, Kind.Q, Kind.n, Mark.total,
        reduceCtorEq, false_and, true_and, ite_false]
      case center => split <;> grind only
      all_goals grind only
    have le := (ν).mono pt
    rw [(ν).add, (ν).add] at le
    have paidB : (ν).val (fun u => (Z u).total f) = (S).m - (S).c :=
      (marginalPaid T leaf sat f).trans g.paidBottom
    have fStrictEq : (ν).val (fun u => if P_Y u then f (Z u).j else 0) = fStrict := by
      dsimp only [fStrict, σm, subMoment, site]
      apply congrArg (ν).val; funext u
      by_cases h : P_Y u <;> simp only [h, ite_true, ite_false, dite_true, dite_false]
    rw [paidB, fStrictEq] at le
    exact le
  let topHit (y : Y) : R := (ν).val (fun u => ((Z u).kind.b + (Z u).kind.Q) * W (site y) (Z u).i)
  let qHit (y : Y) : R := (ν).val (fun u => (Z u).kind.Q * (W (site y) (Z u).j + W (site y) (Z u).l))
  let uncHit (y : Y) : R := (ν).val (fun u => ((Z u).kind.w - (Z u).kind.n) * (Z u).total (W (site y)))
  let lowerHit (y : Y) : R := (ν).val (fun u => (Z u).kind.n * W (site y) (Z u).l)
  let upperHit (y : Y) : R := (ν).val (fun u => (Z u).kind.n * W (site y) (Z u).j)
  have rowY (y : Y) :
      (observations T a.h).deg (site y) = (S).c + topHit y + jHit (site y) +
        (S).b * (observations T a.h).bottom (site y) + qHit y + uncHit y + lowerHit y + upperHit y ∧
      topHit y ≤ eta S ∧ qHit y ≤ 2 * (S).Q ∧ uncHit y ≤ 3 * ((S).w - n₀) ∧ lowerHit y ≤ n₀ := by
    have splitY : (ν).val (fun u => (Z u).total (W (site y))) =
        topHit y + jHit (site y) + (S).b * f (site y) + qHit y + uncHit y + lowerHit y + upperHit y := by
      rw [← bottomPaidMoment T leaf sat (site y)]
      dsimp only [topHit, jHit, Jm, plusM, project, qHit, uncHit, lowerHit, upperHit]
      simp only [← (ν).add]
      apply congrArg (ν).val; funext u
      cases (Z u).kind <;> dsimp only [Kind.b, Kind.Q, Kind.w, Kind.n, Mark.total] <;> grind only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have r := row (site y); rw [splitY] at r
      change dg (site y) = (S).c + topHit y + jHit (site y) + (S).b * f (site y) +
        qHit y + uncHit y + lowerHit y + upperHit y
      grind only
    · -- topHit y ≤ eta S via bridge_top_miss on the center's own bridge (Z y.val).i
      obtain ⟨br, mx, _, _, _⟩ := (place y.val).2.2 y.property.1
      have E := mark5_edges T t₀ y.val
      have dis (h : Fin n) (ht : dg h = D₀) : W (site y) h ≤ 1 - W (Z y.val).i h := by
        have b1 := T.box (site y) h; have b2 := T.box (Z y.val).i h
        by_cases hx : 0 < W (site y) h
        · by_cases hj : 0 < W (Z y.val).i h
          · have cap := T.cap ((Z y.val).i, site y, h) ⟨E.1, hx, (T.symm ..) ▸ hj⟩
            change dg (Z y.val).i + dg (site y) + dg h ≤ β at cap
            have := br.1; exfalso; grind only
          · grind only
        · grind only
      dsimp only [topHit]; rw [topPaidMoment T leaf sat (W (site y))]
      have le := (Vμ).mono (f := fun i => HalfSupportToBand0.topPart T (fun u => pr u * W (site y) u) i)
        (g := fun i => HalfSupportToBand0.topPart T (fun u => pr u * (1 - W (Z y.val).i u)) i) (fun i => by
          by_cases ht : dg i = D₀
          · simp only [HalfSupportToBand0.topPart, ht, ite_true]
            exact mulL (dis i ht) (T.face.prices i).1
          · simp only [HalfSupportToBand0.topPart, ht, ite_false]; exact Std.le_refl _)
      exact Std.le_trans le (bridge_top_miss T leaf sat q cheap br).2
    · have h := (ν).mono (f := fun u => (Z u).kind.Q * (W (site y) (Z u).j + W (site y) (Z u).l))
        (g := fun u => 2 * (Z u).kind.Q) (fun u => by
          have := (T.box (site y) (Z u).j).2; have := (T.box (site y) (Z u).l).2
          cases (Z u).kind <;> dsimp only [Kind.Q] <;> grind only)
      rw [(ν).scale, qm] at h; exact h
    · have h := (ν).mono (f := fun u => ((Z u).kind.w - (Z u).kind.n) * (Z u).total (W (site y)))
        (g := fun u => 3 * ((Z u).kind.w - (Z u).kind.n)) (fun u => by
          have := (T.box (site y) (Z u).i).2; have := (T.box (site y) (Z u).j).2; have := (T.box (site y) (Z u).l).2
          cases (Z u).kind <;> dsimp only [Kind.w, Kind.n, Mark.total] <;> grind only)
      rw [(ν).scale, (ν).sub, wm, nm] at h; exact h
    · have h := (ν).mono (f := fun u => (Z u).kind.n * W (site y) (Z u).l)
        (g := fun u => (Z u).kind.n) (fun u => by
          have := (T.box (site y) (Z u).l).2
          cases (Z u).kind <;> dsimp only [Kind.n] <;> grind only)
      rwa [nm] at h
  let uv : R := σm.val upperHit
  have productRow : τm.asTests.has (fun xy => W (site xy.1) (upper xy.2)) uv := by
    change σm.val (fun x => ζm.val (fun z => W (site x) (upper z))) = σm.val upperHit
    apply congrArg σm.val; funext x
    dsimp only [ζm, subMoment, upper, upperHit]
    apply congrArg (ν).val; funext u
    cases e : (Z u).kind <;> simp only [P_Z, e, Kind.n, reduceCtorEq, dite_true, dite_false,
      Semiring.one_mul, Semiring.zero_mul]
  have first : τm.asTests.has (fun xy => B - jHit (site xy.1)) (n₀ * dStrict) := by
    change σm.val (fun x => ζm.val (fun _ => B - jHit (site x))) = n₀ * dStrict
    simp only [ζm.constVal, ζMass]
    have eq : (fun x : Y => (B - jHit (site x)) * n₀) = fun x => n₀ * (B - jHit (site x)) :=
      funext fun _ => CommSemiring.mul_comm _ _
    rw [eq, σm.scale]
  have second : τm.asTests.has (fun xy => B - jHit (upper xy.2)) (strict * nplus) := by
    change σm.val (fun _ => ζm.val (fun z => B - jHit (upper z))) = strict * nplus
    rw [σm.constVal]; dsimp only [strict, nplus]; grind only
  have occupied (x : Y) (z : Zix) (hit : 0 < W (site x) (upper z)) :
      jHit (site x) + jHit (upper z) ≤ B := by
    obtain ⟨_, _, _, _, sx⟩ := (place x.val).2.2 x.property.1
    obtain ⟨_, _, _, zo, sz⟩ := (place z.val).2.2 z.property
    have xl : dg (Z x.val).l < dg (Z x.val).j := x.property.2
    have pt (j : Fin n) (bj : isJ T j) : W (site x) j + W (upper z) j ≤ 1 := by
      have b1 := T.box (site x) j; have b2 := T.box (upper z) j
      by_cases jx : 0 < W (site x) j
      · by_cases jz : 0 < W (upper z) j
        · have cap := T.cap (j, site x, upper z) ⟨(T.symm ..) ▸ jx, hit, jz⟩
          change dg j + dg (site x) + dg (upper z) ≤ β at cap
          have := bj.1; exfalso; dsimp only [site, upper] at cap; grind only
        · grind only
      · grind only
    have le := jOn (fun j => W (site x) j + W (upper z) j) (fun _ => 1) pt
    rw [Jm.add] at le; change jHit (site x) + jHit (upper z) ≤ Jm.mass at le
    rwa [jMass] at le
  have run (miss : R) (jnt : nplus + nminus ≤ (S).b * v.jp - B * (jrow - miss)) :
      0 ≤ r141 ((S).b * v.jp - B * (jrow - miss)) ∧
      0 ≤ r142 n₀ ((S).b * v.jp - B * (jrow - miss)) B v.pn (centerPM S n₀ (eta S)) (S).b
        ((S).m - (S).c - v.hp - v.jp) := by
    refine ⟨by dsimp only [r141]; grind only, ?_⟩
    exact MarkedBranch.Remaining.row142 g σm.asTests τm.asTests site upper W jHit
      topHit qHit uncHit lowerHit upperHit push
      (by
        change (ν).val (fun u => strictUpper (observations T a.h) (Z u) (fun _ => 1)) = σm.mass
        dsimp only [σm, subMoment, Moment.mass]
        apply congrArg (ν).val; funext u
        unfold strictUpper
        by_cases h1 : (Z u).kind = .center
        · by_cases h2 : dg (Z u).l < dg (Z u).j
          · simp only [P_Y, h1, h2, and_self, dite_true, ite_true, observations]
          · simp only [P_Y, h1, h2, and_false, dite_false, ite_false, observations]
        · simp only [P_Y, h1, false_and, dite_false, ite_false])
      rfl offAnchor rfl rowY jCap productRow first second
      (fun x z => T.box (site x) (upper z)) occupied subrole jnt
  exact ⟨run (eta S) jointEta, run (S).Q jointQ⟩

private def centerBridgeBlock (p : State R) (v : Inputs R) (o : MiddleOrder) : List (Nat × R) :=
  let n₀ := v.n
  let φ₀ := if !o.toBool then v.phi else 0 * p.w
  let B := p.b + n₀
  let jrow := p.t - p.c - p.a - 2 * p.w - φ₀
  let pm := centerPM p n₀ (eta p)
  let rb := p.m - p.c - v.hp - v.jp
  let rj₁ := p.b * v.jp - B * (jrow - eta p)
  let rj₂ := p.b * v.jp - B * (jrow - p.Q)
  [(141, r141 rj₁), (142, r142 n₀ rj₁ B v.pn pm p.b rb),
   (141, r141 rj₂), (142, r142 n₀ rj₂ B v.pn pm p.b rb)]

private theorem centerBridgeLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) :
    ((emitted p (physicalBand b) o .center v).drop 128).take 4 = centerBridgeBlock p v o := by
  rw [sameEmitted]; cases o <;> rfl

/-- Emitted `R141` (×2) and `R142` (×2) on the `center` branch, both orders, all 8 bands. -/
theorem emittedCenterBridgeRows (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) .center) :
    ∀ z ∈ ((emitted S (physicalBand b) o .center (physicalInputs T a)).drop 128).take 4, 0 ≤ z.2 := by
  rw [centerBridgeLayout]
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := centerBridgeMissRows T leaf sat q a guard
  have rm := finiteRoleMasses T leaf
  have cn : (physicalInputs T a).n = (sample T).n := rm.1.symm
  have cf : (if !o.toBool then (physicalInputs T a).phi else 0 * (S).w) = (sample T).φ := by
    cases o with
    | low => exact rm.2.symm
    | high =>
      have z := high_means_no_flat (finiteGraphonTests T leaf sat a.top) ord
      simp only [MiddleOrder.toBool, Bool.not_true, Bool.false_eq_true, ite_false, Semiring.zero_mul, z]
  intro z hz
  dsimp only [centerBridgeBlock] at hz
  rw [cn, cf] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with hh | hh | hh | hh <;> rw [hh] <;>
    first | exact h1 | exact h2 | exact h3 | exact h4

/-! ### Center booking rows — `R174`, `R175`, `R176`, `R177` (Both Orders) -/

private def centerBookingBlock (p : State R) (v : Inputs R) (o : MiddleOrder) : List (Nat × R) :=
  let φ₀ := if !o.toBool then v.phi else 0 * p.w
  let bk := v.n * v.rate + 3 * p.T * p.F * φ₀
  [(174, r174 p.V bk p.T p.F p.Q v.pq), (175, r175 p.V bk),
   (176, r176 p.A p.V bk p.T p.F p.Q p.q p.E v.pq),
   (177, r177 p.A p.V bk p.T p.F p.Q p.q v.pq)]

private theorem centerBookingLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) :
    let rows := emitted p (physicalBand b) o .center v
    rows.drop (rows.length - 4) = centerBookingBlock p v o := by
  dsimp only; rw [sameEmitted]; cases o <;> rfl

/-- Emitted `R174`, `R175`, `R176`, `R177` on the `center` branch, both orders, all 8 bands. -/
theorem emittedCenterBooking (leaf : Leaf) (sat : Sat) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder) (ord : StrictOrder S o) :
    let rows := emitted S (physicalBand b) o .center (physicalInputs T a)
    ∀ z ∈ rows.drop (rows.length - 4), 0 ≤ z.2 := by
  let v := physicalInputs T a
  let g := finiteGraphonTests T leaf sat a.top
  let obs := observations T a.h
  have cost (i : Fin n) : 0 ≤ obs.v S i * obs.r S i := by
    have v0 : 0 ≤ obs.v S i := (reducedRange g.vertex i).1
    have r0 : 0 ≤ obs.r S i :=
      (priceIdentities g.vertex.interior.signs.1
        (show (S).A + (S).q = 1 by dsimp [State.A]; grind only)
        (show (S).A ≤ (S).q by have := g.vertex.interior.half; dsimp [State.A]; grind only)
        (g.vertex.price i).1 (g.vertex.price i).2).1
    exact mulNN v0 r0
  have low (u : PosSupp w) (_ : (Z u).kind = .center) :
      v.rate ≤ (Z u).total (fun i => obs.v S i * obs.r S i) := by
    have := cost (Z u).i; have := cost (Z u).j; have := cost (Z u).l
    change 0 ≤ _; dsimp only [Mark.total]; grind only
  obtain ⟨u1, u2, u3, u4⟩ := booked_rows g (finitePairPrices T a.h) low
  have rm := finiteRoleMasses T leaf
  have cn : v.n = (sample T).n := rm.1.symm
  have cf : (if !o.toBool then v.phi else 0 * (S).w) = (sample T).φ := by
    cases o with
    | low => exact rm.2.symm
    | high =>
      have z := high_means_no_flat g ord
      simp only [MiddleOrder.toBool, Bool.not_true, Bool.false_eq_true, ite_false, Semiring.zero_mul, z]
  dsimp only; intro z hz
  rw [centerBookingLayout] at hz
  dsimp only [centerBookingBlock] at hz
  rw [cn, cf] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with hh | hh | hh | hh <;> rw [hh] <;>
    first | exact u1 | exact u2 | exact u3 | exact u4

/-- Only the role-specific occurrences: no shared row or replacement input. -/
def extraSlice (ls : List (Nat × R)) (r : MainRole) : List (Nat × R) :=
  if r = .once then (ls.drop 64).take 2
  else if r = .center then
    (ls.drop 85).take 3 ++ ((ls.drop 128).take 4 ++ ls.drop (ls.length - 4))
  else []

/-- Positional tags in evaluator order; the two 141/142 pairs are not deduplicated. -/
theorem emittedExtraTags (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) (r : MainRole) :
    (extraSlice (emitted p (physicalBand b) o r v) r).map Prod.fst =
      (if r = .once then [77,78] else if r = .center then
        [98,99,100,141,142,141,142,174,175,176,177] else []) := by
  rw [sameEmitted]; cases r <;> cases o <;> rfl

theorem emittedCenterLength (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) :
    (emitted p (physicalBand b) o .center v).length = 181 := by
  rw [sameEmitted]; cases o <;> rfl

/-- On every minimizing probe pair, the original inputs sign every selected occurrence. -/
theorem emittedExtraRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (ord : StrictOrder S o) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z ∈ extraSlice (emitted S (physicalBand b) o r (physicalInputs T a)) r, 0 ≤ z.2 := by
  cases r with
  | once => exact emittedOnceSpread T leaf sat a b o guard
  | center =>
    have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat guard.2.2.1
    intro z hz
    obtain h | rest := List.mem_append.mp hz
    · exact emittedCenterOneCap T leaf sat q a b o guard z h
    obtain h | h := List.mem_append.mp rest
    · exact emittedCenterBridgeRows T leaf sat q a b o ord guard z h
    · exact emittedCenterBooking T leaf sat a b o ord z h
  | noncheap | noforkcheap | smallH | empty => simp [extraSlice]

open HalfSupportToMasterProfileGlue LexSelectedToCutRemainderAndSelected
open WeaklySafeCarrierAndMomentSelection

/-- A unique bottom supplies saturation, and the original face supplies the minimizing probes. -/
theorem halfSupportFace_extraRows (F : HalfSupportFace) (unique : UniqueBottom F)
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole)
    (ord : StrictOrder (faceState F.hm F.μ F.one F.W F.β F.w) o)
    (guard : StrictRole (faceState F.hm F.μ F.one F.W F.β F.w)
      (blindMass F.equalRowCost) (centerMass F.equalRowCost) r) :
    ∃ a : ProbePair F.equalRowCost, ∀ z ∈ extraSlice
      (emitted (faceState F.hm F.μ F.one F.W F.β F.w) (physicalBand b) o r
        (physicalInputs F.equalRowCost a)) r, 0 ≤ z.2 := by
  obtain ⟨a⟩ := probes_exist F.equalRowCost leaf
  exact ⟨a, emittedExtraRows F.equalRowCost leaf
    (HalfSupportToBands1To8StructuralSections.halfSupportFace_bottomSat F unique) a b o r ord guard⟩

end PhysicalSetup
end Erdos1033.HalfSupportToBands1To8ExtraAndR126R127
