import Erdos1033.Leaf4MiddleShortRemainder

/-! Signed wing spreads on the same paid finite kernel. The partitions are
of marked slots, not disjoint vertex sets. At a midpoint both partner
marginals charge each endpoint one half. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 60000

noncomputable section
namespace Erdos1033.Leaf4MiddleShortAll41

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
private abbrev X := pair C true true
private abbrev Y := pair C true false
private abbrev Z := debris C C.isW_unc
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

private theorem nSplit (f : V K → R) : (N C).val f=
    (root C C.isW_cen C.isB).val f+(X C).val f+(Y C).val f+(Z C).val f := by
  dsimp only [N,X,Y,Z,root,pair,bindM,debris,grp,onSet,plus,point,ite_true]
  simp only [← Moment.add]
  apply congrArg (sm C).val; funext z
  by_cases a : C.isW_cen z.val
  · have nw : ¬C.isW_unc z.val := fun e => e.2 a
    simp only [a,a.1,nw,ite_true,ite_false]
    have h := (rotated C C.isB z).1 f
    have b := (sideProps C (rot C.isB z.val).2.1 (rot C.isB z.val).2.2 f).1
    dsimp only [slots] at h; grind only
  · by_cases w : C.isW z.val
    · have u : C.isW_unc z.val := ⟨w,a⟩
      simp only [a,w,u,ite_false,ite_true]; grind only
    · have u : ¬C.isW_unc z.val := fun e => w e.1
      simp only [a,w,u,ite_false]; grind only

private theorem fullSplit (f : V K → R) : P C f=
    (H C).val f+(J C).val f+(L C).val f+(U C).val f+(Vq C).val f+
    (X C).val f+(Y C).val f+(Z C).val f := by
  have a := qSplit C f; rw [nSplit] at a; dsimp only [J,plus]; grind only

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

private theorem bReserve : C.b*bPay C=(B C).val C.L_pi := by
  change C.b*(tripleIntegral C.wt (fun τ => C.indT C.isU τ*C.L_pi
    (if C.isB τ.1 then τ.1 else if C.isB τ.2.1 then τ.2.1 else τ.2.2))/C.b)=_
  rw [CommSemiring.mul_comm,Field.div_mul_cancel (Ne.symm (Std.ne_of_lt C.b_pos)),← raw]
  dsimp only [B,root,grp,bindM,onSet,point]
  apply congrArg (sm C).val; funext z
  by_cases u : C.isU z.val
  · simp only [u,indT,ite_true,Semiring.one_mul,rot]
    split <;> first | rfl | (split <;> rfl)
  · simp only [u,indT,ite_false,Semiring.zero_mul]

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

private theorem wRow (v : V K) : C.d v=C.c+(H C).val (C.W v)+(J C).val (C.W v)+
    (L C).val (C.W v)+(U C).val (C.W v)+(Vq C).val (C.W v)+
    (X C).val (C.W v)+(Y C).val (C.W v)+(Z C).val (C.W v) := by
  have e := fullSplit C (C.W v); rw [paidRow] at e; grind only

private theorem qMarg (a : M (V K)) : a.val C.d=C.c*a.mass+cross C a (H C)+cross C a (B C)+
    cross C a (L C)+cross C a (U C)+cross C a (Vq C)+cross C a (N C) := by
  rw [funext (qRow C)]; simp only [Moment.add,Moment.constVal,cross]

private theorem wMarg (a : M (V K)) : a.val C.d=C.c*a.mass+cross C a (H C)+cross C a (J C)+
    cross C a (L C)+cross C a (U C)+cross C a (Vq C)+cross C a (X C)+cross C a (Y C)+cross C a (Z C) := by
  rw [funext (wRow C)]; simp only [Moment.add,Moment.constVal,cross]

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

private abbrev own (s : Bool) := root C (fam C s) (anchorClass C s)

private theorem complement (a : M (V K)) (v : V K) :
    a.val (fun i => 1-C.W v i)=miss C a v := by rw [a.sub,a.constVal]; unfold miss; grind only

private theorem wrongSide (s upper : Bool) (v : V K) (deg : C.d v+anchorDeg C s+C.m=C.β) :
    (pair C s upper).val (C.W v)≤(own C s).val (fun i => 1-C.W v i) := by
  dsimp only [pair,own,root,bindM,point]
  apply grpOn C (fam C s); intro z hz
  let r := rWing C s z
  obtain ⟨_,ad,_,xm,ym,occ⟩ := wingGeom C s z hz
  change C.d r.1=anchorDeg C s at ad
  have localBound (x : V K) (hx : C.m<C.d x) (edge : 0<C.W r.1 x) : C.W v x≤1-C.W v r.1 := by
    have h := (SupportIndexedMarkLawsAndMoments.unconditional_exterior_disjoint
      C.feas.1 C.feas.2.1 C.feas.2.2 (by change C.β<C.d r.1+C.d x+C.d v; grind only) edge).2
    rw [C.symW r.1 v,C.symW x v] at h; grind only
  have a := localBound _ xm occ.1
  have b := localBound _ ym (C.symW r.2.2 r.1 ▸ occ.2.2)
  have h := sideBound C upper r.2.1 r.2.2 (f:=C.W v) (g:=fun _ => 1-C.W v r.1) a b
  rw [Moment.constVal] at h
  change (side C upper r.2.1 r.2.2).val (C.W v)≤1-C.W v r.1
  change _≤_*(side C upper r.2.1 r.2.2).val (fun _ => 1) at h
  rw [sideOne] at h; grind only

private theorem wrongCross (s upper : Bool) (a : M (V K))
    (anchor : on a (fun v => C.d v+anchorDeg C s+C.m=C.β)) :
    cross C (pair C s upper) a≤(own C s).val (miss C a) := by
  have h := anchor (f:=fun i => (pair C s upper).val (C.W i)) (g:=miss C (own C s))
    fun i hi => (complement C _ i) ▸ wrongSide C s upper i hi
  change cross C a (pair C s upper)≤_ at h
  rw [missVal,swap C a (pair C s upper),swap C a (own C s)] at h
  rw [missVal]; grind only

private theorem hSquare : cross C (H C) (H C)=0 := by
  have z (x : V K) (hx : C.isH x) : (H C).val (C.W x)=0 := by
    have e := monoEq (hOn C) (f:=C.W x) (g:=fun _ => 0) fun _ hy => C.W_top_top_zero hx hy
    rw [Moment.constVal,Semiring.zero_mul] at e; exact e
  have e := monoEq (hOn C) (f:=fun x => (H C).val (C.W x)) (g:=fun _ => 0) z
  rw [Moment.constVal,Semiring.zero_mul] at e; exact e

private theorem jSquare (qa : C.Q<C.α_phys) (sep : 2*C.A*C.eLam<C.T*C.a) : cross C (J C) (J C)=0 := by
  have z (x : V K) (hx : C.isB x) : (J C).val (C.W x)=0 := by
    have e := monoEq (jOn C) (f:=C.W x) (g:=fun _ => 0) fun _ hy => C.B_star_indep qa sep hx hy
    rw [Moment.constVal,Semiring.zero_mul] at e; exact e
  have e := monoEq (jOn C) (f:=fun x => (J C).val (C.W x)) (g:=fun _ => 0) z
  rw [Moment.constVal,Semiring.zero_mul] at e; exact e

private theorem debrisRow (P : Triple K → Prop) (i : V K) (v : R)
    (h : ∀ z : supp C, P z.val → slots z.val (C.W i)≤v) :
    (debris C P).val (C.W i)≤v*tripleIntegral C.wt (C.indT P) := by
  rw [← massGrp C P]
  exact bound (grp C P) (grpOn C P) h

private theorem intoDiv {x y z : R} (p : 0<y) (h : x*y≤z) : x≤z/y := by
  apply Std.not_lt.mp; intro bad
  have e := OrderedRing.mul_lt_mul_of_pos_right bad p
  rw [Field.div_mul_cancel (Ne.symm (Std.ne_of_lt p))] at e
  exact Std.not_lt_of_ge h e

private theorem topMiss (j : V K) (bj : C.isB j) (qa : C.Q<C.α_phys) (tp : 0<C.T) :
    miss C (H C) j≤C.A*C.eLam/C.T := by
  rw [← complement,hPaid]
  apply intoDiv tp
  have v := C.bridge_miss_pi_H_le qa bj
  have e : P C (filt C.isH (fun i => 1-C.W j i))=
      mean C.μ (fun i => C.indV C.isH i*C.p i*(1-C.W j i)) := by
    apply congrArg (mean C.μ); funext i; by_cases h : C.isH i <;>
      simp only [filt,indV,h,ite_false,ite_true] <;> grind only
  rw [e]; grind only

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

private theorem bridgeUpperQ : cross C (U C) (B C)≤(B C).val (miss C (H C)) := by
  have h := bOn C (f:=fun j => (U C).val (C.W j)) (g:=miss C (H C)) fun j bj => by
    have d := C.Dtm_eq_β; have bt := bj.1
    have p := wrongSide C false true j (by change C.d j+C.D+C.m=C.β; grind only)
    have n := (root C C.isU C.isH).nonneg (f:=fun i => 1-C.W j i) (fun i => by have := C.W_le_one j i; grind only)
    rw [← complement]; change _≤(root C C.isU C.isH).val _+(own C false).val _
    grind only
  exact (swap C (U C) (B C)) ▸ h

/-- In fact the two paid top misses and the mixed-bridge miss pay this
spread with coefficient one, before the nonnegative probe budget is enlarged. -/
theorem probeBudgetSpread : ProbeBudgetSpread C := by
  intro qa _tp
  have u := qMarg C (U C); have v := qMarg C (Vq C)
  have p := wingSpread C false
  change (U C).val C.d-(Vq C).val C.d=C.P_Q at p
  have mass : (U C).mass=C.Q := pairMass C false true
  have vl : (Vq C).mass=C.Q := pairMass C false false
  have sq := square C false (H C) (fun h => hOn C h) (hMass C ▸ C.a_pos) (by
    rw [mass,hMass]; unfold a; have := C.b_nonneg; grind only)
  change cross C (U C) (U C)-cross C (Vq C) (Vq C)≤2*(U C).val (miss C (H C)) at sq
  have bb := bridgeUpperQ C
  have bud := topRowBudget C
  have bot := bottomBudgetQ C
  have cost := crossCap C (U C) (N C)
  rw [mass,dMass] at cost; change _≤3*C.wM*C.Q at cost
  have vn := crossNN C (Vq C) (N C); have vb := crossNN C (Vq C) (B C)
  have vlow := crossNN C (Vq C) (L C)
  rw [mass,crossBottom,swap C (U C) (Vq C)] at u
  rw [vl] at v
  have m₁ := missVal C (U C) (H C); rw [mass,hMass] at m₁
  have m₂ := missVal C (Vq C) (H C); rw [vl,hMass] at m₂
  rw [← bReserve] at bot
  have rawBound : C.P_Q≤C.b*(C.C_phys-bPay C)-C.a*(C.α_phys-C.Q)+3*C.Q*C.wM := by grind only
  have sign := (mixed_probe_payments C qa).2.2.2
  have q : 0≤C.Q/C.a := intoDiv C.a_pos (by have := C.Q_nonneg; grind only)
  have := OrderedRing.mul_nonneg q sign
  grind only

private theorem centeredTop (qa : C.Q<C.α_phys) (tp : 0<C.T) :
    cross C (X C) (H C)≤(C.A*C.eLam/C.T)*C.w_c := by
  have oth : on (H C) (fun v => C.d v+anchorDeg C true+C.m=C.β) :=
    fun h => hOn C fun i hi => h i (by change C.d i+C.t+C.m=C.β; rw [hi]; exact C.Dtm_eq_β)
  have w := wrongCross C true true (H C) oth
  have rb : on (own C true) C.isB := rootOn C _ _ fun _ h => h.2
  have v := bound (own C true) rb (f:=miss C (H C)) (fun i hi => topMiss C i hi qa tp)
  have mass : (own C true).mass=C.w_c := rootMass C _ _
  rw [mass] at v; exact Std.le_trans w v

private theorem bridgeOther (qa : C.Q<C.α_phys) (tp : 0<C.T) {j : V K} (bj : C.isB j) :
    (H C).val (C.W j)+(U C).val (C.W j)+(Vq C).val (C.W j)≤C.a+C.missedCap := by
  have deg : C.d j+anchorDeg C false+C.m=C.β := by
    change C.d j+C.D+C.m=C.β; rw [bj.1]; have := C.Dtm_eq_β; grind only
  have u := wrongSide C false true j deg; have v := wrongSide C false false j deg
  rw [complement] at u v
  have m := (root C C.isU C.isH).nonneg (f:=fun i => 1-C.W j i)
    (fun i => by have := C.W_le_one j i; grind only)
  have inc : miss C (own C false) j≤miss C (H C) j := by
    rw [← complement,← complement]
    change _≤(root C C.isU C.isH).val _+(own C false).val _
    grind only
  have qMass : (own C false).mass=C.Q := rootMass C _ _
  have wn := (own C false).nonneg (C.W_nonneg j)
  have qCap : miss C (own C false) j≤C.Q := by unfold miss; rw [qMass]; grind only
  have price := topMiss C j bj qa tp
  have cap : miss C (own C false) j≤C.missedCap := le_minR qCap (Std.le_trans inc price)
  have hs : miss C (H C) j=C.a-(H C).val (C.W j) := by unfold miss; rw [hMass]
  change (U C).val (C.W j)≤miss C (own C false) j at u
  change (Vq C).val (C.W j)≤miss C (own C false) j at v
  grind only

private theorem reflectedMisses (hi : C.β<3*C.t) (qa : C.Q<C.α_phys) (tp : 0<C.T)
    (sep : 2*C.A*C.eLam<C.T*C.a) :
    (X C).val (miss C (J C))+(Y C).val (miss C (J C))≤
      (J C).val C.L_pi-C.reflectedBridge*(C.b+C.w_c) := by
  have r := wMarg C (J C)
  have jd := monoEq (jOn C) (f:=C.d) (g:=fun _ => C.t) fun _ h => h.1
  rw [Moment.constVal,jMass] at jd
  rw [jd,jMass,jSquare C qa sep,crossBottom] at r
  have h := bound (J C) (jOn C) (f:=fun j => (H C).val (C.W j)+(U C).val (C.W j)+(Vq C).val (C.W j))
    (fun _ bj => bridgeOther C qa tp bj)
  rw [Moment.add,Moment.add,jMass] at h
  change cross C (J C) (H C)+cross C (J C) (U C)+cross C (J C) (Vq C)≤_ at h
  have z := bound (J C) (jOn C) (f:=fun j => (Z C).val (C.W j)) (c:=2*C.δ) fun j bj =>
    debrisRow C C.isW_unc j 2 (fun z _ => C.bridge_slot_W_le_two hi bj.1 z.property)
  change cross C (J C) (Z C)≤_ at z; rw [jMass] at z
  have xm : (X C).mass=C.w_c := pairMass C true true
  have ym : (Y C).mass=C.w_c := pairMass C true false
  rw [missVal,missVal,jMass,xm,ym,swap C (X C) (J C),swap C (Y C) (J C)]
  have cost : C.reflectedBridge=C.t-C.c-C.a-C.missedCap-2*C.δ-2*C.w_c := by
    rw [reflectedBridge,C.gB_phys_eq]; have := C.mass_partition; have := C.w_partition
    unfold a; grind only
  rw [cost]; grind only

private theorem bottomBudgetW (qa : C.Q<C.α_phys) :
    C.a*C.reflectedSpoke+(J C).val C.L_pi+(X C).val C.L_pi≤C.b*C.C_phys := by
  have e := fullSplit C C.L_pi; rw [show P C C.L_pi=_ from C.mean_pi_L_pi] at e
  have h := hOn C (f:=fun _ => C.reflectedSpoke) (g:=C.L_pi) fun _ hi =>
    maxR_le (C.top_L_pi_ge_e_pi_of_Q_lt_alpha qa hi) (C.top_L_pi_ge_alpha_sub_Q hi)
  rw [Moment.constVal,hMass] at h
  have := (L C).nonneg C.L_pi_nonneg; have := (U C).nonneg C.L_pi_nonneg
  have := (Vq C).nonneg C.L_pi_nonneg; have := (Y C).nonneg C.L_pi_nonneg
  have := (Z C).nonneg C.L_pi_nonneg; grind only

/-- The two separate centered misses pay both the bridge term and the
non-midpoint upper square. No sign assumption on the spread is used. -/
theorem reflectedSpread : ReflectedSpread C := by
  intro hi qa tp sep _gp
  have x := wMarg C (X C); have y := wMarg C (Y C)
  have p := wingSpread C true
  change (X C).val C.d-(Y C).val C.d=C.P_W at p
  have xm : (X C).mass=C.w_c := pairMass C true true
  have ym : (Y C).mass=C.w_c := pairMass C true false
  have jm := jMass C; have bn := C.b_pos; have n := C.w_c_nonneg
  have sq := square C true (J C) (fun h => jOn C fun i a => h i a.1)
    (by rw [jm]; grind only) (by rw [xm,jm]; grind only)
  change cross C (X C) (X C)-cross C (Y C) (Y C)≤2*(X C).val (miss C (J C)) at sq
  have bud := reflectedMisses C hi qa tp sep
  have bot := bottomBudgetW C qa
  have opp := centeredTop C qa tp
  have z := crossCap C (X C) (Z C); rw [xm,dMass] at z; change _≤3*C.δ*C.w_c at z
  have u := crossCap C (X C) (U C); rw [xm,pairMass] at u; change _≤C.Q*C.w_c at u
  have v := crossCap C (X C) (Vq C); rw [xm,pairMass] at v; change _≤C.Q*C.w_c at v
  have yn := crossNN C (Y C) (H C); have yb := crossNN C (Y C) (L C)
  have yu := crossNN C (Y C) (U C); have yv := crossNN C (Y C) (Vq C); have yz := crossNN C (Y C) (Z C)
  rw [xm,crossBottom,swap C (X C) (Y C)] at x; rw [ym] at y
  have m₁ := missVal C (X C) (J C); rw [xm,jm] at m₁
  have m₂ := missVal C (Y C) (J C); rw [ym,jm] at m₂
  let bill := C.b*C.C_phys-C.a*C.reflectedSpoke-C.reflectedBridge*(C.b+C.w_c)
  have stronger : C.P_W≤bill+C.w_c*(C.A*C.eLam/C.T+3*C.δ+2*C.Q) := by
    dsimp only [bill]; grind only
  have budget := (C.reflected_budget hi qa tp).1
  have nn : 0≤bill := by dsimp only [bill]; grind only
  have mul := OrderedRing.mul_le_mul_of_nonneg_right (maxR_ge_left 1 (2*C.w_c/(C.b+C.w_c))) nn
  change C.P_W≤maxR _ _*bill+_
  grind only

theorem remaining (half : C.ρ=1/2) (fill : BottomFilling C) :
    MiddleShortRemaining (actualData C) :=
  Leaf4MiddleShortRemainder.remaining_of_spreads C half fill (reflectedSpread C) (probeBudgetSpread C)

/-- The complete input record uses the same kernel, table, minimizing top,
and average mixed-bridge payment as the seven residual fields. -/
def all41 (half : C.ρ=1/2) (fill : BottomFilling C) : MiddleShort3006Inputs :=
  C.step_kkt_to_middle_short_3006_inputs (bPay C) (gammaSeen C) (fStar C) (remaining C half fill)

section Canonical
open StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open MasterGlue (Leaf4 MasterContext)
variable {N : Nat} {μ : Fin N → R} {one : fsum μ=1} {W : Kernel N R}
  {β y : R} {w : List (R × Triple N)}

theorem of_half_face
    (E : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
    (half : density μ W=1/2)
    (master : MasterContext (faceBotProfile E.nonempty μ one W β w) y)
    (leaf : Leaf4 (faceBotProfile E.nonempty μ one W β w))
    (sat : ∀ i, degree μ W i=minDeg E.nonempty μ W → price μ w i=price μ w (botAnchor E.nonempty μ W)) :
    ∃ C : StepKKTMiddleShortContext N, C.μ=μ ∧ C.W=W ∧ C.w=w ∧ C.β=β ∧
      C.m=minDeg E.nonempty μ W ∧ C.D=maxDeg E.nonempty μ W ∧ C.botAnchor=botAnchor E.nonempty μ W ∧
      C.q=price μ w (botAnchor E.nonempty μ W) ∧ C.ρ=1/2 ∧ C.blk=0 ∧ BottomFilling C ∧
      MiddleShortRemaining (actualData C) := by
  obtain ⟨C,mass,kernel,table,score,lo,hi,anchor,ceiling,dens,blk,fill,_⟩ :=
    Leaf4MiddleShortRemainder.of_half_face E half master leaf sat
  exact ⟨C,mass,kernel,table,score,lo,hi,anchor,ceiling,dens,blk,fill,remaining C dens fill⟩

end Canonical
end Erdos1033.Leaf4MiddleShortAll41
