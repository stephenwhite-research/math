import Erdos1033.HalfSupportToBands1To8Complete
import Erdos1033.LexSelectedToCutRemainderAndSelected
import Erdos1033.Band0MixedPhysical

/-! Upper-band exclusions and signed occurrences on the original finite table. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section

namespace Erdos1033.HalfSupportToBands1To8Closure

open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppMoment posSupp_tight)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula
open MainStripBandAssembler AllNineBandsUnifiedStripRefutation Leaf4Bands1To8
local notation "R" => Real1033

variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
variable (T : EqualRowCostFaceKKT μ one W β A₀ w (1/2-β*totalMarkedMass w))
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

private theorem mulL {x y c : R} (h : x≤y) (hc : 0≤c) : c*x≤c*y := OrderedRing.mul_le_mul_of_nonneg_left h hc
private theorem mulR {x y c : R} (h : x≤y) (hc : 0≤c) : x*c≤y*c := OrderedRing.mul_le_mul_of_nonneg_right h hc
private theorem nn {x y : R} (hx : 0≤x) (hy : 0≤y) : 0≤x*y := OrderedRing.mul_nonneg hx hy

private theorem scoreBox (leaf : Leaf) :
    (361227/10000000≤(S).d ∧ (S).d≤394/10000) ∧ (23/1000≤(S).s ∧ (S).s≤1/6) := by
  have a := selectedScoreMassBox leaf.1 leaf.2.1 leaf.2.2 (Std.le_of_lt Real1033.decimal_enclosure.2)
  exact ⟨a.1,a.2.1,leaf.2.1.size.2⟩

/-- Direct cutoffs on the same table; these do not need the fork-specific sections. -/
theorem physicalCutoffs (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T) :
    ((S).α+(S).b≤(S).Q → (S).w<27/1000) ∧
    (3*(S).t≤(S).β → (S).w<34/1000) := by
  let g := finiteGraphonTests T leaf sat a.top
  obtain ⟨⟨dl,du⟩,sl,su⟩ := scoreBox T leaf
  obtain ⟨K0,pay⟩ := HalfSupportToBand0.anchor_payments T leaf q sat
  have anchor : 2*(S).d*(S).s≤(S).A*(S).g := by dsimp only [K] at K0; grind only
  obtain ⟨N,Zn,V,V₀⟩ := densityRows g
  have sg := g.vertex.interior
  refine ⟨UpperCutoffAndLowerStripBridge.noncheapBelowBand6 sg.half sg.price
    (by grind only) (by grind only) N anchor pay (by dsimp only [State.V₀] at V₀; grind only),?_⟩
  apply UpperCutoffAndLowerStripBridge.lowOrderBelowBand7 sg.half sg.price (by grind only) su
    (by grind only) (by grind only) _ (topCount g (finitePaidMarginal T a.h)) anchor Zn V
  have ap := sg.signs.1
  have pos := OrderedRing.mul_pos (show 0<(S).d by grind only) (show 0<(S).s by grind only)
  apply Std.not_lt.mp; intro neg
  have := OrderedRing.mul_neg_of_pos_of_neg ap neg
  grind only

private theorem bandFloors {s w : R} (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ s w) :
    (5≤b.val → 27/1000≤w) ∧ (6≤b.val → 34/1000≤w) := by
  have lower := band.1.1
  match b with
  | 0 | 1 | 2 | 3 | 4 => exact ⟨fun h => False.elim ((by decide : ¬ _) h),fun h => False.elim ((by decide : ¬ _) h)⟩
  | 5 => change (2700000:R)≤100000000*w at lower; exact ⟨fun _ => by grind only,fun h => False.elim ((by decide : ¬ _) h)⟩
  | 6 => change (3400000:R)≤100000000*w at lower; exact ⟨fun _ => by grind only,fun _ => by grind only⟩
  | 7 => change (4000000:R)≤100000000*w at lower; exact ⟨fun _ => by grind only,fun _ => by grind only⟩

theorem upperNoncheapExcluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (upper : 5≤b.val) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (guard : StrictRole S (blindMass T) (centerMass T) .noncheap) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  exact (Std.not_le.mpr ((physicalCutoffs T leaf sat q a).1 guard)) ((bandFloors b band).1 upper)

theorem upperLowExcluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (upper : 6≤b.val) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (ord : StrictOrder S .low) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  exact (Std.not_le.mpr ((physicalCutoffs T leaf sat q a).2 ord)) ((bandFloors b band).2 upper)

theorem scalarRows (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T) :
    0≤r075 (S).b (S).Q (physicalInputs T a).adj ∧ 0≤r079 (S).T (physicalInputs T a).u_pr := by
  have b := (HalfSupportToBand0.mixedWingContact_bounds T leaf).2
  have r := (HalfSupportToBand0.meanRate_bounds T leaf q sat).2
  change 0≤(S).b*(S).Q-HalfSupportToBand0.mixedWingContact T ∧ 0≤(S).T-HalfSupportToBand0.meanRate T
  grind only

/-- In the noncheap branch the guard buys a full second copy of the top mass.
The excess moment and the bottom payment imply `F ≤ 2s`; no directional
product accounts are required on this branch. -/
private theorem noncheapMix {p : State R} {hits : R} (hit : 2≤hits) (sp : 0<p.s)
    (dl : 35/1000≤p.d) (du : p.d≤4/100) (xn : 0≤p.x) (wn : 0≤p.w)
    (bn : 0≤p.b) (an : 0≤p.a) (qp : 0≤p.q) (qu : p.q≤1)
    (K0 : 2*p.d*p.s≤p.A*p.g) (pay : p.e≤p.b) (ex : 0≤p.Eall)
    (guard : p.α+p.b≤p.Q) : 0≤r074 (p.b*(p.a+hits*p.w-p.F)-p.a*(p.α-p.Q)) := by
  have ds := mulR du (Std.le_of_lt sp)
  have ds' := mulR dl (Std.le_of_lt sp)
  have sm := p.identities.2.2.2
  have gb : p.g≤35/100*p.s := by dsimp only [State.e,State.Q] at pay guard; grind only
  have ab := mulL gb (show 0≤p.A by dsimp [State.A]; grind only)
  have aq : 20/100≤p.A := by
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad sp
    grind only
  have qg := mulL gb qp
  have qs := mulR qu (Std.le_of_lt sp)
  have qd := mulL du qp
  have e := ex
  dsimp only [State.Eall,State.Γ,State.m,State.c,State.β,State.A] at e
  have f : p.F≤2*p.s := by
    dsimp only [State.A] at aq
    dsimp only [State.F,State.t,State.m]; grind only
  have wh := mulR hit wn
  have good := mulL (show 0≤2*p.a+hits*p.w-p.F by dsimp only [State.a] at *; grind only) bn
  have top := mulL guard an
  dsimp only [r074]; grind only

theorem noncheapRow074 (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (o : MiddleOrder) (guard : StrictRole S (blindMass T) (centerMass T) .noncheap) :
    0≤r074 ((S).b*((S).a+hits .noncheap o*(S).w-(S).F)-(S).a*((S).α-(S).Q)) := by
  let g := finiteGraphonTests T leaf sat a.top
  obtain ⟨⟨dl,du⟩,sl,_⟩ := scoreBox T leaf
  obtain ⟨K0,pay⟩ := HalfSupportToBand0.anchor_payments T leaf q sat
  have anchor : 2*(S).d*(S).s≤(S).A*(S).g := by dsimp only [K] at K0; grind only
  obtain ⟨sw,_,_,xl,_,bl,_,_,_,_,_,_,_,_⟩ := physicalRows g (finitePaidMarginal T a.h)
    (by grind only) du anchor pay
  have ss : 0<(S).s := by grind only
  have wn : 0≤(S).w := by
    rw [← (finiteMarking T leaf sat a.top).neither]
    apply (ν).nonneg; intro u; cases (Z u).kind <;> dsimp only [Kind.w] <;> grind only
  have extra := allExcessMoment (finiteGraphRows T leaf sat a.top)
  have en : 0≤(S).Eall := by
    rw [show (S).Eall = _ from extra.symm]
    apply (Vμ).nonneg; intro i
    apply nn (T.face.prices i).1
    exact (priceIdentities (q := (S).q) g.vertex.interior.signs.1 (by dsimp only [State.A]; grind only)
      (by have := g.vertex.interior.half; dsimp only [State.A]; grind only)
      (T.face.prices i).1 ((price_ceiling_and_bottom T leaf sat).1 i).2).2.1
  exact noncheapMix (by cases o <;> change (2:R)≤_ <;> first | exact Std.le_refl _ | (change (2:R)≤3; grind only))
    ss (by grind only) (by grind only) (by grind only) wn (by grind only)
    (by dsimp only [State.a]; grind only) (Std.le_of_lt g.vertex.interior.signs.2.1)
    (Std.le_of_lt g.vertex.interior.price) anchor pay en guard

private theorem indBox {Y : Type} (P : Y → Prop) (i : Y) : 0≤indicator (F := R) P i ∧ indicator (F := R) P i≤1 := by
  dsimp only [indicator,masked]; split <;> grind only

private theorem totalInd {Y : Type} (P : Y → Prop) (u : Mark Y) (h : P u.i ∨ P u.j ∨ P u.l) :
    1≤u.total (indicator (F := R) P) := by
  have := indBox P u.i; have := indBox P u.j; have := indBox P u.l
  rcases h with h|h|h <;> simp only [Mark.total,indicator,masked,h,ite_true] at * <;> grind only

private theorem ofRawSlot {P : Fin n → Prop} (u : PosSupp w) :
    AnySlot u.val P ↔ P (Z u).i ∨ P (Z u).j ∨ P (Z u).l := by
  have per := mark5_perm k μ W t₀ u
  dsimp only [SupportIndexedMarkLawsAndMoments.IsSlotPerm] at per
  unfold AnySlot; grind only

private def isTop (i : Fin n) := dg i=D₀
private def isJ := Bridge dg W D₀ t₀

private theorem windowPayments (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : Bool)
    (cheapGuard : ch=true → (S).Q<(S).α+(S).b) :
    let H := isTop T; let J := isJ T
    let oh := (Vμ).val (indicator H); let oj := (Vμ).val (indicator J)
    let rh := (Vμ).val (fun i => pr i*indicator H i)
    let rj := (Vμ).val (fun i => pr i*indicator J i)
    rh=(S).a ∧ (S).T*topPaidFloor S ch≤(S).A*((S).q*oh-rh) ∧
      (S).b+(sample T).n≤rj ∧ rj≤(S).A*oj := by
  let H := isTop T
  let J := isJ T
  let C := fun i => H i ∧ pr i≤(S).A
  let M := finiteMarking T leaf sat a.top
  let g := finiteGraphonTests T leaf sat a.top
  let I := indicator (F := R) (Y := Fin n)
  let cost (P : Fin n → Prop) := (Vμ).val (fun i => pr i*I P i)
  let ord (P : Fin n → Prop) := (Vμ).val (I P)
  have sign := g.vertex.interior.signs
  have marg (f : Fin n → R) : (ν).val (fun u => (Z u).total f)=(Vμ).val (fun i => pr i*f i) :=
    M.marginal f
  have hb : (ν).val (fun u => (Z u).kind.b)=(S).b := M.mixed
  have hQ : (ν).val (fun u => (Z u).kind.Q)=(S).Q := wingMass M
  have cs (u : PosSupp w) := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
  have ftop (u : PosSupp w) : (Z u).total (I H)=(Z u).kind.b+(Z u).kind.Q := by
    rw [(mark5_perm k μ W t₀ u).total_eq]
    let x := u.val.1; let y := u.val.2.1; let z := u.val.2.2
    have tight : dg x+dg y+dg z=β := (posSupp_tight T.face u).2
    have lm (i : Fin n) : m₀≤dg i := argMin_le k dg i
    have := lm x; have := lm y; have := lm z
    have td : t₀<D₀ := leaf.2.1.interior.2
    have top : hasTop k μ W u.val ↔ H x ∨ H y ∨ H z := Iff.rfl
    have kinds := cs u
    have count : (Z u).kind.b+(Z u).kind.Q = (if hasTop k μ W u.val then (1:R) else 0) := by
      cases e : (Z u).kind <;> dsimp only [Kind.b,Kind.Q] <;>
        split <;> grind only
    rw [count]
    change I H x+I H y+I H z=_
    by_cases hx : H x <;> by_cases hy : H y <;> by_cases hz : H z <;>
      simp [I,indicator,masked,top,hx,hy,hz] <;>
      dsimp only [H,isTop] at hx hy hz <;> grind only
  have paidH : cost H=(S).a := by
    change (Vμ).val (fun i => pr i*I H i)=_
    rw [← marg,funext ftop,(ν).add,hb,hQ]
    dsimp only [State.a,State.Q]; grind only
  have cheapTop := finiteTopCheap T leaf sat a.top ch cheapGuard
  have certain (u : PosSupp w) : (Z u).kind.b+(if ch then (Z u).kind.Q else 0)≤(Z u).total (I C) := by
    have non : 0≤(Z u).total (I C) := by
      have := indBox C (Z u).i; have := indBox C (Z u).j; have := indBox C (Z u).l
      dsimp only [Mark.total,I]; grind only
    have atTop (e : (Z u).kind=.mixed ∨ (Z u).kind=.wing) : H (Z u).i := by
      have s := (finiteMarkLaws T leaf sat a.top u).support
      rcases e with e|e
      · rw [e] at s; exact s.1.trans (faceState_coords k μ one W β w).2.1
      · rw [e] at s
        have eq := (M.tight u).tight
        have id := (S).identities.1
        have pair := s.1
        change dg (Z u).j+dg (Z u).l=_ at pair
        change dg (Z u).i+dg (Z u).j+dg (Z u).l=_ at eq
        have d := (faceState_coords k μ one W β w).2.1
        change dg (Z u).i=D₀; grind only
    cases e : (Z u).kind with
    | mixed =>
      have h := totalInd C (Z u) (.inl ⟨atTop (.inl e),cheapTop u (.inl e)⟩)
      cases ch <;> dsimp only [Kind.b,Kind.Q,ite_true,ite_false,Bool.false_eq_true] <;> grind only
    | wing =>
      cases cc : ch
      · dsimp only [Kind.b,Kind.Q,Bool.false_eq_true,ite_false]; grind only
      · have h := totalInd C (Z u) (.inl ⟨atTop (.inr e),cheapTop u (.inr ⟨cc,e⟩)⟩)
        dsimp only [Kind.b,Kind.Q,ite_true]; grind only
    | _ => cases ch <;> dsimp only [Kind.b,Kind.Q,ite_true,ite_false,Bool.false_eq_true] <;> grind only
  have paidC : topPaidFloor S ch≤cost C := by
    have h := (ν).mono certain
    change _≤(ν).val (fun u => (Z u).total (I C)) at h
    rw [marg] at h
    cases ch <;> simp only [Bool.false_eq_true,ite_false,ite_true,Semiring.add_zero,topPaidFloor] at h ⊢
    · exact hb ▸ h
    · rw [(ν).add,hb,hQ] at h
      dsimp only [State.Q,State.a,cost] at *; grind only
  have ph (i : Fin n) : (S).T*(pr i*I C i)≤(S).A*((S).q*I H i-pr i*I H i) := by
    have cap := (g.vertex.price i).2
    change pr i≤(S).q at cap
    by_cases h : H i
    · by_cases c : pr i≤(S).A
      · have := mulL c (Std.le_of_lt sign.2.1)
        simp only [I,C,indicator,masked,h,c,and_self,ite_true,Semiring.mul_one]
        dsimp only [State.A,State.T] at *; grind only
      · have := nn (Std.le_of_lt sign.1) (show 0≤(S).q-pr i by grind only)
        simp only [I,C,indicator,masked,h,c,true_and,ite_true,ite_false,Semiring.mul_one,Semiring.mul_zero]; grind only
    · simp only [I,C,indicator,masked,h,false_and,ite_false,Semiring.mul_zero]; grind only
  have res := (Vμ).mono ph
  rw [(Vμ).scale,(Vμ).scale,(Vμ).sub,(Vμ).scale] at res
  have low := mulL paidC sign.2.2.1
  have jp (u : PosSupp w) : (Z u).kind.b+(Z u).kind.n≤(Z u).total (I J) := by
    have a₁ := (indBox J (Z u).i).1; have a₂ := (indBox J (Z u).j).1; have a₃ := (indBox J (Z u).l).1
    cases e : (Z u).kind with
    | mixed =>
      have s := (finiteMarkLaws T leaf sat a.top u).support; rw [e] at s
      have h := totalInd J (Z u) (.inr (.inl s.2.1))
      dsimp only [Kind.b,Kind.n]; grind only
    | center =>
      have raw := ((cs u).2.2.1.mp e).2
      have h := totalInd J (Z u) ((ofRawSlot T u).mp raw)
      dsimp only [Kind.b,Kind.n]; grind only
    | _ => dsimp only [Kind.b,Kind.n,Mark.total,I]; grind only
  have j := (ν).mono jp
  rw [(ν).add,hb,marg] at j
  have jcap (i : Fin n) : pr i*I J i≤(S).A*I J i := by
    by_cases h : J i
    · simpa only [I,indicator,masked,h,ite_true,Semiring.mul_one] using physical_bridge_cheap T leaf sat h
    · simp only [I,indicator,masked,h,ite_false,Semiring.mul_zero]; exact Std.le_refl _
  have cj := (Vμ).mono jcap
  rw [(Vμ).scale] at cj
  exact ⟨paidH,Std.le_trans low res,j,cj⟩

private theorem singleSum {x y z : R} (bx : 0≤x ∧ x≤1) (by' : 0≤y ∧ y≤1) (bz : 0≤z ∧ z≤1)
    (xy : 0<x → 0<y → False) (yz : 0<y → 0<z → False) (zx : 0<z → 0<x → False) : x+y+z≤1 := by
  by_cases a : 0<x <;> by_cases b : 0<y <;> by_cases c : 0<z <;> grind only

private theorem windowHits (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (o : MiddleOrder) (r : MainRole) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) (u : PosSupp w) (act : (Z u).kind.w=(1:R)) :
    (∀ x, isTop T x → (Z u).total (W x)≤1) ∧ (∀ x, isJ T x → (Z u).total (W x)≤hits r o) := by
  let z := Z u
  have kinds := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
  have ne : z.kind≠.mixed ∧ z.kind≠.wing := by
    change (Z u).kind≠.mixed ∧ (Z u).kind≠.wing
    cases e : (Z u).kind <;> simp only [e,Kind.w] at act <;> grind only
  have nt : ¬hasTop k μ W u.val := by by_cases b : hasBot k μ W u.val <;> grind only
  have nb : ¬hasBot k μ W u.val := fun h => nt (no_bottom_outside_mixed T leaf u h)
  have ht := (ofRawSlot T (P := fun i => dg i=D₀) u).mpr
  have hb := (ofRawSlot T (P := fun i => dg i=m₀) u).mpr
  have mn (i : Fin n) : m₀≤dg i := argMin_le k dg i
  have mx (i : Fin n) : dg i≤D₀ := le_argMax k dg i
  have between (i : Fin n) (slot : i=z.i ∨ i=z.j ∨ i=z.l) : m₀<dg i ∧ dg i<D₀ := by
    have top : ¬(dg z.i=D₀ ∨ dg z.j=D₀ ∨ dg z.l=D₀) := fun h => nt (ht h)
    have bot : ¬(dg z.i=m₀ ∨ dg z.j=m₀ ∨ dg z.l=m₀) := fun h => nb (hb h)
    have := mn i; have := mx i; grind only
  have bi := between z.i (.inl rfl); have bj := between z.j (.inr (.inl rfl)); have bl := between z.l (.inr (.inr rfl))
  have e := mark5_edges T t₀ u
  have tight : dg z.i+dg z.j+dg z.l=β := ((mark5_perm k μ W t₀ u).total_eq dg).trans (posSupp_tight T.face u).2
  have opp (x i j l : Fin n) (ij : 0<W i j) (eq : dg i+dg j+dg l=β)
      (xi : 0<W x i) (xj : 0<W x j) : dg x≤dg l := by
    have cap := T.cap (x,i,j) ⟨xi,ij,(T.symm ..) ▸ xj⟩
    change dg x+dg i+dg j≤β at cap; grind only
  have ax x := opp x z.i z.j z.l e.1 tight
  have ay x := opp x z.j z.l z.i e.2.1 (by grind only)
  have az x := opp x z.l z.i z.j e.2.2 (by grind only)
  constructor
  · intro x top
    change dg x=D₀ at top
    exact singleSum (T.box x _) (T.box x _) (T.box x _) (fun i j => by have := ax x i j; grind only)
      (fun j l => by have := ay x j l; grind only) (fun l i => by have := az x l i; grind only)
  · intro x bridge
    have mid : dg x=t₀ := bridge.1
    by_cases once : r=.once
    · subst r
      have no {i j : Fin n} := HalfSupportToBand0.once_no_two T leaf q sat guard.1 guard.2.2.2 (j := x) (x := i) (y := j) bridge
      exact singleSum (T.box x _) (T.box x _) (T.box x _)
        (fun i j => no bi.1 bj.1 e.1 ⟨i,j⟩) (fun j l => no bj.1 bl.1 e.2.1 ⟨j,l⟩)
        (fun l i => no bl.1 bi.1 e.2.2 ⟨l,i⟩)
    · have h₁ := T.box x z.i; have h₂ := T.box x z.j; have h₃ := T.box x z.l
      cases o with
      | low => simp only [hits,once,ite_false,reduceCtorEq]; change W x z.i+W x z.j+W x z.l≤3; grind only
      | high =>
        have high : β<3*t₀ := by
          change (S).β<3*(S).t at ord
          rwa [(faceState_coords k μ one W β w).1,(faceState_coords k μ one W β w).2.2.1] at ord
        simp only [hits,once,ite_false,ite_true]; change W x z.i+W x z.j+W x z.l≤2
        by_cases i : 0<W x z.i <;> by_cases j : 0<W x z.j <;> by_cases l : 0<W x z.l <;>
          first | (have := ax x i j; have := ay x j l; have := az x l i; grind only) | grind only

private theorem divLe {u v d : R} (dp : 0<d) (h : u≤d*v) : u/d≤v := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp
  rw [Field.div_mul_cancel (Ne.symm (Std.ne_of_lt dp))]; grind only

private theorem topReserve {p : State R} (ch : Bool) (inter : p.Interior) {oh rh : R}
    (rhe : rh=p.a) (res : p.T*topPaidFloor p ch≤p.A*(p.q*oh-rh)) :
    (if ch then p.T*p.a else p.T*p.b)/p.A≤p.q*oh-rh ∧ topOrdFloor p ch≤oh ∧
      topOrdFloor p ch-p.a≤oh-rh ∧ p.a≤rh := by
  have sg := inter.signs
  have H := divLe sg.1 res
  have eqn : (p.q*topOrdFloor p ch-p.a)*p.A=p.T*topPaidFloor p ch := by
    have eq (y : R) : y/p.A*p.A=y := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt sg.1))
    have aq : p.q-p.A=p.T := by dsimp only [State.A,State.T]; grind only
    cases ch
    · have cb := congrArg (p.q*·) (eq p.b)
      have j := congrArg (· *p.A) (Field.div_mul_cancel (x:=p.Q) (Ne.symm (Std.ne_of_lt sg.2.1)))
      have paid : p.b+p.Q=p.a := by dsimp only [State.Q,State.a]; grind only
      dsimp only [topPaidFloor,topOrdFloor,Bool.false_eq_true,ite_false]; grind only
    · have ca := congrArg (p.q*·) (eq p.a)
      dsimp only [topPaidFloor,topOrdFloor,ite_true]; grind only
  have ord : topOrdFloor p ch≤oh := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left sg.2.1).mp
    have u : p.q*topOrdFloor p ch-p.a≤p.q*oh-rh :=
      (Field.IsOrdered.mul_le_mul_iff_of_pos_right sg.1).mp (by grind only)
    grind only
  refine ⟨?_,ord,by grind only,by grind only⟩
  cases ch <;> exact H

private theorem bridgeReserve {p : State R} (inter : p.Interior) {B oj rj : R}
    (floor : B≤rj) (cap : rj≤p.A*oj) :
    p.T*B/p.A≤p.q*oj-rj ∧ B/p.A≤oj ∧ (p.q*B)/p.A≤oj-rj ∧ B≤rj := by
  have sg := inter.signs
  have tq := mulL floor sg.2.2.1
  have qq := mulL floor (Std.le_of_lt sg.2.1)
  have qc := mulL cap (Std.le_of_lt sg.2.1)
  have aq : p.A+p.q=1 := by dsimp only [State.A]; grind only
  have t := congrArg (· *rj) (show p.T=p.q-p.A by dsimp only [State.T,State.A]; grind only)
  have a := congrArg (· *rj) aq
  exact ⟨divLe sg.1 (by grind only),divLe sg.1 (by grind only),divLe sg.1 (by grind only),floor⟩

def windowWeight (p : State R) (v : Inputs R) (r : MainRole) :=
  if fork r then p.b+(if r=.center then v.n else 0*p.w) else p.b

def windowBlock (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) : List (Nat × R) :=
  let B := windowWeight p v r
  let h := topOrdFloor p (cheap r); let m := 3-hits r o
  [(70,r070 p.N p.c p.A p.β ((if cheap r then p.T*p.a else p.T*p.b)/p.A) m (p.T*B/p.A)),
   (71,r071 p.β h m true B p.b p.A),(72,r072 p.s p.c h p.a m p.q true B p.b p.A),
   (73,r073 p.s p.c p.β p.a m true B p.b)]

theorem windowRows (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (o : MiddleOrder) (r : MainRole) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) (wp : 0<(S).w) :
    ∀ z∈windowBlock S (physicalInputs T a) o r, 0≤z.2 := by
  let g := finiteGraphonTests T leaf sat a.top
  let H := isTop T; let J := isJ T
  have ch : cheap r=true → (S).Q<(S).α+(S).b := by cases r <;> first | exact fun _ => guard.1 | (intro bad; contradiction)
  obtain ⟨top,topR,br,brR⟩ := windowPayments T leaf sat a (cheap r) ch
  have hr := topReserve (cheap r) g.vertex.interior top topR
  have floor : windowWeight S (physicalInputs T a) r≤(S).b+(sample T).n := by
    have non := (markedAuxiliaryBounds g).1
    have nEq : (physicalInputs T a).n=(sample T).n := (finiteRoleMasses T leaf).1.symm
    cases r <;> simp only [windowWeight,fork,reduceCtorEq,Bool.false_eq_true,ite_true,ite_false,Semiring.zero_mul,nEq] <;> grind only
  have jr := bridgeReserve g.vertex.interior (Std.le_trans floor br) brR
  have rows := support_window_rows g wp W (hits := hits r o) (by cases r <;> cases o <;> dsimp only [hits,reduceCtorEq,ite_true,ite_false] <;> grind only)
    H J (fun i hi hj => by have d : dg i=D₀ := hi; have t : dg i=t₀ := hj.1; have := leaf.2.1.interior.2; change t₀<D₀ at this; grind only)
    (fun i j => (T.box i j).2) (fun u act => (windowHits T leaf sat q o r ord guard u act).1)
    (fun u act => (windowHits T leaf sat q o r ord guard u act).2)
    (fun i => by change mean μ (fun j => W j i)=dg i; rw [funext fun j => T.symm j i]; rfl)
    (fun i => by
      change mean μ (fun j => pr j*W j i)=dg i-(S).c
      rw [funext fun j => congrArg (pr j*·) (T.symm j i),(faceState_coords k μ one W β w).2.2.2.2.2.1]
      exact paidRow T i)
    (show (Vμ).asTests.has (indicator H) _ from rfl) (show (Vμ).asTests.has (indicator J) _ from rfl)
    (show (Vμ).asTests.has (fun i => pr i*indicator H i) _ from rfl)
    (show (Vμ).asTests.has (fun i => pr i*indicator J i) _ from rfl) hr jr
  intro z hz
  simp only [windowBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h <;> rw [h] <;> first | exact rows.1 | exact rows.2.1 | exact rows.2.2.1 | exact rows.2.2.2

private def min4 (t x y z : R) := clip t (clip x (clip y z))

private theorem minSpec {t x y z : R} (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0≤min4 t x y z ∧ min4 t x y z≤t ∧ min4 t x y z≤x ∧ min4 t x y z≤y ∧ min4 t x y z≤z ∧
      (min4 t x y z=t ∨ min4 t x y z=x ∨ min4 t x y z=y ∨ min4 t x y z=z) := by
  dsimp only [min4,clip]; repeat' split <;> grind only

private def priceBill (p : State R) (x : R) := p.q*excess p.A x
private def boundBill (p : State R) (u : R) := p.q*p.q*u/(p.A+u)
private def rootU (p : State R) (x y z : R) :=
  min4 p.T (rate p.A p.q x) (rate p.A p.q y) (rate p.A p.q z)

private theorem rates {p : State R} (h : p.Interior) {x : R} (hx : 0≤x ∧ x≤p.q) :
    0≤rate p.A p.q x ∧ p.A*rate p.A p.q x+priceBill p x=p.T := by
  have f := priceIdentities (q := p.q) h.signs.1 (by dsimp only [State.A]; grind only)
    (by have := h.half; dsimp only [State.A]; grind only) hx.1 hx.2
  exact ⟨f.1,f.2.2.1⟩

private theorem billZero {p : State R} {x : R} (h : x≤p.A) : priceBill p x=0 := by
  simp only [priceBill,excess,h,ite_true,Semiring.mul_zero]

private theorem halfBill {p : State R} (inter : p.Interior) {x : R} (h : x≤1/2) :
    priceBill p x≤p.q*p.T := by
  have sg := inter.signs
  by_cases cheap : x≤p.A
  · rw [billZero cheap]; exact nn (Std.le_of_lt sg.2.1) sg.2.2.1
  have xp : 0<x := by grind only
  apply mulL _ (Std.le_of_lt sg.2.1)
  simp only [excess,cheap,ite_false]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right xp).mp
  have c := Field.div_mul_cancel (x := p.A) (Ne.symm (Std.ne_of_lt xp))
  have b := mulL h (Std.le_of_lt sg.1)
  dsimp only [State.T,State.A] at *; grind only

/-- If a slot realizes a rate below the cap, its price pins the opposing
price ceiling by the pair law. Multiplication only uses positive factors. -/
private theorem opposing {p : State R} (inter : p.Interior) {x y u : R}
    (un : 0≤u) (lt : u<p.T) (ux : u=rate p.A p.q x) (pair : x+y≤1) :
    p.A<x ∧ priceBill p y≤boundBill p u := by
  have sg := inter.signs
  have ta : p.T≤p.q/p.A-1 := by
    have c := Field.div_mul_cancel (x := p.q) (Ne.symm (Std.ne_of_lt sg.1))
    have f := nn (Std.le_of_lt sg.2.1) sg.2.2.1
    exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right sg.1).mp (by dsimp only [State.A,State.T] at *; grind only)
  have expensive : p.A<x := Std.not_le.mp (fun hx => by
    simp only [rate,hx,ite_true] at ux; grind only)
  have xp : 0<x := Std.lt_trans sg.1 expensive
  have cx := Field.div_mul_cancel (x := p.q) (Ne.symm (Std.ne_of_lt xp))
  have eqx : (1+u)*x=p.q := by
    simp only [rate,Std.not_le.mpr expensive,ite_false] at ux; grind only
  have ap : 0<p.A+u := by grind only
  have budget := mulL pair (show 0≤1+u by grind only)
  have cap : (1+u)*y≤p.A+u := by dsimp only [State.A]; grind only
  refine ⟨expensive,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ap).mp
  rw [boundBill,Field.div_mul_cancel (Ne.symm (Std.ne_of_lt ap))]
  by_cases yc : y≤p.A
  · rw [billZero yc,Semiring.zero_mul]; exact nn (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.1)) un
  have yp : 0<y := by grind only
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right yp).mp
  have cy := Field.div_mul_cancel (x := p.A) (Ne.symm (Std.ne_of_lt yp))
  have cy' := congrArg (p.q*(p.A+u)*·) cy
  have cash := mulL cap (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.1))
  simp only [priceBill,excess,yc,ite_false]
  dsimp only [State.A] at *; grind only

private theorem triangleBills {p : State R} (inter : p.Interior) {x y z : R}
    (xp : 0≤x ∧ x≤p.q) (yp : 0≤y ∧ y≤p.q) (zp : 0≤z ∧ z≤p.q)
    (xy : x+y≤1) (yz : y+z≤1) (zx : z+x≤1) :
    let u := rootU p x y z
    let bill := priceBill p x+priceBill p y+priceBill p z
    let big := p.T-p.A*u; let small := boundBill p u
    0≤u ∧ u≤p.T ∧ bill≤big+2*small ∧ bill≤big+small+p.q*p.T ∧
      ((x≤p.A ∨ y≤p.A ∨ z≤p.A) → bill≤big+small) := by
  let u := rootU p x y z
  let big := p.T-p.A*u; let small := boundBill p u
  have sg := inter.signs
  have rx := rates inter xp; have ry := rates inter yp; have rz := rates inter zp
  obtain ⟨un,ut,ux,uy,uz,pick⟩ := minSpec sg.2.2.1 rx.1 ry.1 rz.1
  change 0≤u at un; change u≤p.T at ut
  change 0≤u ∧ u≤p.T ∧ _
  refine ⟨un,ut,?_⟩
  have first {v : R} (h : u≤rate p.A p.q v) (vpc : 0≤v ∧ v≤p.q) : priceBill p v≤big := by
    have := mulL h (Std.le_of_lt sg.1); have := (rates inter vpc).2; dsimp only [big]; grind only
  have bx := first ux xp; have bY := first uy yp; have bz := first uz zp
  change _≤big+2*small ∧ _≤big+small+p.q*p.T ∧ (_ → _≤big+small)
  change u=p.T ∨ u=rate p.A p.q x ∨ u=rate p.A p.q y ∨ u=rate p.A p.q z at pick
  by_cases cap : u=p.T
  · have eq : p.A+p.T=p.q := by dsimp only [State.A,State.T]; grind only
    have sm : small=p.q*p.T := by
      dsimp only [small,boundBill]; rw [cap,eq]
      have c := Field.div_mul_cancel (x := p.q*p.q*p.T) (Ne.symm (Std.ne_of_lt sg.2.1))
      apply Std.le_antisymm <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right sg.2.1).mp <;> grind only
    have bg : big=p.q*p.T := by dsimp only [big]; rw [cap]; dsimp only [State.A]; grind only
    exact ⟨by grind only,by grind only,fun h => by rcases h with h|h|h <;> have := billZero h <;> grind only⟩
  have below : u<p.T := by grind only
  have use {i j l : R} (root : u=rate p.A p.q i) (ij : i+j≤1) (il : i+l≤1) (jl : j+l≤1)
      (bi : priceBill p i≤big) :
      let sum := priceBill p i+priceBill p j+priceBill p l
      sum≤big+2*small ∧ sum≤big+small+p.q*p.T ∧ ((i≤p.A ∨ j≤p.A ∨ l≤p.A) → sum≤big+small) := by
    obtain ⟨above,bj⟩ := opposing inter (u := u) un below root ij
    have bl : priceBill p l≤small := (opposing inter (u := u) un below root il).2
    change priceBill p j≤small at bj
    have half : j≤1/2 ∨ l≤1/2 := by grind only
    refine ⟨by grind only,?_,?_⟩
    · rcases half with jh|lh
      · have := halfBill inter jh; grind only
      · have := halfBill inter lh; grind only
    · rintro (hh|hh|hh)
      · exact False.elim ((Std.not_le.mpr above) hh)
      · have := billZero hh; grind only
      · have := billZero hh; grind only
  rcases pick with p₁|p₁|p₁|p₁
  · contradiction
  · exact use p₁ xy (by grind only) yz bx
  · have z₁ := use p₁ yz (by grind only : y+x≤1) zx bY; grind only
  · have z₁ := use p₁ zx (by grind only : z+y≤1) xy bz; grind only

private def physicalU (u : PosSupp w) := rootU S (pr u.val.1) (pr u.val.2.1) (pr u.val.2.2)
private def keep (u : PosSupp w) : R := if hasTop k μ W u.val ∧ hasBot k μ W u.val then 0 else 1
private def paidU (u : PosSupp w) : R := if hasTop k μ W u.val ∧ hasBot k μ W u.val then 0 else physicalU T u

private theorem keepEq (leaf : Leaf) (u : PosSupp w) : keep T u=1-(Z u).kind.b := by
  have e := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).1
  cases h : (Z u).kind <;> unfold keep <;> split <;> dsimp only [Kind.b] <;> grind only

private theorem nonmixedPos (leaf : Leaf) (sat : Sat) (a : ProbePair T) : 0<(S).s-(S).b := by
  have Qp : 0<(S).Q := by
    have ⟨_,_,_,_,_,_,_,_,mass⟩ := faceState_coords k μ one W β w
    have parts := (faceKKT_mass_partition k T.face).2.2.2.2
    have rb : massR k μ W w=0 := leaf.2.1.bottomOnly
    have qp : 0<massQ k μ W w := leaf.2.1.topOnly
    change 0<totalMarkedMass w-massW k μ W w-massU k μ W w; grind only
  have M := finiteMarking T leaf sat a.top
  have wp : 0≤(S).w := by rw [← M.neither]; apply (ν).nonneg; intro u; cases (Z u).kind <;> dsimp only [Kind.w] <;> grind only
  dsimp only [State.Q] at Qp; grind only

private theorem physicalMean (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    (ν).val (paidU T)=((S).s-(S).b)*(physicalInputs T a).u_pr := by
  have pos := nonmixedPos T leaf sat a
  have f : (physicalInputs T a).u_pr=(ν).val (paidU T)/((S).s-(S).b) := rfl
  rw [f]; have h := Field.div_mul_cancel (x := (ν).val (paidU T)) (Ne.symm (Std.ne_of_lt pos)); grind only

theorem largestMomentRow (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    0≤r080 (S).V₀ (physicalInputs T a).u_pr (S).s (S).b (S).x (S).d := by
  let o := observations T a.h
  have g := finiteGraphonTests T leaf sat a.top
  have base i := (rates g.vertex.interior (g.vertex.price i)).1
  apply largest_price_moment g (finitePaidMarginal T a.h) (paidU T) _ _ _ (show (Vμ).asTests.has _ _ from rfl)
  · have m := physicalMean T leaf sat a; change (ν).val (paidU T)=_; grind only
  · intro u mix
    have b := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).1.mp mix
    exact ite_eq_left b
  · intro u
    have perm := mark5_perm k μ W t₀ u
    have s := minSpec g.vertex.interior.signs.2.2.1 (base u.val.1) (base u.val.2.1) (base u.val.2.2)
    change 0≤physicalU T u ∧ _ at s
    have h (i : Fin n) (slot : i=u.val.1 ∨ i=u.val.2.1 ∨ i=u.val.2.2) : paidU T u≤o.r S i := by
      unfold paidU; split
      · exact base i
      · rcases slot with h|h|h <;> subst i <;> first | exact s.2.2.1 | exact s.2.2.2.1 | exact s.2.2.2.2.1
    dsimp only [SupportIndexedMarkLawsAndMoments.IsSlotPerm] at perm
    exact ⟨h (Z u).i (by grind only),h (Z u).j (by grind only),h (Z u).l (by grind only)⟩

/-- Subtract the mixed mass from the same triple moment. On this complement
the least capped rate is the observed mean, including ties at one half. -/
theorem largestPriceRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    let up := (physicalInputs T a).u_pr
    let qual := ((S).s-(S).b)*up; let ratio := (S).q*(S).q/((S).A+up)
    0≤r081 (S).T (S).s qual ratio (S).A (S).q (S).Eall ∧
      ((S).Q<(S).α+(S).b → 0≤r082 (S).T (S).s qual ratio (S).A (S).q (S).w (S).Eall) := by
  let o := observations T a.h
  let M := finiteMarking T leaf sat a.top
  let g := finiteGraphonTests T leaf sat a.top
  let u := physicalU T
  let bill (v : PosSupp w) := (S).q*(Z v).total (o.G S)
  let first (v : PosSupp w) := (S).T-(S).A*u v
  let second (v : PosSupp w) := boundBill S (u v)
  let third (v : PosSupp w) := bill v-first v-second v
  let wmark (v : PosSupp w) : R := (Z v).kind.w
  have localBound (v : PosSupp w) :
      0≤u v ∧ u v≤(S).T ∧ bill v≤first v+2*second v ∧
      bill v≤first v+second v+(S).q*(S).T ∧
      (AnySlot v.val (fun i => pr i≤(S).A) → bill v≤first v+second v) := by
    have bank := (mark5_perm k μ W t₀ v).total_eq (o.G S)
    have e := (posSupp_tight T.face v).1
    have p i : 0≤pr i ∧ pr i≤(S).q := g.vertex.price i
    have triangle := triangleBills g.vertex.interior (p _) (p _) (p _)
      (T.face.signs.occupied _ _ e.1) (T.face.signs.occupied _ _ e.2.1) (T.face.signs.occupied _ _ e.2.2)
    have sum : bill v=priceBill S (pr v.val.1)+priceBill S (pr v.val.2.1)+priceBill S (pr v.val.2.2) := by
      dsimp only [bill]; rw [bank]; dsimp only [slots,priceBill,Observables.G,o,observations]; grind only
    rw [sum]; exact triangle
  have wk (v : PosSupp w) : 0≤keep T v := by unfold keep; split <;> grind only
  let τ := maskedSuppTest w (keep T) wk
  have mass : τ.has (fun _ => 1) ((S).s-(S).b) := by
    change (ν).val (fun v => keep T v*1)=_
    simp only [Semiring.mul_one]; rw [funext (keepEq T leaf),(ν).sub]
    change (ν).val (fun _ => 1)-(ν).val (fun v => (Z v).kind.b)=_
    exact (congrArg (·-(ν).val (fun v => (Z v).kind.b)) M.mass).trans (congrArg ((S).s-·) M.mixed)
  have mean : τ.has u (((S).s-(S).b)*(physicalInputs T a).u_pr) := by
    change (ν).val (fun v => keep T v*u v)=_
    rw [← physicalMean T leaf sat a]; apply congrArg (ν).val; funext v
    dsimp only [keep,paidU,u]; split <;> simp only [Semiring.zero_mul,Semiring.one_mul]
  have width : τ.has wmark (S).w := by
    change (ν).val (fun v => keep T v*wmark v)=_
    rw [← M.neither]; apply congrArg (ν).val; funext v
    rw [keepEq T leaf]; dsimp only [wmark,sample]
    cases (Z v).kind <;> dsimp only [Kind.b,Kind.w] <;> grind only
  have full : (ν).val bill=(S).q*(S).Eall := by
    dsimp only [bill]; rw [(ν).scale]
    exact congrArg ((S).q*·) ((M.marginal (o.G S)).trans (allExcessMoment (finiteGraphRows T leaf sat a.top)))
  have mixed (v : PosSupp w) (mx : (Z v).kind=.mixed) : bill v=(S).T := by
    have tc := finiteTopCheap T leaf sat a.top false (fun bad => by contradiction) v (.inl mx)
    have jc := (mixedBridgeCheap T leaf sat a.top v mx).2
    have sup := (finiteMarkLaws T leaf sat a.top v).support; rw [mx] at sup
    have br : pr (Z v).l=(S).q := sup.2.2
    have eq : excess (S).A (S).q=(S).T/(S).q := priceAtBottom g.vertex.interior.signs.1
      (by dsimp only [State.A]; grind only) (by have := g.vertex.interior.half; dsimp only [State.A]; grind only)
    have can := Field.div_mul_cancel (x := (S).T) (Ne.symm (Std.ne_of_lt g.vertex.interior.signs.2.1))
    change pr (Z v).i≤(S).A at tc
    change (S).q*(excess (S).A (pr (Z v).i)+excess (S).A (pr (Z v).j)+excess (S).A (pr (Z v).l))=_
    rw [br,eq,show excess (S).A (pr (Z v).i)=0 from ite_eq_left tc,
      show excess (S).A (pr (Z v).j)=0 from ite_eq_left jc]; grind only
  have measured : τ.has (fun v => first v+second v+third v) ((S).q*(S).Eall-(S).T*(S).b) := by
    change (ν).val (fun v => keep T v*(first v+second v+third v))=_
    have splitBill (v : PosSupp w) : keep T v*(first v+second v+third v)=bill v-(S).T*(Z v).kind.b := by
      rw [keepEq T leaf]; dsimp only [third]
      cases e : (Z v).kind <;> dsimp only [Kind.b] <;> first | (have := mixed v e; grind only) | grind only
    rw [funext splitBill,(ν).sub,full,(ν).scale]
    exact congrArg (fun x => (S).q*(S).Eall-(S).T*x) M.mixed
  have rows := largest_price_jensen (T := (S).T) (q := (S).q) (Eall := (S).Eall)
    τ u first second third wmark g.vertex.interior.signs.1
    (nonmixedPos T leaf sat a) mass mean width measured (by grind only) (fun v => by
      obtain ⟨un,ut,bi,_,_⟩ := localBound v
      exact ⟨un,ut,Std.le_refl _,Std.le_refl _,by change third v≤second v; dsimp only [third]; grind only⟩)
  refine ⟨rows.2.1,fun cheap => rows.2.2 (fun v => ?_)⟩
  obtain ⟨_,_,_,all,free⟩ := localBound v
  have ch := finiteTopCheap T leaf sat a.top true (fun _ => cheap)
  have on {h : (Z v).kind=.mixed ∨ (Z v).kind=.wing} : bill v≤first v+second v := by
    apply free; apply (ofRawSlot T v).mpr; apply Or.inl
    rcases h with m|wing
    · exact ch v (.inl m)
    · exact ch v (.inr ⟨rfl,wing⟩)
  cases e : (Z v).kind <;> dsimp only [third,wmark,e,Kind.w] <;>
    first | (have hh := on (h := .inl e); grind only) | (have hh := on (h := .inr e); grind only) | grind only

private def priceBlock (p : State R) (v : Inputs R) : List (Nat × R) :=
  let u := v.u_pr
  [(79,r079 p.T u),(80,r080 p.V₀ u p.s p.b p.x p.d),
   (81,r081 p.T p.s ((p.s-p.b)*u) (p.q*p.q/(p.A+u)) p.A p.q p.Eall)]

set_option maxRecDepth 8192 in
private theorem noncheapLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) :
    (emitted p (physicalBand b) o .noncheap v).drop (beforeWindow .noncheap)=
      windowBlock p v o .noncheap++[(74,r074 (p.b*(p.a+hits .noncheap o*p.w-p.F)-p.a*(p.α-p.Q))) ]++priceBlock p v := by
  rw [sameEmitted]; cases o <;> rfl

private theorem bandPositive (leaf : Leaf) {b : Fin 8}
    (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w) : 0<(S).w := by
  have z := score_mass_band T leaf b band
  obtain ⟨_,⟨sl,_⟩,_,slope⟩ := z; grind only

/-- All eight remaining noncheap occurrences, on either actual order and in
each upper band. The price columns and the primitive box use the same probe. -/
theorem noncheapSuffix (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (o : MiddleOrder) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) .noncheap) :
    ∀ z∈(emitted S (physicalBand b) o .noncheap (physicalInputs T a)).drop (beforeWindow .noncheap), 0≤z.2 := by
  rw [noncheapLayout]; intro z hz
  rcases List.mem_append.mp hz with pre|costs
  · rcases List.mem_append.mp pre with window|mix
    · exact windowRows T leaf sat q a o .noncheap ord guard (bandPositive T leaf band) z window
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mix
      rw [mix]; exact noncheapRow074 T leaf sat q a o guard
  · simp only [priceBlock,List.mem_cons,List.not_mem_nil,or_false] at costs
    rcases costs with h|h|h <;> rw [h]
    · exact (scalarRows T leaf sat q a).2
    · exact largestMomentRow T leaf sat a
    · exact (largestPriceRows T leaf sat a).1

theorem noncheapExcluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (h : HalfIdx) (ord : StrictOrder S (middle h))
    (guard : StrictRole S (blindMass T) (centerMass T) .noncheap) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  obtain ⟨z,mem,neg⟩ := negative_remaining_occurrence T leaf sat q b band a h 0 ord guard
  exact (Std.not_lt.mpr (noncheapSuffix T leaf sat q b band a (middle h) ord guard z mem)) neg

/-- The selected-face result supplies saturation on this very face; it does
not assert saturation for every possible equal-row-cost presentation. -/
theorem selectedBottomSat (F : HalfSupportToMasterProfileGlue.HalfSupportFace)
    (unique : LexSelectedToCutRemainderAndSelected.UniqueBottom F)
    (lex : WeaklySafeCarrierAndMomentSelection.LexSelected F.β (F.μ,F.W))
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0) :
    BottomSaturated F.equalRowCost :=
  (LexSelectedToCutRemainderAndSelected.leaf4Marked F unique lex).bottomSat leaf.1 leaf.2.1

private def price82 (p : State R) (v : Inputs R) :=
  r082 p.T p.s ((p.s-p.b)*v.u_pr) (p.q*p.q/(p.A+v.u_pr)) p.A p.q p.w p.Eall

private def mix (p : State R) (o : MiddleOrder) (r : MainRole) :=
  p.b*(p.a+hits r o*p.w-p.F)-p.a*(p.α-p.Q)

/-- The four directional occurrences still needed by both cheap nonfork
roles. They are actual entries rather than a table of tag numbers. -/
def directionalRows (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) : List (Nat × R) :=
  let j := mix p o r
  [(74,r074 j),(76,r076 p.T p.b j p.a p.A (K p) v.adj),
   (77,r077 j v.adj p.w p.Q v.pq),(78,r078 p.a p.Q j v.pq v.adj p.w)]

set_option maxRecDepth 8192 in
private theorem allWindowLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) (r : MainRole) :
    ((emitted p (physicalBand b) o r v).drop (beforeWindow r)).take 4=windowBlock p v o r := by
  rw [sameEmitted]; cases r <;> cases o <;> rfl

theorem emittedWindowRows (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (o : MiddleOrder) (r : MainRole) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z∈((emitted S (physicalBand b) o r (physicalInputs T a)).drop (beforeWindow r)).take 4, 0≤z.2 := by
  rw [allWindowLayout]; exact windowRows T leaf sat q a o r ord guard (bandPositive T leaf band)

set_option maxRecDepth 8192 in
private theorem cheapPriceLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (ch : cheap r=true) :
    ((emitted p (physicalBand b) o r v).drop (beforeWindow r+9)).take 4=priceBlock p v++[(82,price82 p v)] := by
  rw [sameEmitted]; cases r <;> cases o <;> first | rfl | contradiction

private theorem cheapPrices (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (ch : (S).Q<(S).α+(S).b) :
    ∀ z∈priceBlock S (physicalInputs T a)++[(82,price82 S (physicalInputs T a))], 0≤z.2 := by
  intro z hz
  simp only [priceBlock,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh <;> rw [hh]
  · exact (scalarRows T leaf sat q a).2
  · exact largestMomentRow T leaf sat a
  · exact (largestPriceRows T leaf sat a).1
  · exact (largestPriceRows T leaf sat a).2 ch

theorem emittedCheapPrices (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (a : ProbePair T) (b : Fin 8) (o : MiddleOrder) (r : MainRole) (ch : cheap r=true)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z∈((emitted S (physicalBand b) o r (physicalInputs T a)).drop (beforeWindow r+9)).take 4, 0≤z.2 := by
  rw [cheapPriceLayout _ _ _ _ _ ch]; apply cheapPrices T leaf sat q a
  cases r <;> first | exact guard.1 | contradiction

set_option maxRecDepth 8192 in
private theorem cheapNonforkMem (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (nr : r=.noforkcheap ∨ r=.smallH) (z : Nat × R)
    (hz : z∈(emitted p (physicalBand b) o r v).drop (beforeWindow r)) :
    z∈windowBlock p v o r ∨ z=(75,r075 p.b p.Q v.adj) ∨
      z∈priceBlock p v++[(82,price82 p v)] ∨ z∈directionalRows p v o r := by
  have layout :
      (emitted p (physicalBand b) o r v).drop (beforeWindow r)=windowBlock p v o r++
      [(74,r074 (mix p o r)),(75,r075 p.b p.Q v.adj)]++(directionalRows p v o r).drop 1++
      (priceBlock p v++[(82,price82 p v)]) := by
    rw [sameEmitted]; rcases nr with hh|hh <;> subst r <;> cases o <;> rfl
  rw [layout] at hz
  simp only [List.mem_append] at hz
  rcases hz with ((ww|hh)|rest)|pay
  · exact .inl ww
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with hh|hh
    · exact .inr (.inr (.inr (List.mem_cons.mpr (.inl hh))))
    · exact .inr (.inl hh)
  · exact .inr (.inr (.inr (List.mem_cons_of_mem _ rest)))
  · exact .inr (.inr (.inl (List.mem_append.mpr pay)))

/-- Every cheap nonfork negative entry can now be chosen from exactly
R074, R076, R077, R078 on the original physical assignment. -/
theorem negativeCheapNonfork (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (h : HalfIdx) (br : BranchIdx) (nr : role br=.noforkcheap ∨ role br=.smallH)
    (ord : StrictOrder S (middle h)) (guard : StrictRole S (blindMass T) (centerMass T) (role br)) :
    ∃ z∈directionalRows S (physicalInputs T a) (middle h) (role br), z.2<0 := by
  obtain ⟨z,hz,neg⟩ := negative_remaining_occurrence T leaf sat q b band a h br ord guard
  rcases cheapNonforkMem S (physicalInputs T a) b (middle h) (role br) nr z hz with win|eq|prices|remain
  · exact False.elim ((Std.not_lt.mpr (windowRows T leaf sat q a _ _ ord guard (bandPositive T leaf band) z win)) neg)
  · rw [eq] at neg; exact False.elim ((Std.not_lt.mpr (scalarRows T leaf sat q a).1) neg)
  · have ch : (S).Q<(S).α+(S).b := by rcases nr with e|e <;> rw [e] at guard <;> exact guard.1
    exact False.elim ((Std.not_lt.mpr (cheapPrices T leaf sat q a ch z prices)) neg)
  · exact ⟨z,remain,neg⟩

private def withoutContact (v : Inputs R) := {v with adj := 0}

private theorem compareBox (p : State R) (v : Inputs R) (b : Fin 8) (h : HalfIdx) (br : BranchIdx)
    (nr : role br=.noforkcheap ∨ role br=.smallH)
    (box : PrimitiveBox (nativeRoot b.succ h br) (assignment p v h br)) :
    PrimitiveBox (nativeRoot b.succ h br) (assignment p (withoutContact v) h br) := by
  have roles : br=1 ∨ br=2 := by match br with | 1 => exact .inl rfl | 2 => exact .inr rfl | 0 | 3 | 4 | 5 => rcases nr with hh|hh <;> contradiction
  intro j iv hit
  by_cases col : j=11
  · subst j
    rw [primitiveInterval_eq] at hit
    have ivEq : (Leaf4Bands1To8.bounds b h br)[11]?=some (0,3000000) := by
      rcases roles with hh|hh <;> subst br <;> cases h <;> rfl
    rw [ivEq] at hit; cases hit
    have z : assignment p (withoutContact v) h br 11=0 := by
      rcases roles with hh|hh <;> subst br <;> cases h <;> rfl
    rw [z,Semiring.mul_zero]; change (0:R)≤0 ∧ 0≤3000000; grind only
  · have same : assignment p (withoutContact v) h br j=assignment p v h br j := by
      rcases roles with hh|hh <;> subst br <;> cases h <;>
        match j with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | _+13 => rfl
        | 11 => contradiction
    rw [same]; exact box j iv hit

private theorem spreadPays {p : State R} {v : Inputs R} {o : MiddleOrder} {r : MainRole}
    (nr : r=.noforkcheap ∨ r=.smallH) (wn : 0≤p.w) (bn : 0≤p.b)
    (qn : 0≤p.Q) (an : 0≤p.a) (tn : 0≤p.T) (mpos : 0≤mix p o r)
    (spread : v.pq≤p.a*(p.s-p.α+p.w)-p.b*p.F) :
    ∀ z∈directionalRows p (withoutContact v) o r, 0≤z.2 := by
  have hw : 2*p.b*p.w≤hits r o*p.b*p.w := by
    have bh := nn bn wn
    rcases nr with hh|hh <;> subst r <;> cases o <;> dsimp only [hits,reduceCtorEq,ite_true,ite_false] <;> grind only
  have qW := nn qn wn
  have cap : v.pq-3*p.w*p.Q≤mix p o r := by
    dsimp only [mix,State.Q,State.a] at *; grind only
  have scale := mulL cap an; have gain := nn qn mpos
  have spare := nn (nn tn bn) mpos
  intro z hz
  simp only [directionalRows,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh <;> rw [hh] <;>
    dsimp only [withoutContact,r074,r076,r077,r078] <;> grind only

private def nonforkPrefix (p : State R) (ah aj pq low : R) (o : MiddleOrder) (r : MainRole) :
    List (Nat × R) :=
  let C := p.m-p.c
  let ell := p.b/p.q
  let h0 := p.a/p.A
  let H := p.T*p.a/p.A
  let bh := p.b/p.A
  let alt := (1+1/2)*p.s+p.d*p.s+p.q*p.g+p.q*p.d-p.A/2
  [(1,r001 p.w (1/100) p.s),(3,r003 p.s p.w),(4,r004 p.g p.s),(5,r005 p.s p.g),
   (6,r006 p.x p.s),(7,r007 p.s p.x),(8,r008 p.b p.s),(9,r009 p.Q),(10,r010 (K p)),
   (11,r011 p.e),(12,r012 p.k),(13,r013 p.F),(14,r014 p.M),(15,r015 p.N),
   (16,r016 p.Z),(17,r017 p.V),(18,r018 p.V₀),(19,r019 o.toBool p.t p.β),
   (20,r020 p.a p.α),(21,r021 p.b p.e),(22,r022 p.Γ),(23,r023 p.A p.s p.q p.Γ),
   (24,r024 p.E),(25,r025 p.M p.Γ p.A (1/2) p.m p.s p.β),
   (26,r026 C p.b p.e),(27,r027 p.b C p.e o.toBool p.s p.a),(28,r028 p.b C p.e p.Q),
   (29,r029 p.b C p.e p.Q p.α),(30,r030 p.b (ah+aj-1) p.e),(31,r031 p.b ah p.α p.Q),
   (32,r032 C p.b p.e p.Q ah o.toBool p.w aj),(33,r033 p.Γ low),
   (34,r034 low p.Γ p.A H p.T p.w p.N p.Z p.q),(35,r035 low p.Γ p.A p.D ell ah true p.a p.b),
   (36,r036 p.D h0 p.w ell ah),(37,r037 ell h0 bh p.Q),(38,r038 p.F p.Q pq),
   (39,r039 p.a p.s p.α p.w p.b p.F pq),(40,r040 p.V p.T p.F p.Q pq),
   (41,r041 p.V₀ p.k p.q low p.A p.T bh p.Q p.F pq),(42,r042 p.A p.V p.q p.F p.E p.T p.Q p.w pq),
   (43,r043 p.A p.V p.F p.q p.Eall p.T p.s),(44,r044 p.A p.V p.q p.M p.E p.T p.F p.Q p.w),
   (45,r045 p.A p.V p.F p.q p.Eall p.T p.s p.a p.α p.w),(46,r046 p.A p.V p.T p.F p.Q p.q p.E pq),
   (47,r047 p.A p.V p.T p.F p.Q p.q pq),(48,r048 p.V p.x p.A (p.d*p.s) p.g p.Z),
   (49,r049 p.x p.A (p.d*p.s) p.g p.Z p.V),(50,r050 p.Eall alt),(51,r051 alt p.Eall),
   (52,r052 low p.Γ p.a p.A p.D p.w p.α p.q),(53,r053 p.T p.Q p.w p.E),
   (54,r054 p.q (MarkedBranch.Remaining.momentValue p) p.k low p.F p.E p.T p.w pq),
   (55,r055 p.A p.V₀ p.q p.M p.E p.k low p.T p.b p.Q p.w),
   (56,r056 p.A p.V₀ p.q p.M p.k p.E low p.T p.b p.Q pq p.w)]++
   (if r=.noforkcheap then [(58,r058 p.α p.b p.Q),(59,r059 p.Q p.α),
    (60,r060 p.N p.Z (H₀ p) p.T bh p.w),(61,r061 p.D h0 bh p.w),
    (62,r062 p.q low p.Γ p.A (H₀ p) p.T bh p.w p.N p.Z),
    (63,r063 p.A p.V p.T p.k p.b p.F p.Q pq),(64,r064 p.A p.V p.F p.q p.Eall p.T p.s p.k p.b),
    (65,r065 p.A p.V p.q p.F p.E p.T p.k p.b p.Q p.w pq)]
   else [(66,r066 p.α p.b p.Q),(67,r067 p.A (K p) p.T p.a)])

set_option maxRecDepth 8192 in
private theorem commonBefore (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) (r : MainRole)
    (nr : r=.noforkcheap ∨ r=.smallH) :
    ((emitted p (physicalBand b) o r (withoutContact v)).take (beforeWindow r))=
    ((emitted p (physicalBand b) o r v).take (beforeWindow r)) := by
  have tr (x : Inputs R) : (emitted p (physicalBand b) o r x).take (beforeWindow r)=
      nonforkPrefix p x.ah x.aj x.pq x.low o r := by
    rw [sameEmitted]; rcases nr with hh|hh <;> subst r <;> cases o <;> rfl
  exact (tr _).trans (tr v).symm

/-- Independently of the measured contact, zero is a valid comparison column
in the native nonfork box. R039 then pays both spread rows once R074 holds.
This proves exclusion, not that the original contact integral equals zero. -/
theorem cheapNonforkExcludedOfMixed (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (h : HalfIdx) (br : BranchIdx) (nr : role br=.noforkcheap ∨ role br=.smallH)
    (ord : StrictOrder S (middle h)) (guard : StrictRole S (blindMass T) (centerMass T) (role br))
    (mixed : 0≤(S).b*((S).a+hits (role br) (middle h)*(S).w-(S).F)-(S).a*((S).α-(S).Q)) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  let v := physicalInputs T a
  let alt := withoutContact v
  have box := compareBox S v b h br nr (primitiveBox_all96 T leaf sat q b band a h br ord guard)
  let M := finiteMarking T leaf sat a.top
  let g := finiteGraphonTests T leaf sat a.top
  have bn : 0≤(S).b := by
    rw [← M.mixed]; apply (ν).nonneg; intro u; cases (Z u).kind <;> dsimp only [Kind.b] <;> grind only
  have qn : 0≤(S).Q := by
    rw [← wingMass M]; apply (ν).nonneg; intro u; cases (Z u).kind <;> dsimp only [Kind.Q] <;> grind only
  have an : 0≤(S).a := by dsimp only [State.a,State.Q] at *; grind only
  have ch : (S).Q<(S).α+(S).b := by rcases nr with e|e <;> rw [e] at guard <;> exact guard.1
  let es := emitted S (physicalBand b) (middle h) (role br) alt
  apply Leaf4Bands1To8.Closure.excluded S alt b h br box
  intro z hz
  have both : z∈es.take (beforeWindow (role br))++es.drop (beforeWindow (role br)) := by
    rw [List.take_append_drop]; exact hz
  rcases List.mem_append.mp both with before|after
  · change z∈(emitted S (physicalBand b) (middle h) (role br) (withoutContact v)).take (beforeWindow (role br)) at before
    rw [commonBefore _ _ _ _ _ nr] at before
    exact emitted_before_window T leaf sat q b band a _ ord _ guard (forkExtras T a) z before
  · rcases cheapNonforkMem S alt b (middle h) (role br) nr z after with win|eq|prices|remain
    · exact windowRows T leaf sat q a _ _ ord guard (bandPositive T leaf band) z win
    · rw [eq]; change 0≤(S).b*(S).Q-0; have := nn bn qn; grind only
    · exact cheapPrices T leaf sat q a ch z prices
    · exact spreadPays nr (Std.le_of_lt (bandPositive T leaf band)) bn qn an g.vertex.interior.signs.2.2.1
        mixed (physical_product_spread T leaf sat) z remain

theorem lowCheapNonforkExcluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (br : BranchIdx) (nr : role br=.noforkcheap ∨ role br=.smallH)
    (ord : StrictOrder S .low) (guard : StrictRole S (blindMass T) (centerMass T) (role br)) : False := by
  apply cheapNonforkExcludedOfMixed T leaf sat q b band .low br nr ord guard
  rcases nr with e|e <;> rw [e] <;> exact Band0MixedPhysical.low_mixed T leaf sat

private def project {I X : Type} (σ : Moment I R) (d : I → R) (pos : ∀ i, 0≤d i)
    (x : I → X) : Moment X R where
  val f := σ.val (fun i => d i*f (x i))
  mono h := σ.mono fun i => mulL (h _) (pos i)
  add f g := by rw [← σ.add]; apply congrArg σ.val; funext i; grind only
  scale c f := by rw [← σ.scale]; apply congrArg σ.val; funext i; grind only

private theorem projectOn {I X : Type} {σ : Moment I R} {d : I → R} {pos : ∀ i, 0≤d i}
    {x : I → X} {P : X → Prop} (on : ∀ i, 0<d i → P (x i))
    {f g : X → R} (agree : ∀ j, P j → f j≤g j) :
    (project σ d pos x).val f≤(project σ d pos x).val g := by
  apply σ.mono; intro i; by_cases h : 0<d i
  · exact mulL (agree _ (on i h)) (pos i)
  · have eq : d i=0 := by have := pos i; grind only
    rw [eq,Semiring.zero_mul,Semiring.zero_mul]; exact Std.le_refl _

private theorem momentSum {X : Type} (σ : Moment X R) (f : Fin n → X → R) :
    σ.val (fun x => fsum (fun i => f i x))=fsum (fun i => σ.val (f i)) := by
  unfold fsum; generalize List.finRange n=l
  induction l with
  | nil => change σ.val (fun _ => 0)=0; rw [σ.constVal,Semiring.zero_mul]
  | cons i l ih => change σ.val (fun x => f i x+_)=σ.val (f i)+_; rw [σ.add,ih]

private theorem crossSwap (a b : Moment (Fin n) R) (sym : ∀ i j, W i j=W j i) :
    a.val (fun i => b.val (W i))=b.val (fun i => a.val (W i)) := by
  let δ (v i : Fin n) : R := if i=v then 1 else 0
  have basis (m : Moment (Fin n) R) (g : Fin n → R) :
      m.val g=fsum (fun i => m.val (δ i)*g i) := by
    calc
      _ = m.val (fun x => fsum (fun i => g i*δ i x)) := by
        apply congrArg m.val; funext x
        exact (fsum_indicator_mul x g).symm.trans (fsum_congr (fun _ => CommSemiring.mul_comm _ _))
      _ = _ := by rw [momentSum]; apply fsum_congr; intro i; rw [m.scale,CommSemiring.mul_comm]
  rw [funext (fun x => basis b (W x)),momentSum]
  simp only [Moment.scale]
  rw [basis b (fun i => a.val (W i))]
  apply fsum_congr; intro i
  rw [show (fun x => W x i)=W i from funext (fun x => sym x i)]

private theorem slotPositions (leaf : Leaf) (sat : Sat) (u : PosSupp w) :
    let z := Z u
    (z.kind=.mixed → dg z.i=D₀ ∧ isJ T z.j ∧ dg z.l=m₀) ∧
    (z.kind=.wing → dg z.i=D₀ ∧ dg z.j<t₀ ∧ dg z.l<t₀) := by
  let z := Z u
  have M := finiteMarkLaws T leaf sat (h := topAnchor k μ W) rfl u
  have score : dg z.i+dg z.j+dg z.l=β :=
    ((mark5_perm k μ W t₀ u).total_eq dg).trans (posSupp_tight T.face u).2
  obtain ⟨_,de,te,me,_,_,_,_,_⟩ := faceState_coords k μ one W β w
  constructor
  · intro mx
    have sup := M.support; rw [mx] at sup
    have a : dg z.i=D₀ := sup.1.trans de
    have b : isJ T z.j := sup.2.1
    have j : dg z.j=t₀ := b.1
    exact ⟨a,b,by change dg z.l=m₀; grind only⟩
  · intro wi
    have sup := M.support; rw [wi] at sup
    have pair : dg z.j+dg z.l=m₀+t₀ := sup.1.trans (by rw [me,te])
    have nb := ((mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.1.mp wi).2
    have nbot : ¬(dg z.i=m₀ ∨ dg z.j=m₀ ∨ dg z.l=m₀) :=
      fun h => nb ((ofRawSlot T (P := fun i => dg i=m₀) u).mpr h)
    have lj : m₀≤dg z.j := argMin_le k dg z.j
    have ll : m₀≤dg z.l := argMin_le k dg z.l
    change dg z.i=D₀ ∧ dg z.j<t₀ ∧ dg z.l<t₀; grind only

private theorem mixedTopBill (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (o : MiddleOrder) (r : MainRole) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r)
    {i : Fin n} (top : isTop T i) (u : PosSupp w) :
    let z := Z u
    z.total (W i)≤z.kind.b*W i z.j+z.kind.b*W i z.l+(2*z.kind.Q+z.kind.w) := by
  let z := Z u
  have no (x : Fin n) (hx : dg x=D₀) : W i x=0 := by
    have gr := finiteGraphRows T leaf sat (h := i) top
    apply gr.vertex.highMiss x; change (S).t<dg x
    rw [(faceState_coords k μ one W β w).2.2.1,hx]; exact leaf.2.1.interior.2
  have hp := slotPositions T leaf sat u
  have bx := T.box i z.j; have by' := T.box i z.l
  change z.total (W i)≤z.kind.b*W i z.j+z.kind.b*W i z.l+(2*z.kind.Q+z.kind.w)
  cases e : z.kind with
  | mixed =>
    have zi := no z.i (hp.1 e).1
    change W i z.i+W i z.j+W i z.l≤1*W i z.j+1*W i z.l+(2*0+0); grind only
  | wing =>
    have zi := no z.i (hp.2 e).1
    change W i z.i+W i z.j+W i z.l≤0*W i z.j+0*W i z.l+(2*1+0); grind only
  | flat | center | ordinary =>
    have cap := (windowHits T leaf sat q o r ord guard u (by change z.kind.w=1; rw [e]; rfl)).1 i top
    change z.total (W i)≤1 at cap
    dsimp only [Kind.b,Kind.Q,Kind.w,Semiring.zero_mul]; grind only

private theorem mixedBridgeBill (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (o : MiddleOrder) (r : MainRole) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r)
    {i : Fin n} (bridge : isJ T i) (u : PosSupp w) :
    let z := Z u
    z.total (W i)≤z.kind.b*W i z.l-(z.kind.b+z.kind.Q)*W i z.i+
      (2*(z.kind.b+z.kind.Q)+hits r o*z.kind.w) := by
  let z := Z u
  have hp := slotPositions T leaf sat u
  have tight : dg z.i+dg z.j+dg z.l=β :=
    ((mark5_perm k μ W t₀ u).total_eq dg).trans (posSupp_tight T.face u).2
  have mid : dg i=t₀ := bridge.1
  have bx := T.box i z.i; have by' := T.box i z.j; have bz := T.box i z.l
  have pair {x y : Fin n} (xy : 0<W x y) (ix : 0<W i x) (iy : 0<W i y) :
      dg i+dg x+dg y≤β := T.cap (i,x,y) ⟨ix,xy,(T.symm ..) ▸ iy⟩
  have E := mark5_edges T t₀ u
  have IJ : 0<W i z.i → 0<W i z.j → dg i+dg z.i+dg z.j≤β := pair E.1
  have LI : 0<W i z.l → 0<W i z.i → dg i+dg z.l+dg z.i≤β := pair E.2.2
  change z.total (W i)≤z.kind.b*W i z.l-(z.kind.b+z.kind.Q)*W i z.i+(2*(z.kind.b+z.kind.Q)+hits r o*z.kind.w)
  cases e : z.kind with
  | mixed =>
    have bottom : dg z.l=m₀ := (hp.1 e).2.2
    have mt : m₀<t₀ := leaf.2.1.interior.1
    have out : 0<W i z.i → W i z.j=0 := by intro a; by_cases b : 0<W i z.j <;> grind only
    change W i z.i+W i z.j+W i z.l≤1*W i z.l-(1+0)*W i z.i+(2*(1+0)+hits r o*0)
    by_cases a : 0<W i z.i <;> grind only
  | wing =>
    have side := (hp.2 e).2
    have out : 0<W i z.i → W i z.j=0 ∧ W i z.l=0 := by
      intro a; by_cases b : 0<W i z.j <;> by_cases c : 0<W i z.l <;> grind only
    change W i z.i+W i z.j+W i z.l≤0*W i z.l-(0+1)*W i z.i+(2*(0+1)+hits r o*0)
    by_cases a : 0<W i z.i <;> grind only
  | flat | center | ordinary =>
    have cap := (windowHits T leaf sat q o r ord guard u (by change z.kind.w=1; rw [e]; rfl)).2 i bridge
    change z.total (W i)≤hits r o at cap
    dsimp only [Kind.b,Kind.Q,Kind.w]; grind only

/-- R074 on the original assignment. Only the three projected marginals are
used: the top in mixed or wing marks, and the bridge and bottom in mixed marks.
The same missed top–bridge edge appears on both sides, so it cancels. -/
theorem physicalMixedRow (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (o : MiddleOrder) (r : MainRole) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    0≤(S).b*((S).a+hits r o*(S).w-(S).F)-(S).a*((S).α-(S).Q) := by
  let b₁ (u : PosSupp w) : R := (Z u).kind.b
  let q₁ (u : PosSupp w) : R := (Z u).kind.Q
  let w₁ (u : PosSupp w) : R := (Z u).kind.w
  let a₁ (u : PosSupp w) := b₁ u+q₁ u
  have bp (u) : 0≤b₁ u := by dsimp only [b₁]; cases (Z u).kind <;> dsimp only [Kind.b] <;> grind only
  have ap (u) : 0≤a₁ u := by dsimp only [a₁,b₁,q₁]; cases (Z u).kind <;> dsimp only [Kind.b,Kind.Q] <;> grind only
  let H := project (ν) a₁ ap (fun u => (Z u).i)
  let B := project (ν) b₁ bp (fun u => (Z u).j)
  let L := project (ν) b₁ bp (fun u => (Z u).l)
  let M := finiteMarking T leaf sat (h := topAnchor k μ W) rfl
  have bm : (ν).val b₁=(S).b := M.mixed
  have qm : (ν).val q₁=(S).Q := wingMass M
  have wm : (ν).val w₁=(S).w := M.neither
  have am : (ν).val a₁=(S).a := by
    change (ν).val (fun u => b₁ u+q₁ u)=_; rw [(ν).add,bm,qm]; dsimp only [State.a,State.Q]; grind only
  have hmass : H.mass=(S).a := by
    change (ν).val (fun u => a₁ u*1)=_; simpa only [Semiring.mul_one] using am
  have bmass : B.mass=(S).b := by
    change (ν).val (fun u => b₁ u*1)=_; simpa only [Semiring.mul_one] using bm
  have lmass : L.mass=(S).b := bmass
  have place := slotPositions T leaf sat
  have hOn (u) (e : 0<a₁ u) : isTop T (Z u).i := by
    dsimp only [a₁,b₁,q₁] at e; cases eq : (Z u).kind with
    | mixed => exact ((place u).1 eq).1
    | wing => exact ((place u).2 eq).1
    | flat | center | ordinary => rw [eq] at e; dsimp only [Kind.b,Kind.Q] at e; grind only
  have mixed (u) (e : 0<b₁ u) : (Z u).kind=.mixed := by
    dsimp only [b₁] at e; cases h : (Z u).kind <;> simp only [h,Kind.b] at e <;> grind only
  have bOn (u) (e : 0<b₁ u) : isJ T (Z u).j := ((place u).1 (mixed u e)).2.1
  have lOn (u) (e : 0<b₁ u) : dg (Z u).l=m₀ := ((place u).1 (mixed u e)).2.2
  obtain ⟨_,de,te,me,_,ce,_,_,_⟩ := faceState_coords k μ one W β w
  have row (i : Fin n) : (ν).val (fun u => (Z u).total (W i))=dg i-(S).c := by
    rw [ce]; exact (M.marginal _).trans (paidRow T i)
  have top (i : Fin n) (hi : isTop T i) :
      (S).D-(S).c-2*(S).Q-(S).w≤B.val (W i)+L.val (W i) := by
    have t := (ν).mono (mixedTopBill T leaf sat q o r ord guard hi)
    change (ν).val (fun u => (Z u).total (W i))≤(ν).val (fun u =>
      b₁ u*W i (Z u).j+b₁ u*W i (Z u).l+(2*q₁ u+w₁ u)) at t
    rw [row,(ν).add,(ν).add,(ν).add,(ν).scale,qm,wm] at t
    change dg i-(S).c≤B.val (W i)+L.val (W i)+(2*(S).Q+(S).w) at t
    change dg i=D₀ at hi; rw [de]; grind only
  have bridge (i : Fin n) (hi : isJ T i) :
      (S).t-(S).c-2*(S).a-hits r o*(S).w≤L.val (W i)-H.val (W i) := by
    have t := (ν).mono (mixedBridgeBill T leaf sat q o r ord guard hi)
    change (ν).val (fun u => (Z u).total (W i))≤(ν).val (fun u =>
      b₁ u*W i (Z u).l-a₁ u*W i (Z u).i+(2*a₁ u+hits r o*w₁ u)) at t
    rw [row,(ν).add,(ν).sub,(ν).add,(ν).scale,(ν).scale,am,wm] at t
    change dg i-(S).c≤L.val (W i)-H.val (W i)+(2*(S).a+hits r o*(S).w) at t
    have eq : dg i=t₀ := hi.1; rw [te]; grind only
  have bottom (i : Fin n) (hi : dg i=m₀) : H.val (W i)+B.val (W i)≤(S).m-(S).c := by
    have bnd (u : PosSupp w) : a₁ u*W i (Z u).i+b₁ u*W i (Z u).j≤(Z u).total (W i) := by
      have := T.box i (Z u).i; have := T.box i (Z u).j; have := T.box i (Z u).l
      dsimp only [a₁,b₁,q₁,Mark.total]; cases (Z u).kind <;> dsimp only [Kind.b,Kind.Q] <;> grind only
    have t := (ν).mono bnd
    rw [(ν).add,row] at t
    change H.val (W i)+B.val (W i)≤dg i-(S).c at t
    exact Std.le_trans t (Std.le_of_eq (congrArg (· -(S).c) (hi.trans me.symm)))
  have ht := projectOn (σ := ν) (pos := ap) hOn top; change H.val _≤H.val _ at ht
  have bt := projectOn (σ := ν) (pos := bp) bOn bridge; change B.val _≤B.val _ at bt
  have lt := projectOn (σ := ν) (pos := bp) lOn bottom; change L.val _≤L.val _ at lt
  rw [H.constVal,H.add,hmass,crossSwap H B T.symm,crossSwap H L T.symm] at ht
  rw [B.constVal,B.sub,bmass,crossSwap B L T.symm] at bt
  rw [L.add,L.constVal,lmass] at lt
  dsimp only [State.α,State.F,State.a,State.Q] at ht bt lt ⊢
  grind only

theorem cheapNonforkExcluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (h : HalfIdx) (br : BranchIdx) (nr : role br=.noforkcheap ∨ role br=.smallH)
    (ord : StrictOrder S (middle h)) (guard : StrictRole S (blindMass T) (centerMass T) (role br)) : False :=
  cheapNonforkExcludedOfMixed T leaf sat q b band h br nr ord guard (physicalMixedRow T leaf sat q _ _ ord guard)

/-- The measured contact pays the two spread rows as well; only the comparison
uses zero. The statement covers every physical order/role with at least two hits. -/
theorem physicalSpreadRows (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (o : MiddleOrder) (r : MainRole) (wide : (2:R)≤hits r o) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let v := physicalInputs T a
    let j := (S).b*((S).a+hits r o*(S).w-(S).F)-(S).a*((S).α-(S).Q)
    0≤r077 j v.adj (S).w (S).Q v.pq ∧ 0≤r078 (S).a (S).Q j v.pq v.adj (S).w := by
  let j := (S).b*((S).a+hits r o*(S).w-(S).F)-(S).a*((S).α-(S).Q)
  let v := physicalInputs T a
  have mx : 0≤j := physicalMixedRow T leaf sat q o r ord guard
  let M := finiteMarking T leaf sat a.top
  have bn : 0≤(S).b := by
    rw [← M.mixed]; apply (ν).nonneg; intro u; cases (Z u).kind <;> dsimp only [Kind.b] <;> grind only
  have wn : 0≤(S).w := by
    rw [← M.neither]; apply (ν).nonneg; intro u; cases (Z u).kind <;> dsimp only [Kind.w] <;> grind only
  have qn : 0≤(S).Q := by
    rw [← wingMass M]; apply (ν).nonneg; intro u; cases (Z u).kind <;> dsimp only [Kind.Q] <;> grind only
  have an : 0≤(S).a := by dsimp only [State.a,State.Q] at *; grind only
  have contact : 0≤v.adj := (HalfSupportToBand0.mixedWingContact_bounds T leaf).1
  have spread : v.pq≤(S).a*((S).s-(S).α+(S).w)-(S).b*(S).F := physical_product_spread T leaf sat
  have hw := mulR wide (nn bn wn)
  have wq := nn wn qn
  have cap : v.pq-v.adj-3*(S).w*(S).Q≤j := by dsimp only [j,State.a,State.Q] at *; grind only
  have sc := mulL cap an; have gain := nn qn mx
  change 0≤r077 j v.adj (S).w (S).Q v.pq ∧ 0≤r078 (S).a (S).Q j v.pq v.adj (S).w
  dsimp only [r077,r078]; grind only

/-- In the native indexing: every nonfork branch, and every low branch in
physical Bands 7 and 8. This does not assert anything about the other domains. -/
theorem excluded54 (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (h : HalfIdx) (br : BranchIdx) (covered : br.val<3 ∨ (h=.low ∧ 6≤b.val))
    (ord : StrictOrder S (middle h)) (guard : StrictRole S (blindMass T) (centerMass T) (role br)) : False := by
  rcases covered with nfr|⟨he,upper⟩
  · match br with
    | 0 => exact noncheapExcluded T leaf sat q b band h ord guard
    | 1 => exact cheapNonforkExcluded T leaf sat q b band h 1 (.inl rfl) ord guard
    | 2 => exact cheapNonforkExcluded T leaf sat q b band h 2 (.inr rfl) ord guard
    | 3 | 4 | 5 => contradiction
  · subst h; exact upperLowExcluded T leaf sat q b upper band ord

open MarkedBranch.Remaining

private def forkN (p : State R) (v : Inputs R) (r : MainRole) := if r=.center then v.n else 0*p.w
private def forkFlat (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :=
  if fork r && !o.toBool then v.phi else 0*p.w

private theorem measuredModes (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    {o : MiddleOrder} {r : MainRole} (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    forkN S (physicalInputs T a) r=(sample T).n ∧ forkFlat S (physicalInputs T a) o r=(sample T).φ := by
  have f := finiteRoleMasses T leaf
  constructor
  · rw [f.1]; by_cases c : r=.center
    · simp only [forkN,c,ite_true]; rfl
    · have z : centerMass T=0 := by
        cases r <;> first | contradiction | exact guard.2.2.2.2 | exact once_no_centers T leaf sat q guard.1 guard.2.2.2
      simp only [forkN,c,ite_false,Semiring.zero_mul,z]
  · cases o with
    | low => simp only [forkFlat,fr,MiddleOrder.toBool]; exact f.2.symm
    | high =>
      have z := high_means_no_flat (finiteGraphonTests T leaf sat a.top) ord
      simp only [forkFlat,fr,MiddleOrder.toBool,z,Semiring.zero_mul]; rfl

/-- Literal fork sublists R083–087, 124, 129–132, 134–137, 162–163 and 171–173.
Both sets of four tangent occurrences are retained. -/
def forkSlice (ls : List (Nat × R)) (r : MainRole) :=
  let first := if r=.center then 88 else 85
  let extra := if r=.center then 4 else 0
  ((ls.drop 70).take 5++(ls.drop (first+23)).take 1)++
  ((ls.drop (first+28)).take 4++(ls.drop (first+33)).take 4)++
  ((ls.drop (ls.length-(18+extra))).take 8++(ls.drop (ls.length-(3+extra))).take 3)

private def forkBills (p : State R) (v : Inputs R) (r : MainRole) (n₁ φ : R) :=
  let l := if r==.once then p.w-n₁ else p.w-n₁-φ
  let d := p.A*l+K p
  let j₂ := J2 p l; let j₃ := J3 p l
  let twice := 2*p.A*p.V+p.q*p.F*p.E-p.T*(2*p.F*(p.Q+n₁)-v.pq+p.F*(p.w-n₁+2*φ))
  [(83,r083 p.T (eta p) p.A (K p)),(84,r084 p.A (K p) p.T (eta p)),(85,r085 p.a (eta p)),
   (86,r086 p.w n₁),(87,r087 (p.w-n₁) φ),(124,r124 p.M n₁ v.pn),
   (129,r129 p.A p.V p.q p.F p.E p.T p.Q p.w φ v.pq),(130,r130 p.A p.V p.F p.q p.Eall p.T p.s φ),
   (131,r131 p.A p.V p.q p.M p.E p.T p.F p.Q p.w p.k φ),(132,r132 v.low p.Γ p.A (H₀ p) p.T p.w φ p.N p.Z p.q),
   (134,r134 p.A p.V₀ p.q p.M p.k p.E v.low p.T p.b p.Q v.pq p.w p.F φ),
   (135,r135 p.M p.A p.V₀ p.q p.k p.E v.low p.T p.b p.Q n₁ φ v.pq (p.w-n₁-φ) p.F v.pn),
   (136,r136 twice p.T v.pn),(137,r137 p.M twice p.T p.F v.pn),
   (162,r162 j₂ (1/2) p.T l (K p) p.q d),(162,r162 j₂ 1 p.T l (K p) p.q d),
   (162,r162 j₂ (3/2) p.T l (K p) p.q d),(162,r162 j₂ 2 p.T l (K p) p.q d),
   (163,r163 j₃ l p.q 1 d),(163,r163 j₃ l p.q 2 d),(163,r163 j₃ l p.q 3 d),(163,r163 j₃ l p.q 4 d),
   (171,r171 p.A p.V p.q p.F p.E p.T p.Q p.w φ v.pq p.M v.xc v.xu),
   (172,r172 p.A p.V p.F p.q p.Eall p.T p.s φ p.k v.xc v.xu),
   (173,r173 p.A p.V₀ p.q p.M p.k p.E v.low p.T p.b p.Q v.pq p.w p.F φ v.xc v.xu)]

set_option maxRecDepth 8192 in
private theorem forkBillLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    forkSlice (emitted p (physicalBand b) o r v) r=forkBills p v r (forkN p v r) (forkFlat p v o r) := by
  rw [sameEmitted]; cases r <;> cases o <;> first | contradiction | rfl

/-- Twenty-five more actual fork occurrences. In particular all eight
tangents are signed separately, including the zero-denominator case. -/
theorem emittedForkBills (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z∈forkSlice (emitted S (physicalBand b) o r (physicalInputs T a)) r, 0≤z.2 := by
  let v := physicalInputs T a
  let g := finiteGraphonTests T leaf sat a.top
  let l := if r==.once then (S).w-(sample T).n else (S).w-(sample T).n-(sample T).φ
  have strict : 2*(S).A*K S<(S).T*(S).a := by cases r <;> first | contradiction | exact guard.2.2.1
  have cheap : (S).Q<(S).α+(S).b := by cases r <;> first | contradiction | exact guard.1
  have kn := (HalfSupportToBand0.anchor_payments T leaf q sat).1
  obtain ⟨_,_,es,ee⟩ := fork_signs g.vertex.interior kn strict
  obtain ⟨a86,a87,a124,a129,a130,a131,a136,a137⟩ := inherited_branch_rows g
  have ms := measuredModes T leaf sat q a fr ord guard
  let marg := finitePaidMarginal T a.h
  let raw := finiteRawSection T leaf sat a.top
  have t132 := row132 g marg (finiteMissSection T a.h) (finitePairPrices T a.h)
    (finiteTopCheap T leaf sat a.top true (fun _ => cheap))
  have t134 := row134 g marg raw; have t135 := row135 g marg raw
  have least : LeastTests S (observations T a.h) Z (ν).asTests v.xc v.xu := ⟨rfl,rfl⟩
  have t171 := row171 g least; have t172 := row172 g least; have t173 := row173 g marg raw least
  have lp : 0≤l := by
    change 0≤(S).w-(sample T).n at a86
    change 0≤(S).w-(sample T).n-(sample T).φ at a87
    dsimp only [l]; split <;> assumption
  have tg (x : R) (xp : 0≤x) :=
    perspective_tangents (T := (S).T) g.vertex.interior.signs.1 g.vertex.interior.signs.2.1 lp kn xp
  have xh := (tg (1/2) (by grind only)).1
  have x1 := tg 1 (by grind only)
  have xt := (tg (3/2) (by grind only)).1
  have x2 := tg 2 (by grind only)
  have x3 := (tg 3 (by grind only)).2
  have x4 := (tg 4 (by grind only)).2
  intro z hz
  rw [forkBillLayout _ _ _ _ _ fr,ms.1,ms.2] at hz
  simp only [forkBills,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh
  all_goals rw [hh]
  · dsimp only [r083]; grind only
  · dsimp only [r084]; grind only
  · dsimp only [r085]; grind only
  · exact a86
  · exact a87
  · exact a124
  · exact a129
  · exact a130
  · exact a131
  · exact t132
  · exact t134
  · exact t135
  · exact a136
  · exact a137
  · exact xh
  · exact x1.1
  · exact xt
  · exact x2.1
  · exact x1.2
  · exact x2.2
  · exact x3
  · exact x4
  · exact t171
  · exact t172
  · exact t173

end Erdos1033.HalfSupportToBands1To8Closure
