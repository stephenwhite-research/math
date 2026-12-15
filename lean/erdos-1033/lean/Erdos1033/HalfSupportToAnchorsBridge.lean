import Erdos1033.HalfSupportToMasterProfileGlue
import Erdos1033.StepKKTToNonLeaf4Bills
import Erdos1033.StepKKTToSelectedExtraBridge
import Erdos1033.WeaklySafeCarrierAndMomentSelection

/-! The finite high-score no-cut endpoint. Collapsing the minimum level preserves
    the high-edge graph. On that representative a single occupied top edge pays
    for its covered mass and opposite neighborhood and satisfies the deficit
    bound. The numerical exclusion then applies without moving prices back. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

noncomputable section
namespace Erdos1033.HalfSupportToAnchorsBridge

open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT
open HalfSupportToMasterProfileGlue MasterGlue
open StepKKTToMasterSelectedBridge (argMin_le le_argMax minDeg maxDeg botAnchor)
open EndToEndBridgeV3 (realY0)

local notation "R" => Real1033

private theorem lin {n : Nat} (μ f g : Fin n → R) (a b : R) :
    mean μ (fun i => a*f i+b*g i) = a*mean μ f+b*mean μ g := by
  unfold mean
  rw [←fsum_scale, ←fsum_scale, ←fsum_add]
  exact fsum_congr fun _ => by grind only

private theorem konst {n : Nat} {μ : Fin n → R} (one : fsum μ=1) (c : R) :
    mean μ (fun _ => c)=c := by
  unfold mean
  rw [fsum_congr (g := fun i => c*μ i) (fun _ => by grind only), fsum_scale, one,
    Semiring.mul_one]

private theorem mono {n : Nat} {μ f g : Fin n → R} (nn : ∀ i, 0≤μ i)
    (h : ∀ i, f i≤g i) : mean μ f≤mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (nn i)

private theorem zero_point {n : Nat} {μ f : Fin n → R} (hp : ∀ i, 0<μ i)
    (nn : ∀ i, 0≤f i) (avg : mean μ f=0) (i : Fin n) : f i=0 := by
  have z := (fsum_eq_zero_iff fun j => OrderedRing.mul_nonneg (Std.le_of_lt (hp j)) (nn j)).mp avg i
  apply Std.le_antisymm _ (nn i)
  exact Std.not_lt.mp fun hi => (Std.ne_of_lt (OrderedRing.mul_pos (hp i) hi)) z.symm

theorem endpoint_identity {F : HalfSupportFace} (ep : Endpoint F.profile) :
    F.β=F.profile.m+2*F.profile.D := by
  have e : F.β-F.profile.m-F.profile.D=F.profile.D := ep.2
  grind only

private theorem filled {F : HalfSupportFace} (ctx : MasterContext F.profile realY0)
    (i : Fin F.m) :
    (price F.μ F.w i < 1-F.profile.star.q → F.W F.bot i=1) ∧
    (1-F.profile.star.q < price F.μ F.w i → F.W F.bot i=0) :=
  ctx.star.filling i trivial

theorem bot_blocked {F : HalfSupportFace} (ctx : MasterContext F.profile realY0)
    (i : Fin F.m) (blocked : ¬Allowed F.W (AdmissibleZero F.μ F.W F.β) F.bot i) :
    1 ≤ price F.μ F.w F.bot + price F.μ F.w i := by
  change 1 ≤ F.profile.star.q+price F.μ F.w i
  apply Std.not_lt.mp; intro lt
  have full := (filled ctx i).1 (by grind only)
  exact blocked (.inl (by rw [full]; exact OrderedRing.zero_lt_one))

/-- This lower bound does not require the chosen minimum cell to maximize price. -/
theorem bot_price_bounds {F : HalfSupportFace} (ctx : MasterContext F.profile realY0) :
    1/2 ≤ F.profile.star.q ∧ F.profile.star.q < 1 := by
  let q := F.profile.star.q
  have hm : degree F.μ F.W F.bot < 1/2 :=
    (StepKKTToMasterSelectedBridge.faceKKT_minDeg_lt_half_lt_maxDeg
      F.hm F.hp F.one F.feas.2.1 F.face F.hs_pos (Std.le_of_eq F.hdens.symm)
      (by have := F.beta_le_masterHi; grind only)).1
  refine ⟨?_, StepKKTToMasterSelectedBridge.faceKKT_price_lt_one F.hp F.face F.bot⟩
  apply Std.not_lt.mp; intro cheap
  change q<1/2 at cheap
  have full : F.W F.bot F.bot=1 := (filled ctx F.bot).1 (show q<1-q by grind only)
  have allFull (i : Fin F.m) : F.W F.bot i=1 := by
    by_cases c : price F.μ F.w i<1-q
    · exact (filled ctx i).1 c
    · have lt : price F.μ F.w F.bot < price F.μ F.w i := show q<_ by grind only
      have twin := (StepKKTToSelectedExtraBridge.strictly_higher_price_is_minDeg_twin
        F.hm F.hp F.feas.2.1 F.face rfl (bot_blocked ctx) lt).2 F.bot
      exact (F.feas.1 F.bot i).trans (twin.trans full)
  change mean F.μ (F.W F.bot)<1/2 at hm
  rw [funext allFull, konst F.one] at hm
  grind only

theorem exterior_price_ceiling {F : HalfSupportFace} (ctx : MasterContext F.profile realY0)
    {i : Fin F.m} (hi : F.profile.m<degree F.μ F.W i) :
    price F.μ F.w i ≤ F.profile.star.q :=
  StepKKTToSelectedExtraBridge.price_le_minDeg_of_deg_gt F.hm F.hp F.feas.2.1 F.face
    rfl (bot_blocked ctx) hi

/-- Every minimum row maximizes the same threshold-weighted row functional:
    equal degree and equal paid row force equality at each strict price. -/
theorem min_row_filling {F : HalfSupportFace} (ctx : MasterContext F.profile realY0)
    {l : Fin F.m} (hl : degree F.μ F.W l=F.profile.m) (j : Fin F.m) :
    (price F.μ F.w j<1-F.profile.star.q → F.W l j=1) ∧
    (1-F.profile.star.q<price F.μ F.w j → F.W l j=0) := by
  let q := F.profile.star.q
  let p := price F.μ F.w
  let δ := fun i => (F.W F.bot i-F.W l i)*(1-q-p i)
  have nn (i) : 0≤δ i := by
    rcases Std.lt_trichotomy (p i) (1-q) with h|h|h
    · have e := (filled ctx i).1 h
      exact OrderedRing.mul_nonneg (by have := (F.feas.2.1 l i).2; grind only)
        (by grind only)
    · dsimp only [δ]; rw [h, show 1-q-(1-q)=0 by grind only, Semiring.mul_zero]
      exact Std.le_refl _
    · have e := (filled ctx i).2 h
      have z := OrderedRing.mul_nonneg (F.feas.2.1 l i).1 (show 0≤p i-(1-q) by grind only)
      dsimp only [δ]; grind only
  let v (k i : Fin F.m) := F.W k i*(1-q-p i)
  have val (k : Fin F.m) : mean F.μ (v k) = F.profile.c-q*degree F.μ F.W k := by
    have eq (i : Fin F.m) : v k i = 1*(F.W k i*(1-p i))+(-q)*F.W k i := by
      dsimp [v]; grind only
    rw [funext eq, lin]
    change 1*rowCost F.μ F.W p k+(-q)*degree F.μ F.W k=_
    have := F.hrows k; change rowCost F.μ F.W p k=F.profile.c at this
    grind only
  have eq (i : Fin F.m) : δ i=1*v F.bot i+(-1)*v l i := by dsimp [δ,v]; grind only
  have avg : mean F.μ δ=0 := by
    rw [funext eq,lin,val,val,hl]; change _+(-1)*(F.profile.c-q*F.profile.m)=0
    have eb : degree F.μ F.W F.bot=F.profile.m := rfl
    grind only
  have z := zero_point F.hp nn avg j
  change (F.W F.bot j-F.W l j)*(1-q-p j)=0 at z
  constructor
  · intro lt
    have h : p j<1-q := lt
    rw [(filled ctx j).1 lt] at z
    apply Std.le_antisymm (F.feas.2.1 l j).2
    apply Std.not_lt.mp; intro nf
    have := OrderedRing.mul_pos (show 0<1-F.W l j by grind only)
      (show 0<1-q-p j by grind only)
    grind only
  · intro lt
    have h : 1-q<p j := lt
    rw [(filled ctx j).2 lt] at z
    apply Std.le_antisymm _ (F.feas.2.1 l j).1
    apply Std.not_lt.mp; intro pos
    have := OrderedRing.mul_pos pos (show 0<p j-(1-q) by grind only)
    grind only

theorem common_neighbor_min {F : HalfSupportFace} (ep : Endpoint F.profile)
    {x y k : Fin F.m} (dx : degree F.μ F.W x=F.profile.D)
    (dy : degree F.μ F.W y=F.profile.D) (xy : 0<F.W x y)
    (xk : 0<F.W x k) (yk : 0<F.W y k) : degree F.μ F.W k=F.profile.m := by
  have cap := F.feas.2.2 (x,y,k) ⟨xy,yk,(F.feas.1 x k) ▸ xk⟩
  have lo : F.profile.m≤degree F.μ F.W k := argMin_le F.hm _ k
  have e := endpoint_identity ep
  change degree F.μ F.W x+degree F.μ F.W y+degree F.μ F.W k≤F.β at cap
  grind only

theorem top_edge_common {F : HalfSupportFace} (ep : Endpoint F.profile)
    {x y : Fin F.m} (dx : degree F.μ F.W x=F.profile.D)
    (dy : degree F.μ F.W y=F.profile.D) (xy : 0<F.W x y) :
    ∃ k, degree F.μ F.W k=F.profile.m ∧ 0<F.W x k ∧ 0<F.W y k := by
  have big : 1/2<F.profile.D :=
    (StepKKTToMasterSelectedBridge.faceKKT_minDeg_lt_half_lt_maxDeg
      F.hm F.hp F.one F.feas.2.1 F.face F.hs_pos (Std.le_of_eq F.hdens.symm)
      (by have := F.beta_le_masterHi; grind only)).2
  apply byContradiction; intro no
  have ub (k) : 1*F.W x k+1*F.W y k≤1 := by
    have nb : ¬(0<F.W x k ∧ 0<F.W y k) :=
      fun ⟨a,b⟩ => no ⟨k,common_neighbor_min ep dx dy xy a b,a,b⟩
    have := (F.feas.2.1 x k).2; have := (F.feas.2.1 y k).2
    by_cases a : 0<F.W x k <;> grind only
  have z := mono (fun i => Std.le_of_lt (F.hp i)) ub
  rw [lin,konst F.one] at z
  change 1*degree F.μ F.W x+1*degree F.μ F.W y≤1 at z
  grind only

/-- The occupied top-edge price bound does not need equal prices on tied minima. -/
theorem top_edge_price {F : HalfSupportFace} (ctx : MasterContext F.profile realY0)
    (ep : Endpoint F.profile) {x y : Fin F.m} (dx : degree F.μ F.W x=F.profile.D)
    (dy : degree F.μ F.W y=F.profile.D) (xy : 0<F.W x y) :
    price F.μ F.w y≤1-F.profile.star.q := by
  obtain ⟨k,hk,_,yk⟩ := top_edge_common ep dx dy xy
  apply Std.not_lt.mp; intro many
  have z := (min_row_filling ctx hk y).2 many
  rw [F.feas.1 y k,z] at yk
  exact Std.lt_irrefl yk

theorem top_anchors_exist {F : HalfSupportFace} (ctx : MasterContext F.profile realY0)
    (ep : Endpoint F.profile) :
    ∃ x y : Fin F.m, degree F.μ F.W x=F.profile.D ∧ degree F.μ F.W y=F.profile.D ∧
      0<F.W x y ∧ ∀ k, F.profile.m<degree F.μ F.W k → F.W x k+F.W y k≤1 := by
  have hq := (bot_price_bounds ctx).1
  exact StepKKTToSelectedExtraBridge.endpoint_occupied_top_edge_of_botPrice_pos
    F.hm F.hp F.feas F.face ep.2 (show 0<F.profile.star.q by grind only)

private theorem mono_on {n : Nat} {ν f g : Fin n → R} (nn : ∀ i, 0≤ν i)
    (h : ∀ i, 0<ν i → f i≤g i) : mean ν f≤mean ν g := by
  apply fsum_mono; intro i
  by_cases pos : 0<ν i
  · exact OrderedRing.mul_le_mul_of_nonneg_left (h i pos) (nn i)
  · rw [Std.le_antisymm (Std.not_lt.mp pos) (nn i),Semiring.zero_mul,Semiring.zero_mul]
    exact Std.le_refl _

private theorem plus {n : Nat} (ν f g : Fin n → R) :
    mean ν (fun i => f i+g i)=mean ν f+mean ν g := by
  simpa only [Semiring.one_mul] using lin ν f g 1 1

private theorem minus {n : Nat} (ν f g : Fin n → R) :
    mean ν (fun i => f i-g i)=mean ν f-mean ν g := by
  have e (i) : f i-g i=1*f i+(-1)*g i := by grind only
  rw [funext e,lin]; grind only

private theorem scale {n : Nat} (ν f : Fin n → R) (a : R) :
    mean ν (fun i => a*f i)=a*mean ν f := by
  unfold mean; rw [←fsum_scale]; exact fsum_congr fun _ => by grind only

private def mask {n : Nat} (P : Fin n → Prop) (f : Fin n → R) (i : Fin n) : R :=
  if P i then f i else 0

private def tops (F : HalfSupportFace) (x i : Fin F.m) : Prop :=
  degree F.μ F.W i=F.profile.D ∧ 0<F.W x i

private def sees (F : HalfSupportFace) (x z : Fin F.m) : Prop :=
  ∃ k, tops F x k ∧ 0<F.W z k

private def vol {n : Nat} (ν : Fin n → R) (P : Fin n → Prop) : R :=
  mean ν (mask P (fun _ => 1))

private theorem cap3 {F : HalfSupportFace} {x y k : Fin F.m}
    (xy : 0<F.W x y) (xk : 0<F.W x k) (yk : 0<F.W y k) :
    degree F.μ F.W x+degree F.μ F.W y+degree F.μ F.W k≤F.β :=
  F.feas.2.2 (x,y,k) ⟨xy,yk,(F.feas.1 x k) ▸ xk⟩

private theorem high_no_shared_top {F : HalfSupportFace} (ep : Endpoint F.profile)
    {z t i : Fin F.m} (hi : F.profile.high z t) (di : degree F.μ F.W i=F.profile.D)
    (zi : 0<F.W z i) : ¬0<F.W t i := by
  intro ti
  have ⟨zt,hgt⟩ := hi
  change F.profile.m+F.profile.D<degree F.μ F.W z+degree F.μ F.W t at hgt
  have := cap3 (F := F) zt zi ti
  have := endpoint_identity ep
  grind only

private theorem split_off {F : HalfSupportFace} (ep : Endpoint F.profile)
    {x y k : Fin F.m} (dx : degree F.μ F.W x=F.profile.D)
    (dy : degree F.μ F.W y=F.profile.D) (xy : 0<F.W x y)
    (out : degree F.μ F.W k≠F.profile.m) : F.W x k+F.W y k≤1 := by
  have nz : 0<F.W x k → ¬0<F.W y k := fun a b => out (common_neighbor_min ep dx dy xy a b)
  have := (F.feas.2.1 x k).2; have := (F.feas.2.1 y k).2
  by_cases a : 0<F.W x k <;> grind only

private theorem end_gap {F : HalfSupportFace} (ep : Endpoint F.profile) :
    F.profile.m<F.profile.D := ep.2 ▸ ep.1

private theorem disjoint_tops {F : HalfSupportFace} (ep : Endpoint F.profile)
    {x y k : Fin F.m} (dx : degree F.μ F.W x=F.profile.D)
    (dy : degree F.μ F.W y=F.profile.D) (xy : 0<F.W x y) (hit : tops F y k) :
    F.W x k=0 := by
  apply Std.le_antisymm _ (F.feas.2.1 x k).1
  apply Std.not_lt.mp; intro pos
  have eq := common_neighbor_min ep dx dy xy pos hit.2
  have := hit.1; have := end_gap ep
  grind only

private theorem chord {C u G a η V : R} (ap : 0≤a) (gp : 0<G) (un : 0≤u)
    (low : 2*u<G) (bill : C≤η-2*a*u) (moment : η*(G-u)≤V) :
    C*G≤V ∨ C*G≤2*V-a*G^2 := by
  by_cases p : C*G≤V
  · exact .inl p
  right; apply Std.not_lt.mp; intro bad
  have e := OrderedRing.mul_pos (show 0<G-2*u by grind only) (show 0<C*G-V by grind only)
  have f := OrderedRing.mul_nonneg un (show 0≤(C+a*G)*G-2*V by grind only)
  have g := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ap un)
    (OrderedRing.mul_nonneg (Std.le_of_lt gp) (by grind only : 0≤G-2*u))
  have b := OrderedRing.mul_le_mul_of_nonneg_right bill (by grind only : 0≤G-u)
  have h := OrderedRing.mul_le_mul_of_nonneg_right
    (show (C+2*a*u)*(G-u)≤V by grind only) (Std.le_of_lt gp)
  grind only

section CutBound
variable {F : HalfSupportFace} {ν : Fin F.m → R} {A a K : R}

private theorem missed_other {x y t : Fin F.m} (ep : Endpoint F.profile)
    (dx : degree F.μ F.W x=F.profile.D) (dy : degree F.μ F.W y=F.profile.D)
    (xy : 0<F.W x y) (hit : tops F x t)
    (nn : ∀ i, 0≤ν i) (off : ∀ i, degree F.μ F.W i=F.profile.m → ν i=0)
    (total : mean ν (fun _ => 1)=2*A+K)
    (row : ∀ i, mean ν (F.W i)=A+a*(F.profile.D-degree F.μ F.W i)) :
    vol ν (tops F y)-K ≤ mean ν (mask (tops F y) (F.W t)) := by
  have m := @mono_on F.m ν
    (fun i => mask (tops F y) (fun _ => 1) i - mask (tops F y) (F.W t) i)
    (fun i => (1-F.W x i)-F.W t i) nn (by
      intro i pi
      by_cases h : tops F y i
      · simp only [mask,h,ite_true,disjoint_tops ep dx dy xy h]; grind only
      · simp only [mask,h,ite_false]
        have out : degree F.μ F.W i≠F.profile.m := fun he => (Std.ne_of_lt pi) (off i he).symm
        have := split_off ep dx hit.1 hit.2 out
        grind only)
  rw [minus,minus,minus,total,row,row,dx,hit.1] at m
  unfold vol; grind only

private theorem shore_row {x z t : Fin F.m} (ep : Endpoint F.profile)
    (dx : degree F.μ F.W x=F.profile.D) (hit : tops F x t) (zt : 0<F.W z t)
    (nn : ∀ i, 0≤ν i) (total : mean ν (fun _ => 1)=2*A+K)
    (row : ∀ i, mean ν (F.W i)=A+a*(F.profile.D-degree F.μ F.W i)) :
    let u := F.profile.D-degree F.μ F.W z
    let E := fun i => degree F.μ F.W i≤F.profile.m+u
    vol ν (tops F x)-K+a*u-mean ν (mask E (F.W t)) ≤ mean ν (mask (tops F x) (F.W z)) := by
  intro u E
  have m := @mono F.m ν
    (fun i => F.W z i+F.W t i-mask (tops F x) (F.W z) i)
    (fun i => 1-mask (tops F x) (fun _ => 1) i+mask E (F.W t) i) nn (by
      intro i
      by_cases c : tops F x i
      · have zero := disjoint_tops ep hit.1 dx (by rw [F.feas.1 t x]; exact hit.2) c
        simp only [mask,c,ite_true,zero]; split <;> grind only
      · simp only [mask,c,ite_false]
        by_cases e : E i
        · rw [ite_eq_left e]; have := (F.feas.2.1 z i).2; grind only
        · rw [ite_eq_right e]
          have dis : 0<F.W z i → ¬0<F.W t i := by
            intro zi ti
            have cap := cap3 (F:=F) zt zi ti
            have := endpoint_identity ep; have := hit.1
            apply e; dsimp only [E,u]; grind only
          have := (F.feas.2.1 z i).2; have := (F.feas.2.1 t i).2
          by_cases p : 0<F.W z i <;> grind only)
  rw [minus,plus,plus,minus,total,row,row,hit.1] at m
  dsimp only [u]; unfold vol; grind only

private theorem shore_bound {x y z z' : Fin F.m} (ep : Endpoint F.profile)
    (dx : degree F.μ F.W x=F.profile.D) (dy : degree F.μ F.W y=F.profile.D)
    (xy : 0<F.W x y) (nn : ∀ i, 0≤ν i) (off : ∀ i, degree F.μ F.W i=F.profile.m → ν i=0)
    (ap : 0≤a) (total : mean ν (fun _ => 1)=2*A+K)
    (row : ∀ i, mean ν (F.W i)=A+a*(F.profile.D-degree F.μ F.W i))
    (hi : F.profile.high z z') (sz : sees F x z) (sz' : sees F x z')
    (order : degree F.μ F.W z' ≤ degree F.μ F.W z) :
    let G := F.profile.D-F.profile.m
    let V := mean ν (fun i => F.profile.D-degree F.μ F.W i)
    let C := vol ν (tops F x)+vol ν (tops F y)-A-3*K
    C*G≤V ∨ C*G≤2*V-a*G^2 := by
  intro G V C
  obtain ⟨t,xt,zt⟩ := sz
  obtain ⟨t',xt',z't'⟩ := sz'
  let u := F.profile.D-degree F.μ F.W z
  let v := F.profile.D-degree F.μ F.W z'
  let E := fun i => degree F.μ F.W i≤F.profile.m+u
  let E' := fun i => degree F.μ F.W i≤F.profile.m+v
  have high := hi.2
  change F.profile.m+F.profile.D<degree F.μ F.W z+degree F.μ F.W z' at high
  have un : 0≤u := by
    have ub : degree F.μ F.W z≤F.profile.D := le_argMax F.hm _ z
    dsimp only [u]; grind only
  have uv : u≤v := by dsimp only [u,v]; grind only
  have uvG : u+v<G := by dsimp only [u,v,G]; grind only
  have b1 := shore_row ep dx xt zt nn total row
  have b2 := shore_row ep dx xt' z't' nn total row
  change vol ν (tops F x)-K+a*u-mean ν (mask E (F.W t)) ≤ _ at b1
  change vol ν (tops F x)-K+a*v-mean ν (mask E' (F.W t')) ≤ _ at b2
  have b3 := missed_other ep dx dy xy xt' nn off total row
  have bl : mean ν (mask E (F.W t)) ≤ vol ν E := mono nn (fun i => by
    by_cases h : E i <;> simp only [mask,h,ite_true,ite_false]
    · exact (F.feas.2.1 t i).2
    · exact Std.le_refl _)
  have br : mean ν (mask E' (F.W t'))+mean ν (mask (tops F y) (F.W t')) ≤ A := by
    rw [←plus]
    have m := @mono F.m ν
      (fun i => mask E' (F.W t') i+mask (tops F y) (F.W t') i) (F.W t') nn (by
        intro i; by_cases h : E' i <;> by_cases k : tops F y i <;>
          simp only [mask,h,k,ite_true,ite_false]
        · have e := k.1; dsimp only [E'] at h; dsimp only [G] at uvG; grind only
        · grind only
        · grind only
        · have := (F.feas.2.1 t' i).1; grind only)
    rw [row,xt'.1] at m; grind only
  have both : mean ν (mask (tops F x) (F.W z))+mean ν (mask (tops F x) (F.W z')) ≤
      vol ν (tops F x) := by
    rw [←plus]; apply mono nn; intro i
    by_cases c : tops F x i <;> simp only [mask,c,ite_true,ite_false]
    · have hnot := high_no_shared_top ep hi c.1
      have := (F.feas.2.1 z i).2; have := (F.feas.2.1 z' i).2
      by_cases p : 0<F.W z i <;> grind only
    · grind only
  have mk : vol ν E*(G-u)≤V := by
    rw [CommSemiring.mul_comm,vol,←scale]
    apply mono nn; intro i
    by_cases h : E i <;> simp only [mask,h,ite_true,ite_false]
    · dsimp only [E] at h; dsimp only [G]; grind only
    · have l : degree F.μ F.W i≤F.profile.D := le_argMax F.hm _ i
      grind only
  apply chord ap (by dsimp only [G]; have := end_gap ep; grind only) un
    (show 2*u<G by grind only) (η:=vol ν E) _ mk
  have := OrderedRing.mul_le_mul_of_nonneg_left uv ap
  dsimp only [C]; grind only

/-- Quantitative no-cut test for a nonnegative deficit measure supported off
    the minimum level. The tail bound uses the whole degree moment, not a cut
    hypothesis or an assumed neighborhood purchase. -/
theorem noCut_deficit_chord {x y : Fin F.m} (no : NoCutEndpoint F.profile)
    (dx : degree F.μ F.W x=F.profile.D) (dy : degree F.μ F.W y=F.profile.D)
    (xy : 0<F.W x y) (nn : ∀ i, 0≤ν i) (off : ∀ i, degree F.μ F.W i=F.profile.m → ν i=0)
    (ap : 0≤a) (total : mean ν (fun _ => 1)=2*A+K)
    (row : ∀ i, mean ν (F.W i)=A+a*(F.profile.D-degree F.μ F.W i)) :
    let G := F.profile.D-F.profile.m
    let V := mean ν (fun i => F.profile.D-degree F.μ F.W i)
    let T := mean ν (fun i => if degree F.μ F.W i=F.profile.D ∧
      (0<F.W x i ∨ 0<F.W y i) then 1 else 0)
    (T-A-3*K)*G≤V ∨ (T-A-3*K)*G≤2*V-a*G^2 := by
  intro G V T
  have ep := no.1
  have yl : 0<F.W y x := (F.feas.1 x y) ▸ xy
  have tv : T=vol ν (tops F x)+vol ν (tops F y) := by
    unfold vol; rw [←plus]; apply congrArg (mean ν); funext i
    have dis (b : tops F y i) : ¬tops F x i := fun c =>
      (Std.ne_of_lt c.2) (disjoint_tops ep dx dy xy b).symm
    change (if _ then _ else _) = _
    by_cases p : tops F x i <;> by_cases q : tops F y i
    · exact (dis q p).elim
    · rw [ite_eq_left ⟨p.1,Or.inl p.2⟩]; simp only [mask,p,q,ite_true,ite_false]; grind only
    · rw [ite_eq_left ⟨q.1,Or.inr q.2⟩]; simp only [mask,p,q,ite_true,ite_false]; grind only
    · rw [ite_eq_right (by rintro ⟨d,l|r⟩; exact p ⟨d,l⟩; exact q ⟨d,r⟩)]
      simp only [mask,p,q,ite_false]; grind only
  rw [tv]
  have estimate (b c : Fin F.m) (db : degree F.μ F.W b=F.profile.D)
      (dc : degree F.μ F.W c=F.profile.D) (bc : 0<F.W b c)
      {i j : Fin F.m} (h : F.profile.high i j) (p : sees F b i) (q : sees F b j) :
      let S := vol ν (tops F b)+vol ν (tops F c)-A-3*K
      S*G≤V ∨ S*G≤2*V-a*G^2 := by
    rcases Std.le_total (a:=degree F.μ F.W j) (b:=degree F.μ F.W i) with ord|ord
    · exact shore_bound ep db dc bc nn off ap total row h p q ord
    · have hs : F.profile.high j i := by
        constructor
        · change 0<F.W j i; rw [F.feas.1 j i]; exact h.1
        · rw [AddCommMonoid.add_comm (F.profile.degree j)]; exact h.2
      exact shore_bound ep db dc bc nn off ap total row hs q p ord
  by_cases cover : ∀ i, sees F x i ∨ sees F y i
  · apply byContradiction; intro bad
    apply no.2
    refine ⟨⟨fun i => decide (sees F x i),trivial⟩,?_⟩
    intro i j h
    change decide (sees F x i)≠decide (sees F x j)
    by_cases p : sees F x i <;> by_cases q : sees F x j <;> simp [p,q]
    · exact bad (estimate x y dx dy xy h p q)
    · have same := estimate y x dy dx yl h ((cover i).resolve_left p) ((cover j).resolve_left q)
      rw [AddCommMonoid.add_comm (vol ν (tops F y))] at same
      exact bad same
  · obtain ⟨i,miss⟩ := Classical.not_forall.mp cover
    have m := @mono F.m ν
      (fun k => F.W i k+(if degree F.μ F.W k=F.profile.D ∧
        (0<F.W x k ∨ 0<F.W y k) then 1 else 0)) (fun _ => 1) nn (by
          intro k; split
          · next h =>
              have n : ¬0<F.W i k := by
                intro pos; apply miss; rcases h with ⟨d,v|v⟩
                · exact .inl ⟨k,⟨d,v⟩,pos⟩
                · exact .inr ⟨k,⟨d,v⟩,pos⟩
              grind only
          · have := (F.feas.2.1 i k).2; grind only)
    rw [plus,total,row] at m
    change A+a*(F.profile.D-degree F.μ F.W i)+T≤2*A+K at m
    have defnn (j : Fin F.m) : 0≤F.profile.D-degree F.μ F.W j := by
      have ub : degree F.μ F.W j≤F.profile.D := le_argMax F.hm _ j; grind only
    have kn := @mono_on F.m ν (fun j => F.W x j+F.W y j) (fun _ => 1) nn (by
      intro j pos; exact split_off ep dx dy xy (fun e => (Std.ne_of_lt pos) (off j e).symm))
    rw [plus,row,row,dx,dy,total] at kn
    have vn : 0≤V := fsum_nonneg fun j => OrderedRing.mul_nonneg (nn j) (defnn j)
    have gn : 0≤G := by dsimp only [G]; have := end_gap ep; grind only
    have := OrderedRing.mul_nonneg ap (defnn i)
    have z := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (show T-A-3*K≤0 by grind only) gn
    rw [tv] at z
    exact .inl (Std.le_trans z vn)

end CutBound

section Reduction
open StepKKTToNonLeaf4Bills WeaklySafeCarrierAndMomentSelection

private theorem baseCore (F : HalfSupportFace) :
    StepKKTCore F.m F.μ F.one F.W F.β (AdmissibleZero F.μ F.W F.β) F.w :=
  ⟨F.hm,F.hp,F.feas,F.face,F.hs_pos,Std.le_of_eq F.hdens.symm,
    by have := F.beta_le_masterHi; grind only⟩

/-- Even a zero entry between two tops cannot be strictly admissible:
    their rows already have an occupied common neighbor. -/
theorem top_pair_not_admissible {F : HalfSupportFace} (ep : Endpoint F.profile)
    {i j : Fin F.m} (di : degree F.μ F.W i=F.profile.D)
    (dj : degree F.μ F.W j=F.profile.D) : ¬AdmissibleZero F.μ F.W F.β i j := by
  intro adm
  have localTest := ((admissible_iff_local F.feas.1 i j).mp adm).2
  have dp : 1/2<F.profile.D := (minDeg_lt_half_lt_maxDeg (baseCore F)).2
  have pt (k : Fin F.m) : F.W i k+F.W j k≤1 := by
    have a := (F.feas.2.1 i k).2; have b := (F.feas.2.1 j k).2
    by_cases h : 0<F.W i k
    · by_cases v : 0<F.W j k
      · have lt := localTest k (.inl h) (.inl v)
        change degree F.μ F.W i+degree F.μ F.W j+degree F.μ F.W k<F.β at lt
        have lo : F.profile.m≤degree F.μ F.W k := argMin_le F.hm _ k
        have e := endpoint_identity ep; grind only
      · grind only
    · grind only
  have z := mono (fun k => Std.le_of_lt (F.hp k)) pt
  rw [plus,konst F.one] at z
  change degree F.μ F.W i+degree F.μ F.W j≤1 at z
  grind only

/-- On the unique-minimum representative all bottom pairs are already allowed
    by the original admissible mask, including pairs tied at the degree cap. -/
theorem unique_bottom_all_allowed {F : HalfSupportFace} (ep : Endpoint F.profile)
    (unique : ∀ i, degree F.μ F.W i=F.profile.m → i=F.bot) (i : Fin F.m) :
    Allowed F.W (AdmissibleZero F.μ F.W F.β) F.bot i := by
  by_cases pos : 0<F.W F.bot i
  · exact .inl pos
  right
  refine (admissible_iff_local F.feas.1 F.bot i).mpr ⟨
    Std.le_antisymm (Std.not_lt.mp pos) (F.feas.2.1 F.bot i).1,?_⟩
  intro j _ ij
  apply Std.not_le.mp; intro bad
  change F.β≤degree F.μ F.W F.bot+degree F.μ F.W i+degree F.μ F.W j at bad
  have ib : degree F.μ F.W i≤F.profile.D := le_argMax F.hm _ i
  have jb : degree F.μ F.W j≤F.profile.D := le_argMax F.hm _ j
  have bot : degree F.μ F.W F.bot=F.profile.m := rfl
  have et := endpoint_identity ep
  have di : degree F.μ F.W i=F.profile.D := by grind only
  have dj : degree F.μ F.W j=F.profile.D := by grind only
  have gap := end_gap ep
  have edge : 0<F.W i j := by
    rcases ij with h|h|⟨a,_⟩|⟨_,b⟩
    · exact h
    · exact (top_pair_not_admissible ep di dj h).elim
    · rw [a,bot] at di; grind only
    · rw [b,bot] at dj; grind only
  obtain ⟨k,dk,ik,_⟩ := top_edge_common ep di dj edge
  rw [unique k dk,F.feas.1 i F.bot] at ik
  exact pos ik

private theorem normalized_core {F : HalfSupportFace} (ep : Endpoint F.profile)
    (unique : ∀ i, degree F.μ F.W i=F.profile.m → i=F.bot) :
    StepExtremalCore F.m F.μ F.one F.W F.β (AdmissibleZero F.μ F.W F.β) F.w := by
  let blk : ∀ i, ¬Allowed F.W (AdmissibleZero F.μ F.W F.β) F.bot i →
      1≤price F.μ F.w F.bot+price F.μ F.w i :=
    fun i no => (no (unique_bottom_all_allowed ep unique i)).elim
  refine ⟨baseCore F,F.stationary,?_,fun i h => congrArg (price F.μ F.w) (unique i h),blk⟩
  intro i
  exact Std.not_lt.mp fun lt => (Std.ne_of_lt lt)
    ((congrArg (price F.μ F.w) (unique i
      (StepKKTToSelectedExtraBridge.strictly_higher_price_is_minDeg_twin
        F.hm F.hp F.feas.2.1 F.face rfl blk lt).1)).symm)

private theorem selected_normalized {F : HalfSupportFace} (no : NoCutEndpoint F.profile)
    (h : StepExtremalCore F.m F.μ F.one F.W F.β (AdmissibleZero F.μ F.W F.β) F.w) :
    Selected F.profile := by
  apply StepKKTToMasterSelectedBridge.faceKKT_to_selected F.hm F.hp F.one F.feas F.face
    F.hs_pos F.hdens F.beta_le_masterHi
  refine ⟨h.botBlockedCheap,F.hrows _,h.priceCeiling,fun _ k hk => (no.2 ⟨k,hk⟩).elim,?_,?_⟩
  · intro interior; exact ((Std.ne_of_lt interior.2) no.1.2).elim
  · intro interior; exact ((Std.ne_of_lt interior.2) no.1.2).elim

/-- Collapsing the minimum level preserves the no-cut obstruction in the
    required direction. Only exterior pairs can have degree sum above `m+D`;
    their entries are unchanged. No price is transported. -/
theorem reduce_to_unique_endpoint {F : HalfSupportFace} (no : NoCutEndpoint F.profile) :
    ∃ G : HalfSupportFace, G.β=F.β ∧ NoCutEndpoint G.profile ∧
      (∀ i, degree G.μ G.W i=G.profile.m → i=G.bot) := by
  let h := F.hm
  let L := nonMinList h F.μ F.W
  let μ' := collapsedMass h F.μ F.W
  let W' := collapsedKernel h F.μ F.W
  have red := minimum_twin_reduction (B:=183/125) F.best F.hp F.hdens (by grind only)
    (by grind only) F.beta_le_masterHi (by have := F.beta_le_masterHi; grind only)
    (admissible_compatible F.μ F.W F.β) F.face F.hs_pos F.hrows
  obtain ⟨_,hp,half,_,unique,best,w,_,face,rows,sp,sl,su,_,_⟩ := red
  obtain ⟨_,_,_,_,zeroD,succD,minD,_,_,_,_⟩ :=
    collapsed_basic_properties h F.hp F.one F.feas.1 F.feas.2.1
  have low : ∃ k, degree μ' W' k≤F.β/3 := by
    obtain ⟨i,hi⟩ := F.hlow
    exact ⟨0,Std.le_trans (Std.le_of_eq zeroD) (Std.le_trans (argMin_le h _ i) hi)⟩
  let G : HalfSupportFace := ⟨_,μ',W',F.β,w,F.hβ_ge,F.hβ_lt,best,hp,half,low,face,
    rows,Std.lt_of_lt_of_le sp sl,su⟩
  have mn : G.profile.m=F.profile.m := minD
  have deg (j : Fin L.length) :
      degree G.μ G.W j.succ=degree F.μ F.W (L.get j) := succD j
  have pre (i : Fin F.m) (o : degree F.μ F.W i≠F.profile.m) : ∃ j : Fin L.length, L.get j=i := by
    have mem : i ∈ L := List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true o⟩
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem mem; exact ⟨⟨j,hj⟩,e⟩
  let back (i : Fin F.m) := if ho : degree F.μ F.W i≠F.profile.m then (pre i ho).choose.succ else 0
  have back_deg (i : Fin F.m) : degree G.μ G.W (back i)=degree F.μ F.W i := by
    by_cases o : degree F.μ F.W i≠F.profile.m
    · simp only [back,dite_eq_left o]; rw [deg,(pre i o).choose_spec]
    · simp only [back,dite_eq_right o]; exact zeroD.trans (Classical.not_not.mp o).symm
  have mx : G.profile.D=F.profile.D := by
    apply Std.le_antisymm
    · have ub (j : Fin (L.length+1)) : degree G.μ G.W j≤F.profile.D := by
        cases j using Fin.cases with
        | zero => rw [zeroD]; exact le_argMax h _ F.bot
        | succ k => rw [deg]; exact le_argMax h _ _
      exact ub G.top
    · have v : degree G.μ G.W (back F.top)≤G.profile.D := le_argMax G.hm _ _
      rw [back_deg] at v; exact v
  have ep : Endpoint G.profile := by
    have e := endpoint_identity no.1
    have gap := end_gap no.1
    change G.profile.m<G.β-G.profile.m-G.profile.D ∧ G.β-G.profile.m-G.profile.D=G.profile.D
    rw [mn,mx]; change _<F.β-_-_ ∧ F.β-_-_=_; grind only
  refine ⟨G,rfl,⟨ep,?_⟩,unique⟩
  rintro ⟨cut,hcut⟩
  apply no.2
  refine ⟨⟨fun i => cut.val (back i),trivial⟩,?_⟩
  intro (i : Fin F.m) (j : Fin F.m) hij
  apply hcut (back i) (back j)
  have oi : degree F.μ F.W i≠F.profile.m := by
    have p : F.profile.m+F.profile.D<degree F.μ F.W i+degree F.μ F.W j := hij.2
    have d : degree F.μ F.W j≤F.profile.D := le_argMax h _ _; grind only
  have oj : degree F.μ F.W j≠F.profile.m := by
    have p : F.profile.m+F.profile.D<degree F.μ F.W i+degree F.μ F.W j := hij.2
    have d : degree F.μ F.W i≤F.profile.D := le_argMax h _ _; grind only
  constructor
  · change 0<G.W (back i) (back j)
    simp only [back,dite_eq_left oi,dite_eq_left oj]
    change 0<F.W (L.get (pre i oi).choose) (L.get (pre j oj).choose)
    rw [(pre i oi).choose_spec,(pre j oj).choose_spec]; exact hij.1
  · change G.profile.m+G.profile.D<degree G.μ G.W (back i)+degree G.μ G.W (back j)
    rw [mn,mx,back_deg i,back_deg j]; exact hij.2

end Reduction

section Payments
open StepKKTToNonLeaf4Bills
set_option maxHeartbeats 300000
variable {F : HalfSupportFace}
local notation "dᵢ" => degree F.μ F.W
local notation "pᵢ" => price F.μ F.w
local notation "D₀" => F.profile.D
local notation "m₀" => F.profile.m
local notation "q₀" => F.profile.star.q
local notation "s₀" => F.profile.s
local notation "c₀" => F.profile.c

private theorem reweight {n : Nat} (μ v f : Fin n → R) :
    mean (fun i => μ i*v i) f=mean μ (fun i => v i*f i) :=
  fsum_congr fun _ => by grind only

private theorem paidrow (i : Fin F.m) : mean F.μ (fun j => pᵢ j*F.W i j)=dᵢ i-c₀ := by
  rw [mean_price_mul_W (baseCore F) i,F.hrows]; rfl

private def covered (x y i : Fin F.m) : R :=
  if dᵢ i=D₀ ∧ (0<F.W x i ∨ 0<F.W y i) then 1 else 0

private theorem cancel_chord {T A K d n v a M : R} (p : 0<d) (m : M=2*A+K)
    (h : (T-A-3*K)*(d*n)≤d*v ∨ (T-A-3*K)*(d*n)≤2*(d*v)-a*(d*n)^2) :
    2*T*n≤(M+5*K)*n+2*v ∨ 2*T*n≤(M+5*K)*n+2*(2*v-a*d*n^2) := by
  subst M
  rcases h with h|h
  · left; apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_pos p (show 0<2*T*n-((2*A+K+5*K)*n+2*v) by grind only)
    grind only
  · right; apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_pos p (show 0<2*T*n-((2*A+K+5*K)*n+2*(2*v-a*d*n^2)) by grind only)
    grind only

private theorem cdf {x y : Fin F.m} (no : NoCutEndpoint F.profile)
    (h : StepExtremalCore F.m F.μ F.one F.W F.β (AdmissibleZero F.μ F.W F.β) F.w)
    (dx : dᵢ x=D₀) (dy : dᵢ y=D₀) (xy : 0<F.W x y) :
    let d := 3/2-F.β
    let r := (D₀-1/2)/d
    let den := 1+3*r
    let a := 1-q₀
    let K := 2*d*(a*r-s₀)
    let v := q₀*r-s₀*den
    let T := mean F.μ (fun i => (q₀-pᵢ i)*covered x y i)
    2*T*den≤(q₀-3*s₀+5*K)*den+2*v ∨
      2*T*den≤(q₀-3*s₀+5*K)*den+2*(2*v-a*d*den^2) := by
  intro d r den a K v T
  let ν := fun i => F.μ i*(q₀-pᵢ i)
  let A := c₀-a*D₀
  have dp : 0<d := by dsimp only [d]; have := F.beta_le_masterHi; grind only
  have dr : d*r=D₀-1/2 := by
    rw [show d*r=((D₀-1/2)/d)*d from CommSemiring.mul_comm _ _,
      Field.div_mul_cancel (Ne.symm (Std.ne_of_lt dp))]
  have et := endpoint_identity no.1
  have gg : D₀-m₀=d*den := by dsimp only [den,d] at *; grind only
  have cn : c₀=1/2-F.β*s₀ := rfl
  have bal : mean F.μ pᵢ=3*s₀ := F.face.balance
  have paid : mean F.μ (fun i => pᵢ i*dᵢ i)=F.β*s₀ := F.face.paid
  have dens : mean F.μ dᵢ=1/2 := F.hdens
  have nn (i) : 0≤ν i := OrderedRing.mul_nonneg (Std.le_of_lt (F.hp i))
    (by have ce : pᵢ i≤q₀ := h.priceCeiling i; grind only)
  have off (i) (hi : dᵢ i=m₀) : ν i=0 := by
    have eq : pᵢ i=q₀ := h.botPriceEq i hi
    dsimp only [ν]; rw [eq]; grind only
  have total : mean ν (fun _ => 1)=q₀-3*s₀ := by
    rw [reweight,show (fun i => (q₀-pᵢ i)*1)=(fun i => q₀-pᵢ i) from funext fun _ => by grind only,
      minus,konst F.one,bal]
  have tot : q₀-3*s₀=2*A+K := by dsimp only [A,K,a,d] at *; grind only
  have row (i) : mean ν (F.W i)=A+a*(D₀-dᵢ i) := by
    rw [reweight,show (fun j => (q₀-pᵢ j)*F.W i j)=(fun j => q₀*F.W i j-pᵢ j*F.W i j)
      from funext fun _ => by grind only,minus,scale,paidrow]
    change q₀*dᵢ i-(dᵢ i-c₀)=_; dsimp only [a,A]; grind only
  have mom : mean ν (fun i => D₀-dᵢ i)=d*v := by
    rw [minus,show mean ν (fun _ => D₀)=D₀*mean ν (fun _ => 1) by
      rw [←scale]; exact congrArg (mean ν) (funext fun _ => (Semiring.mul_one _).symm),total,
      reweight,show (fun i => (q₀-pᵢ i)*dᵢ i)=(fun i => q₀*dᵢ i-pᵢ i*dᵢ i) from
      funext fun _ => by grind only,minus,scale,dens,paid]
    dsimp only [v,den,d] at *; grind only
  have qr := q_ge_half_lt_one h
  have ap : 0≤a := by have hi : q₀<1 := qr.2; dsimp only [a]; grind only
  have line := noCut_deficit_chord no dx dy xy nn off ap (total.trans tot) row
  change (mean ν (covered x y)-A-3*K)*(D₀-m₀)≤_ ∨
    (mean ν (covered x y)-A-3*K)*(D₀-m₀)≤_ at line
  rw [gg,mom,reweight] at line
  change (T-A-3*K)*(d*den)≤d*v ∨ (T-A-3*K)*(d*den)≤2*(d*v)-a*(d*den)^2 at line
  exact cancel_chord dp tot line

private def bottom (i : Fin F.m) : R := if dᵢ i=m₀ then 1 else 0
private def loss (x y i : Fin F.m) : R :=
  if dᵢ i=m₀ then 0 else 1-F.W x i-F.W y i
private def ext (x i : Fin F.m) : R := if dᵢ i=m₀ then 0 else F.W x i

private theorem sorted_slots {n : Nat} (d : Fin n → R) (t : Triple n) :
    ∃ b : Leaf4RawBills.Mark (Fin n), SupportIndexedMarkLawsAndMoments.IsSlotPerm t b ∧
      d b.l≤d b.j ∧ d b.j≤d b.i := by
  let i := t.1; let j := t.2.1; let l := t.2.2
  rcases Std.le_total (a:=d j) (b:=d i) with ji|ij
  · rcases Std.le_total (a:=d l) (b:=d j) with lj|jl
    · exact ⟨⟨.ordinary,i,j,l⟩,.inl ⟨rfl,rfl,rfl⟩,lj,ji⟩
    rcases Std.le_total (a:=d l) (b:=d i) with li|il
    · exact ⟨⟨.ordinary,i,l,j⟩,.inr (.inl ⟨rfl,rfl,rfl⟩),jl,li⟩
    exact ⟨⟨.ordinary,l,i,j⟩,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))),ji,il⟩
  · rcases Std.le_total (a:=d l) (b:=d i) with li|il
    · exact ⟨⟨.ordinary,j,i,l⟩,.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)),li,ij⟩
    rcases Std.le_total (a:=d l) (b:=d j) with lj|jl
    · exact ⟨⟨.ordinary,j,l,i⟩,.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))),il,lj⟩
    exact ⟨⟨.ordinary,l,j,i⟩,.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩)))),ij,jl⟩

private theorem hit_one {x u v : Fin F.m} (ep : Endpoint F.profile)
    (dx : dᵢ x=D₀) (uv : 0<F.W u v) (hi : m₀+D₀<dᵢ u+dᵢ v) :
    F.W x u+F.W x v≤1 := by
  have no (a : 0<F.W x u) (b : 0<F.W x v) : False := by
    have := cap3 (F:=F) a b uv; have := endpoint_identity ep; grind only
  have := (F.feas.2.1 x u).2; have := (F.feas.2.1 x v).2
  by_cases a : 0<F.W x u <;> grind only

private theorem hit_sum {x i j l : Fin F.m} (ep : Endpoint F.profile) (dx : dᵢ x=D₀)
    (ij : 0<F.W i j) (il : 0<F.W i l) (jl : 0<F.W j l)
    (di : dᵢ i<D₀) (dj : dᵢ j<D₀) (dl : dᵢ l<D₀) (tot : dᵢ i+dᵢ j+dᵢ l=F.β) :
    F.W x i+F.W x j+F.W x l≤1 := by
  have et := endpoint_identity ep
  have no {u v : Fin F.m} (edge : 0<F.W u v) (hi : m₀+D₀<dᵢ u+dᵢ v)
      (a : 0<F.W x u) (b : 0<F.W x v) : False := by
    have := cap3 (F:=F) a b edge; grind only
  have n1 := no ij (by grind only); have n2 := no il (by grind only)
  have n3 := no jl (by grind only)
  have := (F.feas.2.1 x i).2; have := (F.feas.2.1 x j).2; have := (F.feas.2.1 x l).2
  by_cases a : 0<F.W x i <;> by_cases b : 0<F.W x j <;> grind only

private theorem charge_bound {k g b X L U z V : R} (k0 : 0≤k) (kg : 0≤k-g)
    (x : X≤U) (l : z≤L) (v : k*b+(2*g-k)+(k-g)*U-k*z≤V) :
    k*b+(2*g-k)+(k-g)*X-k*L≤V := by
  have := OrderedRing.mul_le_mul_of_nonneg_left x kg
  have := OrderedRing.mul_le_mul_of_nonneg_left l k0
  grind only

private theorem sum_cover_one {a b c u v z : R}
    (hi : 1≤a+u) (hb : 0≤b) (hc : 0≤c) (hv : 0≤v) (hz : 0≤z) :
    1+(0+0+0)≤(a+b+c)+(u+v+z) := by grind only

private theorem sum_cover_two {a b c u v z : R}
    (hi : 1≤a+u) (hj : 1≤b+v) (hc : 0≤c) (hz : 0≤z) :
    1+(0+0+1)≤(a+b+c)+(u+v+z) := by grind only

private theorem sum_cover_none {a b c u : R} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hu : 1≤u) :
    1+(0+0+0)≤(a+b+c)+u := by grind only

private theorem scalar_two {k g i j l : R} (a : k+g≤i+j) (b : 0≤l) :
    k*(0+0+1)+(2*g-k)+(k-g)*1-k*0≤i+j+l := by grind only
private theorem scalar_left {k g i j l : R} (a : g≤i) (b : 0≤j) (c : 0≤l) :
    k*(0+0+0)+(2*g-k)+(k-g)*1-k*0≤i+j+l := by grind only
private theorem scalar_right {k g i j l : R} (a : k≤i) (b : 0≤j) (c : 0≤l) :
    k*(0+0+0)+(2*g-k)+(k-g)*2-k*0≤i+j+l := by grind only
private theorem scalar_miss {k g i j l : R} (a : 0≤i) (b : 0≤j) (c : 0≤l) :
    k*(0+0+0)+(2*g-k)+(k-g)*2-k*1≤i+j+l := by grind only
private theorem scalar_none {k g i j l : R} (a : 0≤i) (b : 0≤j) (c : 0≤l) (kg : g≤k) :
    k*(0+0+0)+(2*g-k)+(k-g)*1-k*1≤i+j+l := by grind only
private theorem missed_sum {i j l : R} (a : i≤0) (b : j≤1) (c : l≤1) : i+j+l≤2 := by grind only
private theorem missed_loss {a b j l : R} (x : a≤0) (y : b≤0) (u : 0≤j) (v : 0≤l) :
    1≤(1-a-b)+j+l := by grind only
private theorem ordinary_loss {a b c d e f : R} (x : a+b+c≤1) (y : d+e+f≤1) :
    1≤(1-a-d)+(1-b-e)+(1-c-f) := by grind only

private theorem mark_charges (ep : Endpoint F.profile) {x y : Fin F.m}
    (dx : dᵢ x=D₀) (dy : dᵢ y=D₀) (xy : 0<F.W x y) (f : Fin F.m → R)
    (fnn : ∀ i, 0≤f i) (order : f y≤f x)
    (least : ∀ i j, dᵢ i=D₀ → dᵢ j=D₀ → 0<F.W i j → f x+f y≤f i+f j)
    (t : Triple F.m) (tight : Tight F.μ F.W F.β t) :
    1+slots t bottom≤slots t (covered x y)+slots t (loss x y) ∧
      f x*slots t bottom+(2*f y-f x)+(f x-f y)*slots t (ext x)-f x*slots t (loss x y)
        ≤ slots t f := by
  obtain ⟨b,perm,lj,ji⟩ := sorted_slots dᵢ t
  let i := b.i; let j := b.j; let l := b.l
  have tot : dᵢ i+dᵢ j+dᵢ l=F.β := (perm.total_eq dᵢ).trans tight.2
  obtain ⟨ij,il,jl⟩ := perm.occupied_edges F.feas.1 tight.1
  change 0<F.W i j at ij; change 0<F.W i l at il; change 0<F.W j l at jl
  change dᵢ l≤dᵢ j at lj; change dᵢ j≤dᵢ i at ji
  have rewrite (v : Fin F.m → R) : slots t v=v i+v j+v l := (perm.total_eq v).symm
  simp only [rewrite]
  let C := covered x y; let L := loss x y; let X := ext x
  let b₀ := @bottom F; let k := f x; let g := f y
  change 1+(b₀ i+b₀ j+b₀ l)≤(C i+C j+C l)+(L i+L j+L l) ∧
    k*(b₀ i+b₀ j+b₀ l)+(2*g-k)+(k-g)*(X i+X j+X l)-k*(L i+L j+L l)≤f i+f j+f l
  have top (u) : dᵢ u≤D₀ := le_argMax F.hm _ u
  have bot (u) : m₀≤dᵢ u := argMin_le F.hm _ u
  have gl := end_gap ep; have et := endpoint_identity ep
  have kg : 0≤k := fnn x
  have kg' : 0≤k-g := by change 0≤f x-f y; grind only
  have prices : 0≤f i ∧ 0≤f j ∧ 0≤f l := ⟨fnn i,fnn j,fnn l⟩
  have cn (u) : 0≤C u := by dsimp only [C,covered]; split <;> grind only
  have ln (u) : 0≤L u := by
    dsimp only [L,loss]; split
    · exact Std.le_refl _
    · next ne => have := split_off ep dx dy xy ne; grind only
  have lpos : 0≤L i+L j+L l := by have := ln i; have := ln j; have := ln l; grind only
  have bc {u : Fin F.m} (uout : dᵢ u≠m₀) : b₀ u=0 ∧ X u=F.W x u ∧ L u=1-F.W x u-F.W y u := by
    simp only [b₀,bottom,X,ext,L,loss,uout,ite_false,and_self]
  have ct {u : Fin F.m} (du : dᵢ u=D₀) : 1≤C u+L u := by
    have o : dᵢ u≠m₀ := by grind only
    by_cases hit : 0<F.W x u ∨ 0<F.W y u
    · have e : C u=1 := ite_eq_left ⟨du,hit⟩
      have := ln u; grind only
    · have e : L u=1 := by
        rw [(bc o).2.2]
        have a := (F.feas.2.1 x u).1; have b' := (F.feas.2.1 y u).1; grind only
      have := cn u; grind only
  by_cases bl : dᵢ l=m₀
  · have di : dᵢ i=D₀ := by have := top i; have := top j; grind only
    have dj : dᵢ j=D₀ := by have := top j; grind only
    obtain ⟨bi,xi,_⟩ := bc (u:=i) (by grind only)
    obtain ⟨bj,xj,_⟩ := bc (u:=j) (by grind only)
    have bb : b₀ l=1 := ite_eq_left bl
    have xl : X l=0 := ite_eq_left bl
    have c1 := ct di; have c2 := ct dj; have c3 := cn l; have l3 := ln l
    have sum := hit_one ep dx ij (by grind only)
    have e : k+g≤f i+f j := least i j di dj ij
    rw [bi,bj,bb,xi,xj,xl]
    constructor
    · exact sum_cover_two c1 c2 c3 l3
    · apply charge_bound kg kg' (U:=1) (z:=0) (by simpa only [AddCommMonoid.add_zero] using sum) lpos
      exact scalar_two e (fnn l)
  have oi : dᵢ i≠m₀ := by have := bot l; grind only
  have oj : dᵢ j≠m₀ := by have := bot l; grind only
  obtain ⟨bi,xi,li⟩ := bc oi; obtain ⟨bj,xj,lj'⟩ := bc oj; obtain ⟨bl',xl,ll⟩ := bc bl
  rw [bi,bj,bl']
  have ci := cn i; have cj := cn j; have cl := cn l
  have li0 := ln i; have lj0 := ln j; have ll0 := ln l
  have lo : dᵢ l<D₀ := by have := top i; have := top l; grind only
  have jlo : dᵢ j<D₀ := by have := top i; have := top j; have := bot l; grind only
  by_cases ti : dᵢ i=D₀
  · have cv := ct ti
    constructor
    · exact sum_cover_one cv cj cl lj0 ll0
    have pair (u : Fin F.m) (e : 0<F.W i u) (o : dᵢ u≠m₀) (a : 0<F.W x i) :
        F.W x u=0 := by
      apply Std.le_antisymm _ (F.feas.2.1 x u).1; apply Std.not_lt.mp; intro pos
      exact o (common_neighbor_min ep dx ti a pos e)
    by_cases a : 0<F.W x i
    · have zz := pair j ij oj a; have zz' := pair l il bl a
      have floor : g≤f i := by have := least x i dx ti a; dsimp only [g]; grind only
      have ub := (F.feas.2.1 x i).2
      apply charge_bound kg kg' (U:=1) (z:=0) (by rw [xi,xj,xl,zz,zz']; grind only) lpos
      exact scalar_left floor (fnn j) (fnn l)
    · have ub : X i+X j+X l≤2 := by
        rw [xi,xj,xl]; exact missed_sum (Std.not_lt.mp a) (F.feas.2.1 x j).2 (F.feas.2.1 x l).2
      by_cases a' : 0<F.W y i
      · have floor : k≤f i := by have := least y i dy ti a'; dsimp only [k]; grind only
        apply charge_bound kg kg' ub lpos
        exact scalar_right floor (fnn j) (fnn l)
      · have lossbill : 1≤L i+L j+L l := by
          rw [li]; exact missed_loss (Std.not_lt.mp a) (Std.not_lt.mp a') lj0 ll0
        apply charge_bound kg kg' ub lossbill
        exact scalar_miss (fnn i) (fnn j) (fnn l)
  · have ilow : dᵢ i<D₀ := by have := top i; grind only
    have a1 := hit_sum ep dx ij il jl ilow jlo lo tot
    have a2 := hit_sum ep dy ij il jl ilow jlo lo tot
    have lossbill : 1≤L i+L j+L l := by
      rw [li,lj',ll]; exact ordinary_loss a1 a2
    constructor
    · exact sum_cover_none ci cj cl lossbill
    · apply charge_bound kg kg' (U:=1) (by rw [xi,xj,xl]; exact a1) lossbill
      exact scalar_none (fnn i) (fnn j) (fnn l) order

private theorem lower_atoms {n : Nat} (C : R) (v : Fin n → R) (w : List (R × Triple n))
    (test : ∀ z ∈ w, 0≤z.1 ∧ C≤slots z.2 v) :
    C*totalMarkedMass w≤atoms w (fun t => slots t v) := by
  induction w with
  | nil => change C*0≤0; grind only
  | cons z zs ih =>
    have a := test z List.mem_cons_self
    have b := ih fun u hu => test u (List.mem_cons_of_mem _ hu)
    have := OrderedRing.mul_le_mul_of_nonneg_left a.2 a.1
    change C*(z.1*1+totalMarkedMass zs)≤z.1*slots z.2 v+atoms zs (fun t => slots t v)
    grind only

private theorem charge (C : R) (v : Fin F.m → R)
    (test : ∀ t, Tight F.μ F.W F.β t → C≤slots t v) :
    C*s₀≤mean (fun i => F.μ i*pᵢ i) v := by
  rw [reweight,marginal_test _ F.hp]
  exact lower_atoms C v F.w fun z hz => ⟨(F.face.support z hz).1,test z.2 (F.face.support z hz).2⟩

private theorem cover_test {n : Nat} {t : Triple n} {B C L : Fin n → R}
    (h : 1+slots t B≤slots t C+slots t L) :
    1≤slots t (fun u => C u+L u-B u) := by unfold slots at *; grind only

private theorem opposite_test {n : Nat} {t : Triple n} {B L O f : Fin n → R} {k g : R}
    (h : k*slots t B+(2*g-k)+(k-g)*slots t O-k*slots t L≤slots t f) :
    2*g-k≤slots t (fun u => (f u+k*L u)-(k-g)*O u-k*B u) := by unfold slots at *; grind only

private theorem least_top_pair
    (can : ∃ x y : Fin F.m, dᵢ x=D₀ ∧ dᵢ y=D₀ ∧ 0<F.W x y) (f : Fin F.m → R) :
    ∃ x y : Fin F.m, dᵢ x=D₀ ∧ dᵢ y=D₀ ∧ 0<F.W x y ∧ f y≤f x ∧
      ∀ i j, dᵢ i=D₀ → dᵢ j=D₀ → 0<F.W i j → f x+f y≤f i+f j := by
  let S (i j : Fin F.m) := dᵢ i=D₀ ∧ dᵢ j=D₀ ∧ 0<F.W i j
  obtain ⟨u,v,yes⟩ := can
  let cost i j := if S i j then f i+f j else f u+f v+1
  let near i := StepKKTToMasterSelectedBridge.argMinAux F.m F.hm (cost i)
  let x := StepKKTToMasterSelectedBridge.argMinAux F.m F.hm (fun i => cost i (near i))
  let y := near x
  have least (i j : Fin F.m) : cost x y≤cost i j :=
    Std.le_trans (argMin_le F.hm (fun a => cost a (near a)) i) (argMin_le F.hm (cost i) j)
  have good : S x y := by
    apply byContradiction; intro nogood
    have a := least u v
    simp only [cost,ite_eq_right nogood,ite_eq_left (show S u v from yes)] at a; grind only
  have minPair (i j : Fin F.m) (a : dᵢ i=D₀) (b : dᵢ j=D₀) (c : 0<F.W i j) :
      f x+f y≤f i+f j := by
    have e := least i j; simpa only [cost,ite_eq_left good,ite_eq_left (show S i j from ⟨a,b,c⟩)] using e
  rcases Std.le_total (a:=f y) (b:=f x) with ord|ord
  · exact ⟨x,y,good.1,good.2.1,good.2.2,ord,minPair⟩
  · refine ⟨y,x,good.2.1,good.1,(F.feas.1 x y) ▸ good.2.2,ord,?_⟩
    intro i j a b c; rw [AddCommMonoid.add_comm (f y) (f x)]; exact minPair i j a b c

private theorem purchase_arith {b H Z E M s k g ψ π : R} (bp : 0<b) (en : 0≤E)
    (hn : 0≤H) (eqH : H=b*ψ-E) (eqZ : 2*Z=3*s+E-2*b*k)
    (k1 : k≤1) (g1 : g≤1) (eqψ : ψ=k+g-1)
    (pc : s≤π+H-b) (opp : (2*g-k)*s≤M+k*H-(k-g)*Z-k*b) :
    0≤ψ ∧ ψ≤1 ∧ ψ*(s-E)≤2*M-s-3*E ∧ s*ψ+E≤ψ*π := by
  have buy : E≤b*ψ := by grind only
  have ψn : 0≤ψ := Std.not_lt.mp fun neg => by
    have := OrderedRing.mul_neg_of_pos_of_neg bp neg; grind only
  have bn := Std.le_of_lt bp
  have ψ1 : ψ≤1 := by grind only
  have bk := OrderedRing.mul_le_mul_of_nonneg_left (show ψ≤k by grind only) bn
  have corr := OrderedRing.mul_nonneg (show 0≤1-k by grind only) (show 0≤b*k-E by grind only)
  have cpay := OrderedRing.mul_le_mul_of_nonneg_right pc ψn
  have gain := OrderedRing.mul_le_mul_of_nonneg_right buy (show 0≤1-ψ by grind only)
  have zpay := congrArg (fun u : R => (k-g)*u) eqZ
  refine ⟨ψn,ψ1,?_,?_⟩
  · rw [eqH,eqψ] at opp; rw [eqψ]; grind only
  · rw [eqH] at cpay; grind only

private theorem paid_purchases (ep : Endpoint F.profile)
    (unique : ∀ i, dᵢ i=m₀ → i=F.bot) {x y : Fin F.m}
    (dx : dᵢ x=D₀) (dy : dᵢ y=D₀) (xy : 0<F.W x y)
    (order : F.W F.bot y≤F.W F.bot x)
    (least : ∀ i j, dᵢ i=D₀ → dᵢ j=D₀ → 0<F.W i j →
      F.W F.bot x+F.W F.bot y≤F.W F.bot i+F.W F.bot j)
    (En : 0≤2*(D₀-1/2)-2*(3/2-F.β)*s₀) :
    let ψ := F.W F.bot x+F.W F.bot y-1
    let E := 2*(D₀-1/2)-2*(3/2-F.β)*s₀
    let π := mean F.μ (fun i => pᵢ i*covered x y i)
    0≤ψ ∧ ψ≤1 ∧ ψ*(s₀-E)≤2*(m₀-c₀)-s₀-3*E ∧ s₀*ψ+E≤ψ*π := by
  intro ψ E π
  let f := F.W F.bot; let k := f x; let g := f y
  let ν := fun i => F.μ i*pᵢ i
  let b := mean ν (@bottom F)
  let H := mean ν (loss x y)
  let Z := mean ν (ext x)
  let C := covered x y; let L := loss x y; let O := ext x; let b₀ := @bottom F
  have rows (u) : mean ν (F.W u)=dᵢ u-c₀ := by rw [reweight,paidrow]
  have paidF : mean ν f=m₀-c₀ := rows F.bot
  have total : mean ν (fun _ => 1)=3*s₀ := by
    rw [reweight,show (fun i => pᵢ i*1)=pᵢ from funext fun _ => Semiring.mul_one _]
    exact F.face.balance
  have νn (u) : 0≤ν u := OrderedRing.mul_nonneg (Std.le_of_lt (F.hp u)) (F.face.prices u).1
  have botn (u) : 0≤b₀ u := by dsimp only [b₀,bottom]; split <;> grind only
  have bp : 0<b := by
    apply (fsum_pos_iff fun u => OrderedRing.mul_nonneg (νn u) (botn u)).mpr
    refine ⟨F.bot,?_⟩
    have qb : 1/2≤q₀ := (q_ge_half_lt_one (normalized_core ep unique)).1
    have qq : 0<pᵢ F.bot := show 0<q₀ by grind only
    have bb : b₀ F.bot=1 := ite_eq_left rfl
    rw [bb,Semiring.mul_one]; exact OrderedRing.mul_pos (F.hp _) qq
  have xn (u) : 0≤L u := by
    dsimp only [L,loss]; split
    · exact Std.le_refl _
    · next ne => have := split_off ep dx dy xy ne; grind only
  have hn : 0≤H := fsum_nonneg fun u => OrderedRing.mul_nonneg (νn u) (xn u)
  have extId (a u : Fin F.m) : ext a u=F.W a u-f a*b₀ u := by
    by_cases h : dᵢ u=m₀
    · simp only [ext,b₀,bottom,h,ite_true,Semiring.mul_one]
      rw [unique u h,F.feas.1 a F.bot]; dsimp only [f]; grind only
    · simp only [ext,b₀,bottom,h,ite_false,Semiring.mul_zero]; grind only
  have extRow (a : Fin F.m) : mean ν (ext a)=dᵢ a-c₀-f a*b := by
    rw [funext (extId a),minus,scale,rows]
  have lossId (u : Fin F.m) : L u=(1-b₀ u)-(ext x u+ext y u) := by
    dsimp only [L,loss,b₀,bottom,ext]; split <;> grind only
  have Hval : H=b*ψ-E := by
    change mean ν L=_; rw [funext lossId,minus,minus,plus,total,extRow,extRow,dx,dy]
    have cn : c₀=1/2-F.β*s₀ := rfl
    dsimp only [ψ,E,f]; grind only
  have zval : Z=D₀-c₀-b*k := by rw [show Z=mean ν (ext x) from rfl,extRow,dx]; grind only
  have πval : mean ν C=π := reweight _ _ _
  have ft (t) (ht : Tight F.μ F.W F.β t) := mark_charges ep dx dy xy f
    (fun u => (F.feas.2.1 F.bot u).1) order least t ht
  have pc := charge (F:=F) 1 (fun u => C u+L u-b₀ u) (by
    intro t ht; exact cover_test (ft t ht).1)
  rw [minus,plus,πval] at pc
  change 1*s₀≤π+H-b at pc
  have opp := charge (F:=F) (2*g-k)
    (fun u => (f u+k*L u)-(k-g)*O u-k*b₀ u) (by
      intro t ht; exact opposite_test (ft t ht).2)
  rw [minus,minus,plus,scale,scale,scale,paidF] at opp
  change (2*g-k)*s₀≤((m₀-c₀+k*H)-(k-g)*Z)-k*b at opp
  have cn : c₀=1/2-F.β*s₀ := rfl
  have al : 2*(D₀-c₀-s₀)=s₀+E := by dsimp only [E]; grind only
  exact purchase_arith bp En hn Hval (by rw [zval]; grind only)
    (F.feas.2.1 F.bot x).2 (F.feas.2.1 F.bot y).2 rfl
    (by simpa only [Semiring.one_mul] using pc) opp

/-- On the unique-minimum representative all three quantitative tests are
    purchases on the same minimizing occupied top edge. -/
theorem normalized_cover_data (no : NoCutEndpoint F.profile)
    (unique : ∀ i, dᵢ i=m₀ → i=F.bot) : Nonempty (EndpointCoverData F.profile) := by
  let h := normalized_core no.1 unique
  have et := endpoint_identity no.1
  have qlo : 1/2≤q₀ := (q_ge_half_lt_one h).1
  have can := StepKKTToSelectedExtraBridge.endpoint_occupied_top_edge_of_botPrice_pos
    F.hm F.hp F.feas F.face no.1.2 (show 0<q₀ by grind only)
  obtain ⟨x₀,y₀,dx₀,dy₀,ed₀,_⟩ := can
  obtain ⟨x,y,dx,dy,xy,ord,least⟩ := least_top_pair (F:=F)
    ⟨x₀,y₀,dx₀,dy₀,ed₀⟩ (F.W F.bot)
  let d := 3/2-F.β
  let r := (D₀-1/2)/d
  have dp : 0<d := by dsimp only [d]; have := F.beta_le_masterHi; grind only
  have dr : d*r=D₀-1/2 := by rw [CommSemiring.mul_comm]; exact Field.div_mul_cancel (Ne.symm (Std.ne_of_lt dp))
  have en : 0≤2*(D₀-1/2)-2*d*s₀ := by
    have kp : 2*d*s₀≤(1-q₀)*(F.β-m₀-1) := K_nonneg_of_half h F.hdens
    have ub : 1/2<D₀ := (minDeg_lt_half_lt_maxDeg (baseCore F)).2
    have mn := OrderedRing.mul_nonneg (show 0≤q₀ by grind only) (show 0≤F.β-m₀-1 by grind only)
    grind only
  have buy := paid_purchases no.1 unique dx dy xy ord least en
  have line := cdf no h dx dy xy
  let ψ := F.W F.bot x+F.W F.bot y-1
  let π := mean F.μ (fun i => pᵢ i*covered x y i)
  let lm := mean F.μ (fun i => (q₀-pᵢ i)*covered x y i)
  have e : 2*d*(r-s₀)=2*(D₀-1/2)-2*d*s₀ := by grind only
  change 0≤ψ ∧ ψ≤1 ∧ ψ*(s₀-(2*(D₀-1/2)-2*d*s₀))≤
      2*(m₀-c₀)-s₀-3*(2*(D₀-1/2)-2*d*s₀) ∧ s₀*ψ+(2*(D₀-1/2)-2*d*s₀)≤ψ*π at buy
  refine ⟨⟨x,y,dx,dy,xy,ψ,?_⟩⟩
  change 0≤ψ ∧ ψ≤1 ∧ ψ*(s₀-2*d*(r-s₀))≤2*(m₀-c₀)-s₀-3*(2*d*(r-s₀)) ∧
    s₀*ψ+2*d*(r-s₀)≤ψ*π ∧ _
  rw [e]; exact ⟨buy.1,buy.2.1,buy.2.2.1,buy.2.2.2,line⟩

/-- Exact high no-cut endpoint exclusion. The impossibility is proved on
    its unique-minimum representative, not by moving an unrelated price. -/
theorem no_cut_endpoint_impossible (no : NoCutEndpoint F.profile)
    (band : Closed (145269/100000) F.profile.β (1464/1000)) : False := by
  obtain ⟨G,eq,noG,uniq⟩ := reduce_to_unique_endpoint no
  have bandG : Closed (145269/100000) G.profile.β (1464/1000) := by
    change Closed _ G.β _; rw [eq]; exact band
  let core := normalized_core noG.1 uniq
  obtain ⟨cover⟩ := normalized_cover_data noG uniq
  exact NonStripPart2.noCutFromPayments (selected_normalized noG core) noG.1 bandG
    (stepKKT_anchorPayments core G.hdens noG.1 cover)

/-- `ProfileBridges.anchors` for the supplied half-support face. -/
theorem halfSupport_to_anchors (F : HalfSupportFace) :
    MasterContext F.profile realY0 → NoCutEndpoint F.profile →
      Closed (145269/100000) F.profile.β (1464/1000) → NonStripPart2.AnchorPayments F.profile :=
  fun _ no band => (no_cut_endpoint_impossible no band).elim

end Payments

end Erdos1033.HalfSupportToAnchorsBridge
