import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws
import Erdos1033.StepKKTToMasterSelectedBridge
import Leaf4EmittedToNativeFeasible

/-! Physical Band 0 estimates, not a full exclusion. The vertex measure,
kernel, mark table, and degree levels all belong to the same positive
support. `of_halfSupport` packages the actual covered rows and native boxes;
the unpaid occurrences in `nonfork_unpaid_index` remain a proof obligation. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Erdos1033.HalfSupportToBand0

open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open SupportIndexedMarkLawsAndMoments Leaf4RawBills
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT realY0)

local notation "R" => Real1033
variable {k : Nat} {μ : Fin k → R} {one : fsum μ = 1} {W : Kernel k R}
  {β : R} {v : List (R × Triple k)} {A₀ : Mask k}
local notation "dᵢ" => degree μ W
local notation "πᵢ" => price μ v
local notation "s₀" => totalMarkedMass v
variable (T : EqualRowCostFaceKKT μ one W β A₀ v (1/2-β*totalMarkedMass v))
local notation "k₊" => T.nonempty
local notation "m₀" => minDeg k₊ μ W
local notation "D₀" => maxDeg k₊ μ W
local notation "t₀" => (β-m₀-D₀)
local notation "l₀" => botAnchor k₊ μ W
local notation "q₀" => πᵢ l₀
local notation "X" => faceBotProfile k₊ μ one W β v
local notation "S" => faceState k₊ μ one W β v
local notation "Vμ" => KKTToSection.vertexMoment μ T.pos

private theorem paid (i : Fin k) : (Vμ).val (fun a => πᵢ a*W i a) = dᵢ i-(1/2-β*s₀) := by
  change mean μ _=_
  rw [KKTToSection.paidRow_eq_deg_sub_rowCost,T.equal_row_cost]

/-- It suffices to identify prices on the minimum level: a more expensive
cell would have its entire occupied row underneath the filling anchor row. -/
theorem ceiling_of_bottom (leaf : EndToEndBridgeV2.Leaf4Top X realY0)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) (i : Fin k) : πᵢ i≤q₀ := by
  apply Std.not_lt.mp; intro expensive
  have le (j) : W i j≤W l₀ j := by
    by_cases h : 0<W i j
    · have pair := T.face.signs.occupied i j h
      have fill : πᵢ j<1-q₀ → W l₀ j=1 := (leaf.1.star.filling j trivial).1
      rw [fill (by grind only)]; exact (T.box i j).2
    · exact Std.le_trans (Std.not_lt.mp h) (T.box l₀ j).1
  have eq : dᵢ i=m₀ := Std.le_antisymm ((Vμ).mono le) (argMin_le k₊ dᵢ i)
  exact (Std.ne_of_lt expensive) (sat i eq).symm

private theorem mixed_exists (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀) :
    ∃ z : PosSupp v, hasTop k₊ μ W z.val ∧ hasBot k₊ μ W z.val := by
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have mass := faceKKT_massU_pos_of_noBotOnly k₊ T.pos T.face (by grind only)
    leaf.2.1.bottomOnly (show 0<q₀ by grind only)
  let f (z : Triple k) : R := if hasTop k₊ μ W z ∧ hasBot k₊ μ W z then 1 else 0
  have lift := (posSuppIntegral_lift (fun t => (T.face.table t).1) f).1
  have vp : 0<(posSuppMoment v).val (fun u => f u.val) := by
    change 0<posSuppIntegral v (fun u => f u.val); rw [lift]; exact mass
  apply Classical.byContradiction; intro no
  have z : (fun u : PosSupp v => f u.val) = fun _ => 0 := funext fun u => by
    exact ite_eq_right (fun h => no ⟨u,h⟩)
  rw [z,(posSuppMoment v).constVal,Semiring.zero_mul] at vp; exact Std.lt_irrefl vp

/-- Positive mixed mass produces an occupied pair of the correct degree
levels; the pair is not an LP witness and is not an extra hypothesis. -/
theorem occupied_pair (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀) :
    ∃ h j : Fin k, dᵢ h=D₀ ∧ dᵢ j=t₀ ∧ 0<W h j := by
  obtain ⟨z,top,bot⟩ := mixed_exists T leaf q
  obtain ⟨hit,tight⟩ := posSupp_tight T.face z
  let a := z.val.1; let b := z.val.2.1; let c := z.val.2.2
  change dᵢ a+dᵢ b+dᵢ c=β at tight
  have ab : 0<W a b := hit.1; have bc : 0<W b c := hit.2.1; have ca : 0<W c a := hit.2.2
  have ba : 0<W b a := T.symm b a ▸ ab
  have cb : 0<W c b := T.symm c b ▸ bc
  have ac : 0<W a c := T.symm a c ▸ ca
  change dᵢ a=D₀ ∨ dᵢ b=D₀ ∨ dᵢ c=D₀ at top
  change dᵢ a=m₀ ∨ dᵢ b=m₀ ∨ dᵢ c=m₀ at bot
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have td : t₀<D₀ := leaf.2.1.interior.2
  rcases top with atp|btp|ctp <;> rcases bot with abl|bbl|cbl
  · exfalso; grind only
  · exact ⟨a,c,atp,by grind only,ac⟩
  · exact ⟨a,b,atp,by grind only,ab⟩
  · exact ⟨b,c,btp,by grind only,bc⟩
  · exfalso; grind only
  · exact ⟨b,a,btp,by grind only,ba⟩
  · exact ⟨c,b,ctp,by grind only,cb⟩
  · exact ⟨c,a,ctp,by grind only,ca⟩
  · exfalso; grind only

/-- Each occupied top/bridge pair has exactly this deficit budget. This is
an identity before any estimate on bottom prices or exterior slots. -/
theorem deficit_gap {h j : Fin k} (hd : dᵢ h=D₀) (jd : dᵢ j=t₀) :
    (Vμ).val (fun i => (q₀-πᵢ i)*(1-W h i-W j i)) = MarkedBranch.K S := by
  have form (i) : (q₀-πᵢ i)*(1-W h i-W j i) =
      (q₀-q₀*W h i-q₀*W j i)-(πᵢ i-πᵢ i*W h i-πᵢ i*W j i) := by grind only
  have bal : (Vμ).val πᵢ=3*s₀ := T.face.balance
  have mass : (Vμ).mass=1 := KKTToSection.vertexMoment_mass μ T.pos one
  rw [funext form,(Vμ).sub,(Vμ).sub,(Vμ).sub,(Vμ).sub,(Vμ).sub,(Vμ).constVal,mass,
    (Vμ).scale,(Vμ).scale,paid T,paid T,bal]
  change q₀*1-q₀*dᵢ h-q₀*dᵢ j-(3*s₀-(dᵢ h-(1/2-β*s₀))-(dᵢ j-(1/2-β*s₀)))=_
  rw [hd,jd]
  dsimp only [MarkedBranch.K,State.A,faceState,MarkedToLP.state,faceBotProfile,
    MasterGlue.Profile.t,anchorStar]; grind only

private theorem off_pair {h j i : Fin k} (hd : dᵢ h=D₀) (jd : dᵢ j=t₀)
    (edge : 0<W h j) (out : m₀<dᵢ i) : W h i+W j i≤1 :=
  (KKTToSection.unconditional_exterior_disjoint μ W β T.symm T.box T.cap edge
    (by grind only)).2

private theorem gap_nn (leaf : EndToEndBridgeV2.Leaf4Top X realY0)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) {h j : Fin k} (hd : dᵢ h=D₀) (jd : dᵢ j=t₀)
    (edge : 0<W h j) (i : Fin k) : 0≤(q₀-πᵢ i)*(1-W h i-W j i) := by
  by_cases b : dᵢ i=m₀
  · rw [sat i b]; grind only
  · have mn : m₀≤dᵢ i := argMin_le k₊ dᵢ i
    have dis := off_pair T hd jd edge (i:=i) (by grind only)
    exact OrderedRing.mul_nonneg (by have := ceiling_of_bottom T leaf sat i; grind only) (by grind only)

/-- The two physical anchor bills. The paid overlap needs no saturation;
the deficit vanishes on the bottom when prices there equal the anchor. -/
theorem anchor_payments (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) : 0≤MarkedBranch.K S ∧ (S).e≤(S).b := by
  obtain ⟨h,j,hd,jd,edge⟩ := occupied_pair T leaf q
  have nn := (Vμ).nonneg (gap_nn T leaf sat hd jd edge)
  rw [deficit_gap T hd jd] at nn
  refine ⟨nn,?_⟩
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have bot := faceKKT_bottomPaid_eq_massU_add_massR k₊ T.pos T.face (by grind only)
  have zero : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  rw [zero,Semiring.add_zero] at bot
  have bal : (Vμ).val πᵢ=3*s₀ := T.face.balance
  have pt (i : Fin k) : (πᵢ i*W h i+πᵢ i*W j i)-πᵢ i ≤
      if dᵢ i=m₀ then πᵢ i else 0 := by
    have pn := (T.face.prices i).1
    by_cases b : dᵢ i=m₀
    · rw [ite_eq_left b]
      have := OrderedRing.mul_le_mul_of_nonneg_left (T.box h i).2 pn
      have := OrderedRing.mul_le_mul_of_nonneg_left (T.box j i).2 pn
      grind only
    · rw [ite_eq_right b]
      have mn : m₀≤dᵢ i := argMin_le k₊ dᵢ i
      have := OrderedRing.mul_le_mul_of_nonneg_left (off_pair T hd jd edge (i:=i) (by grind only)) pn
      grind only
  have pay := (Vμ).mono pt
  rw [(Vμ).sub,(Vμ).add,paid T,paid T,bal,hd,jd] at pay
  change _≤mean μ _ at pay
  rw [bot] at pay
  dsimp only [State.e,faceState,MarkedToLP.state,faceBotProfile,MasterGlue.Profile.t]; grind only

/-- The first seven primitive coordinates have no auxiliary choices. -/
structure StateBox (p : State R) : Prop where
  score : 361227/10000000≤p.d ∧ p.d≤394/10000
  mass : 23/1000≤p.s ∧ p.s≤1666667/10000000
  price : 1/2≤p.q ∧ p.q≤94/100
  gap : 161/100000≤p.g ∧ p.g≤185001/1000000
  top : 805/1000000≤p.x ∧ p.x≤92501/1000000
  mixed : 161/100000≤p.b ∧ p.b≤1666667/10000000
  neither : 13/100000≤p.w ∧ p.w≤167/100000

def Slopes (p : State R) : Prop := (3/500)*p.s≤p.w ∧ p.w≤(1/100)*p.s

private theorem physical_arithmetic (p : State R) (inter : p.Interior) (wedge : Slopes p)
    (score : 361227/10000000≤p.d ∧ p.d≤394/10000)
    (sm : 23/1000≤p.s ∧ p.s≤1/6) (gn : 0≤p.g) (wn : 0≤p.w) (Qn : 0≤p.Q)
    (K : 0≤MarkedBranch.K p) (pay : p.e≤p.b) (top : p.α≤p.a) :
    StateBox p ∧ (p.w≤p.s/2 ∧ (7/100)*p.s≤p.g ∧ p.g≤(111/100)*p.s ∧
      (7/200)*p.s≤p.x ∧ p.x≤(111/200)*p.s ∧ (7/100)*p.s≤p.b ∧ 0≤p.e) := by
  have ss : 0<p.s := by have := sm.1; grind only
  have ds := OrderedRing.mul_le_mul_of_nonneg_right
    (show (35/1000:R)≤p.d by have := score.1; grind only) (Std.le_of_lt ss)
  have du := OrderedRing.mul_le_mul_of_nonneg_right score.2 (Std.le_of_lt ss)
  have half := OrderedRing.mul_le_mul_of_nonneg_right
    (show p.A≤1/2 by have := inter.half; dsimp only [State.A]; grind only) gn
  have dt := inter.signs.2.2.2.2.1
  have eq := p.identities.2.2
  have dl : 4*p.d*p.s≤p.g := by dsimp only [MarkedBranch.K] at K; grind only
  have xu : p.x≤(111/200)*p.s := by dsimp only [State.a] at top; grind only
  have gu : p.g≤(111/100)*p.s := by grind only
  have qu : p.q≤94/100 := by
    apply Std.not_lt.mp; intro hg
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (show p.A≤6/100 by dsimp only [State.A]; grind only) gn
    dsimp only [MarkedBranch.K] at K; grind only
  have bs : p.b≤p.s := by dsimp only [State.Q] at Qn; grind only
  have el : 2*p.d*p.s≤p.e := by dsimp only [State.e]; grind only
  have bl : (7/100)*p.s≤p.b := by grind only
  have gh : (7/100)*p.s≤p.g := by grind only
  have xl : (7/200)*p.s≤p.x := by grind only
  obtain ⟨lo,hi⟩ := wedge
  exact ⟨⟨score,⟨sm.1,by have := sm.2; grind only⟩,⟨inter.half,qu⟩,
    ⟨by have := sm.1; grind only,by have := sm.2; grind only⟩,
    ⟨by have := sm.1; grind only,by have := sm.2; grind only⟩,
    ⟨by have := sm.1; grind only,by have := sm.2; grind only⟩,
    ⟨by have := sm.1; grind only,by have := sm.2; grind only⟩⟩,
    by grind only,gh,gu,xl,xu,bl,by grind only⟩

open MarkedBranch MainStripBandAssembler
open MarkedBranch.Formula

/-- Literal prefix of the Band 0 emitter; unlike the upper bands it has
both closed slope faces. -/
def base14 (p : State R) : List (Nat × R) :=
  [(1,r001 p.w (3/500) p.s),(2,r002 (1/100) p.s p.w),(3,r003 p.s p.w),
   (4,r004 p.g p.s),(5,r005 p.s p.g),(6,r006 p.x p.s),(7,r007 p.s p.x),
   (8,r008 p.b p.s),(9,r009 p.Q),(10,r010 (MarkedBranch.K p)),(11,r011 p.e),
   (12,r012 p.k),(13,r013 p.F),(14,r014 p.M)]

set_option maxRecDepth 8192 in
theorem emitted_take14 (p : State R) (y : Inputs R) (o : MiddleOrder) (r : MainRole) :
    (emitted p .b0 o r y).take 14=base14 p := by
  cases r <;> cases o <;> rfl

theorem state_and_prefix (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) :
    StateBox S ∧ (S).α≤(S).a ∧ (S).e≤(S).b ∧
      ∀ o r (y : Inputs R) z, z∈(emitted S .b0 o r y).take 14 → 0≤z.2 := by
  let p := S
  obtain ⟨yb,md,td,mb,sm,co,qb,bm,wm⟩ := faceState_coords k₊ μ one W β v
  have coords : p.Interior := ⟨Std.le_of_lt q,ExtremalPriceCeilingAndBottomLaws.price_lt_one T _,
    by rw [mb,td]; exact leaf.2.1.interior.1,by rw [td,md]; exact leaf.2.1.interior.2⟩
  have feas : FeasibleStep k μ β W := ⟨T.symm,T.box,T.cap⟩
  have small : β<3/2 := Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  have opp := faceKKT_opposite_unconditional k₊ T.pos one feas T.face T.mass_pos T.density_ge small
  have gn : 0≤p.g := Std.le_of_lt opp
  have top := (faceKKT_topCount_bound k₊ T.pos one feas T.face T.mass_pos T.density_ge small
    leaf.2.1.interior.2).1
  rw [T.equal_row_cost] at top
  obtain ⟨_,Qn,_,wn,parts⟩ := faceKKT_mass_partition k₊ T.face
  have zr : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  have al : p.α≤p.a := by
    change p.D-p.c-p.s≤p.s-p.w
    rw [md,co,sm,wm]; grind only
  have Qp : 0≤p.Q := by
    change 0≤p.s-p.w-p.b
    rw [sm,wm,bm]; grind only
  have ax := anchor_payments T leaf q sat
  have box := MarkedToLP.selectedScoreMassBox leaf.1 leaf.2.1 leaf.2.2 (Std.le_of_lt Real1033.decimal_enclosure.2)
  obtain ⟨bx,wl,gl,gu,xl,xu,bl,el⟩ := physical_arithmetic p coords wedge box.1
    ⟨box.2.1,leaf.2.1.size.2⟩ gn wn Qp ax.1 ax.2 al
  refine ⟨bx,al,ax.2,?_⟩
  intro o r y z hz; rw [emitted_take14] at hz
  have lo := wedge.1; have hi := wedge.2
  have pos := coords.signs
  simp only [base14,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  all_goals
    dsimp only [r001,r002,r003,r004,r005,r006,r007,r008,r009,r010,r011,r012,r013,r014]
    change _≤_ ; grind only

private def bit (p : Prop) : R := if p then 1 else 0

def topPart (f : Fin k → R) (i : Fin k) : R := if dᵢ i=D₀ then f i else 0

private theorem mixed_val :
    (posSuppMoment v).val (fun u => bit (hasTop k₊ μ W u.val ∧ hasBot k₊ μ W u.val))=(S).b := by
  refine (posSuppIntegral_lift (fun t => (T.face.table t).1)
    (fun z => bit (hasTop k₊ μ W z ∧ hasBot k₊ μ W z))).1.trans ?_
  change _=massU k₊ μ W v; unfold massU
  apply congrArg (tripleIntegral (weightAt v)); funext u
  by_cases a : hasTop k₊ μ W u ∧ hasBot k₊ μ W u <;> simp only [bit,a,ite_false]

private theorem wing_val :
    (posSuppMoment v).val (fun u => bit (hasTop k₊ μ W u.val ∧ ¬hasBot k₊ μ W u.val))=massQ k₊ μ W v := by
  refine (posSuppIntegral_lift (fun t => (T.face.table t).1)
    (fun z => bit (hasTop k₊ μ W z ∧ ¬hasBot k₊ μ W z))).1.trans ?_
  unfold massQ; apply congrArg (tripleIntegral (weightAt v)); funext u
  by_cases a : hasTop k₊ μ W u ∧ ¬hasBot k₊ μ W u <;> simp only [bit,a,ite_false]

private theorem slots_paid (f : Fin k → R) :
    (posSuppMoment v).val (fun u => slots u.val f)=(Vμ).val (fun i => πᵢ i*f i) := by
  change _=mean μ _
  rw [marginal_test μ T.pos]
  exact (posSuppIntegral_lift (fun t => (T.face.table t).1) (fun u => slots u f)).2

private theorem bounds_from_leaf (leaf : EndToEndBridgeV2.Leaf4Top X realY0) :
    1<D₀+t₀ ∧ ∀ h i, dᵢ h=D₀ → t₀<dᵢ i → W h i=0 := by
  have small : β<3/2 := Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  have feas : FeasibleStep k μ β W := ⟨T.symm,T.box,T.cap⟩
  have cmp := faceKKT_opposite_unconditional k₊ T.pos one feas T.face T.mass_pos T.density_ge small
  exact ⟨by grind only,fun _ i hd hi =>
    highMiss_at_any_maxDeg k₊ T.pos one feas hd (by grind only) i hi⟩

private theorem top_paid (leaf : EndToEndBridgeV2.Leaf4Top X realY0) :
    (Vμ).val (topPart T πᵢ)=(S).a := by
  let ν := posSuppMoment v
  let f (i : Fin k) := bit (dᵢ i=D₀)
  let b (u : PosSupp v) := bit (hasTop k₊ μ W u.val ∧ hasBot k₊ μ W u.val)
  let a (u : PosSupp v) := bit (hasTop k₊ μ W u.val ∧ ¬hasBot k₊ μ W u.val)
  have td : t₀<D₀ := leaf.2.1.interior.2
  have count (u : PosSupp v) : slots u.val f=b u+a u := by
    let i := u.val.1; let j := u.val.2.1; let l := u.val.2.2
    have tight : dᵢ i+dᵢ j+dᵢ l=β := (posSupp_tight T.face u).2
    have ml (x : Fin k) : m₀≤dᵢ x := argMin_le k₊ dᵢ x
    have mi := ml i; have mj := ml j; have mz := ml l
    change (bit (dᵢ i=D₀)+bit (dᵢ j=D₀)+bit (dᵢ l=D₀)) = _
    have e : hasTop k₊ μ W u.val ↔ dᵢ i=D₀ ∨ dᵢ j=D₀ ∨ dᵢ l=D₀ := Iff.rfl
    by_cases h : dᵢ i=D₀ <;> by_cases k' : dᵢ j=D₀ <;> by_cases l' : dᵢ l=D₀ <;>
      by_cases bot : hasBot k₊ μ W u.val <;> simp [b,a,bit,e,h,k',l',bot] <;> grind only
  have equiv (i) : topPart T πᵢ i=πᵢ i*f i := by
    dsimp only [topPart,f,bit]; split <;> grind only
  rw [funext equiv,← slots_paid T,funext count,ν.add]
  have M : ν.val b=massU k₊ μ W v := mixed_val T
  have Q : ν.val a=massQ k₊ μ W v := wing_val T
  rw [M,Q]
  have parts := (faceKKT_mass_partition k₊ T.face).2.2.2.2
  have zr : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  change _=s₀-massW k₊ μ W v; grind only

private theorem neither_top_count {h : Fin k} (hd : dᵢ h=D₀) (u : PosSupp v)
    (nt : ¬hasTop k₊ μ W u.val) : slots u.val (W h)≤1 := by
  let i := u.val.1; let j := u.val.2.1; let l := u.val.2.2
  obtain ⟨occ,e⟩ := posSupp_tight T.face u
  change dᵢ i+dᵢ j+dᵢ l=β at e
  change ¬(dᵢ i=D₀ ∨ dᵢ j=D₀ ∨ dᵢ l=D₀) at nt
  have splitPair (a b c : Fin k) (edge : 0<W a b) (eq : dᵢ a+dᵢ b+dᵢ c=β) (ne : dᵢ c≠D₀) :
      W h a=0 ∨ W h b=0 := by
    by_cases x : 0<W h a
    · apply Or.inr; apply Std.le_antisymm _ (T.box h b).1
      apply Std.not_lt.mp; intro y
      have cap := T.cap (h,a,b) ⟨x,edge,T.symm h b ▸ y⟩
      change dᵢ h+dᵢ a+dᵢ b≤β at cap
      have upper : dᵢ c≤D₀ := le_argMax k₊ dᵢ c
      exact ne (by grind only)
    · exact .inl (Std.le_antisymm (Std.not_lt.mp x) (T.box h a).1)
  have ab := splitPair i j l occ.1 e (by grind only)
  have bc := splitPair j l i occ.2.1 (by grind only) (by grind only)
  have ca := splitPair l i j occ.2.2 (by grind only) (by grind only)
  have := (T.box h i).2; have := (T.box h j).2; have := (T.box h l).2
  change W h i+W h j+W h l≤1; grind only

/-- Every maximum, even a zero-price maximum not used by a marked atom,
is cheap on the actual strict seam `Q < α+b`. The proof uses the paid
row at this maximum; it does not replace the strict seam by `Q < α`. -/
theorem cheap_on_top (leaf : EndToEndBridgeV2.Leaf4Top X realY0)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) (cheap : (S).Q<(S).α+(S).b)
    {h : Fin k} (hd : dᵢ h=D₀) : πᵢ h≤(S).A := by
  apply Std.not_lt.mp; intro bad
  have expensive : 1-q₀<πᵢ h := bad
  have bmiss (l) (bot : dᵢ l=m₀) : W h l=0 := by
    apply Std.le_antisymm _ (T.box h l).1; apply Std.not_lt.mp; intro hit
    have ob := T.face.signs.occupied h l hit; rw [sat l bot] at ob; grind only
  obtain ⟨over,high⟩ := bounds_from_leaf T leaf
  have td : t₀<D₀ := leaf.2.1.interior.2
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have tmiss (j) (mid : dᵢ j=t₀) : W h j=0 := by
    apply Std.le_antisymm _ (T.box h j).1; apply Std.not_lt.mp; intro edge
    have all (i) : W h i+W j i≤1 := by
      by_cases bot : dᵢ i=m₀
      · rw [bmiss i bot]; have := (T.box j i).2; grind only
      · have ge : m₀≤dᵢ i := argMin_le k₊ dᵢ i
        exact off_pair T hd mid edge (by grind only)
    have z := (Vμ).mono all
    rw [(Vμ).add,(Vμ).constVal,KKTToSection.vertexMoment_mass μ T.pos one] at z
    change dᵢ h+dᵢ j≤1*1 at z; grind only
  have vanish (i) (deg : dᵢ i=D₀ ∨ dᵢ i=m₀ ∨ dᵢ i=t₀) : W h i=0 := by
    rcases deg with e|e|e
    · exact high h i hd (by grind only)
    · exact bmiss i e
    · exact tmiss i e
  let ν := posSuppMoment v
  let mix (u : PosSupp v) := bit (hasTop k₊ μ W u.val ∧ hasBot k₊ μ W u.val)
  let wing (u : PosSupp v) := bit (hasTop k₊ μ W u.val ∧ ¬hasBot k₊ μ W u.val)
  have count (u : PosSupp v) : slots u.val (W h)≤1-mix u+wing u := by
    let i := u.val.1; let j := u.val.2.1; let l := u.val.2.2
    by_cases top : hasTop k₊ μ W u.val
    · by_cases bot : hasBot k₊ μ W u.val
      · simp only [mix,wing,bit,top,bot,and_self,not_true_eq_false,and_false,ite_false,ite_true]
        have eq : dᵢ i+dᵢ j+dᵢ l=β := (posSupp_tight T.face u).2
        change dᵢ i=D₀ ∨ dᵢ j=D₀ ∨ dᵢ l=D₀ at top
        change dᵢ i=m₀ ∨ dᵢ j=m₀ ∨ dᵢ l=m₀ at bot
        have vi := vanish i (by grind only); have vj := vanish j (by grind only)
        have vl := vanish l (by grind only)
        change W h i+W h j+W h l≤_; grind only
      · simp only [mix,wing,bit,top,bot,not_false_eq_true,and_self,and_false,ite_true,ite_false]
        change dᵢ i=D₀ ∨ dᵢ j=D₀ ∨ dᵢ l=D₀ at top
        change W h i+W h j+W h l≤_
        have := (T.box h i).2; have := (T.box h j).2; have := (T.box h l).2
        rcases top with z|z|z <;> have := vanish _ (.inl z) <;> grind only
    · have h := neither_top_count T hd u top
      simp only [mix,wing,bit,top,false_and,ite_false]; grind only
  have bill := ν.mono count
  rw [ν.add,ν.sub,slots_paid T,paid T,hd] at bill
  have sm : ν.val (fun _ => 1)=s₀ := posSuppIntegral_one T.face
  have vm : ν.val mix=massU k₊ μ W v := mixed_val T
  have vq : ν.val wing=massQ k₊ μ W v := wing_val T
  rw [sm,vm,vq] at bill
  have parts := (faceKKT_mass_partition k₊ T.face).2.2.2.2
  have zr : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  obtain ⟨_,md,_,_,_,co,_,_,_⟩ := faceState_coords k₊ μ one W β v
  change s₀-massW k₊ μ W v-massU k₊ μ W v < (S).D-(S).c-s₀+massU k₊ μ W v at cheap
  rw [md,co] at cheap; grind only

/-- Actual deficit on all maximum-degree vertices, not only on positive-price
maxima or slots of the multiplier table. -/
def topDeficit : R := (Vμ).val (topPart T (fun i => q₀-πᵢ i))

theorem top_reserve (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (halfPrice : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) (cheap : (S).Q<(S).α+(S).b) :
    MarkedBranch.H₀ S≤topDeficit T := by
  have pt (i) : (S).T*topPart T πᵢ i≤(S).A*topPart T (fun u => q₀-πᵢ u) i := by
    by_cases h : dᵢ i=D₀
    · have lo := cheap_on_top T leaf sat cheap h
      have qr : 0≤q₀ := by grind only
      have mul := OrderedRing.mul_le_mul_of_nonneg_left lo qr
      simp only [topPart,h,ite_true]
      change q₀*πᵢ i≤q₀*(1-q₀) at mul
      change (2*q₀-1)*πᵢ i≤(1-q₀)*(q₀-πᵢ i); grind only
    · simp only [topPart,h,ite_false,Semiring.mul_zero]; exact Std.le_refl _
  have le := (Vμ).mono pt
  rw [(Vμ).scale,(Vμ).scale,top_paid T leaf] at le
  have ap : 0<(S).A := by
    have a := ExtremalPriceCeilingAndBottomLaws.price_lt_one T l₀
    change 0<1-q₀; grind only
  have cancel : MarkedBranch.H₀ S*(S).A=(S).T*(S).a := by
    unfold MarkedBranch.H₀; rw [Field.div_eq_mul_inv,Semiring.mul_assoc,
      Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt ap)),Semiring.mul_one]
  apply Std.not_lt.mp; intro fail
  have := OrderedRing.mul_lt_mul_of_pos_right fail ap
  change _≤(S).A*topDeficit T at le; grind only

private theorem deficit_total : (Vμ).val (fun i => q₀-πᵢ i)=(S).N := by
  rw [(Vμ).sub,(Vμ).constVal,KKTToSection.vertexMoment_mass μ T.pos one]
  change _-mean μ πᵢ=q₀-3*s₀; rw [T.face.balance]; grind only

private theorem deficit_row (i : Fin k) :
    (Vμ).val (fun u => (q₀-πᵢ u)*W i u)=(S).c-(S).A*dᵢ i := by
  rw [show (fun u => (q₀-πᵢ u)*W i u)=(fun u => q₀*W i u-πᵢ u*W i u) from
    funext fun _ => by grind only,(Vμ).sub,(Vμ).scale,paid T]
  have c := (faceState_coords k₊ μ one W β v).2.2.2.2.2.1
  rw [c]; change q₀*dᵢ i-(dᵢ i-(1/2-β*s₀))=(1/2-β*s₀)-(1-q₀)*dᵢ i; grind only

def IsBridge (j : Fin k) : Prop := dᵢ j=t₀ ∧ ∃ h, dᵢ h=D₀ ∧ 0<W h j

/-- Every exterior neighbor of every bridge pays the actual `floorH`. This
uses the unrestricted row equation at that neighbor, including non-tops. -/
theorem bridge_neighbor_floor (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) (cheap : (S).Q<(S).α+(S).b)
    {j x : Fin k} (br : IsBridge T j) (out : m₀<dᵢ x) (hit : 0<W j x) :
    MarkedBranch.floorH S≤(S).A*dᵢ x := by
  obtain ⟨mid,h,hd,edge⟩ := br
  let l (i : Fin k) := q₀-πᵢ i
  have lm (i) : 0≤l i := by have := ceiling_of_bottom T leaf sat i; dsimp only [l]; grind only
  have td : t₀<D₀ := leaf.2.1.interior.2
  have pt (i) : topPart T l i ≤ (l i-l i*W x i)+l i*(1-W h i-W j i) := by
    by_cases top : dᵢ i=D₀
    · have h0 := (bounds_from_leaf T leaf).2 h i hd (by grind only)
      have disj : W x i+W j i≤1 := by
        by_cases xi : 0<W x i
        · by_cases ji : 0<W j i
          · have cap := T.cap (j,x,i) ⟨hit,xi,T.symm j i ▸ ji⟩
            change dᵢ j+dᵢ x+dᵢ i≤β at cap; exfalso; grind only
          · have := (T.box x i).2; grind only
        · have := (T.box j i).2; grind only
      have pay := OrderedRing.mul_le_mul_of_nonneg_left disj (lm i)
      rw [h0]; simp only [topPart,top,ite_true]; grind only
    · have ex := gap_nn T leaf sat hd mid edge i
      change 0≤l i*(1-W h i-W j i) at ex
      have := OrderedRing.mul_le_mul_of_nonneg_left (T.box x i).2 (lm i)
      simp only [topPart,top,ite_false]; grind only
  have p := (Vμ).mono pt
  rw [(Vμ).add,(Vμ).sub] at p
  change topDeficit T≤(Vμ).val (fun i => q₀-πᵢ i)-(Vμ).val (fun i => (q₀-πᵢ i)*W x i)+
    (Vμ).val (fun i => (q₀-πᵢ i)*(1-W h i-W j i)) at p
  rw [deficit_total T,deficit_row T,deficit_gap T hd mid] at p
  have reserve := top_reserve T leaf q sat cheap
  dsimp only [MarkedBranch.floorH]; grind only

/-- On the strict once side an actual bridge cannot see both ends of any
occupied exterior pair. Thus this covers flat as well as nonflat marks. -/
theorem once_no_two (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) (cheap : (S).Q<(S).α+(S).b)
    (once : (S).A*((S).D+(S).m)<2*MarkedBranch.floorH S)
    {j x y : Fin k} (br : IsBridge T j) (ex : m₀<dᵢ x) (ey : m₀<dᵢ y)
    (xy : 0<W x y) : ¬(0<W j x ∧ 0<W j y) := by
  rintro ⟨jx,jy⟩
  have fx := bridge_neighbor_floor T leaf q sat cheap br ex jx
  have fy := bridge_neighbor_floor T leaf q sat cheap br ey jy
  have cap := T.cap (j,x,y) ⟨jx,xy,T.symm j y ▸ jy⟩
  change dᵢ j+dᵢ x+dᵢ y≤β at cap
  have mid := br.1
  have bounds := faceState_coords k₊ μ one W β v
  have mn : (S).m=m₀ := bounds.2.2.2.1
  have mx : (S).D=D₀ := bounds.2.1
  have limit : dᵢ x+dᵢ y≤(S).D+(S).m := by rw [mn,mx]; grind only
  have nn : 0≤(S).A := by
    have up := ExtremalPriceCeilingAndBottomLaws.price_lt_one T l₀
    change 0≤1-q₀; grind only
  have := OrderedRing.mul_le_mul_of_nonneg_left limit nn
  grind only

/-- On the strict reserve side the bridge set is independent, not merely
disjoint from the top. Two adjacent bridges cannot share a top neighbor;
their two top/bridge gaps would have to pay the whole top reserve. -/
theorem bridge_independent (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) (cheap : (S).Q<(S).α+(S).b)
    (large : 2*(S).A*MarkedBranch.K S<(S).T*(S).a)
    {j u : Fin k} (bj : IsBridge T j) (bu : IsBridge T u) : W j u=0 := by
  apply Std.le_antisymm _ (T.box j u).1
  apply Std.not_lt.mp; intro ju
  obtain ⟨jd,h,hd,hj⟩ := bj
  obtain ⟨ud,g,gd,gu⟩ := bu
  let l (i : Fin k) := q₀-πᵢ i
  let γ (a b i : Fin k) := l i*(1-W a i-W b i)
  have pair (i) : topPart T l i≤γ h j i+γ g u i := by
    by_cases top : dᵢ i=D₀
    · have td : t₀<D₀ := leaf.2.1.interior.2
      have mt : m₀<t₀ := leaf.2.1.interior.1
      have wh := (bounds_from_leaf T leaf).2 h i hd (by grind only)
      have wg := (bounds_from_leaf T leaf).2 g i gd (by grind only)
      have no : W j i+W u i≤1 := by
        by_cases ji : 0<W j i
        · by_cases ui : 0<W u i
          · have cap := T.cap (j,u,i) ⟨ju,ui,T.symm j i ▸ ji⟩
            change dᵢ j+dᵢ u+dᵢ i≤β at cap; exfalso; grind only
          · have := (T.box j i).2; grind only
        · have := (T.box u i).2; grind only
      have ln : 0≤l i := by have := ceiling_of_bottom T leaf sat i; dsimp only [l]; grind only
      have := OrderedRing.mul_le_mul_of_nonneg_left no ln
      simp only [topPart,top,ite_true,γ,wh,wg]; grind only
    · have a : 0≤γ h j i := gap_nn T leaf sat hd jd hj i
      have b : 0≤γ g u i := gap_nn T leaf sat gd ud gu i
      simp only [topPart,top,ite_false]; grind only
  have le := (Vμ).mono pair
  rw [(Vμ).add] at le
  change topDeficit T≤(Vμ).val (fun i => (q₀-πᵢ i)*(1-W h i-W j i))+
    (Vμ).val (fun i => (q₀-πᵢ i)*(1-W g i-W u i)) at le
  rw [deficit_gap T hd jd,deficit_gap T gd ud] at le
  have res := top_reserve T leaf q sat cheap
  have ap : 0<(S).A := by
    have := ExtremalPriceCeilingAndBottomLaws.price_lt_one T l₀; change 0<1-q₀; grind only
  have mul := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans res le) (Std.le_of_lt ap)
  have cancel : MarkedBranch.H₀ S*(S).A=(S).T*(S).a := by
    unfold MarkedBranch.H₀; rw [Field.div_eq_mul_inv,Semiring.mul_assoc,
      Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt ap)),Semiring.mul_one]
  rw [cancel] at mul; grind only

private theorem density_payments (leaf : EndToEndBridgeV2.Leaf4Top X realY0)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) :
    0≤(S).N ∧ 0≤(S).Z ∧ 0≤(S).V ∧ 0≤(S).V₀ := by
  let l (i : Fin k) := q₀-πᵢ i
  let h := topAnchor k₊ μ W
  have hn : dᵢ h=D₀ := rfl
  have nn (i) : 0≤l i := by have := ceiling_of_bottom T leaf sat i; dsimp only [l]; grind only
  have all := (Vμ).nonneg nn
  change 0≤(Vμ).val (fun i => q₀-πᵢ i) at all; rw [deficit_total T] at all
  obtain ⟨_,md,td,_,_,_,_,_,_⟩ := faceState_coords k₊ μ one W β v
  have z : (Vμ).val (fun i => l i*W h i)=(S).Z := by
    change (Vμ).val (fun i => (q₀-πᵢ i)*W h i)=(S).c-(S).A*(S).D
    rw [deficit_row T,md,hn]
  have zn := (Vμ).nonneg (fun i => OrderedRing.mul_nonneg (nn i) (T.box h i).1)
  rw [z] at zn
  have sigma := ExtremalPriceCeilingAndBottomLaws.equalRowCost_value T
  have density' : (Vμ).val dᵢ=1/2 := by change density μ W=1/2; grind only
  have paid' : (Vμ).val (fun i => πᵢ i*dᵢ i)=β*s₀ := T.face.paid
  let raw (i : Fin k) := l i*(D₀-dᵢ i)
  have eq (i) : raw i=D₀*l i-(q₀*dᵢ i-πᵢ i*dᵢ i) := by dsimp only [raw,l]; grind only
  have value : (Vμ).val raw=(S).V₀ := by
    rw [funext eq,(Vμ).sub,(Vμ).sub,(Vμ).scale,(Vμ).scale,density',paid']
    change D₀*(Vμ).val (fun i => q₀-πᵢ i)-(q₀*(1/2)-β*s₀)=_
    rw [deficit_total T]
    dsimp only [State.V₀,State.N,faceState,MarkedToLP.state,faceBotProfile,anchorStar]; grind only
  have vr := (Vμ).nonneg (f:=raw) (fun i => OrderedRing.mul_nonneg (nn i)
    (by have mx : dᵢ i≤D₀ := le_argMax k₊ dᵢ i; grind only))
  rw [value] at vr
  have tk : (S).k=D₀-t₀ := by unfold State.k; rw [md,td]
  have hi := (bounds_from_leaf T leaf).2
  have order : t₀<D₀ := leaf.2.1.interior.2
  have point (i) : (S).k*(l i*W h i)≤raw i := by
    by_cases large : t₀<dᵢ i
    · rw [hi h i hn large]; have upper : dᵢ i≤D₀ := le_argMax k₊ dᵢ i
      have := OrderedRing.mul_nonneg (nn i) (show 0≤D₀-dᵢ i by grind only)
      dsimp only [raw]; grind only
    · have u := OrderedRing.mul_le_mul_of_nonneg_left (T.box h i).2
        (show 0≤D₀-t₀ by grind only)
      have cmp : (D₀-t₀)*W h i≤D₀-dᵢ i := by grind only
      have := OrderedRing.mul_le_mul_of_nonneg_left cmp (nn i)
      rw [tk]; dsimp only [raw]; grind only
  have v' := (Vμ).mono point
  rw [(Vμ).scale,z,value] at v'
  exact ⟨all,zn,by dsimp only [State.V]; grind only,vr⟩

def base21 (p : State R) (o : MiddleOrder) : List (Nat × R) :=
  base14 p ++ [(15,r015 p.N),(16,r016 p.Z),(17,r017 p.V),(18,r018 p.V₀),
    (19,r019 o.toBool p.t p.β),(20,r020 p.a p.α),(21,r021 p.b p.e)]

set_option maxRecDepth 8192 in
theorem emitted_take21 (p : State R) (y : Inputs R) (o : MiddleOrder) (r : MainRole) :
    (emitted p .b0 o r y).take 21=base21 p o := by
  cases r <;> cases o <;> rfl

theorem first21 (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀)
    (o : MiddleOrder) (r : MainRole) (y : Inputs R) (order : StrictOrder S o) :
    ∀ z∈(emitted S .b0 o r y).take 21, 0≤z.2 := by
  obtain ⟨_,al,ev,prior⟩ := state_and_prefix T leaf q wedge sat
  obtain ⟨N,Z,V,V₀⟩ := density_payments T leaf sat
  have middle : 0≤r019 o.toBool (S).t (S).β := by
    cases o <;> dsimp only [StrictOrder] at order <;> dsimp only [r019,MiddleOrder.toBool] <;> grind only
  intro z hz; rw [emitted_take21] at hz
  rcases List.mem_append.mp hz with a|b
  · apply prior o r y z; rw [emitted_take14]; exact a
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with e|e|e|e|e|e|e <;> rw [e]
    all_goals dsimp only [r015,r016,r017,r018,r020,r021]; grind only

private theorem bottom_mass (leaf : EndToEndBridgeV2.Leaf4Top X realY0) :
    (Vμ).val (fun i => if dᵢ i=m₀ then πᵢ i else 0)=(S).b := by
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have eq := faceKKT_bottomPaid_eq_massU_add_massR k₊ T.pos T.face (by grind only)
  have zr : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  rw [zr,Semiring.add_zero] at eq; exact eq

/-- The ordinary cheap-price integral, including the zero-price vertices,
is determined by the single filling bottom and its paid row. -/
theorem gamma_value (leaf : EndToEndBridgeV2.Leaf4Top X realY0) :
    (Vμ).val (fun i => Leaf4RawBills.pos ((S).A-πᵢ i))=(S).Γ := by
  have point (i) : Leaf4RawBills.pos ((S).A-πᵢ i)=(S).A*W l₀ i-πᵢ i*W l₀ i := by
    have fill : (πᵢ i<(S).A → W l₀ i=1) ∧ ((S).A<πᵢ i → W l₀ i=0) :=
      leaf.1.star.filling i trivial
    by_cases c : πᵢ i<(S).A
    · rw [fill.1 c]; unfold Leaf4RawBills.pos; split <;> grind only
    · by_cases p : (S).A<πᵢ i
      · rw [fill.2 p]; unfold Leaf4RawBills.pos; split <;> grind only
      · have eq : πᵢ i=(S).A := by grind only
        rw [eq]; unfold Leaf4RawBills.pos; split <;> grind only
  rw [funext point,(Vμ).sub,(Vμ).scale,paid T]
  obtain ⟨_,_,_,md,_,ce,qe,_,_⟩ := faceState_coords k₊ μ one W β v
  change (1-q₀)*m₀-(m₀-(1/2-β*s₀))=(S).c-(S).q*(S).m
  rw [md,ce,qe]; grind only

theorem cheap_moment_bills (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) :
    0≤(S).Γ ∧ (S).Γ≤(S).A*(1-3*(S).s/(S).q) ∧ 0≤(S).E ∧
      (S).A*(1/2-(S).m)-(S).s*((S).β-3*(S).m)≤(S).M*(S).Γ := by
  let a := (S).A
  let l (i : Fin k) := Leaf4RawBills.pos (a-πᵢ i)
  let up (i : Fin k) := (πᵢ i-a)+l i
  let bot (i : Fin k) := if dᵢ i=m₀ then πᵢ i else 0
  have ap : 0≤a := by
    have := ExtremalPriceCeilingAndBottomLaws.price_lt_one T l₀; change 0≤1-q₀; grind only
  have qa : a<q₀ := by change 1-q₀<q₀; grind only
  have qi := Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt (show 0<q₀ by grind only)))
  have inv := Field.IsOrdered.inv_pos_iff.mpr (show 0<q₀ by grind only)
  have mass := KKTToSection.vertexMoment_mass μ T.pos one
  have bal : (Vμ).val πᵢ=3*s₀ := T.face.balance
  have gv : (Vμ).val l=(S).Γ := gamma_value T leaf
  have ln (i) : 0≤l i := by dsimp only [l,Leaf4RawBills.pos]; split <;> grind only
  have N := (Vμ).nonneg ln; rw [gv] at N
  have chord (i) : q₀*l i≤a*(q₀-πᵢ i) := by
    have lo := (T.face.prices i).1
    have hi := ceiling_of_bottom T leaf sat i
    have prod := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt qa) lo
    have rem := OrderedRing.mul_nonneg ap (show 0≤q₀-πᵢ i by grind only)
    dsimp only [l,Leaf4RawBills.pos]; split <;> grind only
  have ch := (Vμ).mono chord
  rw [(Vμ).scale,(Vμ).scale,(Vμ).sub,(Vμ).constVal,mass,bal,gv] at ch
  have chw := OrderedRing.mul_le_mul_of_nonneg_right ch (Std.le_of_lt inv)
  have upper : (S).Γ≤a*(1-3*s₀/q₀) := by
    rw [Field.div_eq_mul_inv (3*s₀) q₀]
    have left : q₀*(S).Γ*q₀⁻¹=(S).Γ := by
      rw [CommSemiring.mul_comm q₀ (S).Γ,Semiring.mul_assoc,qi,Semiring.mul_one]
    have right : a*(q₀*1-3*s₀)*q₀⁻¹=a*(1-3*s₀*q₀⁻¹) := calc
      _ = a*(q₀*q₀⁻¹-3*s₀*q₀⁻¹) := by grind only
      _ = _ := by rw [qi]
    rw [left,right] at chw; exact chw
  have tp : (S).T=q₀-a := by change 2*q₀-1=q₀-(1-q₀); grind only
  have cancel : (S).T/q₀*q₀=(S).T := by
    rw [Field.div_eq_mul_inv (S).T q₀,Semiring.mul_assoc,
      Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt (show 0<q₀ by grind only))),Semiring.mul_one]
  have bp (i) : ((S).T/q₀)*bot i≤up i := by
    by_cases b : dᵢ i=m₀
    · have eq := sat i b
      dsimp only [bot,up]
      rw [ite_eq_left b,eq,cancel,tp]
      have := ln i; grind only
    · simp only [bot,b,ite_false,Semiring.mul_zero,up]
      dsimp only [l,Leaf4RawBills.pos]; split <;> grind only
  have bottom : (Vμ).val bot=(S).b := bottom_mass T leaf
  have eb := (Vμ).mono bp
  change (Vμ).val (fun i => (S).T/q₀*bot i)≤(Vμ).val (fun i => (πᵢ i-a)+l i) at eb
  rw [(Vμ).add,(Vμ).sub,(Vμ).constVal,mass,bal,gv,(Vμ).scale,bottom] at eb
  have qp : (S).q=q₀ := rfl
  have sp : (S).s=s₀ := rfl
  have eb' : 0≤(S).E := by
    change 0≤3*s₀-a+(S).Γ-(S).T*((S).b/q₀)
    rw [Field.div_eq_mul_inv] at *; grind only
  obtain ⟨yb,md,_,mb,_,_,_,_,_⟩ := faceState_coords k₊ μ one W β v
  have M : (S).M=D₀-m₀ := by unfold State.M; rw [md,mb]
  have pt (i) : (a*dᵢ i-πᵢ i*dᵢ i)-(m₀*a-m₀*πᵢ i)≤(S).M*l i := by
    have dn : m₀≤dᵢ i := argMin_le k₊ dᵢ i
    have du : dᵢ i≤D₀ := le_argMax k₊ dᵢ i
    have c := OrderedRing.mul_le_mul_of_nonneg_right (show dᵢ i-m₀≤(S).M by rw [M]; grind only) (ln i)
    by_cases low : 0≤a-πᵢ i
    · have lv : l i=a-πᵢ i := ite_eq_left low
      rw [lv] at c ⊢; grind only
    · have lv : l i=0 := ite_eq_right low
      have := OrderedRing.mul_nonneg (show 0≤dᵢ i-m₀ by grind only) (show 0≤πᵢ i-a by grind only)
      rw [lv]; grind only
  have mom := (Vμ).mono pt
  have sigma := ExtremalPriceCeilingAndBottomLaws.equalRowCost_value T
  have density' : (Vμ).val dᵢ=1/2 := by change density μ W=1/2; grind only
  have paid' : (Vμ).val (fun i => πᵢ i*dᵢ i)=β*s₀ := T.face.paid
  rw [(Vμ).sub,(Vμ).sub,(Vμ).sub,(Vμ).scale a dᵢ,(Vμ).constVal (m₀*a),mass,
    (Vμ).scale m₀ πᵢ,bal,density',paid',(Vμ).scale (S).M l,gv] at mom
  refine ⟨N,upper,eb',?_⟩
  rw [mb,yb,sp]; change a*(1/2-m₀)-s₀*(β-3*m₀)≤_; grind only

def base25 (p : State R) (o : MiddleOrder) : List (Nat × R) :=
  base21 p o ++ [(22,r022 p.Γ),(23,r023 p.A p.s p.q p.Γ),(24,r024 p.E),
    (25,r025 p.M p.Γ p.A (1/2) p.m p.s p.β)]

set_option maxRecDepth 8192 in
theorem emitted_take25 (p : State R) (m : Inputs R) (o : MiddleOrder) (r : MainRole) :
    (emitted p .b0 o r m).take 25=base25 p o := by cases r <;> cases o <;> rfl

theorem first25 (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀)
    (o : MiddleOrder) (r : MainRole) (m : Inputs R) (order : StrictOrder S o) :
    ∀ z∈(emitted S .b0 o r m).take 25, 0≤z.2 := by
  have early := first21 T leaf q wedge sat o r m order
  obtain ⟨a,b,c,d⟩ := cheap_moment_bills T leaf q sat
  intro z hz; rw [emitted_take25] at hz
  rcases List.mem_append.mp hz with l | right
  · apply early z; rw [emitted_take21]; exact l
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at right
    rcases right with e|e|e|e <;> rw [e]
    all_goals dsimp only [r022,r023,r024,r025]; grind only

def bottomSpoke (i : Fin k) : R :=
  (Vμ).val (fun u => if dᵢ u=m₀ then πᵢ u*W i u else 0)/(S).b

private theorem spoke_num (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀) (i : Fin k) :
    (Vμ).val (fun u => if dᵢ u=m₀ then πᵢ u*W i u else 0)=(S).b*bottomSpoke T i := by
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have bp : 0<(S).b := faceKKT_massU_pos_of_noBotOnly k₊ T.pos T.face (by grind only)
    leaf.2.1.bottomOnly (show 0<q₀ by grind only)
  unfold bottomSpoke
  rw [CommSemiring.mul_comm (S).b,Field.div_mul_cancel (Ne.symm (Std.ne_of_lt bp))]

theorem mixed_spoke_payment (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    {h j : Fin k} (hd : dᵢ h=D₀) (jd : dᵢ j=t₀) (hj : 0<W h j) :
    (S).e≤(S).b*(bottomSpoke T h+bottomSpoke T j-1) := by
  let B (i x : Fin k) := if dᵢ x=m₀ then πᵢ x*W i x else 0
  let L (x : Fin k) := if dᵢ x=m₀ then πᵢ x else 0
  have point (x) : (πᵢ x*W h x+πᵢ x*W j x)-πᵢ x≤B h x+B j x-L x := by
    by_cases bot : dᵢ x=m₀
    · simp only [B,L,bot,ite_true]; exact Std.le_refl _
    · have mn : m₀≤dᵢ x := argMin_le k₊ dᵢ x
      have disj := off_pair T hd jd hj (i:=x) (by grind only)
      have := OrderedRing.mul_le_mul_of_nonneg_left disj (T.face.prices x).1
      simp only [B,L,bot,ite_false]; grind only
  have cmp := (Vμ).mono point
  have bal : (Vμ).val πᵢ=3*s₀ := T.face.balance
  have bot : (Vμ).val L=(S).b := bottom_mass T leaf
  have bh : (Vμ).val (B h)=(S).b*bottomSpoke T h := spoke_num T leaf q h
  have bj : (Vμ).val (B j)=(S).b*bottomSpoke T j := spoke_num T leaf q j
  rw [(Vμ).sub,(Vμ).sub,(Vμ).add,(Vμ).add,paid T,paid T,bal,hd,jd,bh,bj,bot] at cmp
  dsimp only [State.e,faceState,MarkedToLP.state,faceBotProfile,MasterGlue.Profile.t] at *; grind only

theorem top_spoke_payment (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    {h : Fin k} (hd : dᵢ h=D₀) : (S).α-(S).Q≤(S).b*bottomSpoke T h := by
  let f (i : Fin k) := if dᵢ i=m₀ then 0 else W h i
  let wing (u : PosSupp v) := bit (hasTop k₊ μ W u.val ∧ ¬hasBot k₊ μ W u.val)
  let ν := posSuppMoment v
  have td : t₀<D₀ := leaf.2.1.interior.2
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have ub (i) : f i≤W h i := by dsimp only [f]; split; exact (T.box h i).1; exact Std.le_refl _
  have unit (i) : f i≤1 := Std.le_trans (ub i) (T.box h i).2
  have top0 (i) (eq : dᵢ i=D₀) : f i=0 := by
    have t := (bounds_from_leaf T leaf).2 h i hd (by grind only)
    dsimp only [f]; split <;> grind only
  have bot0 (i) (eq : dᵢ i=m₀) : f i=0 := ite_eq_left eq
  have count (u : PosSupp v) : slots u.val f≤1+wing u := by
    let i := u.val.1; let j := u.val.2.1; let l := u.val.2.2
    by_cases t : hasTop k₊ μ W u.val
    · have vi := unit i; have vj := unit j; have vl := unit l
      have zi := top0 i; have zj := top0 j; have zl := top0 l
      have bi := bot0 i; have bj := bot0 j; have bl := bot0 l
      by_cases b : hasBot k₊ μ W u.val
      · simp only [wing,bit,t,b,not_true_eq_false,and_false,ite_false]
        change dᵢ i=D₀ ∨ dᵢ j=D₀ ∨ dᵢ l=D₀ at t
        change dᵢ i=m₀ ∨ dᵢ j=m₀ ∨ dᵢ l=m₀ at b
        change f i+f j+f l≤_; grind only
      · simp only [wing,bit,t,b,not_false_eq_true,and_self,ite_true]
        change dᵢ i=D₀ ∨ dᵢ j=D₀ ∨ dᵢ l=D₀ at t
        change f i+f j+f l≤_; grind only
    · have nt := neither_top_count T hd u t
      have i' := ub i; have j' := ub j; have l' := ub l
      change W h i+W h j+W h l≤1 at nt
      simp only [wing,bit,t,false_and,ite_false]
      change f i+f j+f l≤_; grind only
  have bill := ν.mono count
  have sm : ν.val (fun _ => 1)=s₀ := posSuppIntegral_one T.face
  have Qp : ν.val wing=massQ k₊ μ W v := wing_val T
  rw [ν.add,slots_paid T,sm,Qp] at bill
  let b (i : Fin k) := if dᵢ i=m₀ then πᵢ i*W h i else 0
  have decomp (i) : πᵢ i*W h i=b i+πᵢ i*f i := by dsimp only [b,f]; split <;> grind only
  have pay := paid T h
  have bv : (Vμ).val b=(S).b*bottomSpoke T h := spoke_num T leaf q h
  rw [funext decomp,(Vμ).add,bv,hd] at pay
  have parts := (faceKKT_mass_partition k₊ T.face).2.2.2.2
  have zr : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  obtain ⟨_,md,_,_,_,ce,_,_,_⟩ := faceState_coords k₊ μ one W β v
  change ((S).D-(S).c-s₀)-(s₀-massW k₊ μ W v-massU k₊ μ W v)≤_
  rw [md,ce]; grind only

private theorem spoke_box (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀) (i : Fin k) :
    0≤bottomSpoke T i ∧ bottomSpoke T i≤1 := by
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have bp : 0<(S).b := faceKKT_massU_pos_of_noBotOnly k₊ T.pos T.face (by grind only)
    leaf.2.1.bottomOnly (show 0<q₀ by grind only)
  have inv := Field.IsOrdered.inv_pos_iff.mpr bp
  let f (u : Fin k) : R := if dᵢ u=m₀ then πᵢ u*W i u else 0
  have n := (Vμ).nonneg (f:=f) (fun u => by
    dsimp only [f]; split
    · exact OrderedRing.mul_nonneg (T.face.prices u).1 (T.box i u).1
    · exact Std.le_refl _)
  have m := (Vμ).mono (f:=f) (g:=fun u => if dᵢ u=m₀ then πᵢ u else 0) (fun u => by
    dsimp only [f]; split
    · have := OrderedRing.mul_le_mul_of_nonneg_left (T.box i u).2 (T.face.prices u).1; grind only
    · exact Std.le_refl _)
  rw [bottom_mass T leaf] at m
  change 0≤(Vμ).val f/(S).b ∧ (Vμ).val f/(S).b≤1
  rw [Field.div_eq_mul_inv]
  have up := OrderedRing.mul_le_mul_of_nonneg_right m (Std.le_of_lt inv)
  rw [Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt bp))] at up
  exact ⟨OrderedRing.mul_nonneg n (Std.le_of_lt inv),up⟩

private def small (x y : R) : R := if x≤y then x else y
private theorem small_spec (x y : R) : small x y≤x ∧ small x y≤y ∧ (small x y=x ∨ small x y=y) := by
  dsimp only [small]; split <;> grind only

def wingSpread : R :=
  (posSuppMoment v).val fun u =>
    if hasTop k₊ μ W u.val ∧ ¬hasBot k₊ μ W u.val then
      t₀+m₀-2*small (dᵢ u.val.1) (small (dᵢ u.val.2.1) (dᵢ u.val.2.2)) else 0

theorem spread_bounds (leaf : EndToEndBridgeV2.Leaf4Top X realY0) :
    0≤wingSpread T ∧ wingSpread T≤(S).F*(S).Q := by
  let ν := posSuppMoment v
  let low (u : PosSupp v) := small (dᵢ u.val.1) (small (dᵢ u.val.2.1) (dᵢ u.val.2.2))
  let wing (u : PosSupp v) := hasTop k₊ μ W u.val ∧ ¬hasBot k₊ μ W u.val
  let f (u : PosSupp v) : R := if wing u then t₀+m₀-2*low u else 0
  obtain ⟨_,_,td,md,_,_,_,_,_⟩ := faceState_coords k₊ μ one W β v
  have F : (S).F=t₀-m₀ := by dsimp only [State.F]; rw [td,md]
  have bs (u : PosSupp v) : 0≤f u ∧ f u≤(S).F*bit (wing u) := by
    by_cases act : wing u
    · let i := u.val.1; let j := u.val.2.1; let l := u.val.2.2
      have mn (x : Fin k) : m₀≤dᵢ x := argMin_le k₊ dᵢ x
      have s := small_spec (dᵢ i) (small (dᵢ j) (dᵢ l)); have t := small_spec (dᵢ j) (dᵢ l)
      have a := mn i; have b := mn j; have c := mn l
      have top : dᵢ i=D₀ ∨ dᵢ j=D₀ ∨ dᵢ l=D₀ := act.1
      have eq : dᵢ i+dᵢ j+dᵢ l=β := (posSupp_tight T.face u).2
      simp only [f,act,ite_true,bit,Semiring.mul_one]; rw [F]
      change 0≤t₀+m₀-2*small (dᵢ i) (small (dᵢ j) (dᵢ l)) ∧ _; grind only
    · simp only [f,act,ite_false,bit,Semiring.mul_zero]; exact ⟨Std.le_refl _,Std.le_refl _⟩
  have cap := ν.mono (fun u => (bs u).2); rw [ν.scale] at cap
  have val : ν.val (fun u => bit (wing u))=massQ k₊ μ W v := wing_val T
  rw [val] at cap
  have parts := (faceKKT_mass_partition k₊ T.face).2.2.2.2
  have zr : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  have Qp : (S).Q=massQ k₊ μ W v := by
    change s₀-massW k₊ μ W v-massU k₊ μ W v=_; grind only
  rw [Qp]; exact ⟨ν.nonneg (fun u => (bs u).1),cap⟩

def lowMass : R := (Vμ).val fun u => if dᵢ u≤t₀ then Leaf4RawBills.pos ((S).A-πᵢ u) else 0

private theorem low_box (q : 1/2<q₀) : 0≤lowMass T ∧ lowMass T≤1/2 := by
  let f (u : Fin k) : R := if dᵢ u≤t₀ then Leaf4RawBills.pos ((S).A-πᵢ u) else 0
  have pt (u) : 0≤f u ∧ f u≤1/2 := by
    have pn := (T.face.prices u).1
    change 0≤(if dᵢ u≤t₀ then Leaf4RawBills.pos (1-q₀-πᵢ u) else 0) ∧ _
    dsimp only [f,Leaf4RawBills.pos,State.A,faceState,MarkedToLP.state,faceBotProfile,anchorStar]
    split <;> first | split <;> grind only | grind only
  have h := (Vμ).mono (fun u => (pt u).2)
  rw [(Vμ).constVal,KKTToSection.vertexMoment_mass μ T.pos one,Semiring.mul_one] at h
  exact ⟨(Vμ).nonneg (fun u => (pt u).1),h⟩

private def atomRate (u : PosSupp v) : R :=
  let r (i : Fin k) := rate (S).A q₀ (πᵢ i)
  if hasTop k₊ μ W u.val ∧ hasBot k₊ μ W u.val then 0
  else small (S).T (small (r u.val.1) (small (r u.val.2.1) (r u.val.2.2)))

def meanRate : R := (posSuppMoment v).val (atomRate T)/((S).s-(S).b)

theorem meanRate_bounds (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) : 0≤meanRate T ∧ meanRate T≤(S).T := by
  let ν := posSuppMoment v
  let r (i : Fin k) := rate (S).A q₀ (πᵢ i)
  let mixed (u : PosSupp v) := hasTop k₊ μ W u.val ∧ hasBot k₊ μ W u.val
  have ap : 0<(S).A := by
    have up := ExtremalPriceCeilingAndBottomLaws.price_lt_one T l₀; change 0<1-q₀; grind only
  have rn (i) : 0≤r i := (priceIdentities ap (show (S).A+q₀=1 by change 1-q₀+q₀=1; grind only)
    (show (S).A≤q₀ by change 1-q₀≤q₀; grind only) (T.face.prices i).1 (ceiling_of_bottom T leaf sat i)).1
  have tp : 0≤(S).T := by change 0≤2*q₀-1; grind only
  have point (u : PosSupp v) : 0≤atomRate T u ∧ atomRate T u≤(S).T*(1-bit (mixed u)) := by
    change 0≤(if mixed u then 0 else small (S).T (small (r u.val.1) (small (r u.val.2.1) (r u.val.2.2)))) ∧ _
    by_cases m : mixed u
    · change _ ∧ (if mixed u then 0 else _)≤_
      simp only [m,ite_true,bit]; grind only
    · have a := rn u.val.1; have b := rn u.val.2.1; have c := rn u.val.2.2
      let x := small (r u.val.2.1) (r u.val.2.2)
      have s := small_spec (r u.val.2.1) (r u.val.2.2)
      have t := small_spec (r u.val.1) x
      have v' := small_spec (S).T (small (r u.val.1) x)
      change _ ∧ (if mixed u then 0 else small (S).T (small (r u.val.1) x))≤_
      simp only [m,ite_false,bit]; grind only
  have cap := ν.mono (fun u => (point u).2)
  rw [ν.scale,ν.sub] at cap
  have sm : ν.val (fun _ => 1)=s₀ := posSuppIntegral_one T.face
  have mixed' : ν.val (fun u => bit (mixed u))=(S).b := mixed_val T
  rw [sm,mixed'] at cap
  have parts := faceKKT_mass_partition k₊ T.face
  have wing : 0<massQ k₊ μ W v := leaf.2.1.topOnly
  have den : 0<(S).s-(S).b := by change 0<s₀-massU k₊ μ W v; grind only
  have inv := Field.IsOrdered.inv_pos_iff.mpr den
  change ν.val (atomRate T)≤(S).T*((S).s-(S).b) at cap
  have cmp := OrderedRing.mul_le_mul_of_nonneg_right cap (Std.le_of_lt inv)
  rw [Semiring.mul_assoc,Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt den)),Semiring.mul_one] at cmp
  unfold meanRate; rw [Field.div_eq_mul_inv]
  exact ⟨OrderedRing.mul_nonneg (ν.nonneg (fun u => (point u).1)) (Std.le_of_lt inv),cmp⟩

/-- In the finite table the two limiting probe values are attained together. -/
theorem least_pair (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀) :
    ∃ h j : Fin k, dᵢ h=D₀ ∧ dᵢ j=t₀ ∧ 0<W h j ∧
      ∀ a b, dᵢ a=D₀ → dᵢ b=t₀ → 0<W a b →
        bottomSpoke T h+bottomSpoke T j≤bottomSpoke T a+bottomSpoke T b := by
  obtain ⟨a,b,da,db,ab⟩ := occupied_pair T leaf q
  let P (i j : Fin k) := dᵢ i=D₀ ∧ dᵢ j=t₀ ∧ 0<W i j
  let f := bottomSpoke T
  let score (i j : Fin k) := if P i j then f i+f j else f a+f b+1
  let j₀ i := argMinAux k k₊ (score i)
  let h := argMinAux k k₊ (fun i => score i (j₀ i))
  have le (i j) : score h (j₀ h)≤score i j :=
    Std.le_trans (argMin_le k₊ (fun i => score i (j₀ i)) i) (argMin_le k₊ (score i) j)
  have p : P h (j₀ h) := by
    apply Classical.byContradiction; intro no
    have base : P a b := ⟨da,db,ab⟩
    have l := le a b; rw [show score h (j₀ h)=_ from ite_eq_right no,
      show score a b=_ from ite_eq_left base] at l; grind only
  refine ⟨h,j₀ h,p.1,p.2.1,p.2.2,?_⟩
  intro i j di dj edge
  have pij : P i j := ⟨di,dj,edge⟩
  simpa only [score,ite_eq_left p,ite_eq_left pij] using le i j

private def midSlot (u : Triple k) : Fin k :=
  if dᵢ u.1=t₀ then u.1 else if dᵢ u.2.1=t₀ then u.2.1 else u.2.2

private def upperWing (i a b : Fin k) : R :=
  if dᵢ a<dᵢ b then W i b else if dᵢ b<dᵢ a then W i a else (W i a+W i b)/2

private def contact (u z : Triple k) : R :=
  let i := midSlot T u
  let higher := upperWing (μ:=μ) (W:=W) i
  if dᵢ z.1=D₀ then higher z.2.1 z.2.2
  else if dᵢ z.2.1=D₀ then higher z.1 z.2.2 else higher z.1 z.2.1

/-- Mixed bridge against the larger-degree wing of a top-only mark. A
degree tie splits the two slots equally, including repeated slots. -/
def mixedWingContact : R :=
  let ν := posSuppMoment v
  ν.val fun u => if hasTop k₊ μ W u.val ∧ hasBot k₊ μ W u.val then
    ν.val (fun z => if hasTop k₊ μ W z.val ∧ ¬hasBot k₊ μ W z.val then contact T u.val z.val else 0)
    else 0

theorem mixedWingContact_bounds (leaf : EndToEndBridgeV2.Leaf4Top X realY0) :
    0≤mixedWingContact T ∧ mixedWingContact T≤(S).b*(S).Q := by
  let ν := posSuppMoment v
  let mix (u : PosSupp v) := hasTop k₊ μ W u.val ∧ hasBot k₊ μ W u.val
  let wing (z : PosSupp v) := hasTop k₊ μ W z.val ∧ ¬hasBot k₊ μ W z.val
  let row (u z : PosSupp v) := if wing z then contact T u.val z.val else 0
  let f (u : PosSupp v) := if mix u then ν.val (row u) else 0
  have box (i a b : Fin k) : 0≤upperWing (μ:=μ) (W:=W) i a b ∧ upperWing (μ:=μ) (W:=W) i a b≤1 := by
    have := T.box i a; have := T.box i b
    dsimp only [upperWing]; split <;> first | split <;> grind only | grind only
  have unit (u z : Triple k) : 0≤contact T u z ∧ contact T u z≤1 := by
    dsimp only [contact]; split
    · exact box ..
    · split <;> exact box ..
  have paid (u z : PosSupp v) : 0≤row u z ∧ row u z≤bit (wing z) := by
    by_cases w : wing z <;> simp only [row,bit,w,ite_true,ite_false]
    · exact unit ..
    · exact ⟨Std.le_refl _,Std.le_refl _⟩
  have M : ν.val (fun u => bit (mix u))=(S).b := mixed_val T
  have Q : ν.val (fun u => bit (wing u))=massQ k₊ μ W v := wing_val T
  have parts := (faceKKT_mass_partition k₊ T.face).2.2.2.2
  have zr : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  have Qp : (S).Q=massQ k₊ μ W v := by
    change s₀-massW k₊ μ W v-massU k₊ μ W v=_; grind only
  have bounds (u) : 0≤f u ∧ f u≤(S).Q*bit (mix u) := by
    by_cases b : mix u
    · simp only [f,bit,b,ite_true,Semiring.mul_one]
      have h := ν.mono (fun z => (paid u z).2)
      rw [Q,← Qp] at h; exact ⟨ν.nonneg (fun z => (paid u z).1),h⟩
    · simp only [f,bit,b,ite_false,Semiring.mul_zero]; exact ⟨Std.le_refl _,Std.le_refl _⟩
  have hi := ν.mono (fun u => (bounds u).2); rw [ν.scale,M] at hi
  exact ⟨ν.nonneg (fun u => (bounds u).1),by change ν.val f≤_; grind only⟩

/-- The common auxiliary values and the cheap nonfork contact are all
physical moments of one table. Fork-only columns are left untouched. -/
def measuredInputs (h j : Fin k) (rest : Inputs R) : Inputs R :=
  {rest with
    ah := bottomSpoke T h
    aj := bottomSpoke T j
    pq := wingSpread T
    low := lowMass T
    adj := mixedWingContact T
    u_pr := meanRate T}

theorem measured_bounds (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) (h j : Fin k) (rest : Inputs R) :
    let m := measuredInputs T h j rest
    (0≤m.ah ∧ m.ah≤1) ∧ (0≤m.aj ∧ m.aj≤1) ∧ (0≤m.pq ∧ m.pq≤5/100) ∧
      (0≤m.low ∧ m.low≤1/2) ∧ (0≤m.u_pr ∧ m.u_pr≤88/100) ∧ (0≤m.adj ∧ m.adj≤3/100) := by
  have bx := (state_and_prefix T leaf q wedge sat).1
  have pay := spread_bounds T leaf
  have top := meanRate_bounds T leaf q sat
  have den := (faceKKT_mass_partition k₊ T.face)
  have zr : massR k₊ μ W v=0 := leaf.2.1.bottomOnly
  have aq := anchor_payments T leaf q sat
  have sd := bx.score.2; have gu := bx.gap.2
  have zz : (7/100)*(S).s≤(S).b := by
    have ss : 0≤(S).s := Std.le_of_lt T.mass_pos
    have ds := OrderedRing.mul_le_mul_of_nonneg_right
      (show (35/1000:R)≤(S).d by have := bx.score.1; grind only) ss
    have half := OrderedRing.mul_le_mul_of_nonneg_right (show (S).A≤1/2 by change 1-q₀≤1/2; grind only)
      (show 0≤(S).g by have := bx.gap.1; grind only)
    dsimp only [MarkedBranch.K,State.e] at aq; grind only
  have su : (S).s≤1/6 := leaf.2.1.size.2
  have qn : 0≤(S).Q := by change 0≤s₀-massW k₊ μ W v-massU k₊ μ W v; grind only
  have qu : (S).Q≤155/1000 := by
    have wn : 0≤(S).w := den.2.2.2.1
    dsimp only [State.Q]; grind only
  have coord := faceState_coords k₊ μ one W β v
  have ord : (S).t<(S).D := by rw [coord.2.2.1,coord.2.1]; exact leaf.2.1.interior.2
  have cap : (S).F≤317/1000 := by dsimp only [State.F,State.m,State.t,State.D] at *; grind only
  have clip := OrderedRing.mul_le_mul_of_nonneg_right cap qn
  have max' := OrderedRing.mul_le_mul_of_nonneg_left qu (show (0:R)≤317/1000 by grind only)
  have fee : meanRate T≤88/100 := by
    have := bx.price.2; have := top.2; dsimp only [State.T] at *; grind only
  have adj := mixedWingContact_bounds T leaf
  have bm : (S).b≤1/6 := by
    have bs := den.2.2.2.2; have wn := den.2.2.2.1
    change massU k₊ μ W v≤1/6; change s₀≤1/6 at su; grind only
  have amax := OrderedRing.mul_le_mul_of_nonneg_right bm qn
  have amax' := OrderedRing.mul_le_mul_of_nonneg_left qu (show (0:R)≤1/6 by grind only)
  dsimp only [measuredInputs]
  exact ⟨spoke_box T leaf q h,spoke_box T leaf q j,⟨pay.1,by grind only⟩,low_box T q,
    ⟨top.1,fee⟩,adj.1,by grind only⟩

def sparseIndices (r : MainRole) : List Nat :=
  [29,30,32,37,47,48,49,50] ++
    (match r with | .noncheap => [57] | .noforkcheap => [69,73] | _ => [63,67])

private def ealt (p : State R) := (1+1/2)*p.s+p.d*p.s+p.q*p.g+p.q*p.d-p.A/2

def sparseValues (p : State R) (u : Inputs R) (r : MainRole) : List (Nat × R) :=
  [(30,r030 p.b (u.ah+u.aj-1) p.e),(31,r031 p.b u.ah p.α p.Q),(33,r033 p.Γ u.low),
   (38,r038 p.F p.Q u.pq),(48,r048 p.V p.x p.A (p.d*p.s) p.g p.Z),
   (49,r049 p.x p.A (p.d*p.s) p.g p.Z p.V),(50,r050 p.Eall (ealt p)),(51,r051 (ealt p) p.Eall)] ++
   (if cheap r then [(75,r075 p.b p.Q u.adj)] else []) ++ [(79,r079 p.T u.u_pr)]

set_option maxRecDepth 8192 in
theorem emitted_sparse (p : State R) (m : Inputs R) (o : MiddleOrder) (r : MainRole) :
    (sparseIndices r).map (fun i => (emitted p .b0 o r m)[i]?)=(sparseValues p m r).map some := by
  cases r <;> cases o <;> rfl

private theorem exact_identities (p : State R) :
    r048 p.V p.x p.A (p.d*p.s) p.g p.Z=0 ∧ r049 p.x p.A (p.d*p.s) p.g p.Z p.V=0 ∧
      r050 p.Eall (ealt p)=0 ∧ r051 (ealt p) p.Eall=0 := by
  dsimp only [r048,r049,r050,r051,ealt,State.Eall,State.V,State.V₀,State.N,State.Z,
    State.k,State.D,State.t,State.A,State.Γ,State.m,State.c,State.β]; grind only

private theorem sparse_signs (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) {h j : Fin k} (hd : dᵢ h=D₀) (jd : dᵢ j=t₀)
    (edge : 0<W h j) (rest : Inputs R) (r : MainRole) :
    ∀ z∈sparseValues S (measuredInputs T h j rest) r, 0≤z.2 := by
  have pair := mixed_spoke_payment T leaf q hd jd edge
  have top := top_spoke_payment T leaf q hd
  obtain ⟨_,spread⟩ := spread_bounds T leaf
  obtain ⟨_,contact⟩ := mixedWingContact_bounds T leaf
  obtain ⟨_,rate⟩ := meanRate_bounds T leaf q sat
  have point (i) : (if dᵢ i≤t₀ then Leaf4RawBills.pos ((S).A-πᵢ i) else 0)≤
      Leaf4RawBills.pos ((S).A-πᵢ i) := by
    split
    · exact Std.le_refl _
    · unfold Leaf4RawBills.pos; split <;> grind only
  have low := (Vμ).mono point
  change lowMass T≤(Vμ).val (fun i => Leaf4RawBills.pos ((S).A-πᵢ i)) at low
  rw [gamma_value T leaf] at low
  obtain ⟨a,b,c,d⟩ := exact_identities S
  intro z hz
  dsimp only [sparseValues,measuredInputs] at hz
  rw [List.mem_append,List.mem_append] at hz
  rcases hz with (common | adj) | u
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at common
    rcases common with e|e|e|e|e|e|e|e <;> rw [e]
    all_goals dsimp only [r030,r031,r033,r038]; grind only
  · cases hh : cheap r <;> simp only [hh,Bool.false_eq_true,ite_false,List.not_mem_nil,
      ite_true,List.mem_cons,or_false] at adj
    rw [adj]; dsimp only [r075]; grind only
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rw [u]; dsimp only [r079]; grind only

/-- In addition to the prefix, nine (noncheap) or ten (cheap) later
occurrences are paid. Positions are zero based, not row labels. -/
theorem paid_sparse (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀) {h j : Fin k} (hd : dᵢ h=D₀) (jd : dᵢ j=t₀)
    (edge : 0<W h j) (rest : Inputs R) (o : MiddleOrder) (r : MainRole) (i : Nat)
    (hi : i∈sparseIndices r) :
    ∃ z, (emitted S .b0 o r (measuredInputs T h j rest))[i]?=some z ∧ 0≤z.2 := by
  let m := measuredInputs T h j rest
  let rows := emitted S .b0 o r m
  have hit : rows[i]?∈(sparseIndices r).map (fun x => rows[x]?) := List.mem_map.mpr ⟨i,hi,rfl⟩
  change (emitted S .b0 o r m)[i]?∈(sparseIndices r).map (fun x => (emitted S .b0 o r m)[x]?) at hit
  rw [emitted_sparse] at hit
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp hit
  exact ⟨z,eq.symm,sparse_signs T leaf q sat hd jd edge rest r z hz⟩

open AllNineBandsUnifiedStripRefutation
attribute [local instance] Ring.intCast Semiring.natCast

private def Fits : List (Int × Int) → List R → Prop
  | [], _ => True
  | _::_, [] => False
  | i::bs, x::xs => (Int.cast i.1≤100000000*x ∧ 100000000*x≤Int.cast i.2) ∧ Fits bs xs

private theorem fits_lookup {bs : List (Int × Int)} {xs : List R} (f : Fits bs xs)
    (j : Nat) (i : Int × Int) (hit : bs[j]?=some i) :
    Int.cast i.1≤100000000*(xs[j]?).getD 0 ∧ 100000000*(xs[j]?).getD 0≤Int.cast i.2 := by
  induction bs generalizing j xs with
  | nil => simp at hit
  | cons b bs ih =>
    cases xs with
    | nil => exact False.elim f
    | cons x xs =>
      cases j with
      | zero => cases hit; exact f.1
      | succ j => exact ih f.2 j hit

private def commonBoxes : List (Int × Int) :=
  [(3612270,3940000),(2300000,16666670),(50000000,94000000),(161000,18500100),
   (80500,9250100),(161000,16666670),(13000,167000),(0,100000000),(0,100000000),
   (0,5000000),(0,50000000)]

private def commonValues (p : State R) (u : Inputs R) : List R :=
  [p.d,p.s,p.q,p.g,p.x,p.b,p.w,u.ah,u.aj,u.pq,u.low]

private def AuxBox (u : Inputs R) : Prop :=
  (0≤u.ah ∧ u.ah≤1) ∧ (0≤u.aj ∧ u.aj≤1) ∧ (0≤u.pq ∧ u.pq≤5/100) ∧
    (0≤u.low ∧ u.low≤1/2) ∧ (0≤u.u_pr ∧ u.u_pr≤88/100) ∧ (0≤u.adj ∧ u.adj≤3/100)

private theorem fits_common (p : State R) (u : Inputs R) (s : StateBox p) (a : AuxBox u)
    {bs : List (Int × Int)} {xs : List R} (tail : Fits bs xs) :
    Fits (commonBoxes++bs) (commonValues p u++xs) := by
  obtain ⟨bd,bm,bq,bg,bx,bb,bw⟩ := s
  obtain ⟨ah,aj,pq,low,_,_⟩ := a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,tail⟩
  · change (3612270:R)≤100000000*p.d ∧ 100000000*p.d≤3940000; grind only
  · change (2300000:R)≤100000000*p.s ∧ 100000000*p.s≤16666670; grind only
  · change (50000000:R)≤100000000*p.q ∧ 100000000*p.q≤94000000; grind only
  · change (161000:R)≤100000000*p.g ∧ 100000000*p.g≤18500100; grind only
  · change (80500:R)≤100000000*p.x ∧ 100000000*p.x≤9250100; grind only
  · change (161000:R)≤100000000*p.b ∧ 100000000*p.b≤16666670; grind only
  · change (13000:R)≤100000000*p.w ∧ 100000000*p.w≤167000; grind only
  · change (0:R)≤100000000*u.ah ∧ 100000000*u.ah≤100000000; grind only
  · change (0:R)≤100000000*u.aj ∧ 100000000*u.aj≤100000000; grind only
  · change (0:R)≤100000000*u.pq ∧ 100000000*u.pq≤5000000; grind only
  · change (0:R)≤100000000*u.low ∧ 100000000*u.low≤50000000; grind only

private theorem lookup_take {α : Type} (l : List α) {j n : Nat} (lt : j<n) : (l.take n)[j]?=l[j]? := by
  induction l generalizing j n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases j with
      | zero => rfl
      | succ j => exact ih (by omega)

private theorem common_layout (p : State R) (u : Inputs R) (o : HalfIdx) (r : BranchIdx) :
    (Leaf4Band0Emitted.bounds o r).take 11=commonBoxes ∧
      (Leaf4Bands1To8.coordinates p u (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r)).take 11=
        commonValues p u := by
  cases o <;> match r with | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨rfl,rfl⟩

def FirstEleven (p : State R) (m : Inputs R) (o : HalfIdx) (r : BranchIdx) : Prop :=
  ∀ n, n<11 → ∀ i, (Leaf4Band0Emitted.bounds o r)[n]?=some i →
    Int.cast i.1≤100000000*Leaf4Bands1To8.assignment p m o r n ∧
      100000000*Leaf4Bands1To8.assignment p m o r n≤Int.cast i.2

/-- In both native layouts these eleven scaled intervals hold on every
role, including all six fork roots. -/
theorem first_eleven_physical (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀)
    (h j : Fin k) (rest : Inputs R) (o : HalfIdx) (r : BranchIdx) :
    FirstEleven S (measuredInputs T h j rest) o r := by
  let m := measuredInputs T h j rest
  have f : Fits commonBoxes (commonValues S m) := by
    simpa only [List.append_nil] using fits_common S m (state_and_prefix T leaf q wedge sat).1
      (measured_bounds T leaf q wedge sat h j rest) (bs:=[]) (xs:=[]) trivial
  obtain ⟨hb,hx⟩ := common_layout S m o r
  intro n lt i hit
  have hit' : commonBoxes[n]?=some i := by rw [← hb,lookup_take _ lt]; exact hit
  have cost := fits_lookup f n i hit'
  rw [← hx,lookup_take _ lt] at cost
  exact cost

private theorem nonfork_layout (p : State R) (u : Inputs R) (o : HalfIdx) (r : BranchIdx)
    (nr : r.val<3) :
    Leaf4Band0Emitted.bounds o r=commonBoxes++
      ((if cheap (Leaf4Bands1To8.role r) then [(0,3000000)] else [])++[(0,88000000)]) ∧
      Leaf4Bands1To8.coordinates p u (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r)=
        commonValues p u++((if cheap (Leaf4Bands1To8.role r) then [u.adj] else [])++[u.u_pr]) := by
  cases o <;> match r with
    | 0 | 1 | 2 => exact ⟨rfl,rfl⟩
    | 3 | 4 | 5 => contradiction

private theorem nonfork_grid (p : State R) (u : Inputs R) (s : StateBox p) (a : AuxBox u)
    (o : HalfIdx) (r : BranchIdx) (nonfork : r.val<3) : Leaf4Band0Emitted.PhysicalBox p u o r := by
  let c := cheap (Leaf4Bands1To8.role r)
  let bs : List (Int × Int) := (if c then [(0,3000000)] else []) ++ [(0,88000000)]
  let xs : List R := (if c then [u.adj] else []) ++ [u.u_pr]
  have layout : Leaf4Band0Emitted.bounds o r=commonBoxes++bs ∧
      Leaf4Bands1To8.coordinates p u (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r)=
        commonValues p u++xs := by
    exact nonfork_layout p u o r nonfork
  have small := a.2.2.2.2.2
  have rate := a.2.2.2.2.1
  have tr : (0:R)≤100000000*u.u_pr ∧ 100000000*u.u_pr≤88000000 := by grind only
  have ta : (0:R)≤100000000*u.adj ∧ 100000000*u.adj≤3000000 := by grind only
  have tail : Fits bs xs := by
    dsimp only [bs,xs]; cases c
    · exact ⟨tr,trivial⟩
    · exact ⟨ta,tr,trivial⟩
  intro j i hit
  rw [layout.1] at hit
  change _≤100000000*((Leaf4Bands1To8.coordinates p u _ _)[j]?).getD 0 ∧
    100000000*((Leaf4Bands1To8.coordinates p u _ _)[j]?).getD 0≤_
  rw [layout.2]; exact fits_lookup (fits_common p u s a tail) j i hit

/-- Every primitive bound, in the actual order and units of both native
trees, holds on each of the three nonfork shapes. -/
theorem nonfork_physical_box (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀)
    (h j : Fin k) (rest : Inputs R) (o : HalfIdx) (r : BranchIdx) (nr : r.val<3) :
    Leaf4Band0Emitted.PhysicalBox S (measuredInputs T h j rest) o r :=
  nonfork_grid _ _ (state_and_prefix T leaf q wedge sat).1 (measured_bounds T leaf q wedge sat h j rest) o r nr

/-- A precise obstruction, not a refutation: under the actual middle order,
any offending emitted occurrence in a nonfork branch can be taken past
the first 25. No geometry about the remaining occurrences is assumed. -/
theorem nonfork_unpaid_suffix (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀)
    (h j : Fin k) (rest : Inputs R) (o : HalfIdx) (r : BranchIdx) (nr : r.val<3)
    (order : StrictOrder S (Leaf4Bands1To8.middle o)) :
    ∃ z ∈ (emitted S .b0 (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r)
        (measuredInputs T h j rest)).drop 25, z.2<0 := by
  let m := measuredInputs T h j rest
  let rows := emitted S .b0 (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r) m
  have front := first25 T leaf q wedge sat _ (Leaf4Bands1To8.role r) m order
  apply Classical.byContradiction; intro none
  apply Leaf4Band0Emitted.physical_excluded S m o r (nonfork_physical_box T leaf q wedge sat h j rest o r nr)
  intro z hz
  have split : z∈rows.take 25++rows.drop 25 := by rw [List.take_append_drop]; exact hz
  rcases List.mem_append.mp split with l | r'
  · exact front z l
  · exact Std.not_lt.mp (fun bad => none ⟨z,r',bad⟩)

/-- On fork shapes any unproved box obstruction starts at column 11.
If there is none, the original tree excludes a later emitted occurrence. -/
theorem remaining_obstruction (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀)
    (h j : Fin k) (rest : Inputs R) (o : HalfIdx) (r : BranchIdx)
    (order : StrictOrder S (Leaf4Bands1To8.middle o)) :
    let m := measuredInputs T h j rest
    (∃ n, 11≤n ∧ ∃ i, (Leaf4Band0Emitted.bounds o r)[n]?=some i ∧
      ¬(Int.cast i.1≤100000000*Leaf4Bands1To8.assignment S m o r n ∧
       100000000*Leaf4Bands1To8.assignment S m o r n≤Int.cast i.2)) ∨
    ∃ z∈(emitted S .b0 (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r) m).drop 25, z.2<0 := by
  let m := measuredInputs T h j rest
  let rows := emitted S .b0 (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r) m
  dsimp only
  apply Classical.or_iff_not_imp_left.mpr
  intro good
  apply Classical.byContradiction; intro none
  apply Leaf4Band0Emitted.physical_excluded S m o r
  · intro n i hit
    by_cases small : n<11
    · exact first_eleven_physical T leaf q wedge sat h j rest o r n small i hit
    · exact Classical.byContradiction fun bad => good ⟨n,by omega,i,hit,bad⟩
  · intro z hz
    have split : z∈rows.take 25++rows.drop 25 := by rw [List.take_append_drop]; exact hz
    rcases List.mem_append.mp split with l | r'
    · exact first25 T leaf q wedge sat _ _ m order z l
    · exact Std.not_lt.mp (fun bad => none ⟨z,r',bad⟩)

private theorem mem_index {α : Type} {z : α} {l : List α} (member : z∈l) : ∃ n : Nat, l[n]?=some z := by
  induction l with
  | nil => simp at member
  | cons a xs ih =>
    rcases List.mem_cons.mp member with e|m
    · exact ⟨0,by rw [e]; rfl⟩
    · obtain ⟨n,hit⟩ := ih m
      exact ⟨n+1,hit⟩

theorem nonfork_unpaid_index (leaf : EndToEndBridgeV2.Leaf4Top X realY0) (q : 1/2<q₀)
    (wedge : Slopes S) (sat : ∀ i, dᵢ i=m₀ → πᵢ i=q₀)
    {h j : Fin k} (hd : dᵢ h=D₀) (jd : dᵢ j=t₀) (edge : 0<W h j)
    (rest : Inputs R) (o : HalfIdx) (r : BranchIdx) (nr : r.val<3)
    (order : StrictOrder S (Leaf4Bands1To8.middle o)) :
    ∃ n z, 25≤n ∧ n∉sparseIndices (Leaf4Bands1To8.role r) ∧
      (emitted S .b0 (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r) (measuredInputs T h j rest))[n]?=some z ∧
      z.2<0 := by
  obtain ⟨z,member,neg⟩ := nonfork_unpaid_suffix T leaf q wedge sat h j rest o r nr order
  obtain ⟨n,hit⟩ := mem_index member
  simp only [List.getElem?_drop] at hit
  refine ⟨25+n,z,by omega,?_,hit,neg⟩
  intro listed
  obtain ⟨w,ok,nn⟩ := paid_sparse T leaf q sat hd jd edge rest (Leaf4Bands1To8.middle o)
    (Leaf4Bands1To8.role r) (25+n) listed
  have eq := Option.some.inj (hit.symm.trans ok)
  exact Std.not_lt_of_ge nn (eq ▸ neg)

/-- This is a sufficient representative condition. Equality of prices at
the minimum is weaker than uniqueness, and is not asserted by the support
theorem. -/
theorem bottom_prices_of_unique (unique : ∀ i, dᵢ i=m₀ → i=l₀) :
    ∀ i, dᵢ i=m₀ → πᵢ i=q₀ := fun i di => congrArg πᵢ (unique i di)

def PhysicalProgress : Prop :=
  EndToEndBridgeV2.Leaf4Top X realY0 → 1/2<q₀ → Slopes S →
    (∀ i, dᵢ i=m₀ → πᵢ i=q₀) →
    ∃ h j : Fin k, dᵢ h=D₀ ∧ dᵢ j=t₀ ∧ 0<W h j ∧
      (∀ a b, dᵢ a=D₀ → dᵢ b=t₀ → 0<W a b →
        bottomSpoke T h+bottomSpoke T j≤bottomSpoke T a+bottomSpoke T b) ∧
      StateBox S ∧ ∀ (rest : Inputs R) (o : HalfIdx) (r : BranchIdx),
        let m := measuredInputs T h j rest
        let rows := emitted S .b0 (Leaf4Bands1To8.middle o) (Leaf4Bands1To8.role r) m
        StrictOrder S (Leaf4Bands1To8.middle o) →
          FirstEleven S m o r ∧ (∀ z∈rows.take 25, 0≤z.2) ∧
          (∀ i∈sparseIndices (Leaf4Bands1To8.role r), ∃ z, rows[i]?=some z ∧ 0≤z.2) ∧ (r.val<3 →
            Leaf4Band0Emitted.PhysicalBox S m o r ∧ ∃ n z, 25≤n ∧ n∉sparseIndices (Leaf4Bands1To8.role r) ∧
              rows[n]?=some z ∧ z.2<0)

theorem physical_progress : PhysicalProgress T := by
  intro leaf q wedge sat
  obtain ⟨h,j,hd,jd,edge,least⟩ := least_pair T leaf q
  refine ⟨h,j,hd,jd,edge,least,(state_and_prefix T leaf q wedge sat).1,?_⟩
  intro rest o r
  dsimp only
  intro order
  exact ⟨first_eleven_physical T leaf q wedge sat h j rest o r,first25 T leaf q wedge sat _ _ _ order,
    paid_sparse T leaf q sat hd jd edge rest _ _,fun nr =>
    ⟨nonfork_physical_box T leaf q wedge sat h j rest o r nr,
     nonfork_unpaid_index T leaf q wedge sat hd jd edge rest o r nr order⟩⟩

/-- Every primitive measured here is taken on the support of the given
maximizer. The lower mark-mass bound uses the original parameter `B`. -/
theorem of_halfSupport {n : Nat} {β B : R} {Y : Step n} (supp : HalfDensityMaximizerBridge.HalfSupport β B Y) :
    ∃ (k : Nat) (e : Fin k → Fin n), (∀ a b, e a=e b → a=b) ∧
      (∀ i, 0<Y.1 i ↔ ∃ a, e a=i) ∧
      let μ := fun a => Y.1 (e a)
      let W := fun a b => Y.2 (e a) (e b)
      ∃ (best : JointMax β (μ,W)) (v : List (R × Triple k))
        (T : EqualRowCostFaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) v (1/2-β*totalMarkedMass v)),
        density μ W=1/2 ∧ (∃ i, degree μ W i≤β/3) ∧
        0<(1/2-B/3)/B ∧ (1/2-B/3)/B≤totalMarkedMass v ∧ totalMarkedMass v≤1/6 ∧ PhysicalProgress T := by
  obtain ⟨k,e,inj,covers,best,v,hp,half,low,face,rows,lp,ls,su⟩ := supp
  obtain ⟨i,hi⟩ := low
  let T : EqualRowCostFaceKKT _ best.1.1.2 _ _ _ v (1/2-β*totalMarkedMass v) :=
    ⟨Nat.zero_lt_of_lt i.isLt,hp,best.1.2.1,best.1.2.2.1,best.1.2.2.2,
     Std.le_of_eq half.symm,admissible_compatible ..,face,Std.lt_of_lt_of_le lp ls,rows⟩
  exact ⟨k,e,inj,covers,best,v,T,half,⟨i,hi⟩,lp,ls,su,physical_progress T⟩

end Erdos1033.HalfSupportToBand0
