import Erdos1033.HalfSupportToBand0ForkRoots
import Erdos1033.HalfSupportToBand0NonforkAll6
import Erdos1033.HalfSupportToBands1To8StructuralSections
import Erdos1033.HalfSupportToBands1To8TailRows143To170
import Erdos1033.EndToEndMasterAssemblyV2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
namespace Erdos1033.HalfSupportToBand0OnceClosure

open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open SupportIndexedMarkLawsAndMoments Leaf4RawBills
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT realY0)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open MarkedBranch MainStripBandAssembler AllNineBandsUnifiedStripRefutation

local notation "R" => Real1033
variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
  (T : EqualRowCostFaceKKT μ one W β A₀ w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "dᵢ" => degree μ W
local notation "pᵢ" => price μ w
local notation "m₀" => minDeg k μ W
local notation "D₀" => maxDeg k μ W
local notation "t₀" => (β-m₀-D₀)
local notation "q₀" => pᵢ (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w) realY0
local notation "Vμ" => KKTToSection.vertexMoment μ T.pos

/-- The two rows of an occupied bridge edge cannot overlap off the bottom on this role. -/
theorem once_neighbor_disjoint (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (guard : StrictRole S (blindMass T) (centerMass T) .once)
    {j x y : Fin n} (br : HalfSupportToBand0.IsBridge T j)
    (ex : m₀<dᵢ x) (hit : 0<W j x) (ey : m₀<dᵢ y) : W j y+W x y≤1 := by
  by_cases xy : 0<W x y
  · have no := HalfSupportToBand0.once_no_two T leaf q sat guard.1 guard.2.2.2 br ex ey xy
    have jz : ¬0<W j y := fun jy => no ⟨hit,jy⟩
    have := (T.box x y).2; grind only
  · have := (T.box j y).2; grind only

private theorem deficit_income (x : Fin n) :
    (Vμ).val (fun i => (q₀-pᵢ i)*W x i)=(S).c-(S).A*dᵢ x := by
  have pay : (Vμ).val (fun i => pᵢ i*W x i) = dᵢ x-(1/2-β*totalMarkedMass w) := by
    change mean μ _=_
    rw [KKTToSection.paidRow_eq_deg_sub_rowCost,T.equal_row_cost]
  rw [show (fun i => (q₀-pᵢ i)*W x i)=(fun i => q₀*W x i-pᵢ i*W x i) from
    funext fun _ => by grind only,(Vμ).sub,(Vμ).scale,pay]
  rw [(faceState_coords k μ one W β w).2.2.2.2.2.1]
  change q₀*dᵢ x-(dᵢ x-(1/2-β*totalMarkedMass w))=
    (1/2-β*totalMarkedMass w)-(1-q₀)*dᵢ x
  grind only

/-- The entire weighted degree shortfall of an exterior bridge neighbor is paid by `K`.
The shared probe cancels before either integral is replaced by a scalar bound. -/
theorem once_neighbor_shortfall (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (guard : StrictRole S (blindMass T) (centerMass T) .once)
    {j x : Fin n} (br : HalfSupportToBand0.IsBridge T j)
    (ex : m₀<dᵢ x) (hit : 0<W j x) : (S).A*(D₀-dᵢ x)≤K S := by
  obtain ⟨h,hd,_⟩ := br.2
  let l := fun i => q₀-pᵢ i
  have point (i) : l i*W x i-l i*W h i≤l i*(1-W h i-W j i) := by
    by_cases bot : dᵢ i=m₀
    · have eq : l i=0 := by dsimp only [l]; rw [sat i bot]; grind only
      rw [eq]; grind only
    · have mn : m₀≤dᵢ i := argMin_le k dᵢ i
      have dis := once_neighbor_disjoint T leaf sat q guard br ex hit (y:=i) (by grind only)
      have ceil := HalfSupportToBand0.ceiling_of_bottom T leaf sat i
      have nn : 0≤l i := by dsimp only [l]; grind only
      have := OrderedRing.mul_le_mul_of_nonneg_left dis nn
      grind only
  have bound := (Vμ).mono point
  rw [(Vμ).sub] at bound
  change (Vμ).val (fun i => (q₀-pᵢ i)*W x i)-(Vμ).val (fun i => (q₀-pᵢ i)*W h i)≤
    (Vμ).val (fun i => (q₀-pᵢ i)*(1-W h i-W j i)) at bound
  rw [deficit_income T,deficit_income T,HalfSupportToBand0.deficit_gap T hd br.1,hd] at bound
  grind only

/-- Every such pair overlaps in ordinary mass, by a strict amount controlled
by the score and the mass of marks, even when the degree floor is attained. -/
theorem once_neighbor_surplus (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (guard : StrictRole S (blindMass T) (centerMass T) .once)
    {j x : Fin n} (br : HalfSupportToBand0.IsBridge T j)
    (ex : m₀<dᵢ x) (hit : 0<W j x) :
    2*(S).d*(S).s≤(S).A*(dᵢ j+dᵢ x-1) ∧ 1<dᵢ j+dᵢ x := by
  have f := once_neighbor_shortfall T leaf sat q guard br ex hit
  obtain ⟨_,hd,ht,_,_,_,_,_,_⟩ := faceState_coords k μ one W β w
  have dg : D₀+dᵢ j-1=(S).g := by
    rw [br.1,←ht,←hd]; dsimp only [State.t,State.D]; grind only
  have wgt := congrArg (fun z => (S).A*z) dg
  dsimp only [K] at f
  have bound : 2*(S).d*(S).s≤(S).A*(dᵢ j+dᵢ x-1) := by grind only
  refine ⟨bound,?_⟩
  have bx := MarkedToLP.selectedScoreMassBox leaf.1 leaf.2.1 leaf.2.2
    (Std.le_of_lt Real1033.decimal_enclosure.2)
  have score : (361227/10000000:R)≤(S).d := bx.1.1
  have sm : (23/1000:R)≤(S).s := bx.2.1
  have ds := OrderedRing.mul_pos (show 0<2*(S).d by grind only) (show 0<(S).s by grind only)
  have nn : 0≤(S).A := by
    have up := ExtremalPriceCeilingAndBottomLaws.price_lt_one T (botAnchor k μ W)
    change 0≤1-q₀; grind only
  apply Std.not_le.mp; intro fail
  have := OrderedRing.mul_le_mul_of_nonneg_left (show dᵢ j+dᵢ x-1≤0 by grind only) nn
  grind only

/-- In particular, even a neighbor that does not occur in a mark meets the
bottom on this very pair; hence it is cheap and its bridge edge is full. -/
theorem once_neighbor_bottom (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (guard : StrictRole S (blindMass T) (centerMass T) .once)
    {j x : Fin n} (br : HalfSupportToBand0.IsBridge T j)
    (ex : m₀<dᵢ x) (hit : 0<W j x) :
    (∃ i, dᵢ i=m₀ ∧ 1<W j i+W x i) ∧ pᵢ x≤(S).A ∧ W j x=1 := by
  have big := (once_neighbor_surplus T leaf sat q guard br ex hit).2
  have overlap : ∃ i, dᵢ i=m₀ ∧ 1<W j i+W x i := by
    apply Classical.byContradiction; intro no
    have pt (i : Fin n) : W j i+W x i≤1 := by
      by_cases bm : dᵢ i=m₀
      · exact Std.not_lt.mp fun hi => no ⟨i,bm,hi⟩
      · have mn : m₀≤dᵢ i := argMin_le k dᵢ i
        exact once_neighbor_disjoint T leaf sat q guard br ex hit (by grind only)
    have z := (Vμ).mono pt
    rw [(Vμ).add,(Vμ).constVal,KKTToSection.vertexMoment_mass μ T.pos one] at z
    change dᵢ j+dᵢ x≤1*1 at z; grind only
  obtain ⟨i,bot,ov⟩ := overlap
  have xhit : 0<W x i := by have := (T.box j i).2; grind only
  have jhit : 0<W j i := by have := (T.box x i).2; grind only
  have xc := T.face.signs.occupied x i xhit; rw [sat i bot] at xc
  have jc := T.face.signs.occupied j i jhit; rw [sat i bot] at jc
  refine ⟨⟨i,bot,ov⟩,show pᵢ x≤1-q₀ by grind only,?_⟩
  apply Std.le_antisymm (T.box j x).2
  apply Std.not_lt.mp; intro nf
  have eq := T.face.signs.fractional hit nf
  grind only

private theorem bottom_spoke_income (leaf : Leaf) (i : Fin n) :
    (Vμ).val (fun u => if dᵢ u=m₀ then pᵢ u*W i u else 0)=(S).b*spoke μ W w m₀ i := by
  have bp : 0<(S).b := (bottomMass_leaf T leaf).2
  rw [HalfSupportToBand0Complete.spoke_eq T leaf]
  change mean μ _=(S).b*(mean μ _/(S).b)
  have recover (a b : R) (pos : 0<b) : a=b*(a/b) := by
    rw [CommSemiring.mul_comm b (a/b),Field.div_mul_cancel (Ne.symm (Std.ne_of_lt pos))]
  exact recover _ _ bp

/-- Every exterior hit needs a fixed amount of the actual bottom spoke of
each endpoint. The lower bound is not multiplied by the edge weight. -/
theorem once_neighbor_spokes (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (guard : StrictRole S (blindMass T) (centerMass T) .once)
    {j x : Fin n} (br : HalfSupportToBand0.IsBridge T j)
    (ex : m₀<dᵢ x) (hit : 0<W j x) :
    ∀ i, i=j ∨ i=x → q₀*(dᵢ j+dᵢ x-1)≤(S).b*spoke μ W w m₀ i := by
  intro i who
  have nn : 0≤q₀ := by grind only
  have point (u : Fin n) : q₀*(W j u+W x u-1)≤
      if dᵢ u=m₀ then pᵢ u*W i u else 0 := by
    by_cases bot : dᵢ u=m₀
    · rw [ite_eq_left bot,sat u bot]
      apply OrderedRing.mul_le_mul_of_nonneg_left _ nn
      have := (T.box x u).2; have := (T.box j u).2; rcases who with rfl|rfl <;> grind only
    · rw [ite_eq_right bot]
      have mn : m₀≤dᵢ u := argMin_le k dᵢ u
      have dis := once_neighbor_disjoint T leaf sat q guard br ex hit (y:=u) (by grind only)
      have := OrderedRing.mul_le_mul_of_nonneg_left (show W j u+W x u-1≤0 by grind only) nn
      grind only
  have bill := (Vμ).mono point
  rw [(Vμ).scale,(Vμ).sub,(Vμ).add,(Vμ).constVal,
    KKTToSection.vertexMoment_mass μ T.pos one,bottom_spoke_income T leaf] at bill
  change q₀*(dᵢ j+dᵢ x-1*1)≤_ at bill
  simpa only [Semiring.one_mul] using bill

/-- Above the cheap price the bridge only receives income from the bottom
level. This bounds its own spoke, rather than a maximum over different rows. -/
theorem once_bridge_price_bill (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (guard : StrictRole S (blindMass T) (centerMass T) .once)
    {j : Fin n} (br : HalfSupportToBand0.IsBridge T j) :
    q₀*(q₀*dᵢ j-(S).c)≤(S).T*((S).b*spoke μ W w m₀ j) := by
  have nn : 0≤q₀ := by grind only
  have TN : (S).T=2*q₀-1 := rfl
  have AN : (S).A=1-q₀ := rfl
  have pt (u : Fin n) : q₀*(pᵢ u*W j u)≤q₀*((S).A*W j u)+
      (S).T*(if dᵢ u=m₀ then pᵢ u*W j u else 0) := by
    by_cases bot : dᵢ u=m₀
    · rw [ite_eq_left bot,sat u bot,TN,AN]
      have alg (q v : R) : q*(q*v)=q*((1-q)*v)+(2*q-1)*(q*v) := by grind only
      exact Std.le_of_eq (alg _ _)
    · rw [ite_eq_right bot,Semiring.mul_zero,Semiring.add_zero]
      by_cases hit : 0<W j u
      · have mn : m₀≤dᵢ u := argMin_le k dᵢ u
        have cheap := (once_neighbor_bottom T leaf sat q guard br (by grind only) hit).2.1
        exact OrderedRing.mul_le_mul_of_nonneg_left
          (OrderedRing.mul_le_mul_of_nonneg_right cheap (Std.le_of_lt hit)) nn
      · have z : W j u=0 := Std.le_antisymm (Std.not_lt.mp hit) (T.box j u).1
        rw [z]; grind only
  have row : (Vμ).val (fun u => pᵢ u*W j u)=dᵢ j-(S).c := by
    rw [(faceState_coords k μ one W β w).2.2.2.2.2.1]; exact paidRow T j
  have bill := (Vμ).mono pt
  rw [(Vμ).add,(Vμ).scale,(Vμ).scale,(Vμ).scale,(Vμ).scale,row,bottom_spoke_income T leaf] at bill
  change q₀*(dᵢ j-(S).c)≤q₀*((S).A*dᵢ j)+(S).T*((S).b*spoke μ W w m₀ j) at bill
  rw [AN] at bill; grind only

/-- A seven-coordinate necessary condition for either order. The proof first
keeps the same bridge's spoke, then uses that its value is at most one. -/
theorem once_bridge_price_cap (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (guard : StrictRole S (blindMass T) (centerMass T) .once) :
    (S).q*((S).q*(S).t-(S).c)≤(S).T*(S).b := by
  obtain ⟨h,j,hd,jd,edge⟩ := HalfSupportToBand0.occupied_pair T leaf q
  have bill := once_bridge_price_bill T leaf sat q guard (j:=j) ⟨jd,h,hd,edge⟩
  obtain ⟨mb,bp⟩ := bottomMass_leaf T leaf
  have sj := spoke_le_one T (mb ▸ bp) j
  have bn : 0≤(S).b := Std.le_of_lt bp
  have tn : 0≤(S).T := by change 0≤2*q₀-1; grind only
  have cap := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.mul_le_mul_of_nonneg_left sj bn) tn
  have ht := (faceState_coords k μ one W β w).2.2.1
  rw [←ht] at jd; rw [jd] at bill
  change q₀*(q₀*(S).t-(S).c)≤(S).T*(S).b
  grind only

/-- In the low order a bridge has no exterior neighbors at or below its
own degree, including either non-top partner of a wing of smaller degree. -/
theorem low_once_neighbor_above_bridge (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (guard : StrictRole S (blindMass T) (centerMass T) .once) (ord : StrictOrder S .low)
    {j x : Fin n} (br : HalfSupportToBand0.IsBridge T j)
    (ex : m₀<dᵢ x) (hit : 0<W j x) : dᵢ j<dᵢ x := by
  have overlap := (once_neighbor_surplus T leaf sat q guard br ex hit).2
  have βsmall : β<3/2 := Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  have co := faceState_coords k μ one W β w
  change 3*(S).t≤(S).β at ord
  rw [co.1,co.2.2.1,←br.1] at ord; grind only

/-- In Band zero the extra wedge row precedes the anchor bills. No inequality
for an upper band is assumed; the two tails agree as lists, in both orders. -/
def onceTail (ls : List (Nat × R)) : List (Nat × R) :=
  (ls.drop 126).take 27 ++ (ls.drop 163).take 5

private theorem dropCommon {Y : Type} (x y common : List Y) (a b c : Y)
    (hx : x=common++[a,b]) (hy : y=common++[c]) : x.reverse.drop 2=y.reverse.drop 1 := by
  rw [hx,hy]; simp only [List.reverse_append]; rfl

open Lean Meta Elab Tactic in
private theorem sameRest (p : State R) (v : MarkedBranch.Inputs R) (o : MiddleOrder) :
    (emitted p .b0 o .once v).drop 2=(emitted p .b1 o .once v).drop 1 := by
  cases o <;> run_tac withMainContext do
    let target ← whnf (← getMainTarget)
    let_expr Eq _ lhs rhs := target | throwError "expected equality"
    let raw (side : Expr) : MetaM Expr := do
      let side ← withCanUnfoldPred (fun _ i => pure (i.name != ``List.drop)) (whnf side)
      let_expr List.drop _ _ bills := side | throwError "expected list drop"
      let e ← withCanUnfoldPred (fun _ i => pure (i.name != ``List.reverse)) (whnf bills)
      let_expr List.reverse _ acc := e | throwError "expected reverse"
      return acc
    let spine (e : Expr) : MetaM (List Expr) := do
      let mut cur := e
      let mut acc := []
      for _ in [:513] do
        let node ← whnf cur
        if node.isAppOf ``List.nil then return acc.reverse
        let_expr List.cons _ a tail := node | throwError "expected row list"
        acc := a :: acc
        cur := tail
      throwError "row limit"
    let x ← raw lhs
    let y ← raw rhs
    let left ← spine x
    let right ← spine y
    let common := left.dropLast.dropLast
    let [a,b] := left.drop common.length | throwError "expected two wedge rows"
    let [c] := right.drop common.length | throwError "expected one wedge row"
    unless common == right.take common.length do throwError "row suffixes differ"
    let xs ← mkListLit (← inferType a) common
    let proof ← mkAppM ``dropCommon #[x,y,xs,a,b,c,← mkEqRefl x,← mkEqRefl y]
    (← getMainGoal).assign proof
    replaceMainGoal []

theorem onceTail_eq (p : State R) (v : MarkedBranch.Inputs R) (o : MiddleOrder) :
    onceTail (emitted p .b0 o .once v) =
      HalfSupportToBands1To8TailRows143To170.tailSlice
        (emitted p (Leaf4Bands1To8.physicalBand 0) o .once v) .once := by
  let tail (ls : List (Nat × R)) := (ls.drop 124).take 27 ++ (ls.drop 161).take 5
  have h := congrArg tail (sameRest p v o)
  dsimp only [tail] at h; rw [List.drop_drop,List.drop_drop,List.drop_drop,List.drop_drop] at h
  exact h

theorem onceTail_signed (leaf : Leaf) (sat : BottomSaturated T) (a : ProbePair T)
    (o : MiddleOrder) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) .once) :
    ∀ z ∈ onceTail (emitted S .b0 o .once (physicalInputs T a)), 0≤z.2 := by
  rw [onceTail_eq]
  exact HalfSupportToBands1To8TailRows143To170.emittedTailRows T leaf sat a 0 o .once rfl ord guard

open HalfSupportToMasterProfileGlue LexSelectedToCutRemainderAndSelected
open WeaklySafeCarrierAndMomentSelection (LexSelected)
open EndToEndMasterAssemblyV2

/-- Just the two remaining order choices, on the master's selected face. -/
abbrev Once2Residual : Prop :=
  ∀ F : HalfSupportFace, UniqueBottom F → LexSelected F.β (F.μ,F.W) →
    263/182<F.β → EndToEndBridgeV2.Leaf4Top F.profile realY0 → DispatchedStrip F 0 →
      ∀ h : HalfIdx, RefuteRoot F h 4

theorem fork6_of_once2 (rest : Once2Residual) : Band0Fork6Residual := by
  intro F uq lex active leaf strip h b fb ord guard
  have sat := HalfSupportToBands1To8Closure.selectedBottomSat F uq lex leaf
  have wedge := HalfSupportToBand0NonforkAll6.slopes_of_inBand0
    (p:=MarkedToLP.state F.profile) strip.2.1
  by_cases once : b=4
  · subst b; exact rest F uq lex active leaf strip h ord guard
  · have not4 : b.val≠4 := fun e => once (Fin.ext e)
    have other : b.val=3 ∨ b.val=5 := by have hi := b.isLt; omega
    exact HalfSupportToBand0ForkRoots.empty_center_roots_excluded
      F.equalRowCost leaf sat strip.2.2.2 wedge h b other ⟨ord,guard⟩

theorem band0_of_once2 (rest : Once2Residual) : EndToEndMasterAssembly.Band0Residual :=
  band0_of_fork6 (fork6_of_once2 rest)

theorem fork6_iff_once2 : Band0Fork6Residual ↔ Once2Residual :=
  ⟨fun six F uq lex active leaf strip h => six F uq lex active leaf strip h 4 (by decide),
   fork6_of_once2⟩

end Erdos1033.HalfSupportToBand0OnceClosure
