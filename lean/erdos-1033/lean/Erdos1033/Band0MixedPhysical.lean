import Erdos1033.Band0MixedBudget
import Erdos1033.HalfSupportToBands1To8Complete

/-! Match both finite slot decompositions on the same physical table. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
noncomputable section
namespace Erdos1033.Band0MixedPhysical
open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MainStripBandAssembler

local notation "R" => Real1033
variable {n : Nat} {μ : Fin n → R} {one : fsum μ=1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
  (T : EqualRowCostFaceKKT μ one W β A₀ w (1/2-β*totalMarkedMass w))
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
  A_mask := A₀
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

/-- R074 for the low order (the sign actually needs no order or cheap guard). -/
theorem low_mixed (leaf : Leaf) (sat : Sat) :
    0≤(S).b*((S).a+3*(S).w-(S).F)-(S).a*((S).α-(S).Q) := by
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
  have result := Band0MixedBudget.low_mixed C
  rw [bEq,qEq,aEq,wEq,tEq,show C.m=(S).m from me.symm,al] at result
  exact result

end Erdos1033.Band0MixedPhysical
