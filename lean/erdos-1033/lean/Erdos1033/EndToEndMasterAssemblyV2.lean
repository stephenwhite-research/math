import Erdos1033.EndToEndMasterAssembly
import Erdos1033.Leaf4MiddleShort1456Cover
import Erdos1033.HalfSupportToNonLeaf4VariationalComplete
import Erdos1033.HalfSupportToBand0NonforkAll6
import Erdos1033.HalfSupportToBands1To8Closure

/-! Four local inputs suffice for the master conclusion. The finite upper bound
in its third conjunct uses none of them. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.EndToEndMasterAssemblyV2

open Lean.Grind
open EndToEndMasterAssembly
open MasterGlue NonStripPart3 MasterProfileToContradiction
open HalfSupportToMasterProfileGlue LexSelectedToCutRemainderAndSelected
open WeaklySafeCarrierAndMomentSelection (LexSelected)
open EndToEndBridgeV2 (Leaf4Top)
open EndToEndBridgeV3 (realY0)
open HalfSupportToMiddleShortBridge StepKKTToLeaf4MiddleShort
open AllNineBandsUnifiedStripRefutation
open HalfSupportToBands1To8Complete (BottomSaturated blindMass centerMass)
open Leaf4Bands1To8 (middle role)
open MarkedBranch (StrictOrder StrictRole)
open FiniteGraphToStepGraphon HalfDensityMaximizerBridge

local notation "R" => Real1033

/-- Exactly the `wings` field, including the strict price and independence guards. -/
abbrev WingsOnFace (F : HalfSupportFace) : Prop :=
  MasterContext F.profile realY0 → Leaf3 F.profile →
  F.profile.r = 0 → F.profile.β / 3 < F.profile.t →
  16 / 25 < F.profile.star.q → IndependentBridges F.profile →
  ∃ δ B, let p := MarkedToLP.state F.profile
    0 ≤ δ ∧ WingOther p δ ∧ WingMeasures F.profile δ B ∧ SpreadBills p δ B

abbrev WingsResidual : Prop :=
  ∀ F : HalfSupportFace, UniqueBottom F → LexSelected F.β (F.μ, F.W) →
    263 / 182 < F.β → WingsOnFace F

theorem freshWings_of_wings (hWings : WingsResidual) : FreshWingsResidual :=
  fun F uniq lex active =>
    ⟨HalfSupportToNonLeaf4VariationalComplete.fresh F, hWings F uniq lex active⟩

/-- The replay domain supplies the closed upper endpoint `14606/10000`.
Neither of the previously checked boxes is an input obligation. -/
abbrev MidShort14595To14606Residual : Prop :=
  ∀ x : MiddleShort3006Inputs, MiddleShort1456Domain x.toMiddleShortData →
    2919 / 2000 < x.β → x.β < 3 * x.t → x.Q < x.wM →
    ¬ InProvedBox x.toMiddleShortData → False

/-- Keep the actual dispatcher choice at shared endpoints, the native band,
the strict strip ceiling, and the price guard from the strip implication. -/
def DispatchedStrip (F : HalfSupportFace) (i : BandIdx) : Prop :=
  dispatchBand F.profile.s F.profile.w = i ∧ InBand i F.profile.s F.profile.w ∧
    F.profile.w < 495 / 10000 ∧ 1 / 2 < F.profile.star.q

/-- Rule out this order and role on the same physical table as the dispatcher. -/
abbrev RefuteRoot (F : HalfSupportFace) (h : HalfIdx) (br : BranchIdx) : Prop :=
  let T := F.equalRowCost
  let p := MarkedToLP.state F.profile
  StrictOrder p (middle h) → StrictRole p (blindMass T) (centerMass T) (role br) → False

abbrev Fork6OnFace (F : HalfSupportFace) : Prop :=
  ∀ (h : HalfIdx) (br : BranchIdx), 3 ≤ br.val → RefuteRoot F h br

abbrev Band0Fork6Residual : Prop :=
  ∀ F : HalfSupportFace, UniqueBottom F → LexSelected F.β (F.μ, F.W) →
    263 / 182 < F.β → Leaf4Top F.profile realY0 → DispatchedStrip F 0 → Fork6OnFace F

/-- High forks on physical bands 1–8 and low forks on physical bands 1–6. -/
def UpperFork42 (b : Fin 8) (h : HalfIdx) (br : BranchIdx) : Prop :=
  3 ≤ br.val ∧ (h = .high ∨ b.val < 6)

theorem upperFork42_iff (b : Fin 8) (h : HalfIdx) (br : BranchIdx) :
    UpperFork42 b h br ↔ ¬ (br.val < 3 ∨ (h = .low ∧ 6 ≤ b.val)) := by
  cases h <;> simp [UpperFork42] <;> omega

abbrev Bands1To8Fork42Residual : Prop :=
  ∀ F : HalfSupportFace, UniqueBottom F → LexSelected F.β (F.μ, F.W) →
    263 / 182 < F.β → Leaf4Top F.profile realY0 →
    ∀ b : Fin 8, DispatchedStrip F b.succ →
      ∀ (h : HalfIdx) (br : BranchIdx), UpperFork42 b h br → RefuteRoot F h br

private theorem dispatched_mem (F : HalfSupportFace) (top : Leaf4Top F.profile realY0)
    (lo : (3 / 500) * F.profile.s ≤ F.profile.w) (hi : F.profile.w < 495 / 10000) :
    InBand (dispatchBand F.profile.s F.profile.w) F.profile.s F.profile.w := by
  have box := MarkedToLP.selectedScoreMassBox top.1 top.2.1 top.2.2
    (Std.le_of_lt Real1033.decimal_enclosure.2)
  exact dispatch_mem box.2.1 box.2.2 lo (Std.le_of_lt hi)

theorem band0_of_fork6 (rest : Band0Fork6Residual) : Band0Residual := by
  intro F uniq lex active
  apply band0StripFeasible_of_refutation F
  intro owner _ top lo hi q
  have mem := dispatched_mem F top lo hi
  rw [owner] at mem
  have sat := HalfSupportToBands1To8Closure.selectedBottomSat F uniq lex top
  exact HalfSupportToBand0NonforkAll6.band0_refuted_of_fork_excluded F.equalRowCost top sat q
    (HalfSupportToBand0NonforkAll6.slopes_of_inBand0 (p := MarkedToLP.state F.profile) mem)
    (rest F uniq lex active top ⟨owner, mem, hi, q⟩)

theorem bands1To8_of_fork42 (rest : Bands1To8Fork42Residual) : Bands1To8Residual := by
  intro F uniq lex active
  apply bands1To8StripFeasible_of_refutation F
  intro nonzero _ top lo hi q
  obtain ⟨b, owner⟩ : ∃ b : Fin 8, dispatchBand F.profile.s F.profile.w = b.succ :=
    Fin.cases (motive := fun i : Fin 9 => i ≠ 0 → ∃ b : Fin 8, i = b.succ)
      (fun nz => (nz rfl).elim) (fun b _ => ⟨b, rfl⟩) _ nonzero
  have mem := dispatched_mem F top lo hi
  rw [owner] at mem
  have sat := HalfSupportToBands1To8Closure.selectedBottomSat F uniq lex top
  obtain ⟨_, h, br, ord, guard, _⟩ := face_bands1To8_upper_band_progress F top sat q b mem
  by_cases covered : br.val < 3 ∨ (h = .low ∧ 6 ≤ b.val)
  · exact HalfSupportToBands1To8Closure.excluded54 F.equalRowCost top sat q b mem h br
      covered ord guard
  · exact rest F uniq lex active top b ⟨owner, mem, hi, q⟩ h br
      ((upperFork42_iff b h br).2 covered) ord guard

/-- Definitional checks on the two physical values and on the *types* of the
installed projections and adapters. No face satisfying the guards is needed. -/
theorem master_v2_alignment_rfl (F : HalfSupportFace) (b : Fin 8) (h : HalfIdx) (br : BranchIdx) :
    let ty {P : Prop} (_ : P) := P
    let x := F.profile
    let p := MarkedToLP.state x
    let T := F.equalRowCost
    ((HalfSupportToNonLeaf4VariationalComplete.supportOfFace F).profile, p,
      ty (fun (v : ProfileBridges x) => v.fresh),
      ty (fun (v : HalfSupportNonMarkedBridges F) => v.fresh),
      ty (fun (v : FreshWingsOnFace F) => v.fresh),
      ty (fun (v : ProfileBridges x) => v.wings),
      ty (fun (v : HalfSupportNonMarkedBridges F) => v.wings),
      ty (fun (v : FreshWingsOnFace F) => v.wings),
      ty Leaf4MiddleShort1456Cover.cover_of_residual,
      ty (HalfSupportToBand0NonforkAll6.band0_refuted_of_fork_excluded T),
      ty (fun (top : Leaf4Top x realY0) (sat : BottomSaturated T)
          (q : 1 / 2 < x.star.q) (mem : InBand b.succ x.s x.w) =>
        HalfSupportToBands1To8Closure.excluded54 T top sat q b mem h br)) =
    (x, StepKKTToMasterSelectedBridge.faceState T.nonempty F.μ F.one F.W F.β F.w,
      ProfileBridges x → ty (HalfSupportToNonLeaf4VariationalComplete.fresh F),
      HalfSupportNonMarkedBridges F → ty (HalfSupportToNonLeaf4VariationalComplete.fresh F),
      FreshWingsOnFace F → ty (HalfSupportToNonLeaf4VariationalComplete.fresh F),
      ProfileBridges x → WingsOnFace F,
      HalfSupportNonMarkedBridges F → WingsOnFace F,
      FreshWingsOnFace F → WingsOnFace F,
      MidShort14595To14606Residual → MidShort1456Residual,
      Leaf4Top x realY0 → BottomSaturated T → 1 / 2 < x.star.q →
        HalfSupportToBand0.Slopes p → Fork6OnFace F → False,
      Leaf4Top x realY0 → BottomSaturated T → 1 / 2 < x.star.q →
        InBand b.succ x.s x.w → (br.val < 3 ∨ (h = .low ∧ 6 ≤ b.val)) → RefuteRoot F h br) :=
  rfl

/-- Step maximizers, the exact finite lower bound, finite additive-five
sharpness, and both asymptotic directions. Only the lower side needs the
four residuals; the finite construction works for every `n ≥ 100`. -/
theorem erdos_1033_end_to_end_master_v2
    (hWings : WingsResidual)
    (hMidShort14595To14606 : MidShort14595To14606Residual)
    (hBand0Fork6 : Band0Fork6Residual)
    (hBands1To8Fork42 : Bands1To8Fork42Residual) :
    (∀ n : Nat, (hn : 0 < n) → ∀ β : R, β < realY0 →
      FiniteStepExactAllNBridge.NoDenseMaximizer n β ∧ maxDensity hn β ≤ 1 / 2) ∧
    (∀ {n : Nat}, 0 < n → ∀ G : FiniteSimpleGraph n, 4 * edgeCount G > n ^ 2 →
      ∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R)) ∧
    (∀ n : Nat, 100 ≤ n → ∃ G : FiniteSimpleGraph n,
      edgeCount G = n ^ 2 / 4 + 1 ∧ 4 * edgeCount G > n ^ 2 ∧
      (∃ u v w, Triangle G u v w) ∧
      (∀ u v w, Triangle G u v w → (G.triDegSum u v w : R) < realY0 * (n : R) + 5) ∧
      (G.maxTriDegSum : R) < realY0 * (n : R) + 5) ∧
    Erdos1033Asymptotic := by
  have v1 := erdos_1033_end_to_end_master (freshWings_of_wings hWings)
    (Leaf4MiddleShort1456Cover.cover_of_residual hMidShort14595To14606)
    (band0_of_fork6 hBand0Fork6) (bands1To8_of_fork42 hBands1To8Fork42)
  exact ⟨v1.1, v1.2.1, erdos_1033_sharpness_all_n, v1.2.2.2⟩

end Erdos1033.EndToEndMasterAssemblyV2
