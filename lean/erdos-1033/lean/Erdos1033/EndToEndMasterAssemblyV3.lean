import Erdos1033.EndToEndMasterAssemblyV2
import Erdos1033.HalfSupportToWingsVariational
import Erdos1033.Leaf4MiddleShort14595To14606
import Erdos1033.HalfSupportToBand0ForkRoots
import Erdos1033.HalfSupportToBands1To8All96Closure

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.EndToEndMasterAssemblyV3

open Lean.Grind
open EndToEndMasterAssemblyV2
open HalfSupportToMasterProfileGlue (HalfSupportFace)
open LexSelectedToCutRemainderAndSelected (UniqueBottom)
open WeaklySafeCarrierAndMomentSelection (LexSelected)
open EndToEndBridgeV2 (Leaf4Top)
open EndToEndBridgeV3 (realY0)
open AllNineBandsUnifiedStripRefutation (HalfIdx dispatchBand exact_wedge)
open HalfSupportToBands1To8All96Closure (RemainingRoots)
open FiniteGraphToStepGraphon HalfDensityMaximizerBridge

local notation "R" => Real1033

theorem wings : WingsResidual :=
  fun F uniq lex active => (HalfSupportToWingsVariational.freshWings F uniq lex active).wings

theorem midShort14595To14606 : MidShort14595To14606Residual :=
  fun x dom _ _ _ outside => Leaf4MiddleShort14595To14606.hMidShort1456 x dom outside

/-- In physical Band 0 the only remaining branch is `once` (index 4),
in each of the two orders on the same dispatched face. -/
abbrev Band0Once2Residual : Prop :=
  ∀ F : HalfSupportFace, UniqueBottom F → LexSelected F.β (F.μ, F.W) →
    263 / 182 < F.β → Leaf4Top F.profile realY0 → DispatchedStrip F 0 →
    ∀ h : HalfIdx, RefuteRoot F h 4

theorem band0Fork6_of_once2 (once2 : Band0Once2Residual) : Band0Fork6Residual := by
  intro F uniq lex active top strip h br fork
  by_cases eq : br = 4
  · subst br
    exact once2 F uniq lex active top strip h
  · have ne : br.val ≠ 4 := fun e => eq (Fin.ext e)
    have which : br.val = 3 ∨ br.val = 5 := by
      have bound := br.isLt
      omega
    have sat := HalfSupportToBands1To8Closure.selectedBottomSat F uniq lex top
    have slopes := HalfSupportToBand0NonforkAll6.slopes_of_inBand0
      (p := MarkedToLP.state F.profile) strip.2.1
    intro ord guard
    exact HalfSupportToBand0ForkRoots.empty_center_roots_excluded
      F.equalRowCost top sat strip.2.2.2 slopes h br which ⟨ord, guard⟩

/-- The 16-root producer rules out the entire dispatched upper strip.
Apply it to V2's original face, without asking for the other 26 roots. -/
theorem bands1To8Fork42_of_remaining (rest : RemainingRoots) : Bands1To8Fork42Residual := by
  intro F uniq lex active top b strip _ _ _ _ _
  have nz : dispatchBand F.profile.s F.profile.w ≠ 0 := strip.1 ▸ Fin.succ_ne_zero b
  have native := HalfSupportToBands1To8All96Closure.bands1To8Residual_of_remaining
    rest F uniq lex active nz
  have box := MarkedToLP.selectedScoreMassBox top.1 top.2.1 top.2.2
    (Std.le_of_lt Real1033.decimal_enclosure.2)
  have lo := ((exact_wedge box.2.1 box.2.2).1 ⟨b.succ, strip.2.1⟩).1
  obtain ⟨marked, _⟩ := EndToEndMasterAssembly.face_marked F uniq lex top.1 top.2.1
  exact MasterProfileToContradiction.wedge_refuted
    (EndToEndMasterAssembly.face_selected F uniq lex active) top marked native lo strip.2.2.1

/-- Two Band 0 roots and sixteen Band 1–8 roots suffice for all four
conclusions. The finite upper bound uses neither input. -/
theorem erdos_1033_end_to_end_master_v3
    (hBand0Once2 : Band0Once2Residual)
    (hBands1To8Remaining16 : RemainingRoots) :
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
  have v2 := erdos_1033_end_to_end_master_v2 wings midShort14595To14606
    (band0Fork6_of_once2 hBand0Once2) (bands1To8Fork42_of_remaining hBands1To8Remaining16)
  exact ⟨v2.1, v2.2.1, EndToEndMasterAssembly.erdos_1033_sharpness_all_n, v2.2.2.2⟩

end Erdos1033.EndToEndMasterAssemblyV3
