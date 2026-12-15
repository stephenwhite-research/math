import Erdos1033.EndToEndMasterAssemblyV3
import Erdos1033.HalfSupportToBand0OnceComplete
import Erdos1033.HalfSupportToBands1To8Final16Closure

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.Erdos1033Unconditional

open Lean.Grind
open EndToEndBridgeV3 (realY0)
open FiniteGraphToStepGraphon HalfDensityMaximizerBridge

local notation "R" => Real1033

/-- The four conclusions of the V3 master, with both of its inputs discharged. -/
theorem erdos_1033_unconditional :
    (∀ n : Nat, (hn : 0 < n) → ∀ β : R, β < realY0 →
      FiniteStepExactAllNBridge.NoDenseMaximizer n β ∧ maxDensity hn β ≤ 1 / 2) ∧
    (∀ {n : Nat}, 0 < n → ∀ G : FiniteSimpleGraph n, 4 * edgeCount G > n ^ 2 →
      ∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R)) ∧
    (∀ n : Nat, 100 ≤ n → ∃ G : FiniteSimpleGraph n,
      edgeCount G = n ^ 2 / 4 + 1 ∧ 4 * edgeCount G > n ^ 2 ∧
      (∃ u v w, Triangle G u v w) ∧
      (∀ u v w, Triangle G u v w → (G.triDegSum u v w : R) < realY0 * (n : R) + 5) ∧
      (G.maxTriDegSum : R) < realY0 * (n : R) + 5) ∧
    Erdos1033Asymptotic :=
  EndToEndMasterAssemblyV3.erdos_1033_end_to_end_master_v3
    HalfSupportToBand0Complete.once2Residual
    (fun F uniq lex _ top b _ band _ q h br _ =>
      HalfSupportToBands1To8Final16Closure.allRootsExcluded F.equalRowCost top
        (HalfSupportToBands1To8Closure.selectedBottomSat F uniq lex top) q b band h br)

/-- Below the threshold there is no dense step maximizer; the density is at most one half. -/
theorem erdos_1033_upper_bound :
    ∀ n : Nat, (hn : 0 < n) → ∀ β : R, β < realY0 →
      FiniteStepExactAllNBridge.NoDenseMaximizer n β ∧ maxDensity hn β ≤ 1 / 2 :=
  erdos_1033_unconditional.1

/-- The finite graph lower bound has no asymptotic loss. -/
theorem erdos_1033_lower_bound :
    ∀ {n : Nat}, 0 < n → ∀ G : FiniteSimpleGraph n, 4 * edgeCount G > n ^ 2 →
      ∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R) :=
  erdos_1033_unconditional.2.1

/-- For every `n ≥ 100`, one edge above the threshold suffices for additive-five sharpness. -/
theorem erdos_1033_lower_bound_sharpness :
    ∀ n : Nat, 100 ≤ n → ∃ G : FiniteSimpleGraph n,
      edgeCount G = n ^ 2 / 4 + 1 ∧ 4 * edgeCount G > n ^ 2 ∧
      (∃ u v w, Triangle G u v w) ∧
      (∀ u v w, Triangle G u v w → (G.triDegSum u v w : R) < realY0 * (n : R) + 5) ∧
      (G.maxTriDegSum : R) < realY0 * (n : R) + 5 :=
  erdos_1033_unconditional.2.2.1

theorem erdos_1033_asymptotic : Erdos1033Asymptotic :=
  erdos_1033_unconditional.2.2.2

theorem erdos_1033_asymptotic_lower : AsymptoticLower := erdos_1033_asymptotic.1
theorem erdos_1033_asymptotic_upper : AsymptoticUpper := erdos_1033_asymptotic.2

end Erdos1033.Erdos1033Unconditional

namespace Erdos1033
export Erdos1033Unconditional
  (erdos_1033_unconditional erdos_1033_upper_bound erdos_1033_lower_bound
   erdos_1033_lower_bound_sharpness erdos_1033_asymptotic
   erdos_1033_asymptotic_lower erdos_1033_asymptotic_upper)
end Erdos1033

export Erdos1033.Erdos1033Unconditional
  (erdos_1033_unconditional erdos_1033_upper_bound erdos_1033_lower_bound
   erdos_1033_lower_bound_sharpness erdos_1033_asymptotic
   erdos_1033_asymptotic_lower erdos_1033_asymptotic_upper)
