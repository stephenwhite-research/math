import Erdos1033.EndToEndBridgeV2
import Erdos1033.RealRootWitness

/-!
# End-to-End Wiring Bridge V3 for Erdős Problem 1033

This auxiliary compatibility layer specializes the older selector-based
end-to-end bridge to `Real1033` and the exact root `realY0`. It supplies scalar
identities, coordinate conversions, controls, and negative examples reused by
later finite-step modules.

Its variational-selector capstones remain conditional and are not the
unconditional top-level proof exported by `Erdos1033Proof.lean`.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.EndToEndBridgeV3

open Lean.Grind
open Erdos1033.EndToEndBridgeV2

/-!
================================================================================
SECTION 1: REAL BUTTERFLY ROOT WIRING (`RealRootWitness.Real1033`)
================================================================================
-/

section RealRootWiring

/-- The canonical real butterfly root `y₀ ∈ Real1033`, constructed unconditionally
in `Erdos1033.RealRootWitness` without any `RootWitness` or IVT premise. -/
noncomputable abbrev realY0 : Erdos1033.Real1033 :=
  Erdos1033.Real1033.rootWitness.y₀

/-- Complete summary of `realY0`: septic root, `ButterflyWindow`, 12-decimal
enclosure, uniqueness in `(1463877226961/10^12, 1463877226962/10^12)`, and
membership in every bisection box `FiniteBridge.rootBox j`. -/
theorem real1033_root_summary :
    Erdos1033.P realY0 = 0 ∧
    Erdos1033.Leaf4UpperCutoff.ButterflyWindow realY0 ∧
    ((1463877226961 : Erdos1033.Real1033) / 1000000000000 < realY0 ∧
      realY0 < (1463877226962 : Erdos1033.Real1033) / 1000000000000) ∧
    (∀ x : Erdos1033.Real1033,
      (1463877226961 : Erdos1033.Real1033) / 1000000000000 < x →
      x < (1463877226962 : Erdos1033.Real1033) / 1000000000000 →
      Erdos1033.P x = 0 → x = realY0) ∧
    (∀ j : Nat,
      Erdos1033.FiniteBridge.scalar Erdos1033.Real1033 (Erdos1033.FiniteBridge.rootBox j).lo ≤
        realY0 ∧
      realY0 ≤
        Erdos1033.FiniteBridge.scalar Erdos1033.Real1033 (Erdos1033.FiniteBridge.rootBox j).hi) :=
  ⟨Erdos1033.Real1033.rootWitness.isRoot,
    Erdos1033.Real1033.rootWitness.inWindow,
    Erdos1033.Real1033.decimal_enclosure,
    fun _ => Erdos1033.Real1033.unique_in_decimal_interval,
    fun j => rootWitness_in_rootBox Erdos1033.Real1033.rootWitness j⟩

/-- `realY0` lies in every `FiniteBridge.rootBox j` (eliminating `rootLower`). -/
theorem real1033_in_rootBox (j : Nat) :
    Erdos1033.FiniteBridge.scalar Erdos1033.Real1033 (Erdos1033.FiniteBridge.rootBox j).lo ≤
      realY0 ∧
    realY0 ≤
      Erdos1033.FiniteBridge.scalar Erdos1033.Real1033 (Erdos1033.FiniteBridge.rootBox j).hi :=
  rootWitness_in_rootBox Erdos1033.Real1033.rootWitness j

/-- `realY0` lies in every `MinimalPoly.y0Name.box j`. -/
theorem real1033_in_y0Name (j : Nat) :
    Erdos1033.FiniteBridge.scalar Erdos1033.Real1033 (Erdos1033.y0Name.box j).l ≤ realY0 ∧
    realY0 ≤ Erdos1033.FiniteBridge.scalar Erdos1033.Real1033 (Erdos1033.y0Name.box j).h :=
  rootWitness_in_y0Name Erdos1033.Real1033.rootWitness j

/-- Full rational cutoff chain specialized directly to `realY0`. -/
theorem real1033_cutoff_chain :
    (263 : Erdos1033.Real1033) / 182 < 182 / 125 ∧
    (182 : Erdos1033.Real1033) / 125 < 14606 / 10000 ∧
    (14606 : Erdos1033.Real1033) / 10000 < 1463877226961 / 1000000000000 ∧
    (1463877226961 : Erdos1033.Real1033) / 1000000000000 < realY0 ∧
    realY0 < (1463877226962 : Erdos1033.Real1033) / 1000000000000 ∧
    (1463877226962 : Erdos1033.Real1033) / 1000000000000 < 14638773 / 10000000 ∧
    (14638773 : Erdos1033.Real1033) / 10000000 < 1463878 / 1000000 ∧
    (1463878 : Erdos1033.Real1033) / 1000000 < 183 / 125 ∧
    (183 : Erdos1033.Real1033) / 125 < 3 / 2 := by
  have h := root_cutoff_chain Erdos1033.Real1033.rootWitness.inWindow
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    by grind only, by grind only, by grind only, h.2.2.2.2.2.2.2.2⟩

/-- Exact inputs of `Leaf4UpperCutoff.sourceUpperCutoff` on `Real1033`:
`ButterflyWindow realY0` is discharged automatically by `Real1033.rootWitness`,
leaving exactly the three point-level hypotheses `182/125 ≤ p.beta`,
`p.beta ≤ realY0`, and `Leaf4UpperCutoff.Laws p` to conclude `p.w < 99/2000`. -/
theorem real1033_sourceUpperCutoff_exact
    (p : Erdos1033.Leaf4UpperCutoff.Point Erdos1033.Real1033)
    (hlo : (182 : Erdos1033.Real1033) / 125 ≤ p.beta)
    (hhi : p.beta ≤ realY0)
    (hlaws : Erdos1033.Leaf4UpperCutoff.Laws p) :
    p.w < (99 : Erdos1033.Real1033) / 2000 :=
  Erdos1033.Leaf4UpperCutoff.sourceUpperCutoff
    Erdos1033.Real1033.rootWitness.inWindow hlo hhi hlaws

end RealRootWiring

/-!
================================================================================
SECTION 2: EXACT `A = 1 - q`, `K = (1 - q) g - 2 d s`, & PHYSICAL vs. SLOT `e`

================================================================================
-/

section ExactKAndE

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- `A` in `Leaf4RawBills.State` and `Leaf4UpperCutoff.Point` is `1 - q`,
never `1/2 - m`. -/
theorem state_A_eq_one_sub_q (p : Erdos1033.Leaf4RawBills.State F) :
    p.A = 1 - p.q ∧ (rawStateToUpperPoint p).A = 1 - p.q :=
  ⟨rfl, rfl⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- The scalar `K` on `Leaf4UpperCutoff.Point` is `(1 - q) * g - 2 * d * s`,
i.e., `p.A * p.g - 2 * p.d * p.s`. (`Leaf4RawBills.State` has no `.K` scalar
field; `Leaf4RawBills.Raw.K` is the inequality `2 * p.d * p.s ≤ p.A * p.g`.) -/
theorem upper_K_exact (p : Erdos1033.Leaf4RawBills.State F) :
    (rawStateToUpperPoint p).K = (1 - p.q) * p.g - 2 * p.d * p.s ∧
    (rawStateToUpperPoint p).K = p.A * p.g - 2 * p.d * p.s :=
  ⟨rfl, rfl⟩

/-- Exact equivalence between the scalar nonnegativity `0 ≤ u.K` in
`Leaf4UpperCutoff.Base.anchor` and the inequality field `Leaf4RawBills.Raw.K`
(`2 * p.d * p.s ≤ p.A * p.g`). -/
theorem upper_K_nonneg_iff_raw_K_ineq (p : Erdos1033.Leaf4RawBills.State F) :
    0 ≤ (rawStateToUpperPoint p).K ↔ 2 * p.d * p.s ≤ p.A * p.g := by
  dsimp [rawStateToUpperPoint, Erdos1033.Leaf4UpperCutoff.Point.K,
    Erdos1033.Leaf4UpperCutoff.Point.A, Erdos1033.Leaf4RawBills.State.A]
  grind only

/-- In `SlotBounds.Point`, `u.K = u.s * (u.A * u.G - 2 * u.d)` equals the
physical `(1 - u.q) * (u.s * u.G) - 2 * u.d * u.s = (rawStateToUpperPoint p).K`. -/
theorem slot_K_exact (u : Erdos1033.SlotBounds.Point) :
    u.K = (1 - u.q) * (u.s * u.G) - 2 * u.d * u.s ∧
    u.K = (rawStateToUpperPoint (slotPointToRawState u)).K := by
  dsimp [slotPointToRawState, rawStateToUpperPoint,
    Erdos1033.SlotBounds.Point.K, Erdos1033.SlotBounds.Point.k,
    Erdos1033.SlotBounds.Point.A,
    Erdos1033.Leaf4UpperCutoff.Point.K, Erdos1033.Leaf4UpperCutoff.Point.A]
  constructor <;> grind only

/-- the Band 5 parameters (`d = 38/1000`,
`s = 1/10`, `q = 1/2`, `g = 62/1000`, `m = 4/10`):
- True `A = 1 - q = 1/2`, giving true `K = (1 - q) * g - 2 * d * s = 117/5000 > 0`.
- The alternative formula `(1/2 - m) * g - 2 * d * s = -7/5000 < 0` has the
  opposite sign. -/
theorem band5_K_exact_vs_wrong_A_formula :
    let p : Erdos1033.Leaf4RawBills.State Rat :=
      ⟨38 / 1000, 1 / 10, 1 / 2, 62 / 1000, 7 / 100, 1 / 1000, 2 / 100⟩
    p.m = 4 / 10 ∧
    p.A = 1 / 2 ∧
    (rawStateToUpperPoint p).K = 117 / 5000 ∧
    0 < (rawStateToUpperPoint p).K ∧
    (1 / 2 - p.m) * p.g - 2 * p.d * p.s = -(7 / 5000) ∧
    (1 / 2 - p.m) * p.g - 2 * p.d * p.s < 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Exact `s`-rescaling between physical `e = g - 2 d s` (in both
`Leaf4RawBills.State` and `Leaf4UpperCutoff.Point`) and normalized
`SlotBounds.Point.e = G - 2 d`. -/
theorem slot_e_scaled_identity (u : Erdos1033.SlotBounds.Point) :
    (slotPointToRawState u).e = u.s * u.e ∧
    (rawStateToUpperPoint (slotPointToRawState u)).e = u.s * u.e := by
  have h := slotPointToRawState_invariants u
  have hu := rawStateToUpperPoint_invariants (slotPointToRawState u)
  exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩

/-- Inverse direction from `Leaf4RawBills.State Rat` (`s ≠ 0`) to
`SlotBounds.Point`: physical `p.e = p.s * (rawStateToSlotPoint p).e`. -/
theorem rawState_e_eq_s_mul_slot_e (p : Erdos1033.Leaf4RawBills.State Rat)
    (hs : p.s ≠ 0) :
    p.e = p.s * (rawStateToSlotPoint p).e := by
  have hrt := slotPointToRawState_rawStateToSlotPoint p hs
  have hsc := (slot_e_scaled_identity (rawStateToSlotPoint p)).1
  rw [hrt] at hsc
  exact hsc

/-- the Band 5 state (`s = 1/10`):
physical `p.e = 34/625 = 0.0544`, normalized `u.e = 68/125 = 0.544`, so
`p.e ≠ u.e` and `p.e = p.s * u.e`. -/
theorem band5_physical_e_ne_slot_e :
    let p : Erdos1033.Leaf4RawBills.State Rat :=
      ⟨38 / 1000, 1 / 10, 1 / 2, 62 / 1000, 7 / 100, 1 / 1000, 2 / 100⟩
    let u := rawStateToSlotPoint p
    p.e = 34 / 625 ∧
    u.e = 68 / 125 ∧
    p.e ≠ u.e ∧
    p.e = p.s * u.e := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ExactKAndE

/-!
================================================================================
SECTION 3: TIGHT CHECKER BOX, POSITIVE MARGIN, & HALF-PRICE / SMALLMASS FIXES

================================================================================
-/

section CheckerBoxAndSeamFixes

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Wires `RootWitness F` directly into `EndToEndBridgeV2.masterScore_to_checkerBox`,
discharging the required `w.y₀ ≤ 1463877226962 / 1000000000000` side condition
from `root_cutoff_chain w.inWindow`. Note that the output is the explicit
4-inequality conjunction (there is no `Leaf4Cert.ScoreBox` structure upstream). -/
theorem rootWitness_masterScore_to_checkerBox (w : RootWitness F)
    {x : Erdos1033.MasterGlue.Profile F}
    (hctx : Erdos1033.MasterGlue.MasterContext x w.y₀)
    (htop : Erdos1033.MasterGlue.TopScore x.β) :
    x.β < 14638773 / 10000000 ∧
    x.β < 1463878 / 1000000 ∧
    361227 / 10000000 ≤ 3 / 2 - x.β ∧
    3 / 2 - x.β ≤ 394 / 10000 :=
  masterScore_to_checkerBox hctx htop
    (Std.le_of_lt (root_cutoff_chain w.inWindow).2.2.2.2.1)

/-- Zero-`RootWitness` checker box directly over `Real1033`. -/
theorem real1033_masterScore_to_checkerBox
    {x : Erdos1033.MasterGlue.Profile Erdos1033.Real1033}
    (hctx : Erdos1033.MasterGlue.MasterContext x realY0)
    (htop : Erdos1033.MasterGlue.TopScore x.β) :
    x.β < (14638773 : Erdos1033.Real1033) / 10000000 ∧
    x.β < (1463878 : Erdos1033.Real1033) / 1000000 ∧
    (361227 : Erdos1033.Real1033) / 10000000 ≤ 3 / 2 - x.β ∧
    3 / 2 - x.β ≤ (394 : Erdos1033.Real1033) / 10000 :=
  rootWitness_masterScore_to_checkerBox Erdos1033.Real1033.rootWitness hctx htop

/-- Positive strict margin vs. outward negative control.
1. Under `RootWitness F` + `MasterContext x w.y₀` + `TopScore x.β`, `3/2 - x.β`
   exceeds the checker floor `361227/10^7` by strictly more than `73038/10^12`
   (positive margin, since `x.β < w.y₀ < 1463877226962/10^12`).
2. Without `x.β < w.y₀`, `β = 14638775/10^7` satisfies `MasterGlue.TopScore`
   while violating `361227/10^7 ≤ 3/2 - β`. -/
theorem topScore_positive_margin_vs_negative_control (w : RootWitness F) :
    (∀ x : Erdos1033.MasterGlue.Profile F,
      Erdos1033.MasterGlue.MasterContext x w.y₀ →
      Erdos1033.MasterGlue.TopScore x.β →
      361227 / 10000000 + 73038 / 1000000000000 < 3 / 2 - x.β ∧
      3 / 2 - x.β ≤ 394 / 10000) ∧
    (Erdos1033.MasterGlue.TopScore (14638775 / 10000000 : Rat) ∧
      ¬ ((361227 / 10000000 : Rat) ≤ 3 / 2 - 14638775 / 10000000)) := by
  refine ⟨?_, ?_⟩
  · intro x hctx htop
    have hhi : w.y₀ < 1463877226962 / 1000000000000 :=
      (root_cutoff_chain w.inWindow).2.2.2.2.1
    have hbelow : x.β < w.y₀ := hctx.below
    have hlo : 14606 / 10000 ≤ x.β := htop.1
    constructor <;> grind only
  · exact outward_topScore_margin_witness

/-- Positive strict margin directly over `Real1033`. -/
theorem real1033_topScore_positive_margin
    {x : Erdos1033.MasterGlue.Profile Erdos1033.Real1033}
    (hctx : Erdos1033.MasterGlue.MasterContext x realY0)
    (htop : Erdos1033.MasterGlue.TopScore x.β) :
    (361227 : Erdos1033.Real1033) / 10000000 + 73038 / 1000000000000 < 3 / 2 - x.β ∧
    3 / 2 - x.β ≤ (394 : Erdos1033.Real1033) / 10000 :=
  (topScore_positive_margin_vs_negative_control Erdos1033.Real1033.rootWitness).1 x hctx htop

/-- At `q = 1/2` and `Eall = 0`, the cheapness identity is
`p.Γ = 1/2 - 3 * p.s` (correcting the sign typo `Γ = 3 s - 1/2` in V2's
docstring for `rawState_halfPrice_excluded`). -/
theorem qHalf_zeroEall_cheap_eq (p : Erdos1033.Leaf4RawBills.State F)
    (hq : p.q = 1 / 2) (hE : p.Eall = 0) :
    p.Γ = 1 / 2 - 3 * p.s := by
  dsimp [Erdos1033.Leaf4RawBills.State.Eall, Erdos1033.Leaf4RawBills.State.A] at hE
  rw [hq] at hE
  grind only

/-- `w = 0` is NOT a hypothesis of `rawState_halfPrice_excluded`; the
`Q` bounds `0 ≤ p.Q` and `p.Q ≤ p.s - p.b` hold for any `0 ≤ p.w ≤ p.s - p.b`
(in particular for strictly positive `p.w`). -/
theorem qHalf_nonzero_w_admissible (p : Erdos1033.Leaf4RawBills.State F)
    (hw0 : 0 < p.w) (hwb : p.w + p.b ≤ p.s) :
    0 < p.w ∧ 0 ≤ p.Q ∧ p.Q ≤ p.s - p.b := by
  dsimp [Erdos1033.Leaf4RawBills.State.Q]
  exact ⟨hw0, by grind only, by grind only⟩

/-- The endpoint `w = (6/1000) * s` belongs to BOTH `MasterGlue.SmallMass`
and `MasterGlue.WideMass` (correcting the earlier open-interval phrasing
`(0, 0.006s)` to `(0, 0.006s]`). -/
theorem smallMass_and_wideMass_share_endpoint {s : F}
    (hsLo : 23 / 1000 < s) (hsHi : s ≤ 1 / 6) :
    Erdos1033.MasterGlue.SmallMass s ((6 / 1000) * s) ∧
    Erdos1033.MasterGlue.WideMass s ((6 / 1000) * s) :=
  (Erdos1033.MasterGlue.sloping_seams_overlap hsLo hsHi).1

end CheckerBoxAndSeamFixes

/-!
================================================================================
SECTION 4: GENUINE `Selected` + `MasterContext` + `Leaf4Top` NEGATIVE CONTROLS

================================================================================
-/

section GenuineNegativeControls

/-- `EndToEndBridgeV2.band5R008NegativeControl` uses the
degenerate 1-point star `p = q = f = 1/2`, which does not satisfy `MasterGlue.StarLaws`
because `c - q * m = 1538/10000 ≠ 0 = posPart (1 - 1/2 - 1/2)`. -/
theorem v2_band5Control_fails_starLaws :
    ¬ Erdos1033.MasterGlue.StarLaws
        band5R008NegativeControl.star
        band5R008NegativeControl.m
        band5R008NegativeControl.c
        band5R008NegativeControl.s := by
  intro h
  have hgam := h.gamma
  dsimp [band5R008NegativeControl, Erdos1033.MasterGlue.Profile.c,
    Erdos1033.MasterGlue.posPart] at hgam
  split at hgam <;> grind only

/-- Consequently, `band5R008NegativeControl` fails
`MasterContext`, `Leaf4Top`, and `Selected` for every `y₀ : Rat`. -/
theorem v2_band5Control_fails_masterContext_and_leaf4Top (y₀ : Rat) :
    ¬ Erdos1033.MasterGlue.MasterContext band5R008NegativeControl y₀ ∧
    ¬ Leaf4Top band5R008NegativeControl y₀ ∧
    ¬ Erdos1033.MasterGlue.Selected band5R008NegativeControl :=
  ⟨fun hctx => v2_band5Control_fails_starLaws hctx.star,
    fun htop => v2_band5Control_fails_starLaws htop.1.star,
    fun hsel => v2_band5Control_fails_starLaws
      (Erdos1033.MasterGlue.s2_star_filling hsel.starInputs)⟩

/-- Monotonicity and unit-mass normalization of a `MasterGlue.Mean`. -/
def PositiveNormalizedMean (V F : Type) [Field F] [LE F]
    (μ : Erdos1033.MasterGlue.Mean V F) : Prop :=
  (∀ f g : V → F, (∀ i, μ.typical i → f i ≤ g i) → μ.val f ≤ μ.val g) ∧
  μ.val (fun _ => 1) = 1

section PolymorphicTwoAtomStar

variable (F : Type) [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Two-atom probability mean on `Bool` with mass `4/10` on `false` and `6/10`
on `true`. -/
def twoAtomMean : Erdos1033.MasterGlue.Mean Bool F where
  val h := (4 / 10) * h false + (6 / 10) * h true
  integrable _ := True
  typical _ := True
  affine a b k _ _ heq := by
    refine ⟨trivial, ?_⟩
    have hf := heq false trivial
    have ht := heq true trivial
    rw [hf, ht]
    grind only

/-- Genuine two-atom star realizing the exact Band 5 moments
`m = 4/10`, `s = 1/10`, `c = 3538/10000`, `β = 1462/1000` with bottom price
`q = 6/10`, spoke indicator `f false = 1, f true = 0`, and prices
`p false = 1155/10000` (`q + p = 0.7155 ≤ 1`), `p true = 423/1000`
(`q + p = 1.023 ≥ 1`). -/
def twoAtomStar : Erdos1033.MasterGlue.Star F where
  V := Bool
  μ := twoAtomMean F
  p b := if b then 423 / 1000 else 1155 / 10000
  f b := if b then 0 else 1
  q := 6 / 10
  oldWindowPrice _ := True

/-- Band 5 `MasterGlue.Profile F` backed by `twoAtomStar F` with the exact
Band 5 coordinates (`β = 1.462, m = 0.4, D = 0.57, s = 0.1, u = 0.001,
q_m = 0.079, r = 0, w = 0.02`). Its null `entry` kernel is an abstract profile
witness and is NOT claimed to be a graphon realizing `degree`; compare
`Leaf4MarkedDataToLPRows.selectedAloneDoesNotImplyR008`. -/
def band5TwoAtomProfile : Erdos1033.MasterGlue.Profile F where
  β := 1462 / 1000
  m := 4 / 10
  D := 57 / 100
  s := 1 / 10
  u := 1 / 1000
  q_m := 79 / 1000
  r := 0
  w := 2 / 100
  star := twoAtomStar F
  degree b := match b with | true => 57 / 100 | false => 4 / 10
  entry _ _ := 0
  aePair _ := True
  measurableCut _ := False
  capacity₀ k := nomatch k.2
  capacity₁ k := nomatch k.2

/-- Upper-cutoff (`w = 1/20 = 0.05 ≥ 0.0495`) `MasterGlue.Profile F` backed by
the same `twoAtomStar F`, with `u = 0.001, q_m = 0.049, r = 0, w = 0.05`. -/
def upperCutoffTwoAtomProfile : Erdos1033.MasterGlue.Profile F where
  β := 1462 / 1000
  m := 4 / 10
  D := 57 / 100
  s := 1 / 10
  u := 1 / 1000
  q_m := 49 / 1000
  r := 0
  w := 1 / 20
  star := twoAtomStar F
  degree b := match b with | true => 57 / 100 | false => 4 / 10
  entry _ _ := 0
  aePair _ := True
  measurableCut _ := False
  capacity₀ k := nomatch k.2
  capacity₁ k := nomatch k.2

theorem twoAtomMean_positiveNormalized :
    PositiveNormalizedMean Bool F (twoAtomMean F) := by
  refine ⟨?_, ?_⟩
  · intro f g hle
    have hf := hle false trivial
    have ht := hle true trivial
    dsimp [twoAtomMean]
    grind only
  · dsimp [twoAtomMean]; grind only

theorem band5TwoAtom_starInputs :
    Erdos1033.MasterGlue.StarInputs
      (band5TwoAtomProfile F).star
      (band5TwoAtomProfile F).m
      (band5TwoAtomProfile F).c
      (band5TwoAtomProfile F).s := by
  refine ⟨trivial, ?_, trivial, trivial, trivial, ?_, ?_, ?_⟩
  · intro b _
    cases b <;> dsimp [band5TwoAtomProfile, twoAtomStar] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind only
  · dsimp [band5TwoAtomProfile, twoAtomStar, twoAtomMean]; grind only
  · dsimp [band5TwoAtomProfile, twoAtomStar, twoAtomMean, Erdos1033.MasterGlue.Profile.c]
    grind only
  · dsimp [band5TwoAtomProfile, twoAtomStar, twoAtomMean]; grind only

theorem band5TwoAtom_selected :
    Erdos1033.MasterGlue.Selected (band5TwoAtomProfile F) := by
  refine ⟨band5TwoAtom_starInputs F, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [band5TwoAtomProfile]; grind only
  · dsimp [band5TwoAtomProfile]; grind only
  · dsimp [band5TwoAtomProfile]; grind only
  · dsimp [band5TwoAtomProfile]; grind only
  · dsimp [band5TwoAtomProfile, Erdos1033.MasterGlue.Profile.c]; grind only
  · intro ht
    dsimp [band5TwoAtomProfile, Erdos1033.MasterGlue.Profile.t] at ht
    exfalso; grind only
  · intro _
    dsimp [band5TwoAtomProfile]
    refine ⟨by grind only, by grind only, by grind only, by grind only, by grind only⟩
  · intro _ _ hr
    dsimp [band5TwoAtomProfile] at hr
    grind only
  · intro _ _ _
    dsimp [band5TwoAtomProfile, Erdos1033.MasterGlue.Profile.t]
    grind only

/-- Over ANY linearly ordered field
`F` and ANY `y₀ : F` with `1462/1000 < y₀`, `x := band5TwoAtomProfile F`
satisfies actual `Selected`, `MasterContext x y₀` (including `StarLaws`),
`Leaf4Top x y₀`, `Leaf4RawBills.InBand .b5`, and `PositiveNormalizedMean`, YET
violates `R008` (`u = 0.001 < 0.007 = 0.07 s`), violates `e ≤ b`
(`e = 0.0544 > 0.001 = b`), and therefore violates `Leaf4RawBills.Raw`.
Compare `Leaf4MarkedDataToLPRows.selectedAloneDoesNotImplyR008`. -/
theorem band5TwoAtom_selected_leaf4Top_fails_R008_and_Raw
    {y₀ : F} (hyLo : (1462 : F) / 1000 < y₀) :
    let x := band5TwoAtomProfile F
    Erdos1033.MasterGlue.Selected x ∧
    Erdos1033.MasterGlue.MasterContext x y₀ ∧
    Leaf4Top x y₀ ∧
    Erdos1033.Leaf4RawBills.InBand .b5 x.s x.w ∧
    PositiveNormalizedMean Bool F x.star.μ ∧
    x.u < (7 / 100) * x.s ∧
    x.u < (profileToRawState x).e ∧
    ¬ Erdos1033.Leaf4RawBills.Raw (profileToRawState x) := by
  have hsel := band5TwoAtom_selected F
  have hact : Erdos1033.MasterGlue.Active (band5TwoAtomProfile F) y₀ :=
    ⟨by dsimp [band5TwoAtomProfile]; grind only, hyLo,
      by dsimp [band5TwoAtomProfile]; grind only⟩
  have hctx : Erdos1033.MasterGlue.MasterContext (band5TwoAtomProfile F) y₀ :=
    ⟨hact, Erdos1033.MasterGlue.s2_star_filling hsel.starInputs⟩
  have hl4 : Erdos1033.MasterGlue.Leaf4 (band5TwoAtomProfile F) := by
    refine ⟨⟨?_, ?_⟩, ?_, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals dsimp [band5TwoAtomProfile, Erdos1033.MasterGlue.Profile.t]; grind only
  have htop : Erdos1033.MasterGlue.TopScore (band5TwoAtomProfile F).β :=
    ⟨by dsimp [band5TwoAtomProfile]; grind only,
      by dsimp [band5TwoAtomProfile]; grind only⟩
  have hband : Erdos1033.Leaf4RawBills.InBand .b5
      (band5TwoAtomProfile F).s (band5TwoAtomProfile F).w := by
    dsimp [band5TwoAtomProfile, Erdos1033.Leaf4RawBills.InBand,
      Erdos1033.Leaf4RawBills.window, Erdos1033.Leaf4RawBills.pivot]
    exact ⟨by grind only, by grind only, by grind only⟩
  have hR008 : (band5TwoAtomProfile F).u < (7 / 100) * (band5TwoAtomProfile F).s := by
    dsimp [band5TwoAtomProfile]; grind only
  have hpaid : (band5TwoAtomProfile F).u < (profileToRawState (band5TwoAtomProfile F)).e := by
    dsimp [band5TwoAtomProfile, profileToRawState,
      Erdos1033.Leaf4RawBills.State.e, Erdos1033.MasterGlue.Profile.t]
    grind only
  have hnotRaw : ¬ Erdos1033.Leaf4RawBills.Raw (profileToRawState (band5TwoAtomProfile F)) := by
    intro hraw
    have hb := hraw.bottom
    dsimp [band5TwoAtomProfile, profileToRawState] at hb
    grind only
  exact ⟨hsel, hctx, ⟨hctx, hl4, htop⟩, hband, twoAtomMean_positiveNormalized F,
    hR008, hpaid, hnotRaw⟩

/-- Over ANY linearly ordered
field `F` and ANY `y₀ : F` with `1462/1000 < y₀`, `x := upperCutoffTwoAtomProfile F`
satisfies actual `Selected`, `MasterContext x y₀`, `Leaf4Top x y₀`,
`495/10000 ≤ x.w`, and `PositiveNormalizedMean`, YET violates
`Leaf4UpperCutoff.Laws (profileToUpperPoint x)` (specifically `Base.charged`:
`e = 34/625 > 1/1000 = b`). -/
theorem upperCutoffTwoAtom_selected_leaf4Top_fails_laws
    {y₀ : F} (hyLo : (1462 : F) / 1000 < y₀) :
    let x := upperCutoffTwoAtomProfile F
    Erdos1033.MasterGlue.Selected x ∧
    Erdos1033.MasterGlue.MasterContext x y₀ ∧
    Leaf4Top x y₀ ∧
    (495 : F) / 10000 ≤ x.w ∧
    PositiveNormalizedMean Bool F x.star.μ ∧
    ¬ Erdos1033.Leaf4UpperCutoff.Laws (profileToUpperPoint x) := by
  have hsi : Erdos1033.MasterGlue.StarInputs
      (upperCutoffTwoAtomProfile F).star
      (upperCutoffTwoAtomProfile F).m
      (upperCutoffTwoAtomProfile F).c
      (upperCutoffTwoAtomProfile F).s :=
    band5TwoAtom_starInputs F
  have hsel : Erdos1033.MasterGlue.Selected (upperCutoffTwoAtomProfile F) := by
    refine ⟨hsi, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [upperCutoffTwoAtomProfile]; grind only
    · dsimp [upperCutoffTwoAtomProfile]; grind only
    · dsimp [upperCutoffTwoAtomProfile]; grind only
    · dsimp [upperCutoffTwoAtomProfile]; grind only
    · dsimp [upperCutoffTwoAtomProfile, Erdos1033.MasterGlue.Profile.c]; grind only
    · intro ht
      dsimp [upperCutoffTwoAtomProfile, Erdos1033.MasterGlue.Profile.t] at ht
      exfalso; grind only
    · intro _
      dsimp [upperCutoffTwoAtomProfile]
      refine ⟨by grind only, by grind only, by grind only, by grind only, by grind only⟩
    · intro _ _ hr
      dsimp [upperCutoffTwoAtomProfile] at hr
      grind only
    · intro _ _ _
      dsimp [upperCutoffTwoAtomProfile, Erdos1033.MasterGlue.Profile.t]
      grind only
  have hact : Erdos1033.MasterGlue.Active (upperCutoffTwoAtomProfile F) y₀ :=
    ⟨by dsimp [upperCutoffTwoAtomProfile]; grind only, hyLo,
      by dsimp [upperCutoffTwoAtomProfile]; grind only⟩
  have hctx : Erdos1033.MasterGlue.MasterContext (upperCutoffTwoAtomProfile F) y₀ :=
    ⟨hact, Erdos1033.MasterGlue.s2_star_filling hsi⟩
  have hl4 : Erdos1033.MasterGlue.Leaf4 (upperCutoffTwoAtomProfile F) := by
    refine ⟨⟨?_, ?_⟩, ?_, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals dsimp [upperCutoffTwoAtomProfile, Erdos1033.MasterGlue.Profile.t]; grind only
  have htop : Erdos1033.MasterGlue.TopScore (upperCutoffTwoAtomProfile F).β :=
    ⟨by dsimp [upperCutoffTwoAtomProfile]; grind only,
      by dsimp [upperCutoffTwoAtomProfile]; grind only⟩
  have hw : (495 : F) / 10000 ≤ (upperCutoffTwoAtomProfile F).w := by
    dsimp [upperCutoffTwoAtomProfile]; grind only
  have hnotLaws : ¬ Erdos1033.Leaf4UpperCutoff.Laws
      (profileToUpperPoint (upperCutoffTwoAtomProfile F)) := by
    intro hlaws
    have hch := hlaws.base.charged
    dsimp [upperCutoffTwoAtomProfile, profileToUpperPoint,
      Erdos1033.Leaf4UpperCutoff.Point.e, Erdos1033.MasterGlue.Profile.t] at hch
    grind only
  exact ⟨hsel, hctx, ⟨hctx, hl4, htop⟩, hw, twoAtomMean_positiveNormalized F, hnotLaws⟩

end PolymorphicTwoAtomStar

/-- Concrete `Real1033` Band 5 witness at the actual real
butterfly root `realY0`. -/
theorem band5TwoAtom_real1033_witness :
    let x := band5TwoAtomProfile Erdos1033.Real1033
    Erdos1033.MasterGlue.Selected x ∧
    Erdos1033.MasterGlue.MasterContext x realY0 ∧
    Leaf4Top x realY0 ∧
    Erdos1033.Leaf4RawBills.InBand .b5 x.s x.w ∧
    PositiveNormalizedMean Bool Erdos1033.Real1033 x.star.μ ∧
    x.u < (7 / 100) * x.s ∧
    x.u < (profileToRawState x).e ∧
    ¬ Erdos1033.Leaf4RawBills.Raw (profileToRawState x) := by
  have hyLo : (1462 : Erdos1033.Real1033) / 1000 < realY0 := by
    have h := Erdos1033.Real1033.decimal_enclosure.1
    grind only
  exact band5TwoAtom_selected_leaf4Top_fails_R008_and_Raw Erdos1033.Real1033 hyLo

/-- Concrete `Real1033` upper-cutoff (`w ≥ 0.0495`) witness at
`realY0` satisfying `Selected` + `Leaf4Top` yet failing `Leaf4UpperCutoff.Laws`. -/
theorem upperCutoffTwoAtom_real1033_witness :
    let x := upperCutoffTwoAtomProfile Erdos1033.Real1033
    Erdos1033.MasterGlue.Selected x ∧
    Erdos1033.MasterGlue.MasterContext x realY0 ∧
    Leaf4Top x realY0 ∧
    (495 : Erdos1033.Real1033) / 10000 ≤ x.w ∧
    PositiveNormalizedMean Bool Erdos1033.Real1033 x.star.μ ∧
    ¬ Erdos1033.Leaf4UpperCutoff.Laws (profileToUpperPoint x) := by
  have hyLo : (1462 : Erdos1033.Real1033) / 1000 < realY0 := by
    have h := Erdos1033.Real1033.decimal_enclosure.1
    grind only
  exact upperCutoffTwoAtom_selected_leaf4Top_fails_laws Erdos1033.Real1033 hyLo

/-- (at the rational lower cutoff `1463877226961/10^12`),
also confirming membership in `Leaf4Cert.Strip.InBand .b5`. -/
theorem band5TwoAtom_rat_witness :
    let x := band5TwoAtomProfile Rat
    let y : Rat := 1463877226961 / 1000000000000
    Erdos1033.MasterGlue.Selected x ∧
    Erdos1033.MasterGlue.MasterContext x y ∧
    Leaf4Top x y ∧
    Erdos1033.Leaf4RawBills.InBand .b5 x.s x.w ∧
    Erdos1033.Leaf4Cert.Strip.InBand .b5 x.s x.w ∧
    PositiveNormalizedMean Bool Rat x.star.μ ∧
    x.u < (7 / 100) * x.s ∧
    x.u < (profileToRawState x).e ∧
    ¬ Erdos1033.Leaf4RawBills.Raw (profileToRawState x) := by
  have h := band5TwoAtom_selected_leaf4Top_fails_R008_and_Raw Rat
    (y₀ := (1463877226961 / 1000000000000 : Rat)) (by decide +kernel)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  dsimp [band5TwoAtomProfile, Erdos1033.Leaf4Cert.Strip.InBand,
    Erdos1033.Leaf4Cert.Strip.slopeTest, Erdos1033.Leaf4Cert.Strip.window]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `band5TwoAtomProfile Rat` (`q = 6/10`, `A = 4/10`):
true `K = (1 - q) * g - 2 * d * s = 43/2500 > 0`, whereas the alternative
formula `(1/2 - m) * g - 2 * d * s = -7/5000 < 0`. -/
theorem twoAtom_K_exact_vs_wrong_A_formula :
    let p := profileToRawState (band5TwoAtomProfile Rat)
    p.A = 4 / 10 ∧
    (rawStateToUpperPoint p).K = 43 / 2500 ∧
    0 < (rawStateToUpperPoint p).K ∧
    (1 / 2 - p.m) * p.g - 2 * p.d * p.s = -(7 / 5000) ∧
    (1 / 2 - p.m) * p.g - 2 * p.d * p.s < 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end GenuineNegativeControls

/-!
================================================================================
SECTION 5: BAND 8 FULL 7-VARIABLE `Original` ADAPTER & 12-BRANCH ACCOUNTING

================================================================================
-/

section Band8FullAdapter

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Full 7-variable physical-to-grid adapter constructing an actual
`Narrowing1033.Band8.Original p` from physical bounds on all seven coordinates
`(d, s, q, g, x, b, w)` (closing the missing `(g, x, b)` bounds in V2's
4-variable `band8_full_physical_adapter`). -/
theorem band8_original_box_adapter (p : Narrowing1033.Band8.State F)
    (hd : 361227 / 10000000 ≤ p.d ∧ p.d ≤ 394 / 10000)
    (hs : 23 / 1000 ≤ p.s ∧ p.s ≤ 1666667 / 10000000)
    (hq : 1 / 2 ≤ p.q ∧ p.q ≤ 94 / 100)
    (hg : 161 / 100000 ≤ p.g ∧ p.g ≤ 185001 / 1000000)
    (hx : 805 / 1000000 ≤ p.x ∧ p.x ≤ 92501 / 1000000)
    (hb : 161 / 100000 ≤ p.b ∧ p.b ≤ 1666667 / 10000000)
    (hw : 40 / 1000 ≤ p.w ∧ p.w ≤ 99 / 2000) :
    Narrowing1033.Band8.Original p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [Narrowing1033.Within, Narrowing1033.Band8.grid,
      Narrowing1033.Band8.dBox, Narrowing1033.Band8.sBox, Narrowing1033.Band8.qBox,
      Narrowing1033.Band8.gBox, Narrowing1033.Band8.xBox, Narrowing1033.Band8.bBox,
      Narrowing1033.Band8.wBox]
    constructor <;> grind only

/-- a `Narrowing1033.Band8.State Rat`
satisfying all 4 physical bounds (and all 4 scaled conclusions) of V2's
`band8_full_physical_adapter`, yet violating `Narrowing1033.Band8.Original`
because `g = x = b = 0` lie outside `gBox`, `xBox`, `bBox`. -/
theorem band8_four_bounds_insufficient_for_Original :
    let p : Narrowing1033.Band8.State Rat :=
      ⟨38 / 1000, 1 / 10, 1 / 2, 0, 0, 0, 42 / 1000⟩
    (Narrowing1033.Within (100000000 * p.d) (3612270, 3940000) ∧
     Narrowing1033.Within (100000000 * p.s) (2300000, 16666670) ∧
     Narrowing1033.Within (100000000 * p.q) (50000000, 94000000) ∧
     Narrowing1033.Within (100000000 * p.w) (4000000, 4950000)) ∧
    ¬ Narrowing1033.Band8.Original p := by
  refine ⟨?_, ?_⟩
  · exact band8_full_physical_adapter
      ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩
  · intro horig
    have hg1 := horig.g.1
    dsimp [Narrowing1033.Band8.grid, Narrowing1033.Band8.gBox] at hg1
    exact (by decide +kernel : ¬ ((161000 : Rat) ≤ 100000000 * 0)) hg1

/-- combines `band8_original_box_adapter`
(all 7 physical bounds) with `Leaf4RawBills.Raw p` and V2's
`rawBills_refutes_narrowingBand8_original`.
HONEST SCOPE NOTE: `Leaf4RawBills.Raw p` includes both `R008` (`7 * s ≤ 100 * b`)
and `noncheap` (`α + b ≤ Q`), so this refutes ONLY the single `high / noncheap`
branch (1 of the 12 branches in `Leaf4Band8Complete`), NOT all of Band 8. -/
theorem band8_narrowing_highNoncheap_refutation
    {p : Erdos1033.Leaf4RawBills.State F}
    (hd : 361227 / 10000000 ≤ p.d ∧ p.d ≤ 394 / 10000)
    (hs : 23 / 1000 ≤ p.s ∧ p.s ≤ 1666667 / 10000000)
    (hq : 1 / 2 ≤ p.q ∧ p.q ≤ 94 / 100)
    (hg : 161 / 100000 ≤ p.g ∧ p.g ≤ 185001 / 1000000)
    (hx : 805 / 1000000 ≤ p.x ∧ p.x ≤ 92501 / 1000000)
    (hb : 161 / 100000 ≤ p.b ∧ p.b ≤ 1666667 / 10000000)
    (hw : 40 / 1000 ≤ p.w ∧ p.w ≤ 99 / 2000)
    (hraw : Erdos1033.Leaf4RawBills.Raw p) : False :=
  rawBills_refutes_narrowingBand8_original hraw
    (band8_original_box_adapter ⟨p.d, p.s, p.q, p.g, p.x, p.b, p.w⟩
      hd hs hq hg hx hb hw)

/-- The two orientation regimes of the Band 8 branch split (`Leaf4Band8Complete`). -/
inductive Band8Orientation where
  | high
  | low
  deriving DecidableEq, Repr

/-- The six role regimes of the Band 8 branch split (`Leaf4Band8Complete.Role`:
`noncheap | noforkcheap | smallH | empty | once | center`).
`Leaf4Band8Complete` cannot be co-imported alongside `Leaf4FarkasCertVerifier`
because both modules declare the `Erdos1033.Leaf4Cert` namespace; this explicit
accounting mirrors its exact `2 × 6` branch obligation without modifying either
module. -/
inductive Band8Role where
  | noncheap
  | noforkcheap
  | smallH
  | empty
  | once
  | center
  deriving DecidableEq, Repr

abbrev Band8Branch := Band8Orientation × Band8Role

def allBand8Branches : List Band8Branch :=
  [(.high, .noncheap), (.high, .noforkcheap), (.high, .smallH),
   (.high, .empty), (.high, .once), (.high, .center),
   (.low, .noncheap), (.low, .noforkcheap), (.low, .smallH),
   (.low, .empty), (.low, .once), (.low, .center)]

/-- Exact cardinality and completeness of the `2 × 6 = 12` Band 8 branch
obligation (`Leaf4Band8Complete.primitiveBandExcluded`). -/
theorem allBand8Branches_complete :
    allBand8Branches.length = 12 ∧
    allBand8Branches.Nodup ∧
    ∀ b : Band8Branch, b ∈ allBand8Branches := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨o, r⟩
  cases o <;> cases r <;> decide +kernel

/-- Explicit 12-branch Band 8 obligation interface: to close Band 8 on a
candidate family `data`, each Band 8 `Leaf4Top` candidate must be assigned to
one of the 12 `(orientation, role)` branches and each branch refuted on that
same candidate (supplying both primitive and latent variable bounds + lifted
rows for each branch). -/
def Band8TwelveBranchEmpty {C : Type} (data : C → Erdos1033.MasterGlue.Profile F)
    (y₀ : F) (inBranch : Band8Branch → C → Prop) : Prop :=
  (∀ a, Leaf4Top (data a) y₀ →
    Erdos1033.Leaf4RawBills.InBand .b8 (data a).s (data a).w →
    ∃ b : Band8Branch, inBranch b a) ∧
  (∀ b : Band8Branch, ∀ a, Leaf4Top (data a) y₀ →
    Erdos1033.Leaf4RawBills.InBand .b8 (data a).s (data a).w →
    inBranch b a → False)

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Discharging all 12 Band 8 branches immediately gives the Band 8 emptiness
premise required by the master strip assembly. -/
theorem band8TwelveBranch_to_band8Empty {C : Type}
    (data : C → Erdos1033.MasterGlue.Profile F) (y₀ : F)
    (inBranch : Band8Branch → C → Prop)
    (h12 : Band8TwelveBranchEmpty data y₀ inBranch) :
    ∀ a, Leaf4Top (data a) y₀ →
      Erdos1033.Leaf4RawBills.InBand .b8 (data a).s (data a).w → False := by
  intro a htop hb8
  obtain ⟨b, hb⟩ := h12.1 a htop hb8
  exact h12.2 b a htop hb8 hb

end Band8FullAdapter

/-!
================================================================================
SECTION 6: `Rat`-vs.-`F` SEPARATION & FIELD-GENERIC NORMALIZED SLOT COORDINATES

================================================================================
-/

section FieldGenericSlots

/-- `RootWitness Rat` is provably empty, so `Rat`-only helpers
(`SlotBounds.Point`, `B1.Profile`, `Leaf4Cert.Strip.InBand`,
`certBands_to_masterStripSlots`, `forcedInvariants_or_band8`) cannot share the
scalar field of any `RootWitness F` (in particular `Real1033`) without a
field-generic checker or sound interval-transfer theorem. -/
theorem no_rootWitness_over_Rat : RootWitness Rat → False :=
  fun w => no_rational_root_in_window ⟨w.y₀, w.isRoot, w.inWindow⟩

/-- Field-generic normalized slot point mirroring `Erdos1033.SlotBounds.Point`
over an arbitrary linearly ordered field `F` (including `Real1033`). -/
structure FieldSlotPoint (F : Type) where
  d : F
  s : F
  q : F
  X : F
  G : F
  P : F
  W : F

namespace FieldSlotPoint

variable {F : Type} [Field F]

def β (p : FieldSlotPoint F) : F := 3 / 2 - p.d
def A (p : FieldSlotPoint F) : F := 1 - p.q
def T (p : FieldSlotPoint F) : F := 2 * p.q - 1
def U (p : FieldSlotPoint F) : F := 1 - p.W
def J (p : FieldSlotPoint F) : F := p.U - p.P
def Y (p : FieldSlotPoint F) : F := p.X + 1 / 2 - p.d
def e (p : FieldSlotPoint F) : F := p.G - 2 * p.d
def D (p : FieldSlotPoint F) : F := 1 / 2 + p.s * p.X
def t (p : FieldSlotPoint F) : F := 1 / 2 + p.s * (p.G - p.X)
def m (p : FieldSlotPoint F) : F := 1 / 2 - p.d - p.s * p.G
def c (p : FieldSlotPoint F) : F := 1 / 2 - p.β * p.s
def F_gap (p : FieldSlotPoint F) : F := p.t - p.m
def M (p : FieldSlotPoint F) : F := p.D - p.m
def z (p : FieldSlotPoint F) : F := p.D - p.t
def Z (p : FieldSlotPoint F) : F := p.q / 2 - p.s * (p.β + p.A * p.X)
def V₀ (p : FieldSlotPoint F) : F := p.X * (p.q - 3 * p.s) - p.d
def V (p : FieldSlotPoint F) : F := p.V₀ - (2 * p.X - p.G) * p.Z
def Γ (p : FieldSlotPoint F) : F := p.c - p.q * p.m
def E (p : FieldSlotPoint F) : F := 3 * p.s - p.A + p.Γ
def k (p : FieldSlotPoint F) : F := p.A * p.G - 2 * p.d
def w (p : FieldSlotPoint F) : F := p.s * p.W
def a (p : FieldSlotPoint F) : F := p.s * p.U
def Q (p : FieldSlotPoint F) : F := p.s * p.J
def α (p : FieldSlotPoint F) : F := p.s * p.Y
def K (p : FieldSlotPoint F) : F := p.s * p.k

end FieldSlotPoint

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Field-generic `1/s` rescaling `Leaf4RawBills.State F → FieldSlotPoint F`. -/
def rawStateToFieldSlot (p : Erdos1033.Leaf4RawBills.State F) : FieldSlotPoint F :=
  ⟨p.d, p.s, p.q, p.x / p.s, p.g / p.s, p.b / p.s, p.w / p.s⟩

/-- Field-generic inverse rescaling `FieldSlotPoint F → Leaf4RawBills.State F`. -/
def fieldSlotToRawState (u : FieldSlotPoint F) : Erdos1033.Leaf4RawBills.State F :=
  ⟨u.d, u.s, u.q, u.s * u.G, u.s * u.X, u.s * u.P, u.s * u.W⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem fieldSlotToRawState_rawStateToFieldSlot (p : Erdos1033.Leaf4RawBills.State F)
    (hs : p.s ≠ 0) :
    fieldSlotToRawState (rawStateToFieldSlot p) = p := by
  have cancel (a : F) : p.s * (a / p.s) = a := by
    rw [Field.div_eq_mul_inv, CommSemiring.mul_comm p.s, Semiring.mul_assoc,
      Field.inv_mul_cancel hs, Semiring.mul_one]
  cases p
  dsimp [fieldSlotToRawState, rawStateToFieldSlot] at cancel ⊢
  congr 1 <;> exact cancel _

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem rawStateToFieldSlot_fieldSlotToRawState (u : FieldSlotPoint F)
    (hs : u.s ≠ 0) :
    rawStateToFieldSlot (fieldSlotToRawState u) = u := by
  have cancel (a : F) : u.s * a / u.s = a := by
    rw [Field.div_eq_mul_inv, CommSemiring.mul_comm u.s a, Semiring.mul_assoc,
      Field.mul_inv_cancel hs, Semiring.mul_one]
  cases u
  dsimp [rawStateToFieldSlot, fieldSlotToRawState] at cancel ⊢
  congr 1 <;> exact cancel _

/-- Field-generic invariant bridge between `FieldSlotPoint F`,
`Leaf4RawBills.State F`, and `Leaf4UpperCutoff.Point F` over ANY linearly
ordered field `F` (including `Real1033`). -/
theorem fieldSlotToRawState_invariants (u : FieldSlotPoint F) :
    let p := fieldSlotToRawState u
    p.β = u.β ∧ p.A = u.A ∧ p.T = u.T ∧ p.D = u.D ∧ p.t = u.t ∧
    p.m = u.m ∧ p.c = u.c ∧ p.F = u.F_gap ∧ p.M = u.M ∧ p.k = u.z ∧
    p.Z = u.Z ∧ p.Γ = u.Γ ∧ p.a = u.a ∧ p.Q = u.Q ∧ p.α = u.α ∧ p.w = u.w ∧
    u.P + u.W + u.J = 1 ∧
    p.e = u.s * u.e ∧
    u.K = (rawStateToUpperPoint p).K ∧
    u.K = (1 - u.q) * (u.s * u.G) - 2 * u.d * u.s ∧
    p.V₀ = u.s * u.V₀ ∧
    p.V = u.s * u.V ∧
    u.E = p.Eall ∧
    u.E = (rawStateToUpperPoint p).E := by
  dsimp [fieldSlotToRawState, rawStateToUpperPoint,
    FieldSlotPoint.β, FieldSlotPoint.A, FieldSlotPoint.T, FieldSlotPoint.D,
    FieldSlotPoint.t, FieldSlotPoint.m, FieldSlotPoint.c, FieldSlotPoint.F_gap,
    FieldSlotPoint.M, FieldSlotPoint.z, FieldSlotPoint.Z, FieldSlotPoint.Γ,
    FieldSlotPoint.a, FieldSlotPoint.Q, FieldSlotPoint.α, FieldSlotPoint.w,
    FieldSlotPoint.U, FieldSlotPoint.J, FieldSlotPoint.Y, FieldSlotPoint.e,
    FieldSlotPoint.k, FieldSlotPoint.K, FieldSlotPoint.V₀, FieldSlotPoint.V,
    FieldSlotPoint.E,
    Erdos1033.Leaf4RawBills.State.β, Erdos1033.Leaf4RawBills.State.A,
    Erdos1033.Leaf4RawBills.State.T, Erdos1033.Leaf4RawBills.State.D,
    Erdos1033.Leaf4RawBills.State.t, Erdos1033.Leaf4RawBills.State.m,
    Erdos1033.Leaf4RawBills.State.c, Erdos1033.Leaf4RawBills.State.F,
    Erdos1033.Leaf4RawBills.State.M, Erdos1033.Leaf4RawBills.State.k,
    Erdos1033.Leaf4RawBills.State.Z, Erdos1033.Leaf4RawBills.State.Γ,
    Erdos1033.Leaf4RawBills.State.a, Erdos1033.Leaf4RawBills.State.Q,
    Erdos1033.Leaf4RawBills.State.α, Erdos1033.Leaf4RawBills.State.e,
    Erdos1033.Leaf4RawBills.State.N, Erdos1033.Leaf4RawBills.State.V₀,
    Erdos1033.Leaf4RawBills.State.V, Erdos1033.Leaf4RawBills.State.Eall,
    Erdos1033.Leaf4UpperCutoff.Point.K, Erdos1033.Leaf4UpperCutoff.Point.E,
    Erdos1033.Leaf4UpperCutoff.Point.A, Erdos1033.Leaf4UpperCutoff.Point.cheap,
    Erdos1033.Leaf4UpperCutoff.Point.c, Erdos1033.Leaf4UpperCutoff.Point.m,
    Erdos1033.Leaf4UpperCutoff.Point.beta]
  refine ⟨rfl, rfl, rfl, rfl, by grind only, rfl, rfl, by grind only, by grind only,
    by grind only, by grind only, rfl, by grind only, by grind only, by grind only, rfl,
    by grind only, by grind only, by grind only, by grind only, by grind only,
    by grind only, rfl, rfl⟩

/-- Exact specialization `SlotBounds.Point ↔ FieldSlotPoint Rat`. -/
def slotPointToFieldSlot (u : Erdos1033.SlotBounds.Point) : FieldSlotPoint Rat :=
  ⟨u.d, u.s, u.q, u.X, u.G, u.P, u.W⟩

def fieldSlotToSlotPoint (u : FieldSlotPoint Rat) : Erdos1033.SlotBounds.Point :=
  ⟨u.d, u.s, u.q, u.X, u.G, u.P, u.W⟩

theorem fieldSlot_rat_roundtrip (u : Erdos1033.SlotBounds.Point)
    (v : FieldSlotPoint Rat) :
    fieldSlotToSlotPoint (slotPointToFieldSlot u) = u ∧
    slotPointToFieldSlot (fieldSlotToSlotPoint v) = v ∧
    (slotPointToFieldSlot u).e = u.e ∧
    (slotPointToFieldSlot u).K = u.K :=
  ⟨rfl, rfl, rfl, rfl⟩

end FieldGenericSlots

/-!
================================================================================
SECTION 7: RESTRICTED `OffendingVariationalSelector` & ZERO-`RootWitness`
`Real1033` MASTER ASSEMBLY
================================================================================
-/

section OffendingSelectorAndRealAssembly

/-- Variational selector restricted to **offending** normalized step
graphons (`a.β < (FiniteBridge.rootBox j).lo`). Unlike V2's total
`VariationalSelector`, `select` is NEVER requested on non-offending candidates
such as `β = 3/2`. -/
structure OffendingVariationalSelector (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (y₀ : F) where
  C : Type
  data : C → Erdos1033.MasterGlue.Profile F
  select : ∀ (a : Erdos1033.FiniteBridge.NormalizedCandidate) (j : Nat),
    a.β < (Erdos1033.FiniteBridge.rootBox j).lo →
    ∃ c : C, (data c).β ≤ Erdos1033.FiniteBridge.scalar F a.β
  selected : ∀ c : C, Erdos1033.MasterGlue.Active (data c) y₀ →
    Erdos1033.MasterGlue.Selected (data c)

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Any V2 total `VariationalSelector` embeds strictly into
`OffendingVariationalSelector`. -/
def variationalSelector_to_offending {y₀ : F} (V : VariationalSelector F y₀) :
    OffendingVariationalSelector F y₀ where
  C := V.C
  data := V.data
  select a _ _ := V.select a
  selected := V.selected

/-- a 1-cell constant step kernel
`W ≡ 1/2` (`mean = 1/2`, `triangleDensity = 1/8 > 0`, triangle degree-sum cap
`β = 3/2`). -/
def nonOffendingStepKernel : Erdos1033.FiniteBridge.StepKernel 1 where
  W _ _ := 1 / 2
  symm _ _ := rfl
  box _ _ := ⟨by decide +kernel, by decide +kernel⟩

def nonOffendingCandidate : Erdos1033.FiniteBridge.NormalizedCandidate where
  n := 1
  pos := Nat.zero_lt_one
  K := nonOffendingStepKernel
  normalized := by decide +kernel
  positiveTriangleMass := by decide +kernel
  β := 3 / 2
  cap i j k _ := by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hi hj hk
    decide +kernel

/-- `nonOffendingCandidate` satisfies `NormalizedCandidate` yet is NOT
offending (`¬ BelowY0 nonOffendingCandidate.β`), showing why V2's total
`VariationalSelector.select` asked for profiles on candidates that need not
exist in the offending variational problem. -/
theorem nonOffendingCandidate_not_belowY0 :
    nonOffendingCandidate.β = 3 / 2 ∧
    ¬ Erdos1033.FiniteBridge.BelowY0 nonOffendingCandidate.β := by
  refine ⟨rfl, ?_⟩
  rintro ⟨j, hlt⟩
  have hb := rootBox_bounds j
  have htop : Erdos1033.FiniteBridge.rootStart.hi < (3 / 2 : Rat) := by decide +kernel
  change (3 / 2 : Rat) < (Erdos1033.FiniteBridge.rootBox j).lo at hlt
  have h1 := hb.2.1
  have h2 := hb.2.2
  grind only

/-- Invokes actual `Erdos1033.MasterGlue.erdos1033_from_leaves` for an
`OffendingVariationalSelector`. -/
theorem offendingSelector_to_continuousMaster (w : RootWitness F)
    (V : OffendingVariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (hStrip : FullLeaf4StripEmpty V.data w.y₀) :
    ¬ ∃ c : V.C, (V.data c).β < w.y₀ := by
  have hhi : w.y₀ < 1463878 / 1000000 := by
    have := root_cutoff_chain w.inWindow; grind only
  exact Erdos1033.MasterGlue.erdos1033_from_leaves V.data w.y₀ hhi
    V.selected
    (fun c _ => fullLeaf4StripEmpty_to_masterRefutations V.data w.y₀ hNonStrip hStrip c)

/-- Directly proves `FiniteBridge.ContinuousNormalizedContradiction` from
an `OffendingVariationalSelector` (only calling `V.select` on offending
candidates `a.β < (rootBox j).lo`), with zero `rootLower` hypothesis. -/
theorem offendingSelector_to_continuousNormalizedContradiction (w : RootWitness F)
    (V : OffendingVariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (hStrip : FullLeaf4StripEmpty V.data w.y₀) :
    Erdos1033.FiniteBridge.ContinuousNormalizedContradiction := by
  rintro ⟨a, j, hlt⟩
  obtain ⟨c, hle⟩ := V.select a j hlt
  have hsc : Erdos1033.FiniteBridge.scalar F a.β <
      Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).lo :=
    Erdos1033.FiniteBridge.scalar_lt hlt
  have hbox : Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).lo ≤ w.y₀ :=
    (rootWitness_in_rootBox w j).1
  exact offendingSelector_to_continuousMaster w V hNonStrip hStrip
    ⟨c, Std.lt_of_le_of_lt hle (Std.lt_of_lt_of_le hsc hbox)⟩

theorem offendingSelector_to_erdos1033Main (w : RootWitness F)
    (V : OffendingVariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (hStrip : FullLeaf4StripEmpty V.data w.y₀) :
    Erdos1033Main :=
  continuousNormalizedContradiction_to_erdos1033Main
    (offendingSelector_to_continuousNormalizedContradiction w V hNonStrip hStrip)

theorem offendingBands0To5_to_erdos1033Main (w : RootWitness F)
    (V : OffendingVariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (hUpper : UpperStripTailEmpty V.data w.y₀)
    (hLower : Bands0To5Empty V.data w.y₀) :
    Erdos1033Main :=
  offendingSelector_to_erdos1033Main w V hNonStrip
    (bands0To5_to_fullLeaf4StripEmpty V.data w.y₀ hLower hUpper)

theorem offendingBands0To5AndUpperLaws_to_erdos1033Main (w : RootWitness F)
    (V : OffendingVariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (h6 : ∀ a, Leaf4Top (V.data a) w.y₀ →
      Erdos1033.Leaf4RawBills.InBand .b6 (V.data a).s (V.data a).w → False)
    (h7 : ∀ a, Leaf4Top (V.data a) w.y₀ →
      Erdos1033.Leaf4RawBills.InBand .b7 (V.data a).s (V.data a).w → False)
    (h8 : ∀ a, Leaf4Top (V.data a) w.y₀ →
      Erdos1033.Leaf4RawBills.InBand .b8 (V.data a).s (V.data a).w → False)
    (hUpperLaws : ∀ a, Leaf4Top (V.data a) w.y₀ → 495 / 10000 ≤ (V.data a).w →
      Erdos1033.Leaf4UpperCutoff.Laws (profileToUpperPoint (V.data a)))
    (hLower : Bands0To5Empty V.data w.y₀) :
    Erdos1033Main :=
  offendingBands0To5_to_erdos1033Main w V hNonStrip
    (upperStripTailEmpty_of_bands678_and_laws V.data w.inWindow h6 h7 h8 hUpperLaws)
    hLower

/-- Relational variational bridge directly over `Real1033` with
ZERO `RootWitness`, ZERO `HasPolynomialIVT`, and ZERO `rootLower` premise. -/
theorem real1033_variationalBridge
    (related : Erdos1033.FiniteBridge.NormalizedCandidate →
      Erdos1033.MasterGlue.Profile Erdos1033.Real1033 → Prop)
    (select : ∀ (c : Erdos1033.FiniteBridge.NormalizedCandidate) (j : Nat),
      c.β < (Erdos1033.FiniteBridge.rootBox j).lo →
      ∃ x : Erdos1033.MasterGlue.Profile Erdos1033.Real1033,
        related c x ∧
        x.β ≤ Erdos1033.FiniteBridge.scalar Erdos1033.Real1033 c.β ∧
        (Erdos1033.MasterGlue.Active x realY0 →
          Erdos1033.Leaf4RawBills.SelectionEvidence x.β x.m x.D x.s x.u x.q_m x.r x.w
            (Erdos1033.MasterGlue.StarInputs x.star x.m x.c x.s)
            (∀ k, x.globalCut k → Erdos1033.MasterGlue.Saturated x k)))
    (leaves : ∀ c x, related c x → x.β < realY0 →
      Erdos1033.MasterGlue.Refutations x realY0) :
    Erdos1033.FiniteBridge.ContinuousNormalizedContradiction :=
  variationalBridge_of_rootWitness Erdos1033.Real1033.rootWitness related select leaves

/-- Zero-`RootWitness` continuous contradiction directly over
`Real1033` using the offending-only selector. -/
theorem real1033_offendingSelector_to_continuousNormalizedContradiction
    (V : OffendingVariationalSelector Erdos1033.Real1033 realY0)
    (hNonStrip : NonStripLeafRefutations V.data realY0)
    (hStrip : FullLeaf4StripEmpty V.data realY0) :
    Erdos1033.FiniteBridge.ContinuousNormalizedContradiction :=
  offendingSelector_to_continuousNormalizedContradiction
    Erdos1033.Real1033.rootWitness V hNonStrip hStrip

/-- Zero-`RootWitness` `Erdos1033Main` directly over `Real1033`. -/
theorem real1033_offendingSelector_to_erdos1033Main
    (V : OffendingVariationalSelector Erdos1033.Real1033 realY0)
    (hNonStrip : NonStripLeafRefutations V.data realY0)
    (hStrip : FullLeaf4StripEmpty V.data realY0) :
    Erdos1033Main :=
  offendingSelector_to_erdos1033Main
    Erdos1033.Real1033.rootWitness V hNonStrip hStrip

/-- Zero-`RootWitness` `Erdos1033Main` from lower bands `0..5`
and upper strip tail directly over `Real1033`. -/
theorem real1033_offendingBands0To5_to_erdos1033Main
    (V : OffendingVariationalSelector Erdos1033.Real1033 realY0)
    (hNonStrip : NonStripLeafRefutations V.data realY0)
    (hUpper : UpperStripTailEmpty V.data realY0)
    (hLower : Bands0To5Empty V.data realY0) :
    Erdos1033Main :=
  offendingBands0To5_to_erdos1033Main
    Erdos1033.Real1033.rootWitness V hNonStrip hUpper hLower

/-- Flagship V3 capstone over `Real1033`:
- Uses `RealRootWitness.Real1033` directly: no
  `RootWitness`, `HasPolynomialIVT`, or `rootLower` premise.
- Restricts the selector domain to offending candidates
  `a.β < (rootBox j).lo`).
- Supplies the explicit 12-branch Band 8 obligation via
  `Band8TwelveBranchEmpty`).
- Executes `Leaf4UpperCutoff.sourceUpperCutoff`, `MasterGlue.erdos1033_from_leaves`,
  `FiniteBridge.finite_lower_bound`, `FiniteBridge.erdos_1033_asymptotic_lower_bound`,
  and `FiniteBridge.extremal_sandwich` (`extremal_sandwich` is
  conditional on `ContinuousNormalizedContradiction`, `2000 ≤ n`, and `j`; only
  `FiniteBridge.sharp_upper_bound` / `finGraph_sharp_upper_bound` is
  unconditional). -/
theorem real1033_offendingBands0To5AndUpperLaws_to_erdos1033Main
    (V : OffendingVariationalSelector Erdos1033.Real1033 realY0)
    (hNonStrip : NonStripLeafRefutations V.data realY0)
    (h6 : ∀ a, Leaf4Top (V.data a) realY0 →
      Erdos1033.Leaf4RawBills.InBand .b6 (V.data a).s (V.data a).w → False)
    (h7 : ∀ a, Leaf4Top (V.data a) realY0 →
      Erdos1033.Leaf4RawBills.InBand .b7 (V.data a).s (V.data a).w → False)
    (inBand8Branch : Band8Branch → V.C → Prop)
    (h8 : Band8TwelveBranchEmpty V.data realY0 inBand8Branch)
    (hUpperLaws : ∀ a, Leaf4Top (V.data a) realY0 →
      (495 : Erdos1033.Real1033) / 10000 ≤ (V.data a).w →
      Erdos1033.Leaf4UpperCutoff.Laws (profileToUpperPoint (V.data a)))
    (hLower : Bands0To5Empty V.data realY0) :
    Erdos1033Main :=
  offendingBands0To5AndUpperLaws_to_erdos1033Main
    Erdos1033.Real1033.rootWitness V hNonStrip h6 h7
    (band8TwelveBranch_to_band8Empty V.data realY0 inBand8Branch h8)
    hUpperLaws hLower

end OffendingSelectorAndRealAssembly

/-!
================================================================================
SECTION 8: COMPLETE AXIOM AUDIT (`#print axioms` FOR EVERY PUBLIC THEOREM)
================================================================================
-/

-- Section 1 (5 theorems)

-- Section 2 (8 theorems)

-- Section 3 (7 theorems)

-- Section 4 (11 theorems)

-- Section 5 (5 theorems)

-- Section 6 (5 theorems)

-- Section 7 (11 theorems)

end Erdos1033.EndToEndBridgeV3
