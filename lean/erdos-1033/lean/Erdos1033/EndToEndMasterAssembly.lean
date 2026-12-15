import Erdos1033.HalfSupportToMasterProfileGlue
import Erdos1033.StepKKTToNonLeaf4Bills
import Erdos1033.HalfSupportToAnchorsBridge
import Erdos1033.LexSelectedToCutRemainderAndSelected
import Erdos1033.HalfSupportToLeaf4TinyClosure
import Erdos1033.HalfSupportToNonLeaf4VariationalBridge
import Erdos1033.Leaf4MiddleShortAll41
import Erdos1033.Leaf4MiddleShortClosure
import Erdos1033.HalfSupportToMiddleShortBridge
import Erdos1033.HalfSupportToBand0Refutation
import Erdos1033.HalfSupportToBands1To8Refutation
import Erdos1033.HalfSupportToBands1To8Complete
import Erdos1033.FiniteStepExactAllNBridge

/-!
# End-to-End Master Assembly for Erdős Problem 1033

Jointly imports and composes every already-installed Lean 4.36.0 module across
the Erdős Problem 1033 stack into a single end-to-end theorem chain from finite
simple graphs and step-graphons through `HalfSupportFace` and `ProfileBridges`
to contradiction, parameterized solely by the four minimal in-flight residual
interfaces:

1. `FreshWingsResidual`: the `ProfileBridges.fresh` and `ProfileBridges.wings`
   tails on active lexicographically selected unique-bottom faces, with the
   variational helpers already wired directly on `F.profile`.
2. `MidShort1456Residual`: the face-independent `[1.456, 1.4606]` rational box
   cover tail (`HalfSupportToMiddleShortBridge.MiddleShort1456Certificate`),
   already fed by all 41 physical inputs from the middle-short bridge modules.
3. `Band0Residual`: the Band 0 native strip feasibility tail (with Band 0
   `PhysicalProgress` already wired unconditionally on `F`).
4. `Bands1To8Residual`: the Bands 1–8 native strip feasibility tail (with
   priority rows, band bounds, all 96 native primitive boxes, emitted prefix
   rows before R070, and the forced negative suffix row from
   `HalfSupportToBands1To8Complete` already wired unconditionally on `F`,
   plus the suffix-only adapter `bands1To8Residual_of_suffix_nonneg`).

All remaining components — low-score refutation (`β ≤ 263/182`), `Selected`
(5/5 fields), `Leaf4Marked` (3/3 fields) and `MarkedData`/`Geometry`,
`old`/`anchors`/`early`/`third`/`topMarks`/`tinyWings`/`tinyHigh`, all 41/41
middle-short inputs, dense step-graphon reduction to a unique-bottom
lexicographically selected face, and executable sharpness — are discharged
unconditionally from the installed upstream modules.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace Erdos1033.EndToEndMasterAssembly

open Lean.Grind
open Classical
open Erdos1033.FiniteGraphToStarLaws
open Erdos1033.ExtremalKKT
open Erdos1033.UnconditionalAdmissibleKKT
open Erdos1033.SimplexMassMaximizerRowCost
open Erdos1033.HalfDensityMaximizerBridge
open Erdos1033.WeaklySafeCarrierAndMomentSelection
open Erdos1033.FiniteGraphToStepGraphon
open Erdos1033.EndToEndBridgeV3 (realY0)
open Erdos1033.EndToEndBridgeV2 (Leaf4Top)
open Erdos1033.MasterGlue
open Erdos1033.NonStrip
open Erdos1033.NonStripPart2
open Erdos1033.NonStripPart3
open Erdos1033.NonStripWingCoverAndDispatch
open Erdos1033.AllNineBandsUnifiedStripRefutation
open Erdos1033.MasterProfileToContradiction
open Erdos1033.HalfSupportToMasterProfileGlue
open Erdos1033.StepKKTToNonLeaf4Bills
open Erdos1033.HalfSupportToAnchorsBridge
open Erdos1033.LexSelectedToCutRemainderAndSelected
open Erdos1033.HalfSupportToLeaf4TinyClosure
open Erdos1033.HalfSupportToNonLeaf4VariationalBridge
open Erdos1033.Leaf4MiddleShortAll41
open Erdos1033.HalfSupportToMiddleShortBridge

local notation "R" => Erdos1033.Real1033

/-!
================================================================================
SECTION 1: CROSS-MODULE `rfl` ALIGNMENTS, `StepExtremalCore`, AND LOW-SCORE REFUTATION
================================================================================
-/

section LowScoreAndExtremalCore

/-- `HalfSupportFace.profile` is definitionally equal to `stepProfile`. -/
theorem face_profile_eq_stepProfile_rfl (F : HalfSupportFace) :
    F.profile = StepKKTToNonLeaf4Bills.stepProfile F.hm F.μ F.one F.W F.β F.w :=
  rfl

/-- Unconditional  `StepKKTCore` on any `HalfSupportFace`. -/
theorem stepKKTCoreOfFace (F : HalfSupportFace) :
    StepKKTCore F.m F.μ F.one F.W F.β (AdmissibleZero F.μ F.W F.β) F.w :=
  ⟨F.hm, F.hp, F.feas, F.face, F.hs_pos, Std.le_of_eq F.hdens.symm,
    Std.lt_trans F.hβ_lt ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves⟩

/-- Unconditional `StepExtremalCore` on any unique-bottom `HalfSupportFace`,
including `priceCeiling`, `botPriceEq`, and `botBlockedCheap`. -/
theorem stepExtremalCoreOfFace (F : HalfSupportFace) (uniq : UniqueBottom F) :
    StepExtremalCore F.m F.μ F.one F.W F.β (AdmissibleZero F.μ F.W F.β) F.w :=
  ⟨stepKKTCoreOfFace F,
    F.stationary,
    LexSelectedToCutRemainderAndSelected.priceCeiling F uniq,
    fun i hi => congrArg (price F.μ F.w) (uniq i hi),
    fun i hnot => (hnot (LexSelectedToCutRemainderAndSelected.bottom_allowed F uniq i)).elim⟩

/-- Unconditional  preselection bills for `F.β ≤ 263/182` on any unique-bottom face. -/
theorem face_preselectionBills (F : HalfSupportFace) (uniq : UniqueBottom F)
    (hlow : F.profile.β ≤ 263 / 182) : PreselectionBills F.profile :=
  stepKKT_preselectionBills (stepExtremalCoreOfFace F uniq) F.hdens hlow

/-- **Unconditional Low-Score Refutation:** No unique-bottom `HalfSupportFace`
has score `F.β ≤ 263/182`. Requires none of the four in-flight residuals. -/
theorem face_refuted_low_score (F : HalfSupportFace) (uniq : UniqueBottom F)
    (hlow : F.β ≤ 263 / 182) : False :=
  refuteLower (lowerMomentFromBills (face_preselectionBills F uniq hlow)) hlow

end LowScoreAndExtremalCore

/-!
================================================================================
SECTION 2: UNCONDITIONAL DISCHARGES OF ALL COMPLETED ACTIVE-REGIME BRIDGES
================================================================================
-/

section UnconditionalActiveBridges

/-- `ProfileBridges.old` (`SpokePayments` on `β ≤ 145269/100000`). -/
theorem face_old (F : HalfSupportFace) (uniq : UniqueBottom F) :
    MasterContext F.profile realY0 → Endpoint F.profile →
    F.profile.β ≤ 145269 / 100000 → SpokePayments F.profile := fun _ ep _ =>
  stepKKT_spokePayments (stepExtremalCoreOfFace F uniq) F.hdens ep

/-- `ProfileBridges.anchors` (`AnchorPayments` on `NoCutEndpoint`, unconditional on any `F`). -/
theorem face_anchors (F : HalfSupportFace) :
    MasterContext F.profile realY0 → NoCutEndpoint F.profile →
    Closed (145269 / 100000) F.profile.β (1464 / 1000) → AnchorPayments F.profile :=
  HalfSupportToAnchorsBridge.halfSupport_to_anchors F

/-- `ProfileBridges.early` (`SlotField.EarlyRows` on Leaf 3). -/
theorem face_early (F : HalfSupportFace) (uniq : UniqueBottom F) :
    MasterContext F.profile realY0 → Leaf3 F.profile →
    (0 < F.profile.r ∨ F.profile.t ≤ F.profile.β / 3) → SlotField.EarlyRows F.profile :=
  fun ctx l _ => stepKKT_earlyRows (stepExtremalCoreOfFace F uniq) F.hdens ctx.toActive l

/-- `ProfileBridges.third` (`HighThirdBills` on Leaf 3). -/
theorem face_third (F : HalfSupportFace) (uniq : UniqueBottom F) :
    MasterContext F.profile realY0 → Leaf3 F.profile →
    F.profile.r = 0 → F.profile.β / 3 < F.profile.t → HighThirdBills F.profile :=
  fun ctx l z h => stepKKT_highThirdBills (stepExtremalCoreOfFace F uniq) F.hdens ctx.toActive l z h

/-- `ProfileBridges.topMarks` (`AnchorMarks` on Leaf 3). -/
theorem face_topMarks (F : HalfSupportFace) (uniq : UniqueBottom F) :
    MasterContext F.profile realY0 → Leaf3 F.profile →
    F.profile.r = 0 → F.profile.β / 3 < F.profile.t →
    16 / 25 < F.profile.star.q → AnchorMarks F.profile :=
  fun _ l _ _ _ => stepKKT_anchorMarks (stepExtremalCoreOfFace F uniq) F.hdens l

/-- `MasterGlue.Selected F.profile` on active
lexicographically selected unique-bottom faces (all 5 fields unconditional). -/
theorem face_selected (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) (hact : 263 / 182 < F.β) :
    MasterGlue.Selected F.profile :=
  halfSupport_to_selected F (LexSelectedToCutRemainderAndSelected.selected F uniq lex hact)

/-- `ProfileBridges.marked` (`MarkedData` plus guarded `Geometry`,
all 3 `Leaf4Marked` fields unconditional). -/
theorem face_marked (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) :
    MasterContext F.profile realY0 → Leaf4 F.profile →
    ∃ d : UpperCutoffAndLowerStripBridge.MarkedData F.profile,
      182 / 125 ≤ F.profile.β → 495 / 10000 ≤ F.profile.w →
      UpperCutoffAndLowerStripBridge.Geometry d :=
  halfSupport_to_marked F
    (LexSelectedToCutRemainderAndSelected.priceCeiling F uniq)
    (LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex)

/-- `ProfileBridges.tinyWings` on lexicographically selected unique-bottom faces. -/
theorem face_tinyWings (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) :
    MasterContext F.profile realY0 → Leaf4 F.profile →
    182 / 125 < F.profile.β → F.profile.β ≤ Numeric.tinyScoreCeiling →
    F.profile.w < (3 / 500) * F.profile.s → WingPayments (MarkedToLP.state F.profile) :=
  halfSupport_tinyWings_of_leaf4Marked F
    (LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex)

/-- `ProfileBridges.tinyHigh` on lexicographically selected unique-bottom faces. -/
theorem face_tinyHigh (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) :
    MasterContext F.profile realY0 → Leaf4 F.profile →
    Numeric.tinyScoreCeiling < F.profile.β →
    F.profile.w < (3 / 500) * F.profile.s → Tiny3011Bridge F.profile :=
  halfSupport_tinyHigh_of_leaf4Marked F
    (LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex)

end UnconditionalActiveBridges

/-!
================================================================================
SECTION 3: INSTALLED MIDDLE-SHORT AND BAND BRIDGES
================================================================================
-/

section WiredInstalledBridges

private theorem charge_denom_pos (F : HalfSupportFace) : 0 < (2 : R) + 6 * F.profile.s := by
  have hs : 0 < F.profile.s := F.hs_pos
  grind only

private theorem charge_eq_s (F : HalfSupportFace) :
    let B : R := 3 / (2 + 6 * F.profile.s)
    (1 / 2 - B / 3) / B = F.profile.s := by
  dsimp only
  let s : R := F.profile.s
  have hd : (2 : R) + 6 * s ≠ 0 := (Std.ne_of_lt (charge_denom_pos F)).symm
  have hB : (3 : R) / (2 + 6 * s) ≠ 0 := by
    rw [Field.div_eq_mul_inv]
    intro h0
    have hmul := congrArg (· * (2 + 6 * s)) h0
    rw [Semiring.mul_assoc, Field.inv_mul_cancel hd, Semiring.mul_one, Semiring.zero_mul] at hmul
    grind only
  have h1 : (3 : R) / (2 + 6 * s) * (2 + 6 * s) = 3 := Field.div_mul_cancel hd
  have hnum : (1 / 2 - (3 / (2 + 6 * s)) / 3) * (2 + 6 * s) = 3 * s := by
    have hmul : ((3 : R) / (2 + 6 * s)) / 3 * (2 + 6 * s) = 1 := by
      calc ((3 : R) / (2 + 6 * s)) / 3 * (2 + 6 * s)
          = (3 / (2 + 6 * s) * (2 + 6 * s)) / 3 := by grind only
        _ = 3 / 3 := by rw [h1]
        _ = 1 := by grind only
    calc (1 / 2 - (3 / (2 + 6 * s)) / 3) * (2 + 6 * s)
        = (1 / 2) * (2 + 6 * s) - ((3 / (2 + 6 * s)) / 3 * (2 + 6 * s)) := by grind only
      _ = (1 / 2) * (2 + 6 * s) - 1 := by rw [hmul]
      _ = 3 * s := by grind only
  have hprod : (1 / 2 - (3 / (2 + 6 * s)) / 3) = s * (3 / (2 + 6 * s)) := by
    have hmul : (1 / 2 - (3 / (2 + 6 * s)) / 3) * (2 + 6 * s) =
        (s * (3 / (2 + 6 * s))) * (2 + 6 * s) := by
      rw [hnum, Semiring.mul_assoc, h1]
      grind only
    have hcancel := congrArg (· * (2 + 6 * s)⁻¹) hmul
    rw [Semiring.mul_assoc, Semiring.mul_assoc, Field.mul_inv_cancel hd,
      Semiring.mul_one, Semiring.mul_one] at hcancel
    exact hcancel
  rw [hprod, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hB, Semiring.mul_one]

/-- Direct `SupportData` realization on any `HalfSupportFace` with
`e = id`, so `(supportDataOfFace F).profile = F.profile` holds by `rfl`. -/
def supportDataOfFace (F : HalfSupportFace) :
    SupportData F.β (3 / (2 + 6 * F.profile.s)) (F.μ, F.W) where
  size := F.m
  e := id
  inj _ _ h := h
  onto i := ⟨fun _ => ⟨i, rfl⟩, fun _ => F.hp i⟩
  best := F.best
  w := F.w
  pos := F.hp
  half := F.hdens
  low := F.hlow
  face := F.face
  rows := F.hrows
  charge := by
    have heq := charge_eq_s F
    change 0 < (1 / 2 - (3 / (2 + 6 * F.profile.s)) / 3) / (3 / (2 + 6 * F.profile.s)) ∧
      (1 / 2 - (3 / (2 + 6 * F.profile.s)) / 3) / (3 / (2 + 6 * F.profile.s)) ≤ F.profile.s ∧
      F.profile.s ≤ 1 / 6
    rw [heq]
    exact ⟨F.hs_pos, Std.le_refl _, F.hs_le⟩

/-- `(supportDataOfFace F).profile` matches `F.profile` definitionally. -/
theorem supportDataOfFace_profile_rfl (F : HalfSupportFace) :
    (supportDataOfFace F).profile = F.profile :=
  rfl

/-- `UniqueBottom F` supplies `BottomTwins` on `supportDataOfFace F`. -/
theorem face_bottomTwins (F : HalfSupportFace) (uniq : UniqueBottom F) :
    BottomTwins (supportDataOfFace F).hn (supportDataOfFace F).mass
      (supportDataOfFace F).kernel (supportDataOfFace F).w := fun i hi =>
  ⟨congrArg F.W (uniq i hi), congrArg (price F.μ F.w) (uniq i hi)⟩

/-- `freshCutBills_from_halfSupport` wired directly on `F.profile`. -/
theorem face_freshCutBills_from_halfSupport (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (ep : Endpoint F.profile)
    (k : F.profile.Cut) (cut : F.profile.globalCut k) (sat : Saturated F.profile k) :
    ∃ A, FreshCutBills F.profile A
      (mean F.μ (indic (fun i => F.profile.degree i = F.profile.m)))
      (mean F.μ (indic (fun i => F.profile.degree i = F.profile.D))) :=
  (supportDataOfFace F).freshCutBills_from_halfSupport ctx ep k cut sat

/-- `freshContactTotals` wired directly on `F.profile`. -/
theorem face_freshContactTotals (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (ep : Endpoint F.profile)
    (k : F.profile.Cut) (cut : F.profile.globalCut k) (side : Bool) :
    let x := F.profile
    let ℓ := mean F.μ (indic (fun i => x.degree i = x.m))
    let h := mean F.μ (indic (fun i => x.degree i = x.D))
    ∃ (q r : R) (v : Mass F.m), let A := 1 - q; let d := 3 / 2 - F.β
      let Z := fun t => mean F.μ (NonStripPart3.shoreWeight x k t q v)
      let C := fun t i => (x.D - x.degree i) * NonStripPart3.shoreWeight x k t q v i
      0 < q ∧ q < 1 ∧ (∀ i, 0 ≤ v i ∧ v i ≤ q) ∧ (∀ i, x.degree i ≠ x.D → A ≤ v i) ∧
      x.s = A * r ∧ x.D - 1 / 2 = d * r ∧ A * h = x.s + q * ℓ + (x.c - q * x.m) ∧
      2 * A * (Z side + Z (!side)) =
        A * (q + (5 * q - 4) * r) - 2 * q * (d * (q + (1 + q) * r) + (2 * q - 1) * ℓ) ∧
      mean F.μ (fun i => C side i + C (!side) i) = q * (x.D - 1 / 2) - (x.D - x.m) * x.s ∧
      0 ≤ mean F.μ (C side) ∧ 0 ≤ mean F.μ (C (!side)) ∧ 3 * x.s ≤ 2 * q - 1 :=
  (supportDataOfFace F).freshContactTotals ctx ep k cut side

/-- `wingExcess` wired directly on `F.profile` using `UniqueBottom F`. -/
theorem face_wingExcess (F : HalfSupportFace) (uniq : UniqueBottom F)
    (ctx : MasterContext F.profile realY0) (zero : F.profile.r = 0)
    (cost : 1 / 2 < F.profile.star.q) :
    let p := MarkedToLP.state F.profile
    p.E = mean F.μ (fun i => if degree F.μ F.W i = F.profile.m then 0
      else MasterGlue.posPart (F.profile.star.p i - (1 - F.profile.star.q))) ∧ 0 ≤ p.E :=
  (supportDataOfFace F).wingExcess ctx (face_bottomTwins F uniq) zero cost

/-- Aligned 41-field `MiddleShort3006Inputs` witness,
domain bounds, and exclusion of both already-checked boxes directly on `F`. -/
theorem face_middleShort_41_point (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W))
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (closed : Closed (182 / 125) F.profile.β (14606 / 10000))
    (notTiny : (3 / 500) * F.profile.s ≤ F.profile.w) (short : ShortMiddle F.profile) :
    ∃ x : StepKKTToLeaf4MiddleShort.MiddleShort3006Inputs,
      replayState x.toMiddleShortData = MarkedToLP.state F.profile ∧
      MiddleShort1456Domain x.toMiddleShortData ∧
      ¬ InProvedBox x.toMiddleShortData :=
  halfSupport_middleShort_point F
    (LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex)
    ctx leaf closed notTiny short

/-- Direct `StepKKTMiddleShortContext` and 41-field `all41` constructor on `F`. -/
theorem face_middleShort_context_all41 (F : HalfSupportFace) (uniq : UniqueBottom F)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile) :
    ∃ (C : StepKKTToLeaf4MiddleShort.StepKKTMiddleShortContext F.m)
      (half : C.ρ = 1 / 2) (fill : Leaf4MiddleShortRemainder.BottomFilling C),
      C.μ = F.μ ∧ C.W = F.W ∧ C.w = F.w ∧ C.β = F.β ∧
      (Leaf4MiddleShortAll41.all41 C half fill).β = F.profile.β := by
  obtain ⟨C, mu, ker, tbl, sc, _, _, _, _, half, _, fill, _⟩ :=
    Leaf4MiddleShortAll41.of_half_face F.equalRowCost F.hdens ctx leaf
      (fun i hi => congrArg (price F.μ F.w) (uniq i hi))
  exact ⟨C, half, fill, mu, ker, tbl, sc, sc⟩

/-- `Leaf4MiddleShortClosure`: score-band, mass-partition, and seam
identities wired directly on `F.profile`. -/
theorem face_middleShort_closure_seams (F : HalfSupportFace) :
    (Closed (182 / 125) F.profile.β (14606 / 10000) ↔
      ScoreBands (MarkedToLP.state F.profile).d) ∧
    (ShortMiddle F.profile ↔ ShortMass (MarkedToLP.state F.profile)) :=
  ⟨Leaf4MiddleShortClosure.replay_score_domain F.profile,
   Leaf4MiddleShortClosure.shortMiddle_mass_partition F.profile⟩

/-- Band 0 (`3261`): full unconditional `PhysicalProgress` wired directly on `F`. -/
theorem face_band0_physical_progress (F : HalfSupportFace) :
    HalfSupportToBand0.PhysicalProgress F.equalRowCost :=
  HalfSupportToBand0.physical_progress F.equalRowCost

/-- Bands 1–8 (`3254`): priority-row emission wired directly on `F`. -/
theorem face_bands1To8_emitted_priority (F : HalfSupportFace)
    (leaf : Leaf4Top F.profile realY0) :
    let k := F.equalRowCost.nonempty
    let p := StepKKTToMasterSelectedBridge.faceState k F.μ F.one F.W F.β F.w
    let f := HalfSupportToBands1To8.spoke F.μ F.W F.w p.m
    let N := HalfSupportToBands1To8.roleMass F.w (HalfSupportToBands1To8.Center k F.μ F.W p.t)
    let Φ := HalfSupportToBands1To8.roleMass F.w (HalfSupportToBands1To8.Flat k F.μ F.W p.t)
    ∃ h j h₀ j₀ : Fin F.m,
      ∀ (b : Fin 8) (o : MainStripBandAssembler.MiddleOrder)
        (r : MainStripBandAssembler.MainRole) (rest : MarkedBranch.Inputs R),
        MarkedBranch.fork r = true →
        (r ≠ .center → N = 0) →
        (o = .high → F.β < 3 * p.t) →
        HalfSupportToBands1To8.OnceFlat k F.μ F.W F.w p.t j (r == .once) →
        let v := { rest with ah := f h, aj := f j, lh := f h₀, lj := f j₀, n := N, phi := Φ }
        let rows := MarkedBranch.emitted p (Leaf4Bands1To8.physicalBand b) o r v
        let i := HalfSupportToBands1To8.offset101 r
        ∃ x y z : R, rows[i]? = some (101, x) ∧ rows[i + 5]? = some (106, y) ∧
          rows[i + 20]? = some (121, z) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z :=
  HalfSupportToBands1To8.emitted_priority F.equalRowCost leaf

/-- Bands 1–8 (`3254`): score/mass band containment wired directly on `F`. -/
theorem face_bands1To8_score_mass_band (F : HalfSupportFace)
    (leaf : Leaf4Top F.profile realY0) (b : Fin 8)
    (band : InBand b.succ F.profile.s F.profile.w) :
    let p := StepKKTToMasterSelectedBridge.faceState F.equalRowCost.nonempty F.μ F.one F.W F.β F.w
    (361227 / 10000000 ≤ p.d ∧ p.d ≤ 394 / 10000) ∧
      (23 / 1000 ≤ p.s ∧ p.s ≤ 1666667 / 10000000) ∧
      InMassWindow b.succ p.w ∧ 0 ≤ p.w - (1 / 100) * p.s :=
  HalfSupportToBands1To8.score_mass_band F.equalRowCost leaf b band

/-- Bands 1–8 (`3285`): all 96 native primitive boxes, emitted prefix
nonnegativity, and forced negative suffix row wired directly on `F`. -/
theorem face_bands1To8_upper_band_progress (F : HalfSupportFace) :
    HalfSupportToBands1To8Complete.UpperBandProgress F.equalRowCost :=
  HalfSupportToBands1To8Complete.finite_upper_band_progress F.equalRowCost

/-- Unconditional discharge of all three hypotheses (`Leaf`, `BottomSaturated`,
`1/2 < q₀`) of `HalfSupportToBands1To8Complete.UpperBandProgress` on any
lex-selected unique-bottom active face `(F, uniq, lex, hact)`, yielding the
exact probe pair, order, branch, primitive box, and forced negative suffix entry
on every occupied upper band `b : Fin 8`. -/
theorem face_bands1To8_forced_negative_suffix (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) (hact : 263 / 182 < F.β)
    (top : Leaf4Top F.profile realY0)
    (b : Fin 8) (band : InBand b.succ F.profile.s F.profile.w) :
    let T := F.equalRowCost
    let S := StepKKTToMasterSelectedBridge.faceState T.nonempty F.μ F.one F.W F.β F.w
    ∃ (a : HalfSupportToBands1To8Complete.ProbePair T)
      (h : AllNineBandsUnifiedStripRefutation.HalfIdx)
      (br : AllNineBandsUnifiedStripRefutation.BranchIdx),
      MarkedBranch.StrictOrder S (Leaf4Bands1To8.middle h) ∧
      MarkedBranch.StrictRole S
        (HalfSupportToBands1To8Complete.blindMass T)
        (HalfSupportToBands1To8Complete.centerMass T)
        (Leaf4Bands1To8.role br) ∧
      Leaf4Bands1To8.PrimitiveBox
        (AllNineBandsUnifiedStripRefutation.nativeRoot b.succ h br)
        (Leaf4Bands1To8.assignment S
          (HalfSupportToBands1To8Complete.physicalInputs T a) h br) ∧
      ∃ z ∈ (MarkedBranch.emitted S (Leaf4Bands1To8.physicalBand b)
          (Leaf4Bands1To8.middle h)
          (Leaf4Bands1To8.role br)
          (HalfSupportToBands1To8Complete.physicalInputs T a)).drop
            (HalfSupportToBands1To8Complete.beforeWindow (Leaf4Bands1To8.role br)),
        z.2 < 0 := by
  have marked := LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex
  have sat : HalfSupportToBands1To8Complete.BottomSaturated F.equalRowCost :=
    marked.bottomSat top.1 top.2.1
  have ceil := HalfSupportToMarkedInputsBridge.ceiling_of_bottom_saturation
    F.hm F.hp F.feas.2.1 F.face top.1 sat
  obtain ⟨d, _⟩ := HalfSupportToMasterProfileGlue.halfSupport_to_marked F ceil marked top.1 top.2.1
  have bills := NonStripPart2.bandBillsFromMarks d.graph d.marginal d.unit d.rows d.roles
    d.saturated d.near d.bottomIntegral
  have hq : (1 : R) / 2 <
      price F.μ F.w (StepKKTToMasterSelectedBridge.botAnchor F.equalRowCost.nonempty F.μ F.W) :=
    HalfSupportToLeaf4TinyClosure.halfSupport_strict_q F top.1 top.2.1 sat bills (Std.le_of_lt hact)
  exact face_bands1To8_upper_band_progress F top sat hq b band

end WiredInstalledBridges

/-!
================================================================================
SECTION 4: THE FOUR EXACT MINIMAL IN-FLIGHT RESIDUAL INTERFACES
================================================================================
-/

section FourResiduals

/-- Residual 1 (per-face): the two remaining non-Leaf4 fields of `ProfileBridges`
(`fresh` and `wings`). -/
structure FreshWingsOnFace (F : HalfSupportFace) : Prop where
  fresh : MasterContext F.profile realY0 → Endpoint F.profile →
    145269 / 100000 < F.profile.β →
    ∀ k : F.profile.Cut, F.profile.globalCut k → Saturated F.profile k →
      ∃ A ℓ h, FreshCutBills F.profile A ℓ h ∧
        (0 < F.profile.c - (1 - A) * F.profile.m → MeasuredContacts F.profile k A ℓ)
  wings : MasterContext F.profile realY0 → Leaf3 F.profile →
    F.profile.r = 0 → F.profile.β / 3 < F.profile.t →
    16 / 25 < F.profile.star.q → IndependentBridges F.profile →
    ∃ δ B, let p := MarkedToLP.state F.profile
      0 ≤ δ ∧ WingOther p δ ∧ WingMeasures F.profile δ B ∧ SpreadBills p δ B

/-- **In-Flight Residual 1 (`FreshWingsResidual`):** `ProfileBridges.fresh` and
`ProfileBridges.wings` on active lexicographically selected unique-bottom faces. -/
abbrev FreshWingsResidual : Prop :=
  ∀ (F : HalfSupportFace), UniqueBottom F → LexSelected F.β (F.μ, F.W) →
    263 / 182 < F.β → FreshWingsOnFace F

/-- Direct  adapter: supplying `FreshCutVariationalData` and
`WingSpreadResidual` discharges `FreshWingsOnFace F`. -/
theorem freshWingsOnFace_of_stepKKT_variational (F : HalfSupportFace)
    (uniq : UniqueBottom F)
    (hFreshVar : MasterContext F.profile realY0 → Endpoint F.profile →
      145269 / 100000 < F.profile.β →
      ∀ k : F.profile.Cut, F.profile.globalCut k → Saturated F.profile k →
        FreshCutVariationalData F.profile k)
    (hWingVar : MasterContext F.profile realY0 → Leaf3 F.profile →
      F.profile.r = 0 → F.profile.β / 3 < F.profile.t →
      16 / 25 < F.profile.star.q → IndependentBridges F.profile →
      WingSpreadResidual F.profile) :
    FreshWingsOnFace F where
  fresh ctx ep hi k cut sat :=
    stepKKT_freshCutAndContacts (stepKKTCoreOfFace F) (hFreshVar ctx ep hi k cut sat)
  wings ctx l z h q ind :=
    stepKKT_wingPackage (stepExtremalCoreOfFace F uniq) F.hdens ctx.toActive l z h q
      (hWingVar ctx l z h q ind)

/-- **In-Flight Residual 2 (`MidShort1456Residual`):** face-independent rational
box cover on `[1.456, 1.4606]` outside the two already-verified boxes
(`HalfSupportToMiddleShortBridge.MiddleShort1456Certificate`). -/
abbrev MidShort1456Residual : Prop :=
  HalfSupportToMiddleShortBridge.MiddleShort1456Certificate

/-- Direct adapter: any cover of `MiddleShort1456Domain` discharges `MidShort1456Residual`. -/
theorem midShort1456_of_full_cover
    (cover : ∀ x : StepKKTToLeaf4MiddleShort.MiddleShort3006Inputs,
      MiddleShort1456Domain x.toMiddleShortData → False) :
    MidShort1456Residual :=
  HalfSupportToMiddleShortBridge.of_full_cover cover

/-- Residual 3 (per-face): Band 0 native strip feasibility on `F.profile`. -/
def Band0StripFeasible (F : HalfSupportFace) : Prop :=
  dispatchBand F.profile.s F.profile.w = 0 → StripToNativeFeasible F.profile

/-- **In-Flight Residual 3 (`Band0Residual`):** Band 0 strip tail on active
lexicographically selected unique-bottom faces. -/
abbrev Band0Residual : Prop :=
  ∀ (F : HalfSupportFace), UniqueBottom F → LexSelected F.β (F.μ, F.W) →
    263 / 182 < F.β → Band0StripFeasible F

/-- Convenience adapter: a direct Band 0 refutation immediately discharges `Band0StripFeasible F`. -/
theorem band0StripFeasible_of_refutation (F : HalfSupportFace)
    (hRef : dispatchBand F.profile.s F.profile.w = 0 →
      Selected F.profile → Leaf4Top F.profile realY0 →
      (3 / 500) * F.profile.s ≤ F.profile.w → F.profile.w < 495 / 10000 →
      1 / 2 < F.profile.star.q → False) :
    Band0StripFeasible F := fun h0 sel top lo hi q =>
  (hRef h0 sel top lo hi q).elim

/-- Residual 4 (per-face): Bands 1–8 native strip feasibility on `F.profile`. -/
def Bands1To8StripFeasible (F : HalfSupportFace) : Prop :=
  dispatchBand F.profile.s F.profile.w ≠ 0 → StripToNativeFeasible F.profile

/-- **In-Flight Residual 4 (`Bands1To8Residual`):** Bands 1–8 strip tail on
active lexicographically selected unique-bottom faces. -/
abbrev Bands1To8Residual : Prop :=
  ∀ (F : HalfSupportFace), UniqueBottom F → LexSelected F.β (F.μ, F.W) →
    263 / 182 < F.β → Bands1To8StripFeasible F

/-- Convenience adapter: a direct Bands 1–8 refutation immediately discharges `Bands1To8StripFeasible F`. -/
theorem bands1To8StripFeasible_of_refutation (F : HalfSupportFace)
    (hRef : dispatchBand F.profile.s F.profile.w ≠ 0 →
      Selected F.profile → Leaf4Top F.profile realY0 →
      (3 / 500) * F.profile.s ≤ F.profile.w → F.profile.w < 495 / 10000 →
      1 / 2 < F.profile.star.q → False) :
    Bands1To8StripFeasible F := fun h18 sel top lo hi q =>
  (hRef h18 sel top lo hi q).elim

/-- Adapter from suffix-only target (`HalfSupportToBands1To8Complete`):
since all 96 primitive boxes, strict dispatch, bottom saturation, `1/2 < q₀`,
and emitted prefix rows before R070 are already unconditionally discharged in
`face_bands1To8_forced_negative_suffix`, proving nonnegativity of the remaining
emitted suffix entries after `beforeWindow` immediately discharges `Bands1To8Residual`. -/
theorem bands1To8Residual_of_suffix_nonneg
    (hsuffix : ∀ (F : HalfSupportFace), UniqueBottom F → LexSelected F.β (F.μ, F.W) →
      263 / 182 < F.β → Leaf4Top F.profile realY0 →
      ∀ (b : Fin 8), InBand b.succ F.profile.s F.profile.w →
      let T := F.equalRowCost
      let S := StepKKTToMasterSelectedBridge.faceState T.nonempty F.μ F.one F.W F.β F.w
      ∀ (a : HalfSupportToBands1To8Complete.ProbePair T)
        (h : AllNineBandsUnifiedStripRefutation.HalfIdx)
        (br : AllNineBandsUnifiedStripRefutation.BranchIdx),
        MarkedBranch.StrictOrder S (Leaf4Bands1To8.middle h) →
        MarkedBranch.StrictRole S
          (HalfSupportToBands1To8Complete.blindMass T)
          (HalfSupportToBands1To8Complete.centerMass T)
          (Leaf4Bands1To8.role br) →
        ∀ z ∈ (MarkedBranch.emitted S (Leaf4Bands1To8.physicalBand b)
            (Leaf4Bands1To8.middle h)
            (Leaf4Bands1To8.role br)
            (HalfSupportToBands1To8Complete.physicalInputs T a)).drop
              (HalfSupportToBands1To8Complete.beforeWindow (Leaf4Bands1To8.role br)),
          0 ≤ z.2) :
    Bands1To8Residual := by
  intro F uniq lex hact
  refine bands1To8StripFeasible_of_refutation F ?_
  intro hne _ top lo hi _
  have hbox := MarkedToLP.selectedScoreMassBox top.1 top.2.1 top.2.2
    (Std.le_of_lt Real1033.decimal_enclosure.2)
  have hmem : InBand (dispatchBand F.profile.s F.profile.w) F.profile.s F.profile.w :=
    dispatch_mem hbox.2.1 hbox.2.2 lo (Std.le_of_lt hi)
  have hsucc : ∃ b : Fin 8, b.succ = dispatchBand F.profile.s F.profile.w := by
    let idx := dispatchBand F.profile.s F.profile.w
    have hpos : 0 < idx.val := by
      have : idx.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      omega
    exact ⟨⟨idx.val - 1, by have := idx.isLt; omega⟩, Fin.ext (by dsimp [Fin.succ]; omega)⟩
  obtain ⟨b, hb⟩ := hsucc
  rw [← hb] at hmem
  obtain ⟨a, h, br, ord, guard, _, z, hz, hneg⟩ :=
    face_bands1To8_forced_negative_suffix F uniq lex hact top b hmem
  exact Std.not_le.mpr hneg (hsuffix F uniq lex hact top b hmem a h br ord guard z hz)

/-- Bundled container holding all four minimal in-flight residual hypotheses. -/
structure InFlightResiduals : Prop where
  hFreshWings : FreshWingsResidual
  hMidShort1456 : MidShort1456Residual
  hBand0 : Band0Residual
  hBands1To8 : Bands1To8Residual

end FourResiduals

/-!
================================================================================
SECTION 5: MASTER FACE ASSEMBLY AND REFUTATION
================================================================================
-/

section FaceAssembly

/-- Assembles all 12 fields of ` MasterProfileToContradiction.ProfileBridges`
on an active lexicographically selected unique-bottom `HalfSupportFace`:
10/12 fields are discharged unconditionally (`pre`, `old`, `anchors`, `early`,
`third`, `topMarks`, `marked`, `tinyWings`, `tinyHigh`, plus `middleShort`
reduced via `HalfSupportToMiddleShortBridge`), leaving only `FreshWingsOnFace`
and `MidShort1456Residual`. -/
theorem assemble_profileBridges (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) (hact : 263 / 182 < F.β)
    (fw : FreshWingsOnFace F) (hMidShort1456 : MidShort1456Residual) :
    ProfileBridges F.profile where
  pre hle := (Std.not_lt_of_ge hle hact).elim
  old := face_old F uniq
  fresh := fw.fresh
  anchors := face_anchors F
  early := face_early F uniq
  third := face_third F uniq
  topMarks := face_topMarks F uniq
  wings := fw.wings
  marked := face_marked F uniq lex
  tinyWings := face_tinyWings F uniq lex
  tinyHigh := face_tinyHigh F uniq lex
  middleShort := halfSupport_middleShort F
    (LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex) hMidShort1456

/-- Assembles ` MasterProfileToContradiction.StripToNativeFeasible` from the
Band 0 and Bands 1–8 strip pieces by splitting on `dispatchBand = 0`. -/
theorem assemble_stripToNativeFeasible (F : HalfSupportFace)
    (h0 : Band0StripFeasible F) (h18 : Bands1To8StripFeasible F) :
    StripToNativeFeasible F.profile := by
  by_cases hb : dispatchBand F.profile.s F.profile.w = 0
  · exact h0 hb
  · exact h18 hb

/-- **Master face-level refutation:** Every lexicographically selected,
unique-bottom `HalfSupportFace` below `realY0` is refuted from the four minimal
residual interfaces; the range `F.β ≤ 263/182` is refuted unconditionally. -/
theorem lex_unique_halfSupportFace_refuted
    (hFreshWings : FreshWingsResidual)
    (hMidShort1456 : MidShort1456Residual)
    (hBand0 : Band0Residual)
    (hBands1To8 : Bands1To8Residual)
    (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) : False := by
  by_cases hlow : F.β ≤ 263 / 182
  · exact face_refuted_low_score F uniq hlow
  · have hact : 263 / 182 < F.β := Std.not_le.mp hlow
    have hsel : Selected F.profile := face_selected F uniq lex hact
    have hpb : ProfileBridges F.profile :=
      assemble_profileBridges F uniq lex hact
        (hFreshWings F uniq lex hact) hMidShort1456
    have hstrip : StripToNativeFeasible F.profile :=
      assemble_stripToNativeFeasible F
        (hBand0 F uniq lex hact) (hBands1To8 F uniq lex hact)
    exact selected_profile_refuted hsel F.hβ_lt hpb hstrip

end FaceAssembly

/-!
================================================================================
SECTION 6: DENSE STEP-GRAPHON & FIXED-MASS MAXIMIZER EXCLUSION (ALL `n ≥ 1`)
================================================================================
-/

section StepGraphonExclusion

private theorem fsum_bijection_eq {n m : Nat} (e : Fin n → Fin m)
    (inj : ∀ i j, e i = e j → i = j) (sur : ∀ j, ∃ i, e i = j) (f : Fin m → R) :
    fsum (fun i => f (e i)) = fsum f := by
  have slice (j : Fin m) : (fsum fun i => if e i = j then f (e i) else 0) = f j := by
    obtain ⟨k, rfl⟩ := sur j
    have pt (i : Fin n) : (if e i = e k then f (e i) else 0) = (if k = i then f (e k) else 0) := by
      by_cases eq : k = i
      · subst i; simp only [ite_true]
      · rw [ite_eq_right eq, ite_eq_right (fun h => eq (inj _ _ h).symm)]
    rw [funext pt, fsum_indicator]
  calc
    fsum (fun i => f (e i))
      = fsum (fun i => fsum fun j => if e i = j then f (e i) else 0) :=
        fsum_congr fun i => (fsum_indicator (e i) _).symm
    _ = fsum f := (fsum_swap _).trans (fsum_congr slice)

private theorem nodup_filter_len_lt {α : Type} (l : List α) (p : α → Bool)
    {a : α} (ha : a ∈ l) (hf : p a = false) : (l.filter p).length + 1 ≤ l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · rw [hf]; simp only [Bool.false_eq_true, ite_false]; have := List.length_filter_le p xs; omega
    · cases p x <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;>
        have := ih hxs <;> omega

private theorem fin_inj_le {m n : Nat} (e : Fin m → Fin n)
    (inj : ∀ a b, e a = e b → a = b) : m ≤ n := by
  have hnd : ((List.finRange m).map e).Nodup := by
    have haux : ∀ l : List (Fin m), l.Nodup → (l.map e).Nodup := fun l => by
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd
        have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun h => by
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h
          exact hnot (inj y x hyx ▸ hy), ih hxs⟩
    exact haux (List.finRange m) (List.nodup_finRange m)
  have hlen : ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro l₂ hnd hs
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
      have hx2 : x ∈ l₂ := hs x (by simp)
      have hlt := nodup_filter_len_lt l₂ (fun y => decide (y ≠ x)) hx2 (by simp)
      have hsub' : ∀ y ∈ xs, y ∈ l₂.filter (fun z => decide (z ≠ x)) := fun y hy =>
        List.mem_filter.mpr ⟨hs y (List.mem_cons_of_mem _ hy),
          decide_eq_true (fun eq => hnot (eq ▸ hy))⟩
      have hrec := ih _ hxs hsub'
      simp only [List.length_cons]; omega
  have h := hlen _ (List.finRange n) hnd (fun i _ => List.mem_finRange i)
  simpa only [List.length_map, List.length_finRange] using h

private theorem fsum_image_pos {m n : Nat} (e : Fin m → Fin n)
    (inj : ∀ a b, e a = e b → a = b) {μ : Mass n} (nn : ∀ i, 0 ≤ μ i)
    (sur : ∀ i, 0 < μ i ↔ ∃ a, e a = i) (f : Fin n → R) :
    fsum (fun a => μ (e a) * f (e a)) = fsum (fun i => μ i * f i) := by
  have slice (i : Fin n) :
      (fsum fun a => if e a = i then μ (e a) * f (e a) else 0) = μ i * f i := by
    by_cases hi : 0 < μ i
    · obtain ⟨k, rfl⟩ := (sur i).mp hi
      have pt (a : Fin m) :
          (if e a = e k then μ (e a) * f (e a) else 0) =
          (if k = a then μ (e k) * f (e k) else 0) := by
        by_cases eq : k = a
        · subst a; simp only [ite_true]
        · rw [ite_eq_right eq, ite_eq_right (fun h => eq (inj _ _ h).symm)]
      rw [funext pt, fsum_indicator]
    · have hz : μ i = 0 := Std.le_antisymm (Std.not_lt.mp hi) (nn i)
      have pt (a : Fin m) : (if e a = i then μ (e a) * f (e a) else 0) = 0 := by
        by_cases eq : e a = i
        · exact (hi ((sur i).mpr ⟨a, eq⟩)).elim
        · exact ite_eq_right eq
      rw [funext pt, fsum_const, Semiring.mul_zero, hz, Semiring.zero_mul]
  calc
    fsum (fun a => μ (e a) * f (e a))
      = fsum (fun a => fsum fun i => if e a = i then μ (e a) * f (e a) else 0) :=
        fsum_congr fun a => (fsum_indicator (e a) _).symm
    _ = fsum (fun i => μ i * f i) := (fsum_swap _).trans (fsum_congr slice)

/-- Any `n ≥ 1` and cap `B < realY0` with `maxDensity hn B > 1/2` produces a
lexicographically selected, unique-bottom `HalfSupportFace` with `F.β < B` and
`F.m ≤ n`, wiring `HalfDensityMaximizerBridge.half_density_primal` into
`WeaklySafeCarrierAndMomentSelection.exists_lex_selected_half_support` and
`minimum_twin_reduction`. -/
theorem dense_maxDensity_to_lex_unique_face {n : Nat} (hn : 0 < n) {B : R}
    (highB : 1 / 2 < maxDensity hn B) (bad : B < realY0) :
    ∃ F : HalfSupportFace, F.β < B ∧ F.m ≤ n ∧
      LexSelected F.β (F.μ, F.W) ∧ UniqueBottom F ∧
      HalfSupport F.β B (F.μ, F.W) := by
  have hB1 : 1 < B := one_lt_cap_of_high hn highB
  have hBpos : 0 < B := by grind only
  have hB32 : B < 3 / 2 := Std.lt_trans bad ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  obtain ⟨β, hβ1, hβB, _, _, Y₀, best₀, half₀, _, low₀⟩ := half_density_primal hn highB hB32
  have hβy0 : β < realY0 := Std.lt_trans hβB bad
  obtain ⟨Y, hlexY, bestY, halfY, _, suppY⟩ :=
    exists_lex_selected_half_support hn hBpos hB32 (Std.le_of_lt hβB) best₀ half₀ low₀
  obtain ⟨m, e, inj, sur, bestM, wM, hpM, halfM, _, faceM, rowsM, posM, loM, _⟩ := suppY
  let μM : Mass m := fun a => Y.1 (e a)
  let WM : Kernel m R := fun a b => Y.2 (e a) (e b)
  have hdegM (a : Fin m) : degree μM WM a = degree Y.1 Y.2 (e a) :=
    fsum_image_pos e inj bestY.1.1.1 sur (fun i => Y.2 (e a) i)
  have hmomM (k : Nat) : degMoment (μM, WM) k = degMoment Y k := by
    unfold degMoment mean
    rw [show (fun a => μM a * powR (degree μM WM a) k) =
      (fun a => Y.1 (e a) * powR (degree Y.1 Y.2 (e a)) k) from funext fun a => by rw [hdegM a]]
    exact fsum_image_pos e inj bestY.1.1.1 sur (fun i => powR (degree Y.1 Y.2 i) k)
  have hlexM : LexSelected β (μM, WM) :=
    lexSelected_of_embed e inj hlexY bestM.1 (halfM.trans halfY.symm) hmomM
  have hm_le : m ≤ n := fin_inj_le e inj
  have hβ14641 : β ≤ 14641 / 10000 :=
    Std.le_of_lt (Std.lt_trans hβy0 ExtremalPriceCeilingAndBottomLaws.realY0_lt_14641_div_10000)
  have hred := minimum_twin_reduction bestM hpM halfM hBpos hB32 (Std.le_of_lt hβB) hβ14641
    (admissible_compatible μM WM β) faceM (Std.lt_of_lt_of_le posM loM) rowsM
  obtain ⟨hK'm, hμbp, hdens', _, huniq', best', wb, hlex_imp, face', rows', pos', lo', hi', hsupp', _⟩ :=
    hred
  let hK := StepKKTToMasterSelectedBridge.pos_of_fsum_one bestM.1.1.2
  let K' := collapsedOrder hK μM WM
  let μb := collapsedMass hK μM WM
  let Wb := collapsedKernel hK μM WM
  have hlow' : ∃ u, degree μb Wb u ≤ β / 3 := by
    obtain ⟨_, e', inj', sur', _, _, _, _, ⟨j, hj⟩, _⟩ := hsupp'
    refine ⟨e' j, ?_⟩
    have eq := fsum_bijection_eq e' inj' (fun u => (sur' u).mp (hμbp u)) (fun u => μb u * Wb (e' j) u)
    change (fsum fun u => μb (e' u) * Wb (e' j) (e' u)) ≤ β / 3 at hj
    rw [eq] at hj
    exact hj
  let F : HalfSupportFace :=
    ⟨K', μb, Wb, β, wb, hβ1, hβy0, best', hμbp, hdens', hlow', face', rows',
      Std.lt_of_lt_of_le pos' lo', hi'⟩
  exact ⟨F, hβB, Nat.le_trans hK'm hm_le, hlex_imp hlexM, huniq', hsupp'⟩

/-- **Exact Simplex Step-Graphon Density Bound (`maxDensity ≤ 1/2`):**
For every `n ≥ 1` and `B < realY0`, `maxDensity hn B ≤ 1/2`. -/
theorem maxDensity_le_half_below_realY0
    (hFreshWings : FreshWingsResidual)
    (hMidShort1456 : MidShort1456Residual)
    (hBand0 : Band0Residual)
    (hBands1To8 : Bands1To8Residual)
    {n : Nat} (hn : 0 < n) {B : R} (bad : B < realY0) :
    maxDensity hn B ≤ 1 / 2 := by
  apply Std.not_lt.mp
  intro highB
  obtain ⟨F, _, _, lex, uniq, _⟩ := dense_maxDensity_to_lex_unique_face hn highB bad
  exact lex_unique_halfSupportFace_refuted hFreshWings hMidShort1456 hBand0 hBands1To8 F uniq lex

/-- No feasible simplex step-graphon of any finite order `n ≥ 1` with triangle
cap `B < realY0` has edge density strictly greater than `1/2`. -/
theorem simplex_step_cap_refuted
    (hFreshWings : FreshWingsResidual)
    (hMidShort1456 : MidShort1456Residual)
    (hBand0 : Band0Residual)
    (hBands1To8 : Bands1To8Residual)
    {n : Nat} (hn : 0 < n) {B : R} (bad : B < realY0)
    (X : Step n) (feas : FeasibleSimplexStep n B X) (high : 1 / 2 < density X.1 X.2) : False := by
  have hle : density X.1 X.2 ≤ maxDensity hn B := feasible_le_value hn feas
  have hbound : maxDensity hn B ≤ 1 / 2 :=
    maxDensity_le_half_below_realY0 hFreshWings hMidShort1456 hBand0 hBands1To8 hn bad
  exact Std.not_lt_of_ge (Std.le_trans hle hbound) high

/-- **Fixed-Mass Step-Graphon Exclusion (`FiniteStepExactAllNBridge.NoDenseMaximizer`):**
For every `n ≥ 1` and `β < realY0`, there is no fixed-mass `GlobalMaximizer n β U`
with `1/2 < edgeDensity U`. -/
theorem no_dense_maximizer_below_realY0
    (hFreshWings : FreshWingsResidual)
    (hMidShort1456 : MidShort1456Residual)
    (hBand0 : Band0Residual)
    (hBands1To8 : Bands1To8Residual) :
    ∀ n : Nat, 0 < n → ∀ β : R, β < realY0 →
      FiniteStepExactAllNBridge.NoDenseMaximizer n β := by
  rintro n hn β bad ⟨U, best, high⟩
  have hfeas : FeasibleSimplexStep n β (uniform n, U) :=
    ⟨FiniteGraphToStepGraphon.uniform_probability hn, best.1⟩
  have hdens : density (uniform n) U = FiniteStepExactAllNBridge.edgeDensity U := rfl
  exact simplex_step_cap_refuted hFreshWings hMidShort1456 hBand0 hBands1To8 hn bad
    (uniform n, U) hfeas (hdens.symm ▸ high)

end StepGraphonExclusion

/-!
================================================================================
SECTION 7: TOP-LEVEL END-TO-END ERDŐS PROBLEM 1033 THEOREMS
================================================================================
-/

section TopLevelErdos1033

/-- **Finite Simple Graph Cap Refutation:** No finite simple graph on `n ≥ 1`
vertices with `4 * e(G) > n²` has any triangle-degree-sum cap `B < realY0`,
wired directly through `LexSelectedToCutRemainderAndSelected.finite_graph_to_selected`. -/
theorem finite_graph_cap_refuted
    (hFreshWings : FreshWingsResidual)
    (hMidShort1456 : MidShort1456Residual)
    (hBand0 : Band0Residual)
    (hBands1To8 : Bands1To8Residual)
    {n : Nat} (hn : 0 < n) (G : FiniteSimpleGraph n) {B : R}
    (he : 4 * edgeCount G > n ^ 2) (cap : FiniteCap G B) (bad : B < realY0) : False := by
  obtain ⟨F, _, _, lex, uniq, _, _, _, _⟩ :=
    LexSelectedToCutRemainderAndSelected.finite_graph_to_selected hn G he cap bad
  exact lex_unique_halfSupportFace_refuted hFreshWings hMidShort1456 hBand0 hBands1To8 F uniq lex

private theorem natCast_le_of_le {a b : Nat} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp only [Nat.add_zero]; exact Std.le_refl _
  | succ k ih =>
    have hstep : ((a + k : Nat) : R) ≤ ((a + k + 1 : Nat) : R) := by
      have : ((a + k + 1 : Nat) : R) = ((a + k : Nat) : R) + 1 := Semiring.natCast_succ (a + k)
      rw [this]
      have h01 : (0 : R) ≤ 1 := Std.le_of_lt OrderedRing.zero_lt_one
      grind only
    exact Std.le_trans ih hstep

/-- **Exact All-`n ≥ 1` Finite-Graph Lower Bound for Erdős Problem 1033 (Zero `o(n)` Loss):**
Every finite simple graph `G` on `n ≥ 1` vertices with `4 * edgeCount G > n²`
contains a triangle of degree sum at least `realY0 * n` (and `maxTriDegSum ≥ realY0 * n`),
wired via `FiniteStepExactAllNBridge.exact_all_n_at_realY0`. -/
theorem erdos_1033_lower_bound_all_n
    (hFreshWings : FreshWingsResidual)
    (hMidShort1456 : MidShort1456Residual)
    (hBand0 : Band0Residual)
    (hBands1To8 : Bands1To8Residual)
    {n : Nat} (hn : 0 < n) (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n ^ 2) :
    (∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R)) ∧
    realY0 * (n : R) ≤ (G.maxTriDegSum : R) := by
  have hex := FiniteStepExactAllNBridge.exact_all_n_at_realY0
    (no_dense_maximizer_below_realY0 hFreshWings hMidShort1456 hBand0 hBands1To8) n hn G he
  obtain ⟨u, v, w, htri, hge⟩ := hex
  have hle : G.triDegSum u v w ≤ G.maxTriDegSum :=
    (G.maxTriDegSum_le_iff G.maxTriDegSum).1 (Nat.le_refl _) u v w htri
  exact ⟨⟨u, v, w, htri, hge⟩, Std.le_trans hge (natCast_le_of_le hle)⟩

/-- Asymptotic lower bound in `FiniteGraphToStepGraphon.AsymptoticLower`. -/
theorem erdos_1033_asymptotic_lower
    (hFreshWings : FreshWingsResidual)
    (hMidShort1456 : MidShort1456Residual)
    (hBand0 : Band0Residual)
    (hBands1To8 : Bands1To8Residual) :
    FiniteGraphToStepGraphon.AsymptoticLower := by
  intro ε hε
  refine ⟨1, fun n hn G he => ?_⟩
  obtain ⟨⟨u, v, w, htri, hge⟩, _⟩ :=
    erdos_1033_lower_bound_all_n hFreshWings hMidShort1456 hBand0 hBands1To8 (by omega) G he
  have hn_pos : (0 : R) < (n : R) := OrderedRing.pos_natCast_of_pos n (by omega)
  have hsub : (realY0 - ε) * (n : R) ≤ realY0 * (n : R) :=
    OrderedRing.mul_le_mul_of_nonneg_right (by grind only) (Std.le_of_lt hn_pos)
  exact ⟨u, v, w, htri, Std.le_trans hsub hge⟩

/-- **Unconditional Executable Sharpness** (zero residual hypotheses). -/
theorem erdos_1033_explicit_sharpness (ε : R) (pos : 0 < ε) :
    ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N,
      let G := SharpnessConstruction.explicitGraph n
      G.edgeCount = n ^ 2 / 4 + 1 ∧ 4 * G.edgeCount > n ^ 2 ∧
      (G.maximum : R) ≤ (realY0 + ε) * (n : R) :=
  MasterProfileToContradiction.explicit_sharpness ε pos

/-- **Unconditional Finite-`n` Sharpness (`n ≥ 100`)** (zero residual hypotheses). -/
theorem erdos_1033_sharpness_all_n (n : Nat) (hn : 100 ≤ n) :
    ∃ G : FiniteSimpleGraph n,
      edgeCount G = n ^ 2 / 4 + 1 ∧ 4 * edgeCount G > n ^ 2 ∧
      (∃ u v w, Triangle G u v w) ∧
      (∀ u v w, Triangle G u v w → (G.triDegSum u v w : R) < realY0 * (n : R) + 5) ∧
      (G.maxTriDegSum : R) < realY0 * (n : R) + 5 := by
  obtain ⟨heq, hgt, htri, hlt⟩ := FiniteGraphToStepGraphon.sharpness_all_n n hn
  let G := FiniteGraphToStepGraphon.sharpnessGraph n
  obtain ⟨u, v, w, ht, hmax⟩ := G.maxTriDegSum_attained (mantel_triangle_existence G hgt).2.2.1
  refine ⟨G, heq, hgt, htri, hlt, ?_⟩
  rw [← hmax]
  exact hlt u v w ht

/-- **Master End-to-End Theorem for Erdős Problem 1033 (Explicit 4-Parameter Form):**
Parameterized solely by the four exact minimal in-flight residuals
(`hFreshWings`, `hMidShort1456`, `hBand0`, `hBands1To8`), jointly establishes:
1. All-`n ≥ 1` fixed-mass step-graphon maximizer exclusion (`NoDenseMaximizer`)
   and simplex density ceiling (`maxDensity ≤ 1/2`) strictly below `realY0`,
2. Exact all-`n ≥ 1` finite-graph triangle-degree-sum lower bound `realY0 * n`
   (zero `o(n)` loss),
3. Unconditional executable sharpness (`∀ ε > 0, ∃ N ≥ 100, ∀ n ≥ N, ...`),
4. Full two-sided `FiniteGraphToStepGraphon.Erdos1033Asymptotic`. -/
theorem erdos_1033_end_to_end_master
    (hFreshWings : FreshWingsResidual)
    (hMidShort1456 : MidShort1456Residual)
    (hBand0 : Band0Residual)
    (hBands1To8 : Bands1To8Residual) :
    (∀ n : Nat, (hn : 0 < n) → ∀ β : R, β < realY0 →
      FiniteStepExactAllNBridge.NoDenseMaximizer n β ∧ maxDensity hn β ≤ 1 / 2) ∧
    (∀ {n : Nat}, 0 < n → ∀ G : FiniteSimpleGraph n, 4 * edgeCount G > n ^ 2 →
      ∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R)) ∧
    (∀ ε : R, 0 < ε → ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N,
      let G := SharpnessConstruction.explicitGraph n
      G.edgeCount = n ^ 2 / 4 + 1 ∧ 4 * G.edgeCount > n ^ 2 ∧
      (G.maximum : R) ≤ (realY0 + ε) * (n : R)) ∧
    FiniteGraphToStepGraphon.Erdos1033Asymptotic :=
  ⟨fun n hn β hβ =>
    ⟨no_dense_maximizer_below_realY0 hFreshWings hMidShort1456 hBand0 hBands1To8 n hn β hβ,
     maxDensity_le_half_below_realY0 hFreshWings hMidShort1456 hBand0 hBands1To8 hn hβ⟩,
   fun hn G he =>
     (erdos_1033_lower_bound_all_n hFreshWings hMidShort1456 hBand0 hBands1To8 hn G he).1,
   erdos_1033_explicit_sharpness,
   ⟨erdos_1033_asymptotic_lower hFreshWings hMidShort1456 hBand0 hBands1To8,
    FiniteGraphToStepGraphon.sharpness_upper⟩⟩

/-- Bundled 1-argument corollary of `erdos_1033_end_to_end_master`. -/
theorem erdos_1033_end_to_end_master_bundled (res : InFlightResiduals) :
    (∀ n : Nat, (hn : 0 < n) → ∀ β : R, β < realY0 →
      FiniteStepExactAllNBridge.NoDenseMaximizer n β ∧ maxDensity hn β ≤ 1 / 2) ∧
    (∀ {n : Nat}, 0 < n → ∀ G : FiniteSimpleGraph n, 4 * edgeCount G > n ^ 2 →
      ∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R)) ∧
    (∀ ε : R, 0 < ε → ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N,
      let G := SharpnessConstruction.explicitGraph n
      G.edgeCount = n ^ 2 / 4 + 1 ∧ 4 * G.edgeCount > n ^ 2 ∧
      (G.maximum : R) ≤ (realY0 + ε) * (n : R)) ∧
    FiniteGraphToStepGraphon.Erdos1033Asymptotic :=
  erdos_1033_end_to_end_master res.hFreshWings res.hMidShort1456 res.hBand0 res.hBands1To8

/-- Definitional-equality witness confirming zero type or coercion mismatches
across all wired upstream projections (`ProfileBridges`, `HalfSupportNonMarkedBridges`,
`SupportData.profile`, `stepProfile`, and `MiddleShort1456Certificate`). -/
theorem master_alignment_rfl (F : HalfSupportFace) (uniq : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) (hact : 263 / 182 < F.β)
    (fw : FreshWingsOnFace F) (hMidShort1456 : MidShort1456Residual) :
    let T {p : Prop} (_ : p) := p
    (F.profile, (supportDataOfFace F).profile,
      T (assemble_profileBridges F uniq lex hact fw hMidShort1456).middleShort,
      T (assemble_profileBridges F uniq lex hact fw hMidShort1456).anchors,
      T (assemble_profileBridges F uniq lex hact fw hMidShort1456).tinyWings,
      T (assemble_profileBridges F uniq lex hact fw hMidShort1456).tinyHigh) =
    (StepKKTToNonLeaf4Bills.stepProfile F.hm F.μ F.one F.W F.β F.w,
      F.profile,
      T (halfSupport_middleShort F
          (LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex) hMidShort1456),
      T (halfSupport_to_anchors F),
      T (halfSupport_tinyWings_of_leaf4Marked F
          (LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex)),
      T (halfSupport_tinyHigh_of_leaf4Marked F
          (LexSelectedToCutRemainderAndSelected.leaf4Marked F uniq lex))) :=
  rfl

end TopLevelErdos1033

end Erdos1033.EndToEndMasterAssembly
