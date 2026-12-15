import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.StepKKTToMasterSelectedBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws
import Erdos1033.StepKKTToLeaf4MarkedGeometry
import Erdos1033.MasterProfileToContradiction

/-!
# Front-to-Back End-to-End Glue: `HalfSupport` → `MasterGlue.Profile` → Erdős 1033

Wires the five proof modules:
- `HalfDensityMaximizerBridge` (finite simple graph → exact half-density joint
  maximizer on positive support `HalfSupport`)
- `StepKKTToMasterSelectedBridge` (`faceBotProfile`, `FaceKKTSelectedExtra`,
  `faceKKT_to_selected`, support-indexed `PaidMarginal`, four-way mass partition)
- `ExtremalPriceCeilingAndBottomLaws` (unconditional `EqualRowCostFaceKKT` laws
  below `realY0`: row cost, price ceiling `< 1`, degree separation, bottom filling)
- `StepKKTToLeaf4MarkedGeometry` (`face_marked` constructing `MarkedData` and
  `Geometry` directly from `FaceKKT` + `priceCeiling` + `bottomSat` + `HasProbeFloor`
  + `FreshSelection`)
- `MasterProfileToContradiction` (`selected_profile_refuted` plus unconditional
  `explicit_sharpness`)

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `Mathlib`,
zero `import Lean`, and zero `Calibrated`.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace Erdos1033.HalfSupportToMasterProfileGlue

open Lean.Grind Classical
open FiniteGraphMoments
open FiniteGraphToStarLaws
open FiniteGraphToStepGraphon
open ExtremalKKT
open StepGraphonMaximizationToKKT
open UnconditionalAdmissibleKKT
open SimplexMassMaximizerRowCost
open HalfDensityMaximizerBridge
open EndToEndBridgeV3 (realY0)
open MasterGlue
open NonStrip NonStripPart2 NonStripPart3 NonStripWingCoverAndDispatch
open MasterProfileToContradiction

local notation "R" => Real1033

/-!
================================================================================
SECTION 1: SEAM ALIGNMENT BETWEEN  AND 
================================================================================
-/

section SeamAlignment

variable {K : Nat}

/-- `realY0` and `EndToEndBridgeV3.realY0` are definitionally identical. -/
theorem realY0_eq : ExtremalPriceCeilingAndBottomLaws.realY0 = realY0 := rfl

/-- `minDeg` and `minDeg` agree on every nonempty finite support. -/
theorem minDeg_eq (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) :
    ExtremalPriceCeilingAndBottomLaws.minDeg hK μ W =
      StepKKTToMasterSelectedBridge.minDeg hK μ W :=
  Std.le_antisymm
    (ExtremalPriceCeilingAndBottomLaws.minDeg_le_deg hK μ W
      (StepKKTToMasterSelectedBridge.botAnchor hK μ W))
    (StepKKTToMasterSelectedBridge.argMin_le hK (degree μ W)
      (ExtremalPriceCeilingAndBottomLaws.botAnchor hK μ W))

/-- `maxDeg` and `maxDeg` agree on every nonempty finite support. -/
theorem maxDeg_eq (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) :
    ExtremalPriceCeilingAndBottomLaws.maxDeg hK μ W =
      StepKKTToMasterSelectedBridge.maxDeg hK μ W :=
  Std.le_antisymm
    (StepKKTToMasterSelectedBridge.le_argMax hK (degree μ W)
      (ExtremalPriceCeilingAndBottomLaws.topAnchor hK μ W))
    (ExtremalPriceCeilingAndBottomLaws.deg_le_maxDeg hK μ W
      (StepKKTToMasterSelectedBridge.topAnchor hK μ W))

/-- `midThreshold` equals the canonical `t = β - m - D` of `faceBotProfile`. -/
theorem midThreshold_eq (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K)) :
    ExtremalPriceCeilingAndBottomLaws.midThreshold hK μ W β =
      (StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w).t := by
  unfold ExtremalPriceCeilingAndBottomLaws.midThreshold
    MasterGlue.Profile.t StepKKTToMasterSelectedBridge.faceBotProfile
  rw [maxDeg_eq hK μ W, minDeg_eq hK μ W]
  grind only

/-- Direct bridge across the / anchor seam: `botStrictMask` (anchored
at `botAnchor`) is contained in `AdmissibleZero` for every symmetric kernel. -/
theorem botStrictMask_subset_admissibleZero (hK : 0 < K) (μ : Fin K → R)
    {W : Kernel K R} (sw : Symmetric W) (β : R) :
    ∀ i j, StepKKTToMasterSelectedBridge.botStrictMask hK μ W β i j →
      AdmissibleZero μ W β i j := by
  let l := StepKKTToMasterSelectedBridge.botAnchor hK μ W
  let m := StepKKTToMasterSelectedBridge.minDeg hK μ W
  let D := StepKKTToMasterSelectedBridge.maxDeg hK μ W
  rintro i j ⟨hz, ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩⟩
  · refine (admissible_iff_local sw l j).mpr ⟨hz, fun k _ _ => ?_⟩
    have hdk : degree μ W k ≤ D := StepKKTToMasterSelectedBridge.le_argMax hK (degree μ W) k
    have hdl : degree μ W l = m := rfl
    unfold slots; grind only
  · refine (admissible_iff_local sw i l).mpr ⟨hz, fun k _ _ => ?_⟩
    have hdk : degree μ W k ≤ D := StepKKTToMasterSelectedBridge.le_argMax hK (degree μ W) k
    have hdl : degree μ W l = m := rfl
    unfold slots; grind only

/-- Every vertex strictly below `t` is unconditionally `Allowed` at `botAnchor`
on the canonical `AdmissibleZero` face. -/
theorem ms_botAnchor_cheap_allowed (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    {W : Kernel K R} (sw : Symmetric W) (box : Box W) (β : R)
    (w : List (R × Triple K)) {i : Fin K}
    (hcheap : degree μ W i <
      (StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w).t) :
    Allowed W (AdmissibleZero μ W β)
      (StepKKTToMasterSelectedBridge.botAnchor hK μ W) i := by
  let l := StepKKTToMasterSelectedBridge.botAnchor hK μ W
  by_cases hpos : 0 < W l i
  · exact Or.inl hpos
  · have hz : W l i = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (box l i).1
    exact Or.inr (botStrictMask_subset_admissibleZero hK μ sw β l i
      ⟨hz, Or.inl ⟨rfl, hcheap⟩⟩)

/-- Unconditional cheap-vertex bottom filling directly on `botAnchor` (i.e. on
`x.star.q` and `x.star.f`), bridging the private-`argMaxList` anchor seam of . -/
theorem ms_botAnchor_cheap_filling (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} (sw : Symmetric W) (box : Box W) {β : R}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    {i : Fin K}
    (hcheap : degree μ W i <
      (StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w).t) :
    let l := StepKKTToMasterSelectedBridge.botAnchor hK μ W
    let p := price μ w
    (p l + p i < 1 → W l i = 1) ∧
    (1 < p l + p i → W l i = 0) ∧
    (W l i < 1 → 1 ≤ p l + p i) := by
  let l := StepKKTToMasterSelectedBridge.botAnchor hK μ W
  have hall : Allowed W (AdmissibleZero μ W β) l i :=
    ms_botAnchor_cheap_allowed hK μ one sw box β w hcheap
  have hnf : W l i < 1 → 1 ≤ price μ w l + price μ w i := face.signs.nonfull l i hall
  refine ⟨fun hlt => ?_, fun hgt => ?_, hnf⟩
  · apply Std.le_antisymm (box l i).2
    apply Std.not_lt.mp; intro hlt1
    have := hnf hlt1; grind only
  · apply Std.le_antisymm _ (box l i).1
    apply Std.not_lt.mp; intro hpos
    have := face.signs.occupied l i hpos; grind only

/-- Whenever `m < t` and the bottom loop at `botAnchor` is nonfull, `x.star.q ≥ 1/2`. -/
theorem ms_botAnchor_nonfull_loop_ge_half (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} (sw : Symmetric W) (box : Box W) {β : R}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    (hmt : StepKKTToMasterSelectedBridge.minDeg hK μ W <
      (StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w).t)
    (hloop : W (StepKKTToMasterSelectedBridge.botAnchor hK μ W)
      (StepKKTToMasterSelectedBridge.botAnchor hK μ W) < 1) :
    (1 : R) / 2 ≤
      (StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w).star.q := by
  have hfill := (ms_botAnchor_cheap_filling hK sw box face hmt).2.2 hloop
  change (1 : R) / 2 ≤ price μ w (StepKKTToMasterSelectedBridge.botAnchor hK μ W)
  grind only

end SeamAlignment

/-!
================================================================================
SECTION 2: `HalfSupportFace` AND FINITE-GRAPH → `MasterGlue.Profile` GLUE
================================================================================
-/

section HalfSupportGlue

/-- Intrinsic positive-support half-density joint-maximizer face extracted from
` HalfDensityMaximizerBridge.HalfSupport`. Ambient vertex count `n`, embedding
`e : Fin m → Fin n`, outer cap `B`, and unthinned step `Y` are eliminated cleanly. -/
structure HalfSupportFace where
  m : Nat
  μ : Fin m → R
  W : Kernel m R
  β : R
  w : List (R × Triple m)
  hβ_ge : 1 ≤ β
  hβ_lt : β < realY0
  best : JointMax β (μ, W)
  hp : ∀ k, 0 < μ k
  hdens : density μ W = 1 / 2
  hlow : ∃ k, degree μ W k ≤ β / 3
  face : FaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w
  hrows : ∀ k, rowCost μ W (price μ w) k = 1 / 2 - β * totalMarkedMass w
  hs_pos : 0 < totalMarkedMass w
  hs_le : totalMarkedMass w ≤ 1 / 6

namespace HalfSupportFace

theorem one (F : HalfSupportFace) : fsum F.μ = 1 := F.best.1.1.2

theorem hm (F : HalfSupportFace) : 0 < F.m :=
  StepKKTToMasterSelectedBridge.pos_of_fsum_one F.one

theorem feas (F : HalfSupportFace) : FeasibleStep F.m F.μ F.β F.W := F.best.1.2

/-- Canonical `MasterGlue.Profile Real1033` built by `faceBotProfile`. -/
def profile (F : HalfSupportFace) : MasterGlue.Profile R :=
  StepKKTToMasterSelectedBridge.faceBotProfile F.hm F.μ F.one F.W F.β F.w

def bot (F : HalfSupportFace) : Fin F.m :=
  StepKKTToMasterSelectedBridge.botAnchor F.hm F.μ F.W

def top (F : HalfSupportFace) : Fin F.m :=
  StepKKTToMasterSelectedBridge.topAnchor F.hm F.μ F.W

/-- Direct `EqualRowCostFaceKKT` witness with zero extra hypotheses. -/
theorem equalRowCost (F : HalfSupportFace) :
    ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT
      F.μ F.one F.W F.β (AdmissibleZero F.μ F.W F.β) F.w
      (1 / 2 - F.β * totalMarkedMass F.w) where
  nonempty := F.hm
  pos := F.hp
  symm := F.feas.1
  box := F.feas.2.1
  cap := F.feas.2.2
  density_ge := Std.le_of_eq F.hdens.symm
  compatible := admissible_compatible F.μ F.W F.β
  face := F.face
  mass_pos := F.hs_pos
  equal_row_cost := F.hrows

/-- Exact  stationarity form `rowCost = density - β * s`. -/
theorem stationary (F : HalfSupportFace) (k : Fin F.m) :
    rowCost F.μ F.W (price F.μ F.w) k = density F.μ F.W - F.β * totalMarkedMass F.w := by
  rw [F.hdens]
  exact F.hrows k

theorem beta_le_masterHi (F : HalfSupportFace) : F.β ≤ 183 / 125 := by
  have h1 := Real1033.decimal_enclosure.2
  have h2 := F.hβ_lt
  change F.β < Real1033.rootWitness.y₀ at h2
  grind only

end HalfSupportFace

/-- Unpack any ` HalfSupport` witness below `realY0` into a canonical `HalfSupportFace`. -/
theorem halfSupport_to_face {n : Nat} {β B : R} {Y : Step n}
    (h1 : 1 ≤ β) (hβ : β < realY0) (hs : HalfSupport β B Y) :
    ∃ F : HalfSupportFace, F.β = β ∧ (1 / 2 - B / 3) / B ≤ F.profile.s := by
  obtain ⟨m, e, _, _, best, w, hp, hdens, hlow, face, hrows, hpos, hle, hcap⟩ := hs
  refine ⟨{
    m := m
    μ := fun k => Y.1 (e k)
    W := fun k l => Y.2 (e k) (e l)
    β := β
    w := w
    hβ_ge := h1
    hβ_lt := hβ
    best := best
    hp := hp
    hdens := hdens
    hlow := hlow
    face := face
    hrows := hrows
    hs_pos := Std.lt_of_lt_of_le hpos hle
    hs_le := hcap
  }, rfl, hle⟩

/-- Complete unconditional property package on `F.profile`, obtained from the
half-density maximizer, selected-profile bridge, and extremal price laws. -/
theorem halfSupportFace_unconditional_laws (F : HalfSupportFace) :
    let x := F.profile
    (1 ≤ x.β ∧ x.β < realY0 ∧ x.β ≤ 183 / 125) ∧
    (0 < x.s ∧ x.s ≤ 1 / 6) ∧
    density F.μ F.W = 1 / 2 ∧
    (∀ k, rowCost F.μ F.W (price F.μ F.w) k = x.c) ∧
    2 * x.β * x.s ≤ 1 / 2 ∧
    (1 / 4 ≤ x.c ∧ x.c ≤ x.m) ∧
    (0 < 3 * x.s ∧ 3 * x.s < 1 / 2) ∧
    mean F.μ (fun i => price F.μ F.w i * price F.μ F.w i) ≤ (3 / 2) * x.s ∧
    (x.m < 1 / 2 ∧ 1 / 2 < x.D) ∧
    (x.m < x.t ∧ x.t ≤ x.D) ∧
    (2 * x.m + x.D < x.β ∧ x.β ≤ x.m + 2 * x.D) ∧
    1 < x.D + x.t ∧
    (∀ i, x.t < degree F.μ F.W i → F.W F.top i = 0) ∧
    (∀ i, price F.μ F.w i < 1) ∧
    (x.star.q < 1 ∧ ExtremalPriceCeilingAndBottomLaws.maxPrice F.hm F.μ F.w < 1) ∧
    (Compatible F.μ F.W F.β (StepKKTToMasterSelectedBridge.botStrictMask F.hm F.μ F.W F.β) ∧
     ∀ i j, StepKKTToMasterSelectedBridge.botStrictMask F.hm F.μ F.W F.β i j →
       AdmissibleZero F.μ F.W F.β i j) ∧
    (∀ i, degree F.μ F.W i < x.t →
      (x.star.q + price F.μ F.w i < 1 → F.W F.bot i = 1) ∧
      (1 < x.star.q + price F.μ F.w i → F.W F.bot i = 0) ∧
      (F.W F.bot i < 1 → 1 ≤ x.star.q + price F.μ F.w i)) ∧
    (F.W F.bot F.bot < 1 → 1 / 2 ≤ x.star.q ∧ x.star.q < 1) ∧
    ((∃ i j, Allowed F.W (AdmissibleZero F.μ F.W F.β) i j ∧ F.W i j < 1) →
      1 / 2 ≤ ExtremalPriceCeilingAndBottomLaws.maxPrice F.hm F.μ F.w ∧
      ExtremalPriceCeilingAndBottomLaws.maxPrice F.hm F.μ F.w < 1) ∧
    (0 ≤ x.u ∧ 0 ≤ x.q_m ∧ 0 ≤ x.r ∧ 0 ≤ x.w ∧ x.u + x.q_m + x.r + x.w = x.s) ∧
    (∀ t : StepKKTToMasterSelectedBridge.PosTriple F.w,
      Tight F.μ F.W F.β t.val ∧ Occupied F.W t.val) ∧
    MarkedToLP.PaidMarginal
      (StepKKTToMasterSelectedBridge.faceObserved F.hm F.μ F.one F.W F.β F.w)
      (StepKKTToMasterSelectedBridge.supportMark F.hm F.μ F.one F.W F.β F.w)
      (MarkedToLP.starTests x
        (StepKKTToMasterSelectedBridge.face_positiveMean F.hm F.hp F.one F.W F.β F.w))
      (StepKKTToMasterSelectedBridge.supportTestIntegral F.w fun t => (F.face.table t).1) := by
  have h60 :=
    ExtremalPriceCeilingAndBottomLaws.extremal_price_ceiling_and_bottom_laws_below_realY0
      F.equalRowCost F.hβ_lt
  obtain ⟨_, h2bs, hq4, hcm, h3pos, h3lt, hsm, hmlt, hDgt, hmt, htD, hbr, hDt,
    _, hplt, hmaxlt, _, _, _, _, _, hnonfull⟩ := h60
  rw [F.hdens] at h2bs
  rw [minDeg_eq F.hm F.μ F.W] at hcm hmlt hmt hbr
  rw [maxDeg_eq F.hm F.μ F.W] at hDgt htD hbr hDt
  rw [midThreshold_eq F.hm F.μ F.one F.W F.β F.w] at hmt htD hDt
  have h2m : 2 * F.profile.m + F.profile.D < F.profile.β := by
    change 2 * StepKKTToMasterSelectedBridge.minDeg F.hm F.μ F.W +
      StepKKTToMasterSelectedBridge.maxDeg F.hm F.μ F.W < F.β
    change StepKKTToMasterSelectedBridge.minDeg F.hm F.μ F.W <
      F.β - StepKKTToMasterSelectedBridge.minDeg F.hm F.μ F.W -
      StepKKTToMasterSelectedBridge.maxDeg F.hm F.μ F.W at hmt
    grind only
  have hmiss : ∀ i, F.profile.t < degree F.μ F.W i → F.W F.top i = 0 := fun i hi =>
    StepKKTToMasterSelectedBridge.highMiss_at_any_maxDeg
      F.hm F.hp F.one F.feas rfl (Std.le_of_lt hDt) i hi
  refine ⟨⟨F.hβ_ge, F.hβ_lt, F.beta_le_masterHi⟩, ⟨F.hs_pos, F.hs_le⟩, F.hdens,
    F.hrows, h2bs, ⟨hq4, hcm⟩, ⟨h3pos, h3lt⟩, hsm, ⟨hmlt, hDgt⟩, ⟨hmt, htD⟩,
    ⟨h2m, hbr⟩, hDt, hmiss, hplt, ⟨hplt F.bot, hmaxlt⟩,
    ⟨StepKKTToMasterSelectedBridge.botStrictMask_compatible F.hm F.μ F.W F.feas.1 F.β,
      botStrictMask_subset_admissibleZero F.hm F.μ F.feas.1 F.β⟩,
    fun i hi => ms_botAnchor_cheap_filling F.hm F.feas.1 F.feas.2.1 F.face hi,
    fun hloop => ⟨ms_botAnchor_nonfull_loop_ge_half F.hm F.feas.1 F.feas.2.1 F.face hmt hloop,
      hplt F.bot⟩,
    hnonfull,
    StepKKTToMasterSelectedBridge.faceKKT_mass_partition F.hm F.face,
    StepKKTToMasterSelectedBridge.posTriple_tight_and_occupied F.face,
    StepKKTToMasterSelectedBridge.faceKKT_support_paidMarginal F.hm F.hp F.one F.face⟩

/-- **Finite-Graph → `HalfSupport` → `MasterGlue.Profile` Glue (Mission Part 1):**
From ANY finite simple graph `G` on `n ≥ 1` vertices with `4 * e(G) > n²` and any
cap `B < realY0` (`(G.maxTriDegSum : R) ≤ B * n`), invokes  to obtain `HalfSupport`,
unpacks `F : HalfSupportFace`, extracts canonical `x := F.profile : MasterGlue.Profile R`,
and establishes `1 ≤ x.β < B < realY0`, `0 < (1/2 - B/3)/B ≤ x.s ≤ 1/6`, and every
unconditional law from `–`. -/
theorem finite_graph_to_half_support_profile_glue {n : Nat} (hn : 0 < n)
    (G : FiniteSimpleGraph n) {B : R} (he : 4 * edgeCount G > n ^ 2)
    (hmax : (G.maxTriDegSum : R) ≤ B * (n : R)) (bad : B < realY0) :
    ∃ (β : R) (Y : Step n) (F : HalfSupportFace),
      1 ≤ β ∧ β < B ∧ β < realY0 ∧
      maxDensity hn β = 1 / 2 ∧
      (∀ b, maxDensity hn b ≤ 1 / 2 ↔ b ≤ β) ∧
      (∀ b, β < b → 1 / 2 < maxDensity hn b) ∧
      JointMax β Y ∧ density Y.1 Y.2 = 1 / 2 ∧
      MarkedApproach β B Y ∧ HalfSupport β B Y ∧
      F.β = β ∧
      F.profile.β < B ∧ F.profile.β < realY0 ∧
      0 < (1 / 2 - B / 3) / B ∧ (1 / 2 - B / 3) / B ≤ F.profile.s ∧ F.profile.s ≤ 1 / 6 ∧
      (1 / 4 ≤ F.profile.c ∧ F.profile.c ≤ F.profile.m ∧
        F.profile.m < 1 / 2 ∧ 1 / 2 < F.profile.D ∧
        F.profile.m < F.profile.t ∧ F.profile.t ≤ F.profile.D ∧
        1 < F.profile.D + F.profile.t ∧
        0 < 3 * F.profile.s ∧ 3 * F.profile.s < 1 / 2 ∧
        (∀ i, price F.μ F.w i < 1) ∧ F.profile.star.q < 1) := by
  have hcap : FiniteCap G B := (finite_cap_iff_max G he B).mpr hmax
  obtain ⟨β, h1, hβB, hβY0, hmd, hiff, hgt, Y, hjm, hdensY, hma, hs⟩ :=
    finite_graph_half_density_maximizer hn G he hcap bad
  obtain ⟨F, hFβ, hcharge⟩ := halfSupport_to_face h1 hβY0 hs
  have hBpos : 0 < B := Std.lt_of_lt_of_le (Std.lt_of_lt_of_le OrderedRing.zero_lt_one h1)
    (Std.le_of_lt hβB)
  have hB32 : B < 3 / 2 := by
    have h := Real1033.decimal_enclosure.2
    change B < Real1033.rootWitness.y₀ at bad
    grind only
  have hch_pos : 0 < (1 / 2 - B / 3) / B := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr hBpos)
  have hl := halfSupportFace_unconditional_laws F
  refine ⟨β, Y, F, h1, hβB, hβY0, hmd, hiff, hgt, hjm, hdensY, hma, hs, hFβ,
    (by change F.β < B; rw [hFβ]; exact hβB), F.hβ_lt, hch_pos, hcharge, F.hs_le,
    hl.2.2.2.2.2.1.1, hl.2.2.2.2.2.1.2,
    hl.2.2.2.2.2.2.2.2.1.1, hl.2.2.2.2.2.2.2.2.1.2,
    hl.2.2.2.2.2.2.2.2.2.1.1, hl.2.2.2.2.2.2.2.2.2.1.2,
    hl.2.2.2.2.2.2.2.2.2.2.2.1,
    hl.2.2.2.2.2.2.1.1, hl.2.2.2.2.2.2.1.2,
    hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1⟩

end HalfSupportGlue

/-!
================================================================================
SECTION 3: MINIMAL `HalfSupportClosureInputs` & END-TO-END ERDŐS 1033 THEOREMS
================================================================================
-/

section EndToEndMasterTemplate

/-- Residual fields needed for `MasterGlue.Selected F.profile` on an active
`HalfSupportFace`. `botRowCost` and cheap bottom pairs `deg i < t` are already
discharged by the imported half-support and price-law bridges. -/
structure HalfSupportSelectedResidual (F : HalfSupportFace) : Prop where
  botBlockedGeT : ∀ i, F.profile.t ≤ degree F.μ F.W i →
    ¬ Allowed F.W (AdmissibleZero F.μ F.W F.β) F.bot i →
    1 ≤ price F.μ F.w F.bot + price F.μ F.w i
  priceCeiling : ∀ i, price F.μ F.w i ≤ price F.μ F.w F.bot
  saturation : F.profile.t = F.profile.D →
    ∀ k, F.profile.globalCut k → MasterGlue.Saturated F.profile k
  noBottomOnly : MasterGlue.Interior F.profile →
    0 < StepKKTToMasterSelectedBridge.massQ F.hm F.μ F.W F.w →
    0 < StepKKTToMasterSelectedBridge.massR F.hm F.μ F.W F.w → False
  mixedPos : MasterGlue.Interior F.profile →
    0 < StepKKTToMasterSelectedBridge.massU F.hm F.μ F.W F.w

/-- Direct construction of `MasterGlue.Selected F.profile` via
`faceKKT_to_selected`. -/
theorem halfSupport_to_selected (F : HalfSupportFace)
    (h : HalfSupportSelectedResidual F) : MasterGlue.Selected F.profile := by
  have hblk : ∀ i, ¬ Allowed F.W (AdmissibleZero F.μ F.W F.β) F.bot i →
      1 ≤ price F.μ F.w F.bot + price F.μ F.w i := fun i hnot => by
    by_cases hlt : degree F.μ F.W i < F.profile.t
    · exact (hnot (ms_botAnchor_cheap_allowed F.hm F.μ F.one F.feas.1 F.feas.2.1 F.β F.w hlt)).elim
    · exact h.botBlockedGeT i (Std.not_lt.mp hlt) hnot
  have hextra : StepKKTToMasterSelectedBridge.FaceKKTSelectedExtra
      F.hm F.μ F.one F.W F.β (AdmissibleZero F.μ F.W F.β) F.w := {
    botBlockedCheap := hblk
    botRowCost := F.hrows F.bot
    priceCeiling := h.priceCeiling
    saturation := h.saturation
    noBottomOnly := h.noBottomOnly
    mixedPos := h.mixedPos
  }
  exact StepKKTToMasterSelectedBridge.faceKKT_to_selected
    F.hm F.hp F.one F.feas F.face F.hs_pos F.hdens F.beta_le_masterHi hextra

/-- Residual  fields needed to discharge ` ProfileBridges.marked` via
` StepKKTToLeaf4MarkedGeometry.face_marked`. Properly guarded by `MasterContext`
and `Leaf4`, and sharing `priceCeiling` from `HalfSupportSelectedResidual`. -/
structure HalfSupportLeaf4MarkedResidual (F : HalfSupportFace) : Prop where
  bottomSat : MasterContext F.profile realY0 → Leaf4 F.profile →
    ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = price F.μ F.w F.bot
  probe : MasterContext F.profile realY0 → Leaf4 F.profile →
    StepKKTToLeaf4MarkedGeometry.HasProbeFloor F.hm F.one (W := F.W) (β := F.β) (w := F.w)
  freshCut : MasterContext F.profile realY0 → Leaf4 F.profile →
    StepKKTToLeaf4MarkedGeometry.FreshSelection F.profile

/-- Exact ` ProfileBridges.marked` field discharged directly by `face_marked`. -/
theorem halfSupport_to_marked (F : HalfSupportFace)
    (ceil : ∀ i, price F.μ F.w i ≤ price F.μ F.w F.bot)
    (h : HalfSupportLeaf4MarkedResidual F) :
    MasterContext F.profile realY0 → Leaf4 F.profile →
    ∃ d : UpperCutoffAndLowerStripBridge.MarkedData F.profile,
      182 / 125 ≤ F.profile.β → 495 / 10000 ≤ F.profile.w →
      UpperCutoffAndLowerStripBridge.Geometry d := fun ctx l =>
  StepKKTToLeaf4MarkedGeometry.face_marked
    F.hm F.hp F.feas F.face F.stationary ceil
    (h.bottomSat ctx l) (h.probe ctx l) (h.freshCut ctx l) ctx l

/-- Remaining active-regime non-`marked` fields of ` ProfileBridges`. -/
structure HalfSupportNonMarkedBridges (F : HalfSupportFace) : Prop where
  old : MasterContext F.profile realY0 → Endpoint F.profile →
    F.profile.β ≤ 145269 / 100000 → SpokePayments F.profile
  fresh : MasterContext F.profile realY0 → Endpoint F.profile →
    145269 / 100000 < F.profile.β →
    ∀ k : F.profile.Cut, F.profile.globalCut k → Saturated F.profile k →
      ∃ A ℓ h, FreshCutBills F.profile A ℓ h ∧
        (0 < F.profile.c - (1 - A) * F.profile.m → MeasuredContacts F.profile k A ℓ)
  anchors : MasterContext F.profile realY0 → NoCutEndpoint F.profile →
    Closed (145269 / 100000) F.profile.β (1464 / 1000) → AnchorPayments F.profile
  early : MasterContext F.profile realY0 → Leaf3 F.profile →
    (0 < F.profile.r ∨ F.profile.t ≤ F.profile.β / 3) → SlotField.EarlyRows F.profile
  third : MasterContext F.profile realY0 → Leaf3 F.profile →
    F.profile.r = 0 → F.profile.β / 3 < F.profile.t → HighThirdBills F.profile
  topMarks : MasterContext F.profile realY0 → Leaf3 F.profile →
    F.profile.r = 0 → F.profile.β / 3 < F.profile.t →
    16 / 25 < F.profile.star.q → AnchorMarks F.profile
  wings : MasterContext F.profile realY0 → Leaf3 F.profile →
    F.profile.r = 0 → F.profile.β / 3 < F.profile.t →
    16 / 25 < F.profile.star.q → IndependentBridges F.profile →
    ∃ δ B, let p := MarkedToLP.state F.profile
      0 ≤ δ ∧ WingOther p δ ∧ WingMeasures F.profile δ B ∧ SpreadBills p δ B
  tinyWings : MasterContext F.profile realY0 → Leaf4 F.profile →
    182 / 125 < F.profile.β → F.profile.β ≤ Numeric.tinyScoreCeiling →
    F.profile.w < (3 / 500) * F.profile.s → WingPayments (MarkedToLP.state F.profile)
  tinyHigh : MasterContext F.profile realY0 → Leaf4 F.profile →
    Numeric.tinyScoreCeiling < F.profile.β →
    F.profile.w < (3 / 500) * F.profile.s → Tiny3011Bridge F.profile
  middleShort : MasterContext F.profile realY0 → Leaf4 F.profile →
    182 / 125 < F.profile.β → F.profile.β < 14606 / 10000 →
    (3 / 500) * F.profile.s ≤ F.profile.w → ShortMiddle F.profile → False

/-- Minimal residual closure bundle for the final `EndToEndMaster.lean` assembly:
separates the low-score preselection bill (`β ≤ 263/182`, needing no `Selected` or
`Leaf4` data) from the active regime (`263/182 < β < realY0`), discharges `botRowCost`
and cheap bottom entries `< t`, and constructs `MarkedData` and `Geometry`
through `StepKKTToLeaf4MarkedGeometry.face_marked`. -/
structure HalfSupportClosureInputs : Prop where
  pre : ∀ F : HalfSupportFace, F.β ≤ 263 / 182 → PreselectionBills F.profile
  selected : ∀ F : HalfSupportFace, 263 / 182 < F.β → HalfSupportSelectedResidual F
  leaf4Marked : ∀ F : HalfSupportFace, 263 / 182 < F.β → HalfSupportLeaf4MarkedResidual F
  bridges : ∀ F : HalfSupportFace, 263 / 182 < F.β → HalfSupportNonMarkedBridges F
  strip : ∀ F : HalfSupportFace, 263 / 182 < F.β → StripToNativeFeasible F.profile

/-- Refutation of ANY `HalfSupportFace` below `realY0` from `HalfSupportClosureInputs`,
dispatching directly to ` MasterProfileToContradiction.selected_profile_refuted`
on the active regime and to `NonStrip.refuteLower` below `263/182`. -/
theorem halfSupportFace_refuted (inp : HalfSupportClosureInputs)
    (F : HalfSupportFace) : False := by
  by_cases hlow : F.β ≤ 263 / 182
  · exact refuteLower (lowerMomentFromBills (inp.pre F hlow)) hlow
  · have hact : 263 / 182 < F.β := Std.not_le.mp hlow
    have hselRes := inp.selected F hact
    have hsel : MasterGlue.Selected F.profile := halfSupport_to_selected F hselRes
    have hbr := inp.bridges F hact
    have hpb : ProfileBridges F.profile := {
      pre := fun hle => (hlow hle).elim
      old := hbr.old
      fresh := hbr.fresh
      anchors := hbr.anchors
      early := hbr.early
      third := hbr.third
      topMarks := hbr.topMarks
      wings := hbr.wings
      marked := halfSupport_to_marked F hselRes.priceCeiling (inp.leaf4Marked F hact)
      tinyWings := hbr.tinyWings
      tinyHigh := hbr.tinyHigh
      middleShort := hbr.middleShort
    }
    exact selected_profile_refuted hsel F.hβ_lt hpb (inp.strip F hact)

/-- No finite simple graph on `n ≥ 1` vertices with `4 * e(G) > n²` admits any
triangle-degree-sum cap `B < realY0`. -/
theorem finite_graph_cap_refuted (inp : HalfSupportClosureInputs) {n : Nat}
    (hn : 0 < n) (G : FiniteSimpleGraph n) {B : R}
    (he : 4 * edgeCount G > n ^ 2) (cap : FiniteCap G B) (bad : B < realY0) : False := by
  obtain ⟨β, h1, _, hβY0, _, _, _, Y, _, _, _, hs⟩ :=
    finite_graph_half_density_maximizer hn G he cap bad
  obtain ⟨F, _, _⟩ := halfSupport_to_face h1 hβY0 hs
  exact halfSupportFace_refuted inp F

/-- **Exact Finite-`n` Lower Bound for Erdős Problem 1033 (All `n ≥ 1`, Zero `o(n)` Loss):**
Given `HalfSupportClosureInputs`, EVERY finite simple graph `G` on `n ≥ 1` vertices
with `4 * edgeCount G > n²` contains a triangle of degree sum at least `realY0 * n`
(and its maximum triangle degree sum is at least `realY0 * n`). -/
theorem erdos_1033_lower_bound_all_n (inp : HalfSupportClosureInputs) {n : Nat}
    (hn : 0 < n) (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n ^ 2) :
    (∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R)) ∧
    realY0 * (n : R) ≤ (G.maxTriDegSum : R) := by
  have hmax : realY0 * (n : R) ≤ (G.maxTriDegSum : R) := by
    apply Std.not_lt.mp
    intro hlt
    have hn_pos : (0 : R) < (n : R) := OrderedRing.pos_natCast_of_pos n hn
    have hn_ne : (n : R) ≠ 0 := (Std.ne_of_lt hn_pos).symm
    let B : R := (G.maxTriDegSum : R) / (n : R)
    have hmul : B * (n : R) = (G.maxTriDegSum : R) := Field.div_mul_cancel hn_ne
    have hbad : B < realY0 := by
      apply Std.not_le.mp
      intro hge
      have hscaled := OrderedRing.mul_le_mul_of_nonneg_right hge (Std.le_of_lt hn_pos)
      rw [hmul] at hscaled
      exact Std.not_lt_of_ge hscaled hlt
    have hcap : FiniteCap G B := (finite_cap_iff_max G he B).mpr (Std.le_of_eq hmul.symm)
    exact finite_graph_cap_refuted inp hn G he hcap hbad
  obtain ⟨u, v, w, htri, heq⟩ := G.maxTriDegSum_attained (mantel_triangle_existence G he).2.2.1
  exact ⟨⟨u, v, w, htri, heq ▸ hmax⟩, hmax⟩

/-- Immediate asymptotic lower-bound corollary in `FiniteGraphToStepGraphon.AsymptoticLower`. -/
theorem erdos_1033_asymptotic_lower (inp : HalfSupportClosureInputs) :
    FiniteGraphToStepGraphon.AsymptoticLower := by
  intro ε hε
  refine ⟨1, fun n hn G he => ?_⟩
  obtain ⟨⟨u, v, w, htri, hge⟩, _⟩ := erdos_1033_lower_bound_all_n inp (by omega) G he
  have hn_pos : (0 : R) < (n : R) := OrderedRing.pos_natCast_of_pos n (by omega)
  have hsub : (realY0 - ε) * (n : R) ≤ realY0 * (n : R) :=
    OrderedRing.mul_le_mul_of_nonneg_right (by grind only) (Std.le_of_lt hn_pos)
  exact ⟨u, v, w, htri, Std.le_trans hsub hge⟩

/-- **Unconditional Executable Sharpness for Erdős Problem 1033**, re-exported
directly from ` MasterProfileToContradiction.explicit_sharpness`. -/
theorem erdos_1033_explicit_sharpness (ε : R) (pos : 0 < ε) :
    ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N,
      let G := SharpnessConstruction.explicitGraph n
      G.edgeCount = n ^ 2 / 4 + 1 ∧ 4 * G.edgeCount > n ^ 2 ∧
      (G.maximum : R) ≤ (realY0 + ε) * (n : R) :=
  MasterProfileToContradiction.explicit_sharpness ε pos

/-- **Unified End-to-End Master Template Theorem for Erdős Problem 1033:**
Combines (1) the exact all-`n ≥ 1` finite-graph lower bound `realY0 * n` (zero `o(n)` loss)
conditional ONLY on `HalfSupportClosureInputs`, (2) unconditional executable sharpness
from , and (3) `FiniteGraphToStepGraphon.Erdos1033Asymptotic`. -/
theorem erdos_1033_end_to_end_master (inp : HalfSupportClosureInputs) :
    (∀ {n : Nat}, 0 < n → ∀ G : FiniteSimpleGraph n, 4 * edgeCount G > n ^ 2 →
      ∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R)) ∧
    (∀ ε : R, 0 < ε → ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N,
      let G := SharpnessConstruction.explicitGraph n
      G.edgeCount = n ^ 2 / 4 + 1 ∧ 4 * G.edgeCount > n ^ 2 ∧
      (G.maximum : R) ≤ (realY0 + ε) * (n : R)) ∧
    FiniteGraphToStepGraphon.Erdos1033Asymptotic :=
  ⟨fun hn G he => (erdos_1033_lower_bound_all_n inp hn G he).1,
   erdos_1033_explicit_sharpness,
   ⟨erdos_1033_asymptotic_lower inp, FiniteGraphToStepGraphon.sharpness_upper⟩⟩

end EndToEndMasterTemplate

end Erdos1033.HalfSupportToMasterProfileGlue
