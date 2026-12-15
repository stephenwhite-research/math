import Erdos1033.FiniteGraphToPositiveMassKKT
import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws
import Erdos1033.KKTMarkedGraphonToSectionData
import Erdos1033.StepKKTToMasterSelectedBridge
import Erdos1033.MasterProfileToContradiction

/-! Finite physical inputs for the two strict tiny branches.
Wires the exact half-density positive-support maximizer (`HalfSupport`) and
`ExtremalPriceCeilingAndBottomLaws` into `Leaf4MarkedStep` and
`ProfileBridges.tinyWings` / `ProfileBridges.tinyHigh`, unconditionally
discharges `ProductTests` via tied-wing symmetrization, reduces
`LocalAnchorPairs` to `NoMiddleCoverPartner`, and simplifies `LocalApexBlocks`
to `LocalApexCut` + `ProfileCutMatch`. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Erdos1033.StepKKTToLeaf4TinyBills

open Lean.Grind MasterGlue Leaf4RawBills MarkedToLP NonStrip NonStripPart2
open FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT KKTToSection
open NonStripPart3 NonStripWingCoverAndDispatch

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F] {n k : Nat}

private theorem divLe {a b c : F} (cp : 0 < c) (h : a ≤ b*c) : a/c ≤ b := by
  have eq := Field.div_mul_cancel (x := a) (by grind only : c ≠ 0)
  apply Std.not_lt.mp; intro opp
  have := OrderedRing.mul_lt_mul_of_pos_right opp cp; grind only

private theorem leDiv {a b c : F} (cp : 0 < c) (h : a*c ≤ b) : a ≤ b/c := by
  have eq := Field.div_mul_cancel (x := b) (by grind only : c ≠ 0)
  apply Std.not_lt.mp; intro opp
  have := OrderedRing.mul_lt_mul_of_pos_right opp cp; grind only

/-- This obstruction applies even if some face has constant cost on every row. -/
theorem dense_not_same_section {μ : Fin n → F} {W : Kernel n F}
    (dense : 1/2 < density μ W) (S : Leaf4MarkedStep n k F) :
    ¬ (S.μ = μ ∧ S.W = W) := by
  rintro ⟨rfl,rfl⟩
  exact (Std.ne_of_lt dense) S.density_half.symm

/-- Direct specialization of the finite graph front half: its positive
face is genuine, and its own kernel cannot be the half-density section. -/
theorem finite_front {β : Real1033} (hn : 0<n) (small : β<EndToEndBridgeV3.realY0)
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    (edges : 4*FiniteGraphToStepGraphon.edgeCount G > n^2)
    (cap : ∀ i j l, FiniteGraphToStepGraphon.Triangle G i j l →
      (FiniteGraphToStepGraphon.deg G i : Real1033) + (FiniteGraphToStepGraphon.deg G j : Real1033) +
        (FiniteGraphToStepGraphon.deg G l : Real1033) ≤ β*(n : Real1033)) :
    let μ := FiniteGraphToStepGraphon.uniform n
    let one := (FiniteGraphToStepGraphon.uniform_probability hn).2
    ∃ (β' : Real1033) (W : Kernel n Real1033), β'≤β ∧
      (∀ k (S : Leaf4MarkedStep n k Real1033), ¬(S.μ=μ ∧ S.W=W)) ∧
      ∀ A : Mask n, Compatible μ W β' A → ∃ w, FaceKKT μ one W β' A w ∧ 0<totalMarkedMass w := by
  obtain ⟨β',W,_,_,le,_,_,_,_,_,_,dense,_,faces⟩ :=
    FiniteGraphToPositiveMassKKT.finite_graph_to_positive_mass_kkt_below_realY0 hn small G edges cap
  refine ⟨β',W,le,fun _ S => dense_not_same_section dense S,?_⟩
  intro A h
  obtain ⟨w,ok,pos,_,_⟩ := faces A h
  exact ⟨w,ok,pos⟩

/-- Unpack exact half-density positive-support maximizer (`HalfSupport`)
directly into 's `EqualRowCostFaceKKT` package on `AdmissibleZero`. -/
theorem halfSupport_to_equalRowCost {β B : Real1033} {Y : SimplexMassMaximizerRowCost.Step n}
    (hs : HalfDensityMaximizerBridge.HalfSupport β B Y) :
    ∃ (m : Nat) (e : Fin m → Fin n) (μ : Fin m → Real1033) (one : fsum μ = 1)
      (W : Kernel m Real1033) (w : List (Real1033 × Triple m)),
      Function.Injective e ∧ (∀ i, 0 < Y.1 i ↔ ∃ k, e k = i) ∧
      (∀ k, μ k = Y.1 (e k)) ∧ (∀ k l, W k l = Y.2 (e k) (e l)) ∧
      density μ W = 1 / 2 ∧
      (∃ k, degree μ W k ≤ β / 3) ∧
      0 < (1 / 2 - B / 3) / B ∧
      (1 / 2 - B / 3) / B ≤ totalMarkedMass w ∧ totalMarkedMass w ≤ 1 / 6 ∧
      ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
        (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w) := by
  obtain ⟨m, e, inj, sur, best, w, hp, half, low, face, rows, sPos, sLo, sHi⟩ := hs
  let μ : Fin m → Real1033 := fun k => Y.1 (e k)
  let W : Kernel m Real1033 := fun k l => Y.2 (e k) (e l)
  obtain ⟨k0, hk0⟩ := low
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le k0.val) k0.isLt
  have hEq : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ best.1.1.2 W β
      (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w) :=
    { nonempty := hm
      pos := hp
      symm := best.1.2.1
      box := best.1.2.2.1
      cap := best.1.2.2.2
      density_ge := Std.le_of_eq half.symm
      compatible := UnconditionalAdmissibleKKT.admissible_compatible μ W β
      face := face
      mass_pos := Std.lt_of_lt_of_le sPos sLo
      equal_row_cost := rows }
  exact ⟨m, e, μ, best.1.1.2, W, w, inj, sur, fun _ => rfl, fun _ _ => rfl,
    half, ⟨k0, hk0⟩, sPos, sLo, sHi, hEq⟩

/-- **Exact half-density finite-graph front end**: replaces the dead `density > 1/2`
same-kernel hook by wiring `finite_graph_half_density_maximizer`
directly to 's `EqualRowCostFaceKKT` and `extremal_price_ceiling_and_bottom_laws_below_realY0`. -/
theorem half_density_front {B : Real1033} (hn : 0 < n)
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    (edges : 4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2)
    (cap : FiniteGraphToStepGraphon.FiniteCap G B)
    (bad : B < EndToEndBridgeV3.realY0) :
    ∃ (β : Real1033) (m : Nat) (μ : Fin m → Real1033) (one : fsum μ = 1)
      (W : Kernel m Real1033) (w : List (Real1033 × Triple m)),
      1 ≤ β ∧ β < B ∧ β < EndToEndBridgeV3.realY0 ∧
      density μ W = 1 / 2 ∧
      0 < (1 / 2 - B / 3) / B ∧
      (1 / 2 - B / 3) / B ≤ totalMarkedMass w ∧ totalMarkedMass w ≤ 1 / 6 ∧
      ∃ hEq : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
        (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w),
        let D := ExtremalPriceCeilingAndBottomLaws.maxDeg hEq.nonempty μ W
        let mDeg := ExtremalPriceCeilingAndBottomLaws.minDeg hEq.nonempty μ W
        let t := ExtremalPriceCeilingAndBottomLaws.midThreshold hEq.nonempty μ W β
        let l := ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W
        let h := ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W
        (1 / 4 ≤ 1 / 2 - β * totalMarkedMass w ∧ 1 / 2 - β * totalMarkedMass w ≤ mDeg) ∧
        (mDeg < 1 / 2 ∧ 1 / 2 < D ∧ mDeg < t ∧ t ≤ D ∧ 1 < D + t) ∧
        (∀ i, t < degree μ W i → W h i = 0) ∧
        (∀ i, price μ w i < 1) ∧
        (∀ i, degree μ W i < t → price μ w l + price μ w i < 1 → W l i = 1) ∧
        (W l l < 1 → 1 / 2 ≤ price μ w l ∧ price μ w l < 1) := by
  obtain ⟨β, h1, hltB, hltY0, _, _, _, Y, _, _, _, hs⟩ :=
    HalfDensityMaximizerBridge.finite_graph_half_density_maximizer hn G edges cap bad
  obtain ⟨m, _, μ, one, W, w, _, _, _, _, half, _, sPos, sLo, sHi, hEq⟩ :=
    halfSupport_to_equalRowCost hs
  have pkg := ExtremalPriceCeilingAndBottomLaws.extremal_price_ceiling_and_bottom_laws_below_realY0
    hEq (show β < ExtremalPriceCeilingAndBottomLaws.realY0 from hltY0)
  refine ⟨β, m, μ, one, W, w, h1, hltB, hltY0, half, sPos, sLo, sHi, hEq, ?_⟩
  rcases pkg with ⟨_, _, hcLo, hcHi, _, _, _, hmHalf, hHalfD, hmt, htD, _, hover, hmiss,
    hpLt, _, _, _, _, hfill, hloop, _⟩
  exact ⟨⟨hcLo, hcHi⟩, ⟨hmHalf, hHalfD, hmt, htD, hover⟩, hmiss, hpLt, hfill,
    fun hl => ⟨(hloop hl).1, Std.lt_of_le_of_lt (hloop hl).2.1 (hloop hl).2.2⟩⟩

/-- Minimal remaining Leaf 4 anchor/role-table data on top of a half-density
`EqualRowCostFaceKKT` witness. Every price ceiling `< 1`,
`1/2 ≤ q` (from `W l l < 1`), `m < t`, `1 < D + t`, `highMiss`, equal row cost
on all cells, expensive bottom-star filling, cheap bottom-star filling on `deg < t`,
and `tieBridge`/`bridges` are discharged automatically. -/
structure HalfSupportLeaf4Extra {m : Nat} (k : Nat) (μ : Fin m → Real1033)
    (one : fsum μ = 1) (W : Kernel m Real1033) (β : Real1033)
    (w : List (Real1033 × Triple m))
    (hEq : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
      (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w)) where
  j0 : Fin m
  anchor_tight : Tight μ W β
    (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W, j0,
     ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W)
  mid_lt_top : degree μ W j0 <
    degree μ W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W)
  bot_loop_lt_one :
    W (ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W)
      (ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W) < 1
  price_le_q : ∀ i, price μ w i ≤
    price μ w (ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W)
  high_cheap_bottom : ∀ i,
    degree μ W j0 ≤ degree μ W i →
    price μ w i < 1 - price μ w (ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W) →
    W (ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W) i = 1
  marks : Fin k → Mark (Fin m)
  mw : Fin k → Real1033
  mw_nonneg : ∀ r, 0 ≤ mw r
  marks_occ : ∀ r, Occupied W ((marks r).i, (marks r).j, (marks r).l)
  marks_tight : ∀ r, (marks r).total (degree μ W) = β
  marks_marginal : ∀ f : Fin m → Real1033,
    atoms w (fun t => slots t f) = mean mw (fun r => (marks r).total f)
  marks_mass : fsum mw = totalMarkedMass w
  marks_support : ∀ r, match (marks r).kind with
    | .mixed =>
        degree μ W (marks r).i =
          degree μ W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) ∧
        (degree μ W (marks r).j = degree μ W j0 ∧
          0 < W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) (marks r).j) ∧
        price μ w (marks r).l =
          price μ w (ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W)
    | .wing =>
        degree μ W (marks r).j + degree μ W (marks r).l =
          degree μ W (ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W) +
          degree μ W j0 ∧
        degree μ W (marks r).l ≤ degree μ W (marks r).j ∧
        degree μ W (marks r).j ≤ degree μ W j0
    | .center =>
        degree μ W (marks r).i = degree μ W j0 ∧
        degree μ W (marks r).j + degree μ W (marks r).l =
          degree μ W (ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W) +
          degree μ W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) ∧
        degree μ W (marks r).l ≤ degree μ W (marks r).j ∧
        degree μ W (marks r).j <
          degree μ W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W)
    | .ordinary =>
        degree μ W (marks r).i <
          degree μ W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) ∧
        degree μ W (marks r).j <
          degree μ W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) ∧
        degree μ W (marks r).l <
          degree μ W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W)
    | .flat =>
        (degree μ W j0 ≤ degree μ W (marks r).i ∧
          degree μ W j0 ≤ degree μ W (marks r).j ∧
          degree μ W j0 ≤ degree μ W (marks r).l) ∧
        ¬ (degree μ W (marks r).i = degree μ W j0 ∧
          0 < W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) (marks r).i) ∧
        ¬ (degree μ W (marks r).j = degree μ W j0 ∧
          0 < W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) (marks r).j) ∧
        ¬ (degree μ W (marks r).l = degree μ W j0 ∧
          0 < W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) (marks r).l)

/-- Build `Leaf4MarkedStep` directly from a half-density `EqualRowCostFaceKKT`
and `HalfSupportLeaf4Extra`. -/
def halfSupport_to_leaf4MarkedStep {m k : Nat} {μ : Fin m → Real1033} {one : fsum μ = 1}
    {W : Kernel m Real1033} {β : Real1033} {w : List (Real1033 × Triple m)}
    (hEq : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
      (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w))
    (hβ : β < EndToEndBridgeV3.realY0) (half : density μ W = 1 / 2)
    (E : HalfSupportLeaf4Extra k μ one W β w hEq) : Leaf4MarkedStep m k Real1033 := by
  have pkg := ExtremalPriceCeilingAndBottomLaws.extremal_price_ceiling_and_bottom_laws_below_realY0
    hEq (show β < ExtremalPriceCeilingAndBottomLaws.realY0 from hβ)
  rcases pkg with ⟨_, _, _, _, _, _, _, _, _, hmtPkg, _, _, _, hmissPkg,
    hpLt, _, _, _, _, hfillPkg, hloopPkg, _⟩
  let h0 := ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W
  let l0 := ExtremalPriceCeilingAndBottomLaws.botAnchor hEq.nonempty μ W
  have hmid : degree μ W E.j0 = ExtremalPriceCeilingAndBottomLaws.midThreshold hEq.nonempty μ W β := by
    have ht := E.anchor_tight.2
    dsimp only [slots] at ht
    dsimp only [ExtremalPriceCeilingAndBottomLaws.midThreshold,
      ExtremalPriceCeilingAndBottomLaws.maxDeg, ExtremalPriceCeilingAndBottomLaws.minDeg]
    grind only
  have hqHalf : 1 / 2 ≤ price μ w l0 := (hloopPkg E.bot_loop_lt_one).1
  have hqLt : price μ w l0 < 1 := hpLt l0
  have hmt : degree μ W l0 < degree μ W E.j0 := by
    rw [hmid]
    exact hmtPkg
  have hmiss : ∀ i, degree μ W E.j0 < degree μ W i → W h0 i = 0 := by
    intro i hi
    rw [hmid] at hi
    exact hmissPkg i hi
  have hfill : ∀ i, (price μ w i < 1 - price μ w l0 → W l0 i = 1) ∧
      (1 - price μ w l0 < price μ w i → W l0 i = 0) := by
    intro i
    refine ⟨fun hcheap => ?_, fun hexp => ?_⟩
    · by_cases hlt : degree μ W i < degree μ W E.j0
      · rw [hmid] at hlt
        exact hfillPkg i hlt (by grind only)
      · exact E.high_cheap_bottom i (Std.not_lt.mp hlt) hcheap
    · apply Std.le_antisymm _ (hEq.box l0 i).1
      apply Std.not_lt.mp
      intro hpos
      have hle := hEq.face.signs.occupied l0 i hpos
      grind only
  exact
    { μ := μ
      μ_pos := hEq.pos
      μ_one := one
      W := W
      W_sym := hEq.symm
      W_box := hEq.box
      β := β
      W_cap := hEq.cap
      w := w
      w_supp := hEq.face.support
      edge_price_le := hEq.face.signs.occupied
      h := h0
      j := E.j0
      l := l0
      anchor_tight := E.anchor_tight
      density_half := half
      q := price μ w l0
      q_half := hqHalf
      q_lt_one := hqLt
      price_le_q := E.price_le_q
      price_l := rfl
      deg_range := fun i =>
        ⟨ExtremalPriceCeilingAndBottomLaws.minDeg_le_deg hEq.nonempty μ W i,
         ExtremalPriceCeilingAndBottomLaws.deg_le_maxDeg hEq.nonempty μ W i⟩
      deg_order := ⟨hmt, E.mid_lt_top⟩
      anchor_cost := ⟨hEq.equal_row_cost h0, hEq.equal_row_cost E.j0, hEq.equal_row_cost l0⟩
      bridge := fun i => degree μ W i = degree μ W E.j0 ∧ 0 < W h0 i
      highMiss := hmiss
      tieBridge := fun _ hd hp => ⟨hd, hp⟩
      bottom_filling := hfill
      marks := E.marks
      mw := E.mw
      mw_nonneg := E.mw_nonneg
      marks_occ := E.marks_occ
      marks_tight := E.marks_tight
      marks_marginal := E.marks_marginal
      marks_mass := E.marks_mass
      marks_support := E.marks_support }

theorem halfSupport_step_facts {m k : Nat} {μ : Fin m → Real1033} {one : fsum μ = 1}
    {W : Kernel m Real1033} {β : Real1033} {w : List (Real1033 × Triple m)}
    (hEq : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
      (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w))
    (hβ : β < EndToEndBridgeV3.realY0) (half : density μ W = 1 / 2)
    (E : HalfSupportLeaf4Extra k μ one W β w hEq) :
    let S := halfSupport_to_leaf4MarkedStep hEq hβ half E
    (∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c) ∧
    (∀ i, S.bridge i → S.observables.deg i = S.state.t) ∧
    (∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t) ∧
    1 < S.state.D + S.state.t := by
  let S := halfSupport_to_leaf4MarkedStep hEq hβ half E
  have hc := S.state_coords
  have pkg := ExtremalPriceCeilingAndBottomLaws.extremal_price_ceiling_and_bottom_laws_below_realY0
    hEq (show β < ExtremalPriceCeilingAndBottomLaws.realY0 from hβ)
  have hall : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c := fun i => by
    rw [hc.2.2.2.2.1]; exact hEq.equal_row_cost i
  have hbr : ∀ i, S.bridge i → S.observables.deg i = S.state.t := fun i hi => by
    rw [hc.2.2.1]; exact hi.1
  have hmix : ∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t := by
    intro r hr
    have supp := (S.markLaws r).support
    rw [hr] at supp
    exact hbr _ supp.2.1
  have hover : 1 < S.state.D + S.state.t := by
    have ht := E.anchor_tight.2
    dsimp only [slots] at ht
    rcases pkg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _⟩
    dsimp only [ExtremalPriceCeilingAndBottomLaws.midThreshold,
      ExtremalPriceCeilingAndBottomLaws.maxDeg, ExtremalPriceCeilingAndBottomLaws.minDeg] at h1
    have hD : S.state.D = degree μ W (ExtremalPriceCeilingAndBottomLaws.topAnchor hEq.nonempty μ W) :=
      hc.2.1
    have hT : S.state.t = degree μ W E.j0 := hc.2.2.1
    grind only
  exact ⟨hall, hbr, hmix, hover⟩

/-- The paid row of a single cell, on the *same* admissible face. Equality
with the mean is needed only for that cell; the density is not set to `1/2`. -/
theorem paid_row_on_face {μ : Fin n → Real1033} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel n Real1033} (sym : Symmetric W) {β : Real1033}
    {A : Mask n} {w : List (Real1033 × Triple n)} (face : FaceKKT μ one W β A w)
    (i : Fin n) (eq : rowCost μ W (price μ w) i = mean μ (rowCost μ W (price μ w))) :
    mean μ (fun j => price μ w j * W i j) =
      degree μ W i - (density μ W - β * totalMarkedMass w) := by
  rw [paidRow_eq_deg_sub_rowCost, eq,
    FiniteGraphToPositiveMassKKT.faceKKT_average_row_cost hp sym face]

/-- The first paired-wing bill is identically the old wing-top bill. -/
theorem wing_base_iff (p : State F) :
    p.b*(p.F-2*p.w) ≤ p.a*(p.a-p.α) ↔
      p.Q*(p.α-p.Q) ≤ p.b*(p.m-p.c-p.b-p.e) := by
  dsimp only [State.a,State.Q,State.α,State.F,State.e,State.c,State.β,State.t,State.D,State.m]
  grind only

private theorem marked_top_degree (S : Leaf4MarkedStep n k F) (r : Fin k)
    (hr : (S.marks r).kind = .mixed ∨ (S.marks r).kind = .wing) :
    S.observables.deg (S.marks r).i = S.state.D := by
  have supp := (S.markLaws r).support
  rcases hr with h | h <;> rw [h] at supp
  · exact supp.1
  · have := supp.1
    have := S.state.identities.1
    have tight := (S.markLaws r).tight
    dsimp only [Mark.total] at tight
    grind only

theorem wings_from_step (S : Leaf4MarkedStep n k F)
    (mix : ∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t)
    (products : ProductTests S.state S.observables S.marks S.mTests S.W)
    (wingTop : S.state.Q*(S.state.α-S.state.Q) ≤
      S.state.b*(S.state.m-S.state.c-S.state.b-S.state.e)) : WingPayments S.state :=
  wingsFromProducts S.graphonTests S.pairPrices mix S.W S.W_box products
    ((wing_base_iff S.state).2 wingTop)

private theorem div_two_nonneg {a : F} (ha : 0 ≤ a) : 0 ≤ a / 2 :=
  leDiv (by grind only : (0 : F) < 2) (by grind only)

private theorem half_add_half (a : F) : a / 2 + a / 2 = a := by
  have h := Field.div_mul_cancel (x := a) (by grind only : (2 : F) ≠ 0)
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem fsum_perm {m : Nat} (e e' : Fin m → Fin m)
    (he : ∀ i, e' (e i) = i) (he' : ∀ i, e (e' i) = i) (f : Fin m → F) :
    fsum (fun i => f (e i)) = fsum f := by
  have step (i : Fin m) : f (e i) = fsum (fun j => if e i = j then f j else 0) :=
    (fsum_indicator (e i) (f (e i))).symm.trans (fsum_congr (fun j => by
      by_cases h : e i = j
      · subst h; simp only [ite_true]
      · simp only [h, ite_false]))
  rw [fsum_congr step, fsum_swap]
  apply fsum_congr; intro j
  rw [fsum_congr (g := fun i => if e' j = i then f j else 0) (fun i => by
    by_cases h : e i = j
    · have h' : e' j = i := by rw [← h, he]
      simp only [h, h', ite_true]
    · have h' : e' j ≠ i := fun eq => h (by rw [← eq, he'])
      simp only [h, h', ite_false])]
  exact fsum_indicator (e' j) (f j)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem fsum_add_split (a b : Nat) (f : Fin (a + b) → F) :
    fsum f =
      fsum (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      fsum (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  have eq1 (r : Fin (a + b)) :
      f r = fsum (fun i : Fin a => if i.val = r.val then f r else 0) +
            fsum (fun j : Fin b => if a + j.val = r.val then f r else 0) := by
    by_cases h : r.val < a
    · have z2 : fsum (fun j : Fin b => if a + j.val = r.val then f r else 0) = 0 := by
        rw [fsum_congr (g := fun _ => (0 : F)) (fun j => ite_eq_right (by omega)), fsum_const]; grind only
      have s1 : fsum (fun i : Fin a => if i.val = r.val then f r else 0) = f r := by
        rw [fsum_congr (g := fun i : Fin a => if (⟨r.val, h⟩ : Fin a) = i then f r else 0)
          (fun i => by
            by_cases eq : i.val = r.val
            · have : (⟨r.val, h⟩ : Fin a) = i := Fin.ext eq.symm
              simp only [eq, this, ite_true]
            · have : (⟨r.val, h⟩ : Fin a) ≠ i := fun c => eq (congrArg Fin.val c).symm
              simp only [eq, this, ite_false]), fsum_indicator]
      rw [s1, z2]; grind only
    · have z1 : fsum (fun i : Fin a => if i.val = r.val then f r else 0) = 0 := by
        rw [fsum_congr (g := fun _ => (0 : F)) (fun i => ite_eq_right (by omega)), fsum_const]; grind only
      have rb : r.val - a < b := by omega
      have s2 : fsum (fun j : Fin b => if a + j.val = r.val then f r else 0) = f r := by
        rw [fsum_congr (g := fun j : Fin b => if (⟨r.val - a, rb⟩ : Fin b) = j then f r else 0)
          (fun j => by
            by_cases eq : a + j.val = r.val
            · have : (⟨r.val - a, rb⟩ : Fin b) = j := Fin.ext (by dsimp only; omega)
              simp only [eq, this, ite_true]
            · have : (⟨r.val - a, rb⟩ : Fin b) ≠ j := fun c => eq (by
                have hc := congrArg Fin.val c; dsimp only at hc; omega)
              simp only [eq, this, ite_false]), fsum_indicator]
      rw [z1, s2]; grind only
  rw [fsum_congr eq1, fsum_add]
  congr 1
  · rw [fsum_swap]
    apply fsum_congr; intro i
    rw [fsum_congr (g := fun r : Fin (a + b) =>
      if (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)) = r
      then f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ else 0) (fun r => by
        by_cases eq : i.val = r.val
        · have hr : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)) = r := Fin.ext eq
          subst hr; simp only [ite_true]
        · have hr : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)) ≠ r :=
            fun c => eq (congrArg Fin.val c)
          simp only [eq, hr, ite_false]), fsum_indicator]
  · rw [fsum_swap]
    apply fsum_congr; intro j
    rw [fsum_congr (g := fun r : Fin (a + b) =>
      if (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)) = r
      then f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ else 0) (fun r => by
        by_cases eq : a + j.val = r.val
        · have hr : (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)) = r := Fin.ext eq
          subst hr; simp only [ite_true]
        · have hr : (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)) ≠ r :=
            fun c => eq (congrArg Fin.val c)
          simp only [eq, hr, ite_false]), fsum_indicator]

open Classical in
private noncomputable def prodMoment {m : Nat} (mw : Fin m → F) (hw : ∀ r, 0 ≤ mw r)
    (P Q : Fin m → Prop) : Moment ({r : Fin m // P r} × {r : Fin m // Q r}) F where
  val f := fsum fun r => if hr : P r then
    fsum fun r' => if hr' : Q r' then mw r * mw r' * f (⟨r, hr⟩, ⟨r', hr'⟩) else 0 else 0
  add f g := by
    rw [← fsum_add]
    apply fsum_congr; intro r
    by_cases hr : P r
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr, ← fsum_add]
      apply fsum_congr; intro r'
      by_cases hr' : Q r'
      · rw [dite_eq_left hr', dite_eq_left hr', dite_eq_left hr']; grind only
      · rw [dite_eq_right hr', dite_eq_right hr', dite_eq_right hr']; grind only
    · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; grind only
  scale c f := by
    rw [← fsum_scale]
    apply fsum_congr; intro r
    by_cases hr : P r
    · rw [dite_eq_left hr, dite_eq_left hr, ← fsum_scale]
      apply fsum_congr; intro r'
      by_cases hr' : Q r'
      · rw [dite_eq_left hr', dite_eq_left hr']; grind only
      · rw [dite_eq_right hr', dite_eq_right hr']; grind only
    · rw [dite_eq_right hr, dite_eq_right hr]; grind only
  mono h := by
    apply fsum_mono; intro r
    by_cases hr : P r
    · rw [dite_eq_left hr, dite_eq_left hr]
      apply fsum_mono; intro r'
      by_cases hr' : Q r'
      · rw [dite_eq_left hr', dite_eq_left hr']
        exact OrderedRing.mul_le_mul_of_nonneg_left (h (⟨r, hr⟩, ⟨r', hr'⟩))
          (OrderedRing.mul_nonneg (hw r) (hw r'))
      · rw [dite_eq_right hr', dite_eq_right hr']; exact Std.le_refl _
    · rw [dite_eq_right hr, dite_eq_right hr]; exact Std.le_refl _

/-- Every degree-`D` cell misses every cell of degree strictly above `t` whenever `1 < D + t`. -/
theorem highMiss_all (S : Leaf4MarkedStep n k F) (over : 1 < S.state.D + S.state.t)
    {u v : Fin n} (du : S.observables.deg u = S.state.D) (hv : S.state.t < S.observables.deg v) :
    S.W u v = 0 := by
  apply Std.le_antisymm _ (S.W_box u v).1
  apply Std.not_lt.mp
  intro uv
  have disjoint (z : Fin n) : S.W u z + S.W v z ≤ 1 := by
    have uz := S.W_box u z
    have vz := S.W_box v z
    by_cases hu : 0 < S.W u z
    · by_cases hvv : 0 < S.W v z
      · have cap := S.W_cap (u, v, z) ⟨uv, hvv, by rw [S.W_sym z u]; exact hu⟩
        change S.observables.deg u + S.observables.deg v + S.observables.deg z ≤ S.β at cap
        have hβ := S.state_coords.1
        have id := S.state.identities.1
        have lo := (S.vertexLaws.degree z).1
        grind only
      · grind only
    · grind only
  have sep := S.vMoment.mono disjoint
  rw [S.vMoment.add, S.vMoment.constVal, S.graphRows.one] at sep
  change S.observables.deg u + S.observables.deg v ≤ 1 * 1 at sep
  grind only

theorem neither_deg_lt_top (S : Leaf4MarkedStep n k F) (r : Fin k)
    (hr : (S.marks r).kind ≠ .mixed ∧ (S.marks r).kind ≠ .wing) :
    S.observables.deg (S.marks r).i < S.state.D ∧
    S.observables.deg (S.marks r).j < S.state.D ∧
    S.observables.deg (S.marks r).l < S.state.D := by
  have supp := (S.markLaws r).support
  have tight := (S.markLaws r).tight
  have hmt := S.vertexLaws.interior.mt
  have htD := S.vertexLaws.interior.tD
  have id := S.state.identities.1
  have di := (S.vertexLaws.degree (S.marks r).i).2
  have dj := (S.vertexLaws.degree (S.marks r).j).2
  have dl := (S.vertexLaws.degree (S.marks r).l).2
  cases hk : (S.marks r).kind with
  | mixed => exact (hr.1 hk).elim
  | wing => exact (hr.2 hk).elim
  | ordinary => rw [hk] at supp; exact supp
  | center => rw [hk] at supp; dsimp only at supp; grind only
  | flat =>
    rw [hk] at supp
    dsimp only at supp
    dsimp only [Mark.total] at tight
    grind only

theorem top_hits_neither_le_one (S : Leaf4MarkedStep n k F) {u : Fin n}
    (du : S.observables.deg u = S.state.D) (r : Fin k)
    (hr : (S.marks r).kind ≠ .mixed ∧ (S.marks r).kind ≠ .wing) :
    (S.marks r).total (S.W u) ≤ 1 := by
  let a := (S.marks r).i
  let b := (S.marks r).j
  let c := (S.marks r).l
  obtain ⟨da, db, dc⟩ := neither_deg_lt_top S r hr
  obtain ⟨hab, hbc, hca⟩ := S.marks_occ r
  have tight := (S.markLaws r).tight
  dsimp only [Mark.total] at tight ⊢
  have hβ := S.state_coords.1
  have noPair (x y z : Fin n) (hxy : 0 < S.W x y) (dz : S.observables.deg z < S.state.D)
      (hsum : S.observables.deg x + S.observables.deg y + S.observables.deg z = S.state.β) :
      ¬ (0 < S.W u x ∧ 0 < S.W u y) := by
    rintro ⟨hux, huy⟩
    have cap := S.W_cap (u, x, y) ⟨hux, hxy, by rw [S.W_sym y u]; exact huy⟩
    change S.observables.deg u + S.observables.deg x + S.observables.deg y ≤ S.β at cap
    grind only
  have ba := S.W_box u a; have bb := S.W_box u b; have bc := S.W_box u c
  have h1 := noPair a b c hab dc (by grind only)
  have h2 := noPair b c a hbc da (by grind only)
  have h3 := noPair c a b hca db (by grind only)
  by_cases ha : 0 < S.W u a <;> by_cases hb : 0 < S.W u b <;> by_cases hc : 0 < S.W u c <;>
    grind only

private def swapJL {X : Type} (z : Mark X) : Mark X := { z with j := z.l, l := z.j }

private def symmFlip (k : Nat) (r : Fin (k + k)) : Fin (k + k) :=
  if h : r.val < k then ⟨r.val + k, by omega⟩ else ⟨r.val - k, by omega⟩

private theorem symmFlip_inv (k : Nat) (r : Fin (k + k)) :
    symmFlip k (symmFlip k r) = r := by
  dsimp only [symmFlip]
  by_cases h : r.val < k
  · rw [dite_eq_left h, dite_eq_right (by dsimp only; omega)]
    exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right h, dite_eq_left (by dsimp only; omega)]
    exact Fin.ext (by dsimp only; omega)

open Classical in
private noncomputable def symmMark (S : Leaf4MarkedStep n k F) (r : Fin (k + k)) : Mark (Fin n) :=
  if h : r.val < k then S.marks ⟨r.val, h⟩
  else
    let z := S.marks ⟨r.val - k, by omega⟩
    if z.kind = .wing ∧ tied S.state S.observables z = true then swapJL z else z

private def symmWeight (S : Leaf4MarkedStep n k F) (r : Fin (k + k)) : F :=
  if h : r.val < k then S.mw ⟨r.val, h⟩ / 2
  else S.mw ⟨r.val - k, by omega⟩ / 2

private theorem symmWeight_flip (S : Leaf4MarkedStep n k F) (r : Fin (k + k)) :
    symmWeight S (symmFlip k r) = symmWeight S r := by
  dsimp only [symmWeight, symmFlip]
  by_cases h : r.val < k
  · simp only [dite_eq_left h]
    rw [dite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel]
  · simp only [dite_eq_right h]
    rw [dite_eq_left (by omega)]

open Classical in
omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem tied_iff {X : Type} (p : State F) (o : Observables X F) (z : Mark X) :
    tied p o z = true ↔ o.deg z.j = (p.m + p.t) / 2 := decide_eq_true_iff

/-- Tied-wing symmetrization of any `Leaf4MarkedStep`: splits each mark into two
half-weight copies, swapping `(j, l)` on one copy of every tied wing mark. Preserves
`state`, `observables`, all cell weights, kernel, and KKT row costs identically. -/
noncomputable def symmTied (S : Leaf4MarkedStep n k F) : Leaf4MarkedStep n (k + k) F where
  μ := S.μ
  μ_pos := S.μ_pos
  μ_one := S.μ_one
  W := S.W
  W_sym := S.W_sym
  W_box := S.W_box
  β := S.β
  W_cap := S.W_cap
  w := S.w
  w_supp := S.w_supp
  edge_price_le := S.edge_price_le
  h := S.h
  j := S.j
  l := S.l
  anchor_tight := S.anchor_tight
  density_half := S.density_half
  q := S.q
  q_half := S.q_half
  q_lt_one := S.q_lt_one
  price_le_q := S.price_le_q
  price_l := S.price_l
  deg_range := S.deg_range
  deg_order := S.deg_order
  anchor_cost := S.anchor_cost
  bridge := S.bridge
  highMiss := S.highMiss
  tieBridge := S.tieBridge
  bottom_filling := S.bottom_filling
  marks := symmMark S
  mw := symmWeight S
  mw_nonneg := fun r => by
    dsimp only [symmWeight]
    by_cases h : r.val < k
    · rw [dite_eq_left h]; exact div_two_nonneg (S.mw_nonneg _)
    · rw [dite_eq_right h]; exact div_two_nonneg (S.mw_nonneg _)
  marks_occ := fun r => by
    dsimp only [symmMark]
    by_cases h : r.val < k
    · rw [dite_eq_left h]; exact S.marks_occ _
    · rw [dite_eq_right h]
      split
      · obtain ⟨hij, hjl, hli⟩ := S.marks_occ ⟨r.val - k, by omega⟩
        exact ⟨S.W_sym _ _ ▸ hli, S.W_sym _ _ ▸ hjl, S.W_sym _ _ ▸ hij⟩
      · exact S.marks_occ _
  marks_tight := fun r => by
    dsimp only [symmMark]
    by_cases h : r.val < k
    · rw [dite_eq_left h]; exact S.marks_tight _
    · rw [dite_eq_right h]
      split
      · have ht := S.marks_tight ⟨r.val - k, by omega⟩
        dsimp only [swapJL, Mark.total] at ht ⊢; grind only
      · exact S.marks_tight _
  marks_marginal := fun f => by
    rw [S.marks_marginal f]
    unfold mean
    rw [fsum_add_split k k]
    have hL : fsum (fun r : Fin k =>
        symmWeight S ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right k k)⟩ *
          (symmMark S ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right k k)⟩).total f) =
        fsum (fun r : Fin k => (S.mw r / 2) * (S.marks r).total f) := by
      apply fsum_congr; intro r
      dsimp only [symmWeight, symmMark]
      rw [dite_eq_left r.isLt, dite_eq_left r.isLt]
    have hR : fsum (fun r : Fin k =>
        symmWeight S ⟨k + r.val, Nat.add_lt_add_left r.isLt k⟩ *
          (symmMark S ⟨k + r.val, Nat.add_lt_add_left r.isLt k⟩).total f) =
        fsum (fun r : Fin k => (S.mw r / 2) * (S.marks r).total f) := by
      apply fsum_congr; intro r
      dsimp only [symmWeight, symmMark]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have heq : (⟨k + r.val - k, by omega⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
      rw [heq]
      split
      · dsimp only [swapJL, Mark.total]; grind only
      · rfl
    rw [hL, hR, ← fsum_add]
    apply fsum_congr; intro r
    have hh := half_add_half (S.mw r)
    grind only
  marks_mass := by
    rw [← S.marks_mass, fsum_add_split k k]
    have hL : fsum (fun r : Fin k =>
        symmWeight S ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right k k)⟩) =
        fsum (fun r : Fin k => S.mw r / 2) := by
      apply fsum_congr; intro r; dsimp only [symmWeight]; rw [dite_eq_left r.isLt]
    have hR : fsum (fun r : Fin k =>
        symmWeight S ⟨k + r.val, Nat.add_lt_add_left r.isLt k⟩) =
        fsum (fun r : Fin k => S.mw r / 2) := by
      apply fsum_congr; intro r; dsimp only [symmWeight]; rw [dite_eq_right (by omega)]
      have heq : (⟨k + r.val - k, by omega⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
      rw [heq]
    rw [hL, hR, ← fsum_add]
    exact fsum_congr (fun r => half_add_half (S.mw r))
  marks_support := fun r => by
    dsimp only [symmMark]
    by_cases h : r.val < k
    · rw [dite_eq_left h]; exact S.marks_support _
    · rw [dite_eq_right h]
      by_cases hwt : (S.marks ⟨r.val - k, by omega⟩).kind = .wing ∧
          tied S.state S.observables (S.marks ⟨r.val - k, by omega⟩) = true
      · rw [ite_eq_left hwt]
        have hs := S.marks_support ⟨r.val - k, by omega⟩
        rw [hwt.1] at hs
        dsimp only at hs
        have ht : S.observables.deg (S.marks ⟨r.val - k, by omega⟩).j =
            (S.state.m + S.state.t) / 2 := (tied_iff _ _ _).mp hwt.2
        have hm := S.state_coords.2.2.2.1
        have htm := S.state_coords.2.2.1
        have h2 := half_add_half (S.state.m + S.state.t)
        dsimp only [swapJL]
        rw [hwt.1]
        change degree S.μ S.W (S.marks ⟨r.val - k, by omega⟩).l +
            degree S.μ S.W (S.marks ⟨r.val - k, by omega⟩).j =
            degree S.μ S.W S.l + degree S.μ S.W S.j ∧
          degree S.μ S.W (S.marks ⟨r.val - k, by omega⟩).j ≤
            degree S.μ S.W (S.marks ⟨r.val - k, by omega⟩).l ∧
          degree S.μ S.W (S.marks ⟨r.val - k, by omega⟩).l ≤ degree S.μ S.W S.j
        change degree S.μ S.W (S.marks ⟨r.val - k, by omega⟩).j = (S.state.m + S.state.t) / 2 at ht
        grind only
      · rw [ite_eq_right hwt]; exact S.marks_support _

private theorem symmMark_kind (S : Leaf4MarkedStep n k F) (r : Fin (k + k)) :
    (symmMark S r).kind =
      if h : r.val < k then (S.marks ⟨r.val, h⟩).kind else (S.marks ⟨r.val - k, by omega⟩).kind := by
  dsimp only [symmMark]
  by_cases h : r.val < k
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h]; split <;> rfl

theorem symmTied_state (S : Leaf4MarkedStep n k F) : (symmTied S).state = S.state := by
  have kindSum (g : Kind → F) :
      mean (symmWeight S) (fun r => g (symmMark S r).kind) =
      mean S.mw (fun r => g (S.marks r).kind) := by
    unfold mean
    rw [fsum_add_split k k]
    have hL : fsum (fun r : Fin k =>
        symmWeight S ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right k k)⟩ *
          g (symmMark S ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right k k)⟩).kind) =
        fsum (fun r : Fin k => (S.mw r / 2) * g (S.marks r).kind) := by
      apply fsum_congr; intro r
      rw [symmMark_kind, dite_eq_left r.isLt]
      dsimp only [symmWeight]; rw [dite_eq_left r.isLt]
    have hR : fsum (fun r : Fin k =>
        symmWeight S ⟨k + r.val, Nat.add_lt_add_left r.isLt k⟩ *
          g (symmMark S ⟨k + r.val, Nat.add_lt_add_left r.isLt k⟩).kind) =
        fsum (fun r : Fin k => (S.mw r / 2) * g (S.marks r).kind) := by
      apply fsum_congr; intro r
      rw [symmMark_kind, dite_eq_right (by dsimp only; omega)]
      dsimp only [symmWeight]; rw [dite_eq_right (by omega)]
      have heq : (⟨k + r.val - k, by omega⟩ : Fin k) = r := Fin.ext (by dsimp only; omega)
      rw [heq]
    rw [hL, hR, ← fsum_add]
    apply fsum_congr; intro r
    have hh := half_add_half (S.mw r)
    grind only
  dsimp only [Leaf4MarkedStep.state, symmTied]
  congr 1
  · exact kindSum Kind.b
  · exact kindSum Kind.w

private theorem symmTied_mix (S : Leaf4MarkedStep n k F)
    (mix : ∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t) :
    ∀ r, ((symmTied S).marks r).kind = .mixed →
      (symmTied S).observables.deg ((symmTied S).marks r).j = (symmTied S).state.t := by
  rw [symmTied_state]
  intro r hr
  change (symmMark S r).kind = .mixed at hr
  dsimp only [symmTied, symmMark] at hr ⊢
  by_cases h : r.val < k
  · rw [dite_eq_left h] at hr ⊢; exact mix _ hr
  · rw [dite_eq_right h] at hr ⊢
    split at hr
    · next hwt => dsimp only [swapJL] at hr; rw [hwt.1] at hr; cases hr
    · next hwt => rw [ite_eq_right hwt]; exact mix _ hr

private theorem symmMark_flip_tied (S : Leaf4MarkedStep n k F)
    (mix : ∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t)
    (r : Fin (k + k))
    (hT : (symmMark S r).kind = .mixed ∨ (symmMark S r).kind = .wing)
    (ht : tied S.state S.observables (symmMark S r) = true) :
    symmMark S (symmFlip k r) = swapJL (symmMark S r) ∧
    (symmMark S (symmFlip k r)).kind = .wing ∧
    tied S.state S.observables (symmMark S (symmFlip k r)) = true := by
  have hwing : (symmMark S r).kind = .wing := by
    rcases hT with hm | hw
    · exfalso
      have hdj := symmTied_mix S mix r hm
      rw [symmTied_state] at hdj
      have heq : S.observables.deg (symmMark S r).j = (S.state.m + S.state.t) / 2 :=
        (tied_iff _ _ _).mp ht
      have hmt := S.vertexLaws.interior.mt
      have h2 := half_add_half (S.state.m + S.state.t)
      change S.observables.deg (symmMark S r).j = S.state.t at hdj
      grind only
    · exact hw
  have flipEq : symmMark S (symmFlip k r) = swapJL (symmMark S r) := by
    dsimp only [symmMark, symmFlip] at hwing ht ⊢
    by_cases h : r.val < k
    · simp only [dite_eq_left h] at hwing ht ⊢
      rw [dite_eq_right (by omega)]
      have heq : (⟨r.val + k - k, by omega⟩ : Fin k) = ⟨r.val, h⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, ite_eq_left ⟨hwing, ht⟩]
    · simp only [dite_eq_right h] at hwing ht ⊢
      rw [dite_eq_left (by omega)]
      by_cases hwt : (S.marks ⟨r.val - k, by omega⟩).kind = .wing ∧
          tied S.state S.observables (S.marks ⟨r.val - k, by omega⟩) = true
      · rw [ite_eq_left hwt]; rfl
      · rw [ite_eq_right hwt] at hwing ht
        exact (hwt ⟨hwing, ht⟩).elim
  have hkind : (symmMark S (symmFlip k r)).kind = .wing := by
    rw [flipEq]; exact hwing
  have htied' : tied S.state S.observables (symmMark S (symmFlip k r)) = true := by
    rw [flipEq]
    have hs := ((symmTied S).markLaws r).support
    rw [symmTied_state] at hs
    dsimp only [symmTied] at hs
    change (symmMark S r).kind = .wing at hwing
    rw [hwing] at hs
    dsimp only at hs
    have hsum : S.observables.deg (symmMark S r).j + S.observables.deg (symmMark S r).l =
        S.state.m + S.state.t := hs.1
    have heq : S.observables.deg (symmMark S r).j = (S.state.m + S.state.t) / 2 :=
      (tied_iff _ _ _).mp ht
    have h2 := half_add_half (S.state.m + S.state.t)
    apply (tied_iff _ _ _).mpr
    change S.observables.deg (symmMark S r).l = (S.state.m + S.state.t) / 2
    grind only
  exact ⟨flipEq, hkind, htied'⟩

private theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private theorem bool_and_false (b : Bool) : (b && false) = false := by cases b <;> rfl

private theorem bool_and_true : (true && true) = true := rfl

/-- **Unconditional discharge of `ProductTests`** on the tied-wing symmetrization
`symmTied S`: requires only universal row-cost equality (`allCost`, free from
`HalfSupport`), middle-degree mixed anchors (`mix`), and `1 < D + t` (`over`). -/
theorem productTests_of_symmTied (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (mix : ∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t)
    (over : 1 < S.state.D + S.state.t) :
    ProductTests (symmTied S).state (symmTied S).observables (symmTied S).marks
      (symmTied S).mTests (symmTied S).W := by
  classical
  let S' := symmTied S
  have hst : S'.state = S.state := symmTied_state S
  have hmix' : ∀ r, (S'.marks r).kind = .mixed → S'.observables.deg (S'.marks r).j = S'.state.t :=
    symmTied_mix S mix
  have hover' : 1 < S'.state.D + S'.state.t := hst ▸ over
  have hall' : ∀ i, rowCost S'.μ S'.W (price S'.μ S'.w) i = S'.state.c := fun i => by
    rw [hst]; exact allCost i
  let T : Fin (k + k) → Prop := fun r => (S'.marks r).kind = .mixed ∨ (S'.marks r).kind = .wing
  let N : Fin (k + k) → Prop := fun r => (S'.marks r).kind ≠ .mixed ∧ (S'.marks r).kind ≠ .wing
  letI (r : Fin (k + k)) : Decidable (T r) := Classical.propDecidable _
  letI (r : Fin (k + k)) : Decidable (N r) := Classical.propDecidable _
  let ttM := prodMoment S'.mw S'.mw_nonneg T T
  let twM := prodMoment S'.mw S'.mw_nonneg T N
  have hTN (r : Fin (k + k)) : T r ↔ ¬ N r := by
    dsimp only [T, N]; cases (S'.marks r).kind <;> simp
  have hKindT (r : Fin (k + k)) :
      (S'.marks r).kind.b + (S'.marks r).kind.Q = if T r then (1 : F) else 0 := by
    by_cases hr : T r
    · rw [ite_eq_left hr]
      rcases hr with h | h <;> rw [h] <;> dsimp only [Kind.b, Kind.Q] <;> grind only
    · rw [ite_eq_right hr]
      cases h : (S'.marks r).kind <;> first
        | exact (hr (.inl h)).elim
        | exact (hr (.inr h)).elim
        | dsimp only [Kind.b, Kind.Q]; grind only
  have hKindN (r : Fin (k + k)) :
      (S'.marks r).kind.w = if N r then (1 : F) else 0 := by
    by_cases hn : N r
    · rw [ite_eq_left hn]
      cases h : (S'.marks r).kind <;> first | exact (hn.1 h).elim | exact (hn.2 h).elim | rfl
    · rw [ite_eq_right hn]
      rcases (hTN r).mpr hn with h | h <;> rw [h] <;> rfl
  have hMassW : fsum (fun r => if N r then S'.mw r else 0) = S'.state.w := by
    change fsum (fun r => if N r then S'.mw r else 0) = mean S'.mw (fun r => (S'.marks r).kind.w)
    unfold mean
    apply fsum_congr; intro r
    dsimp only
    rw [hKindN r]
    by_cases h : N r <;> simp only [h, ite_true, ite_false] <;> grind only
  have hMassA : fsum (fun r => if T r then S'.mw r else 0) = S'.state.a := by
    have hsplit : fsum S'.mw =
        fsum (fun r => if T r then S'.mw r else 0) + fsum (fun r => if N r then S'.mw r else 0) := by
      rw [← fsum_add]
      apply fsum_congr; intro r
      by_cases h : T r
      · have hn : ¬ N r := (hTN r).mp h
        simp only [h, hn, ite_true, ite_false]; grind only
      · have hn : N r := Classical.byContradiction (fun c => h ((hTN r).mpr c))
        simp only [h, hn, ite_true, ite_false]; grind only
    have hs : fsum S'.mw = S'.state.s := S'.marks_mass
    dsimp only [State.a]
    grind only
  have ha_nn : 0 ≤ S'.state.a := by
    rw [← hMassA]
    apply fsum_nonneg; intro r
    by_cases h : T r
    · simp only [h, ite_true]; exact S'.mw_nonneg r
    · simp only [h, ite_false]; exact Std.le_refl _
  let topHit : Fin n → F := fun u => fsum (fun r => if T r then S'.mw r * S'.W (S'.marks r).i u else 0)
  let Δ : Fin n → F := fun u => if S'.state.a = 0 then 1 else 1 - topHit u / S'.state.a
  have hΔ_nn (u : Fin n) : 0 ≤ Δ u := by
    dsimp only [Δ]
    by_cases ha : S'.state.a = 0
    · rw [ite_eq_left ha]; grind only
    · rw [ite_eq_right ha]
      have hap : 0 < S'.state.a := by grind only
      have hle : topHit u ≤ S'.state.a := by
        rw [← hMassA]
        apply fsum_mono; intro r
        by_cases h : T r
        · simp only [h, ite_true]
          have := OrderedRing.mul_le_mul_of_nonneg_left (S'.W_box (S'.marks r).i u).2 (S'.mw_nonneg r)
          grind only
        · simp only [h, ite_false]; exact Std.le_refl _
      have hdiv : topHit u / S'.state.a ≤ 1 := divLe hap (by grind only)
      grind only
  have hΔ_mean (u : Fin n) :
      fsum (fun r => if T r then S'.mw r * (S'.W (S'.marks r).i u + Δ u) else 0) = S'.state.a := by
    by_cases ha : S'.state.a = 0
    · have hz : ∀ r, (if T r then S'.mw r else 0) = 0 :=
        (fsum_eq_zero_iff (fun r => by
          by_cases h : T r
          · simp only [h, ite_true]; exact S'.mw_nonneg r
          · simp only [h, ite_false]; exact Std.le_refl _)).mp (hMassA.trans ha)
      rw [ha]
      rw [fsum_congr (g := fun _ => (0 : F)) (fun r => by
        by_cases h : T r
        · have hr0 : S'.mw r = 0 := by have := hz r; simp only [h, ite_true] at this; exact this
          simp only [h, ite_true, hr0]; grind only
        · simp only [h, ite_false]), fsum_const]
      grind only
    · have hsp : fsum (fun r => if T r then S'.mw r * (S'.W (S'.marks r).i u + Δ u) else 0) =
          topHit u + Δ u * fsum (fun r => if T r then S'.mw r else 0) := by
        rw [← fsum_scale, ← fsum_add]
        apply fsum_congr; intro r
        by_cases h : T r
        · simp only [h, ite_true]; grind only
        · simp only [h, ite_false]; grind only
      rw [hsp, hMassA]
      dsimp only [Δ]
      rw [ite_eq_right ha]
      have hcancel := Field.div_mul_cancel (x := topHit u) ha
      grind only
  have hRow (u : Fin n) :
      mean S'.mw (fun r' => (S'.marks r').total (S'.W u)) = S'.observables.deg u - S'.state.c := by
    have hp := paidRow_eq_deg_sub_rowCost S'.μ S'.W (price S'.μ S'.w) u
    rw [hall' u] at hp
    exact S'.paidMarginal (S'.W u) (S'.observables.deg u - S'.state.c) hp
  let sTT := ttM.val (fun p =>
    crossHU S'.W (S'.marks p.1.val) (S'.marks p.2.val) +
    S'.W (S'.marks p.1.val).j (S'.marks p.2.val).j -
    S'.W (S'.marks p.1.val).l (S'.marks p.2.val).l)
  let sTW := twM.val (fun p =>
    (S'.marks p.2.val).total (S'.W (S'.marks p.1.val).i) +
    (S'.marks p.2.val).total (S'.W (S'.marks p.1.val).j) -
    (S'.marks p.2.val).total (S'.W (S'.marks p.1.val).l))
  let midSq := ttM.val (fun p =>
    if tied S'.state S'.observables (S'.marks p.1.val) &&
       tied S'.state S'.observables (S'.marks p.2.val)
    then S'.W (S'.marks p.1.val).j (S'.marks p.2.val).j else 0)
  let midW := twM.val (fun p =>
    if tied S'.state S'.observables (S'.marks p.1.val)
    then (S'.marks p.2.val).total (S'.W (S'.marks p.1.val).j) else 0)
  refine ⟨TopIx S'.marks × TopIx S'.marks, TopIx S'.marks × NeitherIx S'.marks,
    ttM.asTests, twM.asTests, Prod.fst, Prod.snd, Prod.fst, Prod.snd,
    Δ, sTT, sTW, midSq, midW, hΔ_nn, ?_, rfl, ?_, rfl, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · -- Clause 2: `mTests.has signedTest (sTT + sTW)`
    change mean S'.mw (fun r => signedTest S'.observables S'.state (S'.marks r)) = sTT + sTW
    have hSigned : mean S'.mw (fun r => signedTest S'.observables S'.state (S'.marks r)) =
        fsum (fun r => if T r then
          fsum (fun r' => S'.mw r * S'.mw r' *
            ((S'.marks r').total (S'.W (S'.marks r).i) +
             (S'.marks r').total (S'.W (S'.marks r).j) -
             (S'.marks r').total (S'.W (S'.marks r).l))) else 0) := by
      unfold mean
      apply fsum_congr; intro r
      dsimp only [signedTest]
      rw [hKindT r]
      by_cases h : T r
      · simp only [h, ite_true]
        have hi := hRow (S'.marks r).i
        have hj := hRow (S'.marks r).j
        have hl := hRow (S'.marks r).l
        have hlin : S'.observables.deg (S'.marks r).i - S'.state.c +
            S'.observables.deg (S'.marks r).j - S'.observables.deg (S'.marks r).l =
            mean S'.mw (fun r' =>
              (S'.marks r').total (S'.W (S'.marks r).i) +
              (S'.marks r').total (S'.W (S'.marks r).j) -
              (S'.marks r').total (S'.W (S'.marks r).l)) := by
          unfold mean at hi hj hl ⊢
          rw [show (fun r' => S'.mw r' *
              ((S'.marks r').total (S'.W (S'.marks r).i) +
               (S'.marks r').total (S'.W (S'.marks r).j) -
               (S'.marks r').total (S'.W (S'.marks r).l))) =
              (fun r' => (S'.mw r' * (S'.marks r').total (S'.W (S'.marks r).i) +
                S'.mw r' * (S'.marks r').total (S'.W (S'.marks r).j)) -
                S'.mw r' * (S'.marks r').total (S'.W (S'.marks r).l)) by
              funext r'; grind only]
          rw [fsum_sub, fsum_add, hi, hj, hl]; grind only
        rw [show (1 : F) * _ = S'.observables.deg (S'.marks r).i - S'.state.c +
            S'.observables.deg (S'.marks r).j - S'.observables.deg (S'.marks r).l by grind only,
          hlin]
        unfold mean
        rw [← fsum_scale]
        exact fsum_congr (fun r' => by grind only)
      · simp only [h, ite_false]; grind only
    rw [hSigned]
    have hsplit :
        fsum (fun r => if T r then
          fsum (fun r' => S'.mw r * S'.mw r' *
            ((S'.marks r').total (S'.W (S'.marks r).i) +
             (S'.marks r').total (S'.W (S'.marks r).j) -
             (S'.marks r').total (S'.W (S'.marks r).l))) else 0) =
        fsum (fun r => if T r then
          fsum (fun r' => if T r' then S'.mw r * S'.mw r' *
            ((S'.marks r').total (S'.W (S'.marks r).i) +
             (S'.marks r').total (S'.W (S'.marks r).j) -
             (S'.marks r').total (S'.W (S'.marks r).l)) else 0) else 0) + sTW := by
      have htwEq : sTW = fsum (fun r => if T r then
          fsum (fun r' => if N r' then S'.mw r * S'.mw r' *
            ((S'.marks r').total (S'.W (S'.marks r).i) +
             (S'.marks r').total (S'.W (S'.marks r).j) -
             (S'.marks r').total (S'.W (S'.marks r).l)) else 0) else 0) := by
        dsimp only [sTW, twM, prodMoment]
        apply fsum_congr; intro r
        by_cases hr : T r
        · rw [dite_eq_left hr, ite_eq_left hr]
          apply fsum_congr; intro r'
          by_cases hr' : N r'
          · rw [dite_eq_left hr', ite_eq_left hr']
          · rw [dite_eq_right hr', ite_eq_right hr']
        · rw [dite_eq_right hr, ite_eq_right hr]
      rw [htwEq, ← fsum_add]
      apply fsum_congr; intro r
      by_cases hr : T r
      · simp only [hr, ite_true, ← fsum_add]
        apply fsum_congr; intro r'
        by_cases hr' : T r'
        · have hn' : ¬ N r' := (hTN r').mp hr'
          simp only [hr', hn', ite_true, ite_false]; grind only
        · have hn' : N r' := Classical.byContradiction (fun c => hr' ((hTN r').mpr c))
          simp only [hr', hn', ite_true, ite_false]; grind only
      · simp only [hr, ite_false]; grind only
    rw [hsplit]
    congr 1
    -- Show T×T sum equals sTT using highMiss_all and symmetry cancellation
    have hCancel (a b : Mark (Fin n) → Fin n) :
        fsum (fun r => if T r then
          fsum (fun r' => if T r' then
            S'.mw r * S'.mw r' * (S'.W (a (S'.marks r)) (b (S'.marks r')) -
              S'.W (b (S'.marks r)) (a (S'.marks r'))) else 0) else 0) = 0 := by
      have h1 : fsum (fun r => if T r then
          fsum (fun r' => if T r' then
            S'.mw r * S'.mw r' * S'.W (a (S'.marks r)) (b (S'.marks r')) else 0) else 0) =
          fsum (fun r => if T r then
          fsum (fun r' => if T r' then
            S'.mw r * S'.mw r' * S'.W (b (S'.marks r)) (a (S'.marks r')) else 0) else 0) := by
        have hlift (g : Fin (k + k) → Fin (k + k) → F) :
            fsum (fun r => if T r then fsum (fun r' => if T r' then g r r' else 0) else 0) =
            fsum (fun r => fsum (fun r' => if T r then (if T r' then g r r' else 0) else 0)) := by
          apply fsum_congr; intro r
          by_cases hr : T r
          · simp only [hr, ite_true]
          · simp only [hr, ite_false, fsum_const]; grind only
        rw [hlift, fsum_swap, hlift]
        apply fsum_congr; intro r
        apply fsum_congr; intro r'
        by_cases hr : T r <;> by_cases hr' : T r' <;> simp only [hr, hr', ite_true, ite_false] <;>
          try rfl
        rw [S'.W_sym (a (S'.marks r')) (b (S'.marks r))]; grind only
      have hsub : fsum (fun r => if T r then
          fsum (fun r' => if T r' then
            S'.mw r * S'.mw r' * (S'.W (a (S'.marks r)) (b (S'.marks r')) -
              S'.W (b (S'.marks r)) (a (S'.marks r'))) else 0) else 0) =
          fsum (fun r => if T r then
          fsum (fun r' => if T r' then
            S'.mw r * S'.mw r' * S'.W (a (S'.marks r)) (b (S'.marks r')) else 0) else 0) -
          fsum (fun r => if T r then
          fsum (fun r' => if T r' then
            S'.mw r * S'.mw r' * S'.W (b (S'.marks r)) (a (S'.marks r')) else 0) else 0) := by
        rw [← fsum_sub]
        apply fsum_congr; intro r
        by_cases hr : T r
        · simp only [hr, ite_true, ← fsum_sub]
          apply fsum_congr; intro r'
          by_cases hr' : T r'
          · simp only [hr', ite_true]; grind only
          · simp only [hr', ite_false]; grind only
        · simp only [hr, ite_false]; grind only
      rw [hsub, h1]; grind only
    have hcIL := hCancel Mark.i Mark.l
    have hcJL := hCancel Mark.j Mark.l
    have hsTTEq : sTT = fsum (fun r => if T r then
        fsum (fun r' => if T r' then
          S'.mw r * S'.mw r' * (crossHU S'.W (S'.marks r) (S'.marks r') +
            S'.W (S'.marks r).j (S'.marks r').j - S'.W (S'.marks r).l (S'.marks r').l) else 0)
        else 0) := by
      dsimp only [sTT, ttM, prodMoment]
      apply fsum_congr; intro r
      by_cases hr : T r
      · rw [dite_eq_left hr, ite_eq_left hr]
        apply fsum_congr; intro r'
        by_cases hr' : T r'
        · rw [dite_eq_left hr', ite_eq_left hr']
        · rw [dite_eq_right hr', ite_eq_right hr']
      · rw [dite_eq_right hr, ite_eq_right hr]
    have hdiff :
        fsum (fun r => if T r then
          fsum (fun r' => if T r' then S'.mw r * S'.mw r' *
            ((S'.marks r').total (S'.W (S'.marks r).i) +
             (S'.marks r').total (S'.W (S'.marks r).j) -
             (S'.marks r').total (S'.W (S'.marks r).l)) else 0) else 0) - sTT = 0 := by
      rw [hsTTEq, ← fsum_sub]
      have hterm : fsum (fun r =>
          (if T r then fsum (fun r' => if T r' then S'.mw r * S'.mw r' *
            ((S'.marks r').total (S'.W (S'.marks r).i) +
             (S'.marks r').total (S'.W (S'.marks r).j) -
             (S'.marks r').total (S'.W (S'.marks r).l)) else 0) else 0) -
          (if T r then fsum (fun r' => if T r' then S'.mw r * S'.mw r' *
            (crossHU S'.W (S'.marks r) (S'.marks r') +
              S'.W (S'.marks r).j (S'.marks r').j - S'.W (S'.marks r).l (S'.marks r').l) else 0)
            else 0)) =
          fsum (fun r => if T r then fsum (fun r' => if T r' then
            S'.mw r * S'.mw r' * (S'.W (S'.marks r).i (S'.marks r').l -
              S'.W (S'.marks r).l (S'.marks r').i) else 0) else 0) +
          fsum (fun r => if T r then fsum (fun r' => if T r' then
            S'.mw r * S'.mw r' * (S'.W (S'.marks r).j (S'.marks r').l -
              S'.W (S'.marks r).l (S'.marks r').j) else 0) else 0) := by
        rw [← fsum_add]
        apply fsum_congr; intro r
        by_cases hr : T r
        · simp only [hr, ite_true, ← fsum_sub, ← fsum_add]
          apply fsum_congr; intro r'
          by_cases hr' : T r'
          · simp only [hr', ite_true]
            have hii : S'.W (S'.marks r).i (S'.marks r').i = 0 :=
              highMiss_all S' hover' (marked_top_degree S' r hr)
                (by rw [marked_top_degree S' r' hr']; exact S'.vertexLaws.interior.tD)
            dsimp only [Mark.total, crossHU]
            rw [hii]
            grind only
          · simp only [hr', ite_false]; grind only
        · simp only [hr, ite_false]; grind only
      rw [hterm, hcIL, hcJL]; grind only
    grind only
  · -- Clause 4: `tt.has (crossHU + Δ z.j + Δ y.j) (2 * a * a)`
    change ttM.val (fun p =>
      crossHU S'.W (S'.marks p.1.val) (S'.marks p.2.val) +
      Δ (S'.marks p.1.val).j + Δ (S'.marks p.2.val).j) = 2 * S'.state.a * S'.state.a
    dsimp only [ttM, prodMoment, crossHU]
    have hsplit :
        fsum (fun r => if _ : T r then fsum (fun r' => if _ : T r' then
          S'.mw r * S'.mw r' * (S'.W (S'.marks r).i (S'.marks r').j +
            S'.W (S'.marks r).j (S'.marks r').i + Δ (S'.marks r).j + Δ (S'.marks r').j) else 0)
          else 0) =
        fsum (fun r => fsum (fun r' => if T r then (if T r' then
          S'.mw r * S'.mw r' * (S'.W (S'.marks r).i (S'.marks r').j + Δ (S'.marks r').j) else 0) else 0)) +
        fsum (fun r => fsum (fun r' => if T r then (if T r' then
          S'.mw r * S'.mw r' * (S'.W (S'.marks r').i (S'.marks r).j + Δ (S'.marks r).j) else 0) else 0)) := by
      rw [← fsum_add]
      apply fsum_congr; intro r
      by_cases hr : T r
      · rw [dite_eq_left hr, ← fsum_add]
        apply fsum_congr; intro r'
        by_cases hr' : T r'
        · rw [dite_eq_left hr', ite_eq_left hr, ite_eq_left hr', ite_eq_left hr, ite_eq_left hr',
            S'.W_sym (S'.marks r').i (S'.marks r).j]
          grind only
        · rw [dite_eq_right hr', ite_eq_left hr, ite_eq_right hr', ite_eq_left hr, ite_eq_right hr']; grind only
      · rw [dite_eq_right hr, ← fsum_add]
        rw [fsum_congr (g := fun _ => (0 : F)) (fun r' => by simp only [hr, ite_false]; grind only),
          fsum_const]
        grind only
    rw [hsplit, fsum_swap (f := fun r r' => if T r then (if T r' then
      S'.mw r * S'.mw r' * (S'.W (S'.marks r).i (S'.marks r').j + Δ (S'.marks r').j) else 0) else 0)]
    have hA1 : fsum (fun r' => fsum (fun r => if T r then (if T r' then
        S'.mw r * S'.mw r' * (S'.W (S'.marks r).i (S'.marks r').j + Δ (S'.marks r').j) else 0) else 0)) =
        S'.state.a * S'.state.a := by
      rw [fsum_congr (g := fun r' => if T r' then S'.mw r' * S'.state.a else 0) (fun r' => by
        by_cases hr' : T r'
        · rw [ite_eq_left hr', ← hΔ_mean (S'.marks r').j, ← fsum_scale]
          apply fsum_congr; intro r
          by_cases hr : T r
          · simp only [hr, hr', ite_true]; grind only
          · simp only [hr, ite_false]; grind only
        · rw [ite_eq_right hr', fsum_congr (g := fun _ => (0 : F)) (fun r => by
            by_cases hr : T r <;> simp [hr, hr']), fsum_const]; grind only)]
      rw [fsum_congr (g := fun r' => S'.state.a * (if T r' then S'.mw r' else 0)) (fun r' => by
        by_cases hr' : T r' <;> simp only [hr', ite_true, ite_false] <;> grind only),
        fsum_scale, hMassA]
    have hA2 : fsum (fun r => fsum (fun r' => if T r then (if T r' then
        S'.mw r * S'.mw r' * (S'.W (S'.marks r').i (S'.marks r).j + Δ (S'.marks r).j) else 0) else 0)) =
        S'.state.a * S'.state.a := by
      rw [fsum_congr (g := fun r => if T r then S'.mw r * S'.state.a else 0) (fun r => by
        by_cases hr : T r
        · rw [ite_eq_left hr, ← hΔ_mean (S'.marks r).j, ← fsum_scale]
          apply fsum_congr; intro r'
          by_cases hr' : T r'
          · simp only [hr, hr', ite_true]; grind only
          · simp only [hr, hr', ite_true, ite_false]; grind only
        · rw [ite_eq_right hr, fsum_congr (g := fun _ => (0 : F)) (fun r' => by
            simp only [hr, ite_false]), fsum_const]; grind only)]
      rw [fsum_congr (g := fun r => S'.state.a * (if T r then S'.mw r else 0)) (fun r => by
        by_cases hr : T r <;> simp only [hr, ite_true, ite_false] <;> grind only),
        fsum_scale, hMassA]
    rw [hA1, hA2]; grind only
  · -- Clause 6: `tt.has (if tied z && tied y then W z.l y.l else 0) midSq`
    change ttM.val (fun p =>
      if tied S'.state S'.observables (S'.marks p.1.val) &&
         tied S'.state S'.observables (S'.marks p.2.val)
      then S'.W (S'.marks p.1.val).l (S'.marks p.2.val).l else 0) = midSq
    dsimp only [midSq, ttM, prodMoment]
    rw [← fsum_perm (symmFlip k) (symmFlip k) (symmFlip_inv k) (symmFlip_inv k)]
    apply fsum_congr; intro r
    have flipTerm :
        (if _ : T (symmFlip k r) then
          fsum (fun r' => if _ : T r' then S'.mw (symmFlip k r) * S'.mw r' *
            (if tied S'.state S'.observables (S'.marks (symmFlip k r)) &&
                tied S'.state S'.observables (S'.marks r')
             then S'.W (S'.marks (symmFlip k r)).l (S'.marks r').l else 0) else 0) else 0) =
        (if _ : T r then
          fsum (fun r' => if _ : T r' then S'.mw r * S'.mw r' *
            (if tied S'.state S'.observables (S'.marks r) &&
                tied S'.state S'.observables (S'.marks r')
             then S'.W (S'.marks r).j (S'.marks r').j else 0) else 0) else 0) := by
      have hflip (x : Fin (k + k)) :
          (T x ∧ tied S'.state S'.observables (S'.marks x) = true) ↔
          (T (symmFlip k x) ∧ tied S'.state S'.observables (S'.marks (symmFlip k x)) = true) := by
        constructor
        · rintro ⟨hx, htx⟩
          have hf := symmMark_flip_tied S mix x hx (hst ▸ htx)
          exact ⟨.inr hf.2.1, hst.symm ▸ hf.2.2⟩
        · rintro ⟨hx, htx⟩
          have hf := symmMark_flip_tied S mix (symmFlip k x) hx (hst ▸ htx)
          rw [symmFlip_inv] at hf
          exact ⟨.inr hf.2.1, hst.symm ▸ hf.2.2⟩
      by_cases hrt : T r ∧ tied S'.state S'.observables (S'.marks r) = true
      · have hrt' := (hflip r).mp hrt
        rw [dite_eq_left hrt'.1, dite_eq_left hrt.1]
        rw [← fsum_perm (symmFlip k) (symmFlip k) (symmFlip_inv k) (symmFlip_inv k)]
        apply fsum_congr; intro r'
        by_cases hrt2 : T r' ∧ tied S'.state S'.observables (S'.marks r') = true
        · have hrt2' := (hflip r').mp hrt2
          rw [dite_eq_left hrt2'.1, dite_eq_left hrt2.1]
          simp only [show ∀ x, S'.mw (symmFlip k x) = S'.mw x from symmWeight_flip S]
          simp only [hrt.2, hrt'.2, hrt2.2, hrt2'.2, bool_and_true, ite_true]
          have hf1 := (symmMark_flip_tied S mix r hrt.1 (hst ▸ hrt.2)).1
          have hf2 := (symmMark_flip_tied S mix r' hrt2.1 (hst ▸ hrt2.2)).1
          change S'.mw r * S'.mw r' * S'.W (symmMark S (symmFlip k r)).l (symmMark S (symmFlip k r')).l = _
          rw [hf1, hf2]; rfl
        · have hrt2' : ¬ (T (symmFlip k r') ∧ tied S'.state S'.observables (S'.marks (symmFlip k r')) = true) :=
            fun c => hrt2 ((hflip r').mpr c)
          have z1 : (if _ : T (symmFlip k r') then S'.mw (symmFlip k r) * S'.mw (symmFlip k r') *
              (if tied S'.state S'.observables (S'.marks (symmFlip k r)) &&
                  tied S'.state S'.observables (S'.marks (symmFlip k r'))
               then S'.W (S'.marks (symmFlip k r)).l (S'.marks (symmFlip k r')).l else 0) else 0) = 0 := by
            by_cases h' : T (symmFlip k r')
            · have hf : tied S'.state S'.observables (S'.marks (symmFlip k r')) = false :=
                bool_eq_false_of_ne_true (fun c => hrt2' ⟨h', c⟩)
              rw [dite_eq_left h', hf, bool_and_false, ite_eq_right (by decide)]; grind only
            · rw [dite_eq_right h']
          have z2 : (if _ : T r' then S'.mw r * S'.mw r' *
              (if tied S'.state S'.observables (S'.marks r) &&
                  tied S'.state S'.observables (S'.marks r')
               then S'.W (S'.marks r).j (S'.marks r').j else 0) else 0) = 0 := by
            by_cases h' : T r'
            · have hf : tied S'.state S'.observables (S'.marks r') = false :=
                bool_eq_false_of_ne_true (fun c => hrt2 ⟨h', c⟩)
              rw [dite_eq_left h', hf, bool_and_false, ite_eq_right (by decide)]; grind only
            · rw [dite_eq_right h']
          rw [z1, z2]
      · have hrt' : ¬ (T (symmFlip k r) ∧ tied S'.state S'.observables (S'.marks (symmFlip k r)) = true) :=
          fun c => hrt ((hflip r).mpr c)
        have z1 : (if _ : T (symmFlip k r) then
            fsum (fun r' => if _ : T r' then S'.mw (symmFlip k r) * S'.mw r' *
              (if tied S'.state S'.observables (S'.marks (symmFlip k r)) &&
                  tied S'.state S'.observables (S'.marks r')
               then S'.W (S'.marks (symmFlip k r)).l (S'.marks r').l else 0) else 0) else 0) = 0 := by
          by_cases h' : T (symmFlip k r)
          · have hf : tied S'.state S'.observables (S'.marks (symmFlip k r)) = false :=
              bool_eq_false_of_ne_true (fun c => hrt' ⟨h', c⟩)
            rw [dite_eq_left h', fsum_congr (g := fun _ => (0 : F)) (fun r' => by
              by_cases hr' : T r'
              · rw [dite_eq_left hr', hf, Bool.false_and, ite_eq_right (by decide)]; grind only
              · rw [dite_eq_right hr']), fsum_const]; grind only
          · rw [dite_eq_right h']
        have z2 : (if _ : T r then
            fsum (fun r' => if _ : T r' then S'.mw r * S'.mw r' *
              (if tied S'.state S'.observables (S'.marks r) &&
                  tied S'.state S'.observables (S'.marks r')
               then S'.W (S'.marks r).j (S'.marks r').j else 0) else 0) else 0) = 0 := by
          by_cases h' : T r
          · have hf : tied S'.state S'.observables (S'.marks r) = false :=
              bool_eq_false_of_ne_true (fun c => hrt ⟨h', c⟩)
            rw [dite_eq_left h', fsum_congr (g := fun _ => (0 : F)) (fun r' => by
              by_cases hr' : T r'
              · rw [dite_eq_left hr', hf, Bool.false_and, ite_eq_right (by decide)]; grind only
              · rw [dite_eq_right hr']), fsum_const]; grind only
          · rw [dite_eq_right h']
        rw [z1, z2]
    exact flipTerm
  · -- Clause 7: `¬ (tied z && tied y) → W z.j y.j ≤ Δ z.j + Δ y.j`
    rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
    let z := S'.marks r₁; let y := S'.marks r₂
    change (tied S'.state S'.observables z && tied S'.state S'.observables y) = false →
      S'.W z.j y.j ≤ Δ z.j + Δ y.j
    intro hnot
    have midGe (r : Fin (k + k)) (hr : T r) :
        (S'.state.m + S'.state.t) / 2 ≤ S'.observables.deg (S'.marks r).j := by
      have h2 := half_add_half (S'.state.m + S'.state.t)
      rcases hr with hm | hw
      · have hd := hmix' r hm
        have hmt := S'.vertexLaws.interior.mt
        grind only
      · have hs := (S'.markLaws r).support
        rw [hw] at hs
        dsimp only at hs
        grind only
    have hsum : S'.state.m + S'.state.t < S'.observables.deg z.j + S'.observables.deg y.j := by
      have g1 : (S'.state.m + S'.state.t) / 2 ≤ S'.observables.deg z.j := midGe r₁ hr₁
      have g2 : (S'.state.m + S'.state.t) / 2 ≤ S'.observables.deg y.j := midGe r₂ hr₂
      have h2 := half_add_half (S'.state.m + S'.state.t)
      have hne : S'.observables.deg z.j ≠ (S'.state.m + S'.state.t) / 2 ∨
          S'.observables.deg y.j ≠ (S'.state.m + S'.state.t) / 2 := by
        by_cases h1 : tied S'.state S'.observables z = true
        · rw [h1, Bool.true_and] at hnot
          exact .inr (fun eq => by
            have : tied S'.state S'.observables y = true := (tied_iff _ _ _).mpr eq
            rw [this] at hnot; cases hnot)
        · exact .inl (fun eq => h1 ((tied_iff _ _ _).mpr eq))
      rw [← h2]
      rcases hne with h | h
      · exact Std.lt_of_lt_of_le (OrderedAdd.add_lt_left (Std.lt_of_le_of_ne g1 h.symm) _)
          (OrderedAdd.add_le_right _ g2)
      · exact Std.lt_of_le_of_lt (OrderedAdd.add_le_left g1 _)
          (OrderedAdd.add_lt_right _ (Std.lt_of_le_of_ne g2 h.symm))
    by_cases hpos : 0 < S'.W z.j y.j
    · by_cases ha : S'.state.a = 0
      · have hb := (S'.W_box z.j y.j).2
        dsimp only [Δ]; rw [ite_eq_left ha, ite_eq_left ha]; grind only
      · have hap : 0 < S'.state.a := by grind only
        have hcapSum : topHit z.j + topHit y.j ≤ S'.state.a := by
          rw [← hMassA]
          dsimp only [topHit]
          rw [← fsum_add]
          apply fsum_mono; intro r
          by_cases hr : T r
          · simp only [hr, ite_true]
            let u := (S'.marks r).i
            have du : S'.observables.deg u = S'.state.D := marked_top_degree S' r hr
            have hdisj : S'.W u z.j + S'.W u y.j ≤ 1 := by
              have b1 := S'.W_box u z.j; have b2 := S'.W_box u y.j
              by_cases hu1 : 0 < S'.W u z.j
              · by_cases hu2 : 0 < S'.W u y.j
                · have cap := S'.W_cap (u, z.j, y.j) ⟨hu1, hpos, by rw [S'.W_sym y.j u]; exact hu2⟩
                  change S'.observables.deg u + S'.observables.deg z.j + S'.observables.deg y.j ≤ S'.β at cap
                  have hβ := S'.state_coords.1
                  have id := S'.state.identities.1
                  grind only
                · grind only
              · grind only
            have := OrderedRing.mul_le_mul_of_nonneg_left hdisj (S'.mw_nonneg r)
            grind only
          · simp only [hr, ite_false]; grind only
        have hdiv : (topHit z.j + topHit y.j) / S'.state.a ≤ 1 := divLe hap (by grind only)
        have hadd : topHit z.j / S'.state.a + topHit y.j / S'.state.a =
            (topHit z.j + topHit y.j) / S'.state.a := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
        have hb := (S'.W_box z.j y.j).2
        dsimp only [Δ]; rw [ite_eq_right ha, ite_eq_right ha]; grind only
    · have hz0 : S'.W z.j y.j = 0 := by have := (S'.W_box z.j y.j).1; grind only
      rw [hz0]
      have := hΔ_nn z.j; have := hΔ_nn y.j; grind only
  · -- Clause 8: `tw.has 1 (a * w)`
    change twM.val (fun _ => 1) = S'.state.a * S'.state.w
    dsimp only [twM, prodMoment]
    have hinner (r : Fin (k + k)) :
        (if _ : T r then fsum (fun r' => if _ : N r' then S'.mw r * S'.mw r' * 1 else 0) else 0) =
        S'.state.w * (if T r then S'.mw r else 0) := by
      by_cases hr : T r
      · rw [dite_eq_left hr, ite_eq_left hr,
          show S'.state.w * S'.mw r = S'.mw r * S'.state.w by grind only, ← hMassW, ← fsum_scale]
        apply fsum_congr; intro r'
        by_cases hr' : N r'
        · rw [dite_eq_left hr', ite_eq_left hr']; grind only
        · rw [dite_eq_right hr', ite_eq_right hr']; grind only
      · rw [dite_eq_right hr, ite_eq_right hr]; grind only
    rw [fsum_congr hinner, fsum_scale, hMassA]; grind only
  · -- Clause 11: `tw.has (if tied z then y.total (W z.l) else 0) midW`
    change twM.val (fun p =>
      if tied S'.state S'.observables (S'.marks p.1.val)
      then (S'.marks p.2.val).total (S'.W (S'.marks p.1.val).l) else 0) = midW
    dsimp only [midW, twM, prodMoment]
    rw [← fsum_perm (symmFlip k) (symmFlip k) (symmFlip_inv k) (symmFlip_inv k)]
    apply fsum_congr; intro r
    have hflip :
        (T r ∧ tied S'.state S'.observables (S'.marks r) = true) ↔
        (T (symmFlip k r) ∧ tied S'.state S'.observables (S'.marks (symmFlip k r)) = true) := by
      constructor
      · rintro ⟨hx, htx⟩
        have hf := symmMark_flip_tied S mix r hx (hst ▸ htx)
        exact ⟨.inr hf.2.1, hst.symm ▸ hf.2.2⟩
      · rintro ⟨hx, htx⟩
        have hf := symmMark_flip_tied S mix (symmFlip k r) hx (hst ▸ htx)
        rw [symmFlip_inv] at hf
        exact ⟨.inr hf.2.1, hst.symm ▸ hf.2.2⟩
    by_cases hrt : T r ∧ tied S'.state S'.observables (S'.marks r) = true
    · have hrt' := hflip.mp hrt
      rw [dite_eq_left hrt'.1, dite_eq_left hrt.1]
      apply fsum_congr; intro r'
      by_cases hr' : N r'
      · simp only [dite_eq_left hr', show ∀ x, S'.mw (symmFlip k x) = S'.mw x from symmWeight_flip S]
        simp only [hrt.2, hrt'.2, ite_true]
        have hf := (symmMark_flip_tied S mix r hrt.1 (hst ▸ hrt.2)).1
        change S'.mw r * S'.mw r' * (S'.marks r').total (S'.W (symmMark S (symmFlip k r)).l) = _
        rw [hf]; rfl
      · rw [dite_eq_right hr', dite_eq_right hr']
    · have hrt' : ¬ (T (symmFlip k r) ∧ tied S'.state S'.observables (S'.marks (symmFlip k r)) = true) :=
        fun c => hrt (hflip.mpr c)
      have z1 : (if _ : T (symmFlip k r) then
          fsum (fun r' => if _ : N r' then S'.mw (symmFlip k r) * S'.mw r' *
            (if tied S'.state S'.observables (S'.marks (symmFlip k r))
             then (S'.marks r').total (S'.W (S'.marks (symmFlip k r)).l) else 0) else 0) else 0) = 0 := by
        by_cases h' : T (symmFlip k r)
        · have hf : tied S'.state S'.observables (S'.marks (symmFlip k r)) = false :=
            bool_eq_false_of_ne_true (fun c => hrt' ⟨h', c⟩)
          rw [dite_eq_left h', fsum_congr (g := fun _ => (0 : F)) (fun r' => by
            by_cases hr' : N r'
            · rw [dite_eq_left hr', hf, ite_eq_right (by decide)]; grind only
            · rw [dite_eq_right hr']), fsum_const]; grind only
        · rw [dite_eq_right h']
      have z2 : (if _ : T r then
          fsum (fun r' => if _ : N r' then S'.mw r * S'.mw r' *
            (if tied S'.state S'.observables (S'.marks r)
             then (S'.marks r').total (S'.W (S'.marks r).j) else 0) else 0) else 0) = 0 := by
        by_cases h' : T r
        · have hf : tied S'.state S'.observables (S'.marks r) = false :=
            bool_eq_false_of_ne_true (fun c => hrt ⟨h', c⟩)
          rw [dite_eq_left h', fsum_congr (g := fun _ => (0 : F)) (fun r' => by
            by_cases hr' : N r'
            · rw [dite_eq_left hr', hf, ite_eq_right (by decide)]; grind only
            · rw [dite_eq_right hr']), fsum_const]; grind only
        · rw [dite_eq_right h']
      rw [z1, z2]
  · -- Clause 12: `y.total (W z.i) ≤ 1 ∧ forwardCap ∧ reverseCap`
    rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
    dsimp only
    let z := S'.marks r₁; let y := S'.marks r₂
    have dz : S'.observables.deg z.i = S'.state.D := marked_top_degree S' r₁ hr₁
    have hβ := S'.state_coords.1
    refine ⟨top_hits_neither_le_one S' dz r₂ hr₂, ?_, ?_⟩
    · obtain ⟨hij, hjl, hli⟩ := S'.marks_occ r₂
      have fwd (a b : Fin n) (hab : 0 < S'.W a b)
          (hov : S'.state.β < S'.observables.deg z.j + S'.observables.deg a + S'.observables.deg b) :
          S'.W z.j a * S'.W z.j b = 0 := by
        by_cases ha : 0 < S'.W z.j a
        · by_cases hb : 0 < S'.W z.j b
          · have cap := S'.W_cap (z.j, a, b) ⟨ha, hab, by rw [S'.W_sym b z.j]; exact hb⟩
            change S'.observables.deg z.j + S'.observables.deg a + S'.observables.deg b ≤ S'.β at cap
            grind only
          · have zb : S'.W z.j b = 0 := by have := (S'.W_box z.j b).1; grind only
            rw [zb]; grind only
        · have za : S'.W z.j a = 0 := by have := (S'.W_box z.j a).1; grind only
          rw [za]; grind only
      exact ⟨fwd y.i y.j hij, fwd y.i y.l (S'.W_sym y.l y.i ▸ hli), fwd y.j y.l hjl⟩
    · intro u _ hov
      have hzij := (S'.marks_occ r₁).1
      by_cases hi : 0 < S'.W z.i u
      · by_cases hj : 0 < S'.W z.j u
        · have cap := S'.W_cap (z.i, z.j, u) ⟨hzij, hj, by rw [S'.W_sym u z.i]; exact hi⟩
          change S'.observables.deg z.i + S'.observables.deg z.j + S'.observables.deg u ≤ S'.β at cap
          grind only
        · have zj : S'.W z.j u = 0 := by have := (S'.W_box z.j u).1; grind only
          rw [zj]; grind only
      · have zi : S'.W z.i u = 0 := by have := (S'.W_box z.i u).1; grind only
        rw [zi]; grind only

/-- **`WingPayments` without any `ProductTests` hypothesis**: applies
`productTests_of_symmTied` to `symmTied S` and transports back along `symmTied_state`. -/
theorem wings_of_equal_row_cost (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (mix : ∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (wingTop : S.state.Q * (S.state.α - S.state.Q) ≤
      S.state.b * (S.state.m - S.state.c - S.state.b - S.state.e)) :
    WingPayments S.state := by
  have hst := symmTied_state S
  have hw := wings_from_step (symmTied S) (symmTied_mix S mix)
    (productTests_of_symmTied S allCost mix over) (hst.symm ▸ wingTop)
  exact hst ▸ hw

/-- All fifteen common bills use a single physical bottom and a single
`ApproachingProbes` law; no global price equality on absent edges is used. -/
theorem band_bills_from_step (S : Leaf4MarkedStep n k F) (L : Fin n → Bool)
    (bottom : ∀ i, L i = true ↔ degree S.μ S.W i = degree S.μ S.W S.l)
    (sat : ∀ i, L i = true → price S.μ S.w i = S.q) (roles : bottomRoles S.marks L)
    {ah aj : F}
    (near : ApproachingProbes S.state S.observables S.marks S.vTests S.mTests S.W L ah aj) :
    BandBills S.state := by
  have g := S.graphonTests
  obtain ⟨ol,eb⟩ := S.occupiedPayments_from_step L bottom sat roles
  have bp := bottomPaidFromMarks (p := S.state) S.paidMarginal L roles g.mixed
    (vertexTests_measured S.μ S.μ_pos _)
  obtain ⟨uv,ov,top,fl⟩ := spokeLimitRows g S.paidMarginal S.W L
    (fun r hr => (roles r).2.2.2 hr) bp near
  obtain ⟨res,oc,wo,wt⟩ := spokeConsequences g uv ov top fl
  obtain ⟨_,_,v,v₀⟩ := densityRows g
  obtain ⟨ga,ch,mo⟩ := gammaRows g
  have qp := g.vertex.interior.signs.2.1
  have ha := congrArg (S.state.A * ·)
    (Field.div_mul_cancel (x := 3*S.state.s) (by grind only : S.state.q ≠ 0))
  have ht := congrArg (S.state.T * ·)
    (Field.div_mul_cancel (x := S.state.b) (by grind only : S.state.q ≠ 0))
  have chord := OrderedRing.mul_le_mul_of_nonneg_right ch (Std.le_of_lt qp)
  have excess := OrderedRing.mul_nonneg (Std.le_of_lt qp) (excessRow g)
  exact ⟨g.vertex.interior,ol,eb,topCount g S.paidMarginal,(wingRows g).1,v₀,v,ga,
    by grind only,by dsimp only [State.E] at excess; grind only,mo,res,oc,wo,wt⟩

/-- An expensive top cannot meet *any* cell at or above the middle
degree. Otherwise their rows overlap; every common neighbor is a minimum,
whose saturated price prohibits its edge to this top. -/
theorem expensive_top_misses (S : Leaf4MarkedStep n k F)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (over : 1 < S.state.D + S.state.t) {u : Fin n}
    (top : S.observables.deg u = S.state.D) (exp : S.state.A < S.observables.price u)
    {v : Fin n} (mid : S.state.t ≤ S.observables.deg v) : S.W u v = 0 := by
  apply Std.le_antisymm _ (S.W_box u v).1
  apply Std.not_lt.mp
  intro uv
  have disjoint (z : Fin n) : S.W u z + S.W v z ≤ 1 := by
    have uz := S.W_box u z
    have vz := S.W_box v z
    by_cases hu : 0 < S.W u z
    · by_cases hv : 0 < S.W v z
      · have cap := S.W_cap (u,v,z) ⟨uv,hv,by rw [S.W_sym z u]; exact hu⟩
        change S.observables.deg u + S.observables.deg v + S.observables.deg z ≤ S.β at cap
        have hβ := S.state_coords.1
        have id := S.state.identities.1
        have lo := (S.vertexLaws.degree z).1
        have cheap := S.edge_price_le u z hu
        change S.observables.price u + S.observables.price z ≤ 1 at cheap
        rw [sat z (by grind only)] at cheap
        dsimp only [State.A] at exp
        grind only
      · grind only
    · grind only
  have sep := S.vMoment.mono disjoint
  rw [S.vMoment.add,S.vMoment.constVal,S.graphRows.one] at sep
  change S.observables.deg u + S.observables.deg v ≤ 1*1 at sep
  grind only

/-- Reanchor the physical row at the allegedly expensive marked root.
Only expensive *wing roots* need row-cost stationarity; mixed roots are
already cheap by the occupied edge to their saturated partner. -/
theorem marked_tops_cheap (S : Leaf4MarkedStep n k F)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (cost : ∀ r, (S.marks r).kind = .wing → S.state.A < S.observables.price (S.marks r).i →
      rowCost S.μ S.W (price S.μ S.w) (S.marks r).i = S.state.c)
    (over : 1 < S.state.D + S.state.t) (forced : S.state.s-S.state.α < 2*S.state.b+S.state.w) :
    TopCheap S.state S.observables S.marks true := by
  classical
  intro r role
  rcases role with mix | ⟨_,wing⟩
  · have supp := (S.markLaws r).support
    rw [mix] at supp
    have pair := (S.pairPrices r).2.1
    rw [supp.2.2] at pair
    dsimp only [State.A]; grind only
  apply Std.not_lt.mp
  intro exp
  let u := (S.marks r).i
  let o : Observables (Fin n) F := {S.observables with top := S.W u}
  have du : S.observables.deg u = S.state.D := marked_top_degree S r (.inr wing)
  have zero {v : Fin n} (mid : S.state.t ≤ S.observables.deg v) : S.W u v = 0 :=
    expensive_top_misses S sat over du exp mid
  have v : VertexLaws S.state o :=
    ⟨S.vertexLaws.interior,S.vertexLaws.degree,S.vertexLaws.price,S.W_box u,S.vertexLaws.bottom,
     fun _ hi => zero (Std.le_of_lt hi), fun i eq hit => by
       have zz := zero (v := i) (Std.le_of_eq eq.symm)
       change 0 < S.W u i at hit
       grind only⟩
  have paid : S.vMoment.val (fun i => o.price i * o.top i) = S.state.D-S.state.c := by
    change mean S.μ (fun i => price S.μ S.w i * S.W u i) = _
    rw [paidRow_eq_deg_sub_rowCost, cost r wing exp]
    exact congrArg (· - S.state.c) du
  have g : GraphRows S.state o S.vMoment :=
    ⟨v,S.graphRows.one,S.graphRows.mean,S.graphRows.priceMass,S.graphRows.paidDegree,
      du,paid,S.graphRows.bottomDegree,S.graphRows.bottomPaid,S.graphRows.filling⟩
  have mk : Marking S.state o S.vMoment S.sample := by
    refine ⟨?_,S.marking.marginal,S.marking.mass,S.marking.mixed,S.marking.neither⟩
    intro a
    have oc := S.marks_occ a
    have pc := unconditional_pairCap S.μ S.W S.state o S.W_sym S.W_box
      (by rw [S.state_coords.1]; exact S.W_cap) (h := u) rfl rfl du
    exact ⟨(S.markLaws a).tight,⟨pc _ _ oc.1,pc _ _ (by rw [S.W_sym]; exact oc.2.2),
      pc _ _ oc.2.1⟩,(S.markLaws a).support⟩
  let L := fun i => decide (S.observables.price i = S.state.q)
  have mixed (a : Fin k) (hm : (S.sample.mark a).kind = .mixed) : L (S.sample.mark a).l = true := by
    have h := (S.markLaws a).support
    change (S.marks a).kind = .mixed at hm
    rw [hm] at h
    exact decide_eq_true h.2.2
  have miss (i : Fin n) (hi : L i = true) : o.top i = 0 := by
    have eq : S.observables.price i = S.state.q := of_decide_eq_true hi
    apply Std.le_antisymm _ (S.W_box u i).1
    apply Std.not_lt.mp
    intro hit
    have p := S.edge_price_le u i hit
    change S.observables.price u + S.observables.price i ≤ 1 at p
    rw [eq] at p
    change 1-S.state.q < S.observables.price u at exp
    grind only
  have h := noncheapTopBill g mk mixed miss (fun i hi => zero (Std.le_of_eq (bridges i hi).symm))
  dsimp only [State.Q] at h
  grind only

/-- The ordinary and neutral capacities are integrals on one set: cheap
degree-`D` cells. The marked marginal places at least `a` paid mass there.
The selected top misses this entire set, not just almost every marked root. -/
theorem all_tops_fit (S : Leaf4MarkedStep n k F) (cheap : TopCheap S.state S.observables S.marks true) :
    AllTopsFits S.state := by
  classical
  let f : Fin n → F := fun i =>
    if S.observables.deg i = S.state.D ∧ S.observables.price i ≤ S.state.A then 1 else 0
  have fn (i : Fin n) : 0 ≤ f i := by dsimp only [f]; split <;> grind only
  have root (r : Fin k) (hr : (S.marks r).kind = .mixed ∨ (S.marks r).kind = .wing) :
      f (S.marks r).i = 1 := by
    have c := cheap r (hr.imp_right (fun h => ⟨rfl,h⟩))
    exact ite_eq_left ⟨marked_top_degree S r hr,c⟩
  have cover (r : Fin k) : (S.marks r).kind.b+(S.marks r).kind.Q ≤ (S.marks r).total f := by
    have h₁ := fn (S.marks r).i; have h₂ := fn (S.marks r).j; have h₃ := fn (S.marks r).l
    cases h : (S.marks r).kind <;> simp only [Kind.b,Kind.Q,Mark.total]
    · rw [root r (.inl h)]; grind only
    · rw [root r (.inr h)]; grind only
    all_goals grind only
  have lower := S.sample.ν.mono cover
  change S.sample.ν.val (fun r => (S.sample.mark r).kind.b+(S.sample.mark r).kind.Q) ≤
    S.sample.ν.val (fun r => (S.sample.mark r).total f) at lower
  rw [S.sample.ν.add,S.marking.mixed,wingMass S.marking,S.marking.marginal] at lower
  have cost := S.vMoment.mono (f := fun i => S.observables.price i*f i)
    (g := fun i => S.state.A*f i) (fun i => by dsimp only [f]; split <;> grind only)
  rw [S.vMoment.scale] at cost
  have ap := S.vertexLaws.interior.signs.1
  have ht : h0 S.state ≤ S.vMoment.val f := by
    apply divLe ap
    dsimp only [State.Q,State.a] at lower ⊢
    grind only
  have miss (i : Fin n) (d : S.observables.deg i = S.state.D) : S.observables.top i = 0 :=
    S.vertexLaws.highMiss i (d ▸ S.vertexLaws.interior.tD)
  have ord := S.vMoment.mono (f := fun i => S.observables.top i + f i)
    (g := fun _ => 1) (fun i => by
      have h := (S.vertexLaws.top i).2
      dsimp only [f]; split
      · next h => rw [miss i h.1]; grind only
      · grind only)
  rw [S.vMoment.add,S.graphRows.topDegree,S.vMoment.constVal,S.graphRows.one] at ord
  have neutral := S.vMoment.mono
    (f := fun i => S.state.T*f i + (S.state.q*S.observables.top i - S.observables.price i*S.observables.top i))
    (g := fun i => S.state.q-S.observables.price i) (fun i => by
      have p := (S.vertexLaws.price i).2
      have w := (S.vertexLaws.top i).2
      dsimp only [f]; split
      · next h =>
        rw [miss i h.1]
        have a := h.2; dsimp only [State.A] at a
        dsimp only [State.T]; grind only
      · have := OrderedRing.mul_nonneg (show 0 ≤ S.state.q-S.observables.price i by grind only)
            (show 0 ≤ 1-S.observables.top i by grind only)
        grind only)
  rw [S.vMoment.add,S.vMoment.scale,S.vMoment.sub,S.vMoment.scale,S.graphRows.topDegree,
      S.graphRows.topPaid,S.vMoment.sub,S.vMoment.constVal,S.graphRows.one,S.graphRows.priceMass] at neutral
  have tt := OrderedRing.mul_le_mul_of_nonneg_left ht S.vertexLaws.interior.signs.2.2.1
  constructor
  · dsimp only [R0,State.N,State.Z,State.A]
    grind only
  · grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem swap_mean (μ : Fin n → F) (ν : Fin k → F) (f : Fin n → Fin k → F) :
    mean μ (fun i => mean ν (f i)) = mean ν (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (g := fun i => fsum fun j => μ i*(ν j*f i j)) (fun _ => (fsum_scale ..).symm),
    fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

/-- Physical neutral row at any cell for which the cost is known. -/
theorem neutral_row (S : Leaf4MarkedStep n k F) {i : Fin n}
    (cost : rowCost S.μ S.W (price S.μ S.w) i = S.state.c) :
    S.vMoment.val (fun j => (S.state.q-S.observables.price j)*S.W i j) =
      S.state.c-S.state.A*S.observables.deg i := by
  have h := paidRow_eq_deg_sub_rowCost S.μ S.W (price S.μ S.w) i
  rw [cost] at h
  have eq : (fun j => (S.state.q-S.observables.price j)*S.W i j) =
      fun j => S.state.q*S.W i j - S.observables.price j*S.W i j := funext fun _ => by grind only
  rw [eq,S.vMoment.sub,S.vMoment.scale]
  change S.state.q * degree S.μ S.W i - mean S.μ (fun j => price S.μ S.w j*S.W i j) = _
  rw [h]; dsimp only [State.A,Leaf4MarkedStep.observables]; grind only

/-- `K` is the actual unused neutral mass of a top/middle pair.
On the minimum level the integrand is zero by price saturation even when
the sum of the two kernel entries exceeds one. -/
theorem unused_neutral_pair (S : Leaf4MarkedStep n k F) {u v : Fin n}
    (degrees : S.observables.deg u + S.observables.deg v = S.state.D+S.state.t)
    (cu : rowCost S.μ S.W (price S.μ S.w) u = S.state.c)
    (cv : rowCost S.μ S.W (price S.μ S.w) v = S.state.c) :
    S.vMoment.val (fun i => (S.state.q-S.observables.price i)*(1-S.W u i-S.W v i)) =
      unseen S.state := by
  let neutral := fun i => S.state.q-S.observables.price i
  have eq : (fun i => neutral i*(1-S.W u i-S.W v i)) =
      fun i => (neutral i-neutral i*S.W u i)-neutral i*S.W v i := funext fun _ => by grind only
  change S.vMoment.val (fun i => neutral i*(1-S.W u i-S.W v i)) = _
  rw [eq,S.vMoment.sub,S.vMoment.sub,neutral_row S cu,neutral_row S cv]
  dsimp only [neutral]; rw [S.vMoment.sub,S.vMoment.constVal,S.graphRows.one,S.graphRows.priceMass]
  have e := congrArg (S.state.A * ·) degrees
  dsimp only [unseen,State.A,State.c,State.β,State.t,State.D] at *; grind only

/-- Local largest-slot payment. The residual geometric premise is only
the existence of a completely missed, cheap slot on each *hit* neither
mark, not the integrated anchor inequality. -/
theorem local_anchor_budget (S : Leaf4MarkedStep n k F) {u v : Fin n}
    (pair : 0 < S.W u v)
    (degrees : S.observables.deg u + S.observables.deg v = S.state.D+S.state.t)
    (cu : rowCost S.μ S.W (price S.μ S.w) u = S.state.c)
    (cv : rowCost S.μ S.W (price S.μ S.w) v = S.state.c)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (pick : Fin k → Fin n)
    (miss : ∀ r, (S.marks r).kind.w = (1:F) → 0 < S.W (pick r) u →
      ∃ i, (i=(S.marks r).i ∨ i=(S.marks r).j ∨ i=(S.marks r).l) ∧
        S.W u i=0 ∧ S.W v i=0 ∧ S.observables.price i ≤ 1/2) :
    S.state.T*S.mMoment.val (fun r => (S.marks r).kind.w*S.W (pick r) u) ≤ unseen S.state := by
  classical
  let f : Fin n → F := fun i => if S.W u i=0 ∧ S.W v i=0 ∧ S.observables.price i≤1/2 then 1 else 0
  have fn (i : Fin n) : 0 ≤ f i := by dsimp only [f]; split <;> grind only
  have marked (r : Fin k) : (S.marks r).kind.w*S.W (pick r) u ≤ (S.marks r).total f := by
    have nn₁ := fn (S.marks r).i; have nn₂ := fn (S.marks r).j; have nn₃ := fn (S.marks r).l
    have unit := S.W_box (pick r) u
    have kw : (S.marks r).kind.w = (0:F) ∨ (S.marks r).kind.w = (1:F) := by
      cases (S.marks r).kind <;> simp only [Kind.w] <;> grind only
    dsimp only [Mark.total]
    rcases kw with zero | one
    · rw [zero]; grind only
    by_cases hit : 0 < S.W (pick r) u
    · obtain ⟨i,mem,hu,hv,pr⟩ := miss r one hit
      have fi : f i=1 := ite_eq_left ⟨hu,hv,pr⟩
      rw [one]; rcases mem with rfl | rfl | rfl <;> grind only
    · rw [one]; grind only
  have bound := S.mMoment.mono marked
  change _ ≤ S.sample.ν.val (fun r => (S.sample.mark r).total f) at bound
  rw [S.marking.marginal] at bound
  have nn := S.vertexLaws.interior.signs.2.2.1
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left bound nn
  have point (i : Fin n) : S.state.T*(S.observables.price i*f i) ≤
      (S.state.q-S.observables.price i)*(1-S.W u i-S.W v i) := by
    have p := S.vertexLaws.price i
    dsimp only [f]; split
    · next h =>
      have b := OrderedRing.mul_nonneg (Std.le_of_lt S.vertexLaws.interior.signs.2.1)
        (show 0 ≤ 1-2*S.observables.price i by have := h.2.2; grind only)
      rw [h.1,h.2.1]; dsimp only [State.T]; grind only
    · by_cases bot : S.observables.deg i = S.state.m
      · rw [sat i bot]; grind only
      · have d := (S.vertexLaws.degree i).1
        have hβ := S.state_coords.1; have id := S.state.identities.1
        have over : S.β < S.observables.deg u + S.observables.deg v + S.observables.deg i := by grind only
        have sep := (unconditional_exterior_disjoint S.μ S.W S.β S.W_sym S.W_box S.W_cap pair over).2
        have := OrderedRing.mul_nonneg (show 0 ≤ S.state.q-S.observables.price i by grind only)
          (show 0 ≤ 1-S.W u i-S.W v i by grind only)
        grind only
  have cap := S.vMoment.mono point
  rw [S.vMoment.scale,unused_neutral_pair S degrees cu cv] at cap
  exact Std.le_trans scaled cap

private def anchorDensity (S : Leaf4MarkedStep n k F) (H : Fin n → Bool) (i : Fin n) : F :=
  if H i then S.state.q-S.observables.price i else 0

/-- The marked root and middle slots pay the advertised lower bound for
the *actual* neutral anchor set. The projection need not be injective. -/
theorem anchor_mass_floor (S : Leaf4MarkedStep n k F) (H : Fin n → Bool)
    (cheap : ∀ i, H i=true → S.observables.price i≤S.state.A)
    (root : ∀ r, (S.marks r).kind=.mixed ∨ (S.marks r).kind=.wing → H (S.marks r).i=true)
    (center : ∀ r, (S.marks r).kind=.mixed → H (S.marks r).j=true) :
    S.state.T*(h0 S.state + bridge S.state) ≤
      S.vMoment.val (fun i => if H i then S.state.q-S.observables.price i else 0) := by
  let f : Fin n → F := fun i => if H i then 1 else 0
  have fn (i : Fin n) : 0 ≤ f i := by dsimp only [f]; cases H i <;> simp <;> grind only
  have count (r : Fin k) : (S.marks r).kind.b+(S.marks r).kind.b+(S.marks r).kind.Q ≤
      (S.marks r).total f := by
    have a := fn (S.marks r).i; have b := fn (S.marks r).j; have c := fn (S.marks r).l
    dsimp only [Mark.total]; cases h : (S.marks r).kind <;> simp only [Kind.b,Kind.Q]
    · simp only [f, root r (.inl h),center r h,ite_true]; dsimp only [f] at c; grind only
    · simp only [f, root r (.inr h),ite_true]; dsimp only [f] at b c; grind only
    all_goals grind only
  have lower := S.sample.ν.mono count
  change S.sample.ν.val (fun r => (S.sample.mark r).kind.b+(S.sample.mark r).kind.b+(S.sample.mark r).kind.Q) ≤
    S.sample.ν.val (fun r => (S.sample.mark r).total f) at lower
  rw [S.sample.ν.add,S.sample.ν.add,S.marking.mixed,wingMass S.marking,S.marking.marginal] at lower
  have tn := S.vertexLaws.interior.signs.2.2.1; have ap := S.vertexLaws.interior.signs.1
  have extra := OrderedRing.mul_le_mul_of_nonneg_left lower tn
  have cost := S.vMoment.mono (f := fun i => S.state.T*(S.observables.price i*f i))
    (g := fun i => S.state.A*anchorDensity S H i) (fun i => by
      dsimp only [f,anchorDensity]; cases h : H i <;> simp only [Bool.false_eq_true,ite_true,ite_false]
      · grind only
      · have cp := cheap i h
        have q := S.vertexLaws.interior.signs.2.1
        have := OrderedRing.mul_le_mul_of_nonneg_left cp (Std.le_of_lt q)
        dsimp only [State.A,State.T] at *; grind only)
  rw [S.vMoment.scale,S.vMoment.scale] at cost
  have ea := Field.div_mul_cancel (x := S.state.a) (by grind only : S.state.A ≠ 0)
  have eb := Field.div_mul_cancel (x := S.state.b) (by grind only : S.state.A ≠ 0)
  change _ ≤ S.vMoment.val (anchorDensity S H)
  apply Std.not_lt.mp; intro bad
  have big := OrderedRing.mul_lt_mul_of_pos_right bad ap
  have eq : (S.state.T*(h0 S.state+bridge S.state))*S.state.A =
      S.state.T*(S.state.a+S.state.b) := by
    dsimp only [h0,bridge]; grind only
  rw [eq] at big
  dsimp only [State.Q,State.a] at extra big
  grind only

/-- Integrate local incidence in both orders. The only row-payment
identities used here are those of the selected neither slots. The true
anchor mass may exceed the scalar floor; it is not substituted by fiat. -/
theorem charge_from_incidence (S : Leaf4MarkedStep n k F) (H : Fin n → Bool) (pick : Fin k → Fin n)
    (floor : S.state.T*(h0 S.state+bridge S.state) ≤
      S.vMoment.val (fun i => if H i then S.state.q-S.observables.price i else 0))
    (cost : ∀ r, (S.marks r).kind.w = (1:F) →
      rowCost S.μ S.W (price S.μ S.w) (pick r) = S.state.c)
    (cap : ∀ i, H i=true →
      S.state.T*S.mMoment.val (fun r => (S.marks r).kind.w*S.W (pick r) i) ≤ unseen S.state)
    (wp : 0 ≤ S.state.w) (tp : 0 < S.state.T) (up : 0 ≤ S.state.N-S.state.Z)
    (hn : 0 ≤ S.state.T*(h0 S.state+bridge S.state)) :
    S.state.w*(S.state.T*(h0 S.state+bridge S.state)+S.state.Z-S.state.N) ≤
      (S.state.T*(h0 S.state+bridge S.state))*unseen S.state/S.state.T := by
  let p := S.state
  let a := anchorDensity S H
  let M := S.vMoment.val a
  let h := p.T*(h0 p+bridge p)
  let kw := fun r => (S.marks r).kind.w (R := F)
  let weight := fun i => p.q-S.observables.price i
  have lo (i : Fin n) : 0 ≤ a i ∧ a i ≤ weight i := by
    have b := (S.vertexLaws.price i).2
    dsimp only [a,anchorDensity,weight,p]; cases H i <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> grind only
  have total : S.vMoment.val weight = p.N := by
    dsimp only [weight]; rw [S.vMoment.sub,S.vMoment.constVal,S.graphRows.one,S.graphRows.priceMass]
    dsimp only [State.N,p]; grind only
  have nn := S.vertexLaws.interior.signs.1
  have seen (r : Fin k) : kw r*(M+p.Z-p.N) ≤
      kw r*S.vMoment.val (fun i => a i*S.W (pick r) i) := by
    by_cases isOne : kw r=1
    · have neutral := neutral_row S (cost r isOne)
      have monot := S.vMoment.mono (f := fun i => a i-a i*S.W (pick r) i)
        (g := fun i => weight i-weight i*S.W (pick r) i) (fun i => by
          have := OrderedRing.mul_le_mul_of_nonneg_right (lo i).2
            (show 0 ≤ 1-S.W (pick r) i by have := (S.W_box (pick r) i).2; grind only)
          grind only)
      rw [S.vMoment.sub,S.vMoment.sub,total,neutral] at monot
      have le := OrderedRing.mul_le_mul_of_nonneg_left (S.vertexLaws.degree (pick r)).2 (Std.le_of_lt nn)
      rw [isOne]; dsimp only [M,State.Z,p]; grind only
    · have zero : kw r=0 := by
        dsimp only [kw] at *
        cases h' : (S.marks r).kind <;> simp only [h',Kind.w] at isOne ⊢ <;> contradiction
      rw [zero]; grind only
  have integ := S.mMoment.mono seen
  have wmass : S.mMoment.val kw = p.w := S.marking.neither
  have swap (r : Fin k) : kw r * S.vMoment.val (fun i => a i * S.W (pick r) i) =
      S.vMoment.val (fun i => a i*(kw r*S.W (pick r) i)) := by
    rw [← S.vMoment.scale]; exact congrArg S.vMoment.val (funext fun _ => by grind only)
  have eqL (r : Fin k) : kw r*(M+p.Z-p.N) = (M+p.Z-p.N)*kw r := by grind only
  rw [funext eqL,S.mMoment.scale,wmass,funext swap] at integ
  change _ ≤ mean S.mw (fun r => mean S.μ (fun i => a i*(kw r*S.W (pick r) i))) at integ
  rw [swap_mean] at integ
  change _ ≤ S.vMoment.val (fun i => S.mMoment.val (fun r => a i*(kw r*S.W (pick r) i))) at integ
  simp only [S.mMoment.scale] at integ
  have point (i : Fin n) :
      p.T*(a i*S.mMoment.val (fun r => kw r*S.W (pick r) i)) ≤ unseen p*a i := by
    cases hi : H i with
    | false => have z : a i=0 := by simp only [a,anchorDensity,hi,Bool.false_eq_true,ite_false]
               rw [z]; grind only
    | true => have c := OrderedRing.mul_le_mul_of_nonneg_right (cap i hi) (lo i).1
              dsimp only [kw,p]; grind only
  have bound := S.vMoment.mono point
  rw [S.vMoment.scale,S.vMoment.scale] at bound
  have actual : p.T*p.w*(M+p.Z-p.N) ≤ unseen p*M := by
    have mul := OrderedRing.mul_le_mul_of_nonneg_left integ (Std.le_of_lt tp)
    dsimp only [M]; grind only
  have hfloor : h ≤ M := floor
  apply leDiv tp
  change p.w*(h+p.Z-p.N)*p.T ≤ h*unseen p
  by_cases slope : unseen p ≤ p.T*p.w
  · have compare := OrderedRing.mul_nonneg (show 0 ≤ p.T*p.w-unseen p by grind only)
      (show 0 ≤ M-h by grind only)
    grind only
  · have easy := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt (Std.not_le.mp slope))
      (show 0 ≤ h from hn)
    have prod := OrderedRing.mul_nonneg (Std.le_of_lt tp) wp
    have diff := OrderedRing.mul_nonneg prod up
    change 0 ≤ p.T*p.w*(p.N-p.Z) at diff
    grind only

/-- Restriction of the original cell measure (not a normalized new graph). -/
def blockMoment (S : Leaf4MarkedStep n k F) (colour : Fin n → Fin 3) (z : Fin 3) : Moment (Fin n) F :=
  indexedMoment (fun i => if colour i=z then S.μ i else 0)
    (fun i => by split <;> first | exact Std.le_of_lt (S.μ_pos i) | exact Std.le_refl _)

def blockEdges (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (a b : Fin 3) : F :=
  (blockMoment S c a).val (fun i => (blockMoment S c b).val (S.W i))

private theorem split3 (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (f : Fin n → F) :
    S.vMoment.val f = (blockMoment S c 0).val f + (blockMoment S c 1).val f + (blockMoment S c 2).val f := by
  change fsum _ = fsum _+fsum _+fsum _
  rw [← fsum_add,← fsum_add]
  apply fsum_congr; intro i
  match h : c i with
  | 0 | 1 | 2 => simp only [h,ite_true]; grind

private theorem block_congr (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (z : Fin 3)
    {f g : Fin n → F} (h : ∀ i, c i=z → f i=g i) :
    (blockMoment S c z).val f = (blockMoment S c z).val g := by
  apply fsum_congr; intro i
  by_cases eq : c i=z
  · rw [h i eq]
  · change (if c i=z then S.μ i else 0)*_ = (if c i=z then S.μ i else 0)*_
    simp only [ite_eq_right eq,Semiring.zero_mul]

private theorem block_mono (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (z : Fin 3)
    {f g : Fin n → F} (h : ∀ i, c i=z → f i≤g i) :
    (blockMoment S c z).val f ≤ (blockMoment S c z).val g := by
  apply fsum_mono; intro i
  change (if c i=z then S.μ i else 0)*_ ≤ (if c i=z then S.μ i else 0)*_
  by_cases eq : c i=z
  · rw [ite_eq_left eq]; exact OrderedRing.mul_le_mul_of_nonneg_left (h i eq) (Std.le_of_lt (S.μ_pos i))
  · simp only [ite_eq_right eq,Semiring.zero_mul,Std.le_refl]

private theorem block_symm (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (i j : Fin 3) :
    blockEdges S c i j = blockEdges S c j i := by
  unfold blockEdges; change mean _ (fun x => mean _ (S.W x)) = mean _ (fun x => mean _ (S.W x))
  rw [swap_mean]; exact congrArg (mean _) (funext fun x => congrArg (mean _) (funext fun y => S.W_sym y x))

private theorem degree_blocks (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (z : Fin 3) :
    (blockMoment S c z).val S.observables.deg =
      blockEdges S c z 0 + blockEdges S c z 1 + blockEdges S c z 2 := by
  have h (i : Fin n) := split3 S c (S.W i)
  change (blockMoment S c z).val (fun i => S.vMoment.val (S.W i)) = _
  rw [funext h,(blockMoment S c z).add,(blockMoment S c z).add]; rfl

private theorem independent_block (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (z : Fin 3)
    (h : ∀ i j, c i=z → c j=z → S.W i j=0) : blockEdges S c z z=0 := by
  unfold blockEdges
  rw [block_congr S c z (g := fun _ => 0) (fun i hi => by
    rw [block_congr S c z (g := fun _ => 0) (fun j hj => h i j hi hj),(blockMoment S c z).constVal]
    grind only),(blockMoment S c z).constVal]; grind only

private theorem block_edge_upper (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (i j : Fin 3) :
    blockEdges S c i j ≤ (blockMoment S c i).mass*(blockMoment S c j).mass := by
  have row (x : Fin n) : (blockMoment S c j).val (S.W x) ≤ (blockMoment S c j).mass :=
    (blockMoment S c j).mono (fun y => (S.W_box x y).2)
  have b := (blockMoment S c i).mono row
  rw [(blockMoment S c i).constVal] at b
  unfold blockEdges; grind only

/-- Finite symmetric edge charging, including residual rows of degree zero.
This turns local normalized surplus tests into an integral, by swapping the
two ends of the *same* residual edge. -/
theorem integrate_edge_surplus (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3)
    (surplus : Fin n → F)
    (zero : ∀ i, c i=2 → (blockMoment S c 2).val (S.W i)=0 → 0≤surplus i)
    (edge : ∀ i j, c i=2 → c j=2 → 0<S.W i j →
      0 ≤ surplus i / (blockMoment S c 2).val (S.W i) + surplus j / (blockMoment S c 2).val (S.W j)) :
    0 ≤ (blockMoment S c 2).val surplus := by
  let μ := blockMoment S c 2
  let d := fun i => μ.val (S.W i)
  let r := fun i => surplus i / d i
  let A := fun i => μ.val (fun j => S.W i j*r i)
  let B := fun i => μ.val (fun j => S.W i j*r j)
  have hsym : μ.val A = μ.val B := by
    change mean _ (fun i => mean _ (fun j => S.W i j*r i)) =
      mean _ (fun i => mean _ (fun j => S.W i j*r j))
    rw [swap_mean]
    exact congrArg (mean _) (funext fun i => congrArg (mean _) (funext fun j => by rw [S.W_sym j i]))
  have row (i : Fin n) : A i = r i*d i := by
    dsimp only [A,d]; rw [← μ.scale]
    exact congrArg μ.val (funext fun _ => by grind only)
  have pos : 0 ≤ μ.val (fun i => A i+B i) := by
    have lb := block_mono S c 2 (f := fun _ => 0) (g := fun i => A i+B i) (fun i hi => by
      have h := block_mono S c 2 (f := fun _ => 0)
        (g := fun j => S.W i j*r i + S.W i j*r j) (fun j hj => by
          have unit := (S.W_box i j).1
          by_cases h : 0 < S.W i j
          · have b : 0 ≤ r i+r j := edge i j hi hj h
            have := OrderedRing.mul_nonneg unit b; grind only
          · have z : S.W i j=0 := by grind only
            rw [z]; grind only)
      change μ.val _ ≤ μ.val _ at h
      rw [μ.constVal,μ.add] at h; dsimp only [A,B]; grind only)
    change μ.val _ ≤ μ.val _ at lb
    rw [μ.constVal] at lb; grind only
  rw [μ.add,← hsym] at pos
  have h := block_mono S c 2 (f := A) (g := surplus) (fun i hi => by
    rw [row]
    by_cases hz : d i=0
    · have h := zero i hi hz; rw [hz]; grind only
    · have eq := Field.div_mul_cancel (x := surplus i) hz
      dsimp only [r]; grind only)
  change μ.val A ≤ μ.val surplus at h
  change 0 ≤ μ.val surplus
  grind only

open Classical in
/-- The clipped fraction of residual internal degree, with the physical
residual spoke `t-a` (not the degree of the top cell) in its denominator. -/
def apexFraction (m t a : F) : F := if m+t≤2*a then 0 else (m+t-2*a)/(2*(t-a))

private theorem row_surplus_floor {v y k e g r : F} (kn : 0≤k) (ko : k≤1) (en : 0≤e)
    (gp : 0<g) (yv : y≤v) (row : r*g=k*(v-y)+(1-k)*(2*e-g)) : -(1-k)≤r := by
  have := OrderedRing.mul_nonneg kn (show 0≤v-y by grind only)
  have := OrderedRing.mul_nonneg (show 0≤1-k by grind only) en
  apply Std.not_lt.mp; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_right bad gp; grind only

private theorem small_row_surplus {v y k e g r : F} (kn : 0≤k) (ko : k≤1) (en : 0≤e)
    (gp : 0<g) (yv : y≤v) (budget : g≤y+e) (row : r*g=k*(v-y)+(1-k)*(2*e-g))
    (lo : -(1-k)≤r) (hi : r<1-k) : 0<y ∧ k*v≤(r+1)*y := by
  have kp := OrderedRing.mul_nonneg kn (show 0≤v-y by grind only)
  constructor
  · apply Std.not_le.mp; intro yn
    have := OrderedRing.mul_nonneg (show 0≤1-k by grind only) (show 0≤e-g by grind only)
    have := OrderedRing.mul_lt_mul_of_pos_right hi gp; grind only
  · have := OrderedRing.mul_nonneg (show 0≤r+1-k by grind only) (show 0≤y+e-g by grind only)
    have := OrderedRing.mul_nonneg (show 0≤1-k-r by grind only) en
    grind only

/-- Local `3011` edge calculation. Every low degree-sum edge pays
automatically. A high edge needs only a common capacity or product bound
on its two actual apex misses, not an assumed normalized surplus. -/
theorem residual_edge_surplus {v y Y k e E g G : F} (vn : 0≤v) (kn : 0≤k) (ko : k≤1)
    (en : 0≤e) (En : 0≤E) (gp : 0<g) (Gp : 0<G) (yv : y≤v) (Yv : Y≤v)
    (bg : g≤y+e) (bG : G≤Y+E)
    (cover : y+Y≤2*k*v ∨ (g≤e+E ∧ G≤e+E) ∨ v*v≤e*E) :
    0 ≤ (k*(v-y)+(1-k)*(2*e-g))/g + (k*(v-Y)+(1-k)*(2*E-G))/G := by
  let r := (k*(v-y)+(1-k)*(2*e-g))/g
  let R := (k*(v-Y)+(1-k)*(2*E-G))/G
  have row : r*g=k*(v-y)+(1-k)*(2*e-g) := Field.div_mul_cancel (by grind only : g≠0)
  have row' : R*G=k*(v-Y)+(1-k)*(2*E-G) := Field.div_mul_cancel (by grind only : G≠0)
  have gn := Std.le_of_lt gp; have Gn := Std.le_of_lt Gp
  change 0≤r+R
  apply Std.not_lt.mp; intro bad
  rcases cover with low|high
  · have lr := row_surplus_floor kn ko en gp yv row; have lR := row_surplus_floor kn ko En Gp Yv row'
    obtain ⟨yp,p⟩ := small_row_surplus kn ko en gp yv bg row lr (by grind only)
    obtain ⟨Yp,P⟩ := small_row_surplus kn ko En Gp Yv bG row' lR (by grind only)
    have := OrderedRing.mul_le_mul_of_nonneg_right p (Std.le_of_lt Yp)
    have := OrderedRing.mul_le_mul_of_nonneg_right P (Std.le_of_lt yp)
    have := OrderedRing.mul_lt_mul_of_pos_right bad (OrderedRing.mul_pos yp Yp)
    have := OrderedRing.mul_le_mul_of_nonneg_right low (show 0≤y+Y by grind only)
    have sq : 0≤(y-Y)*(y-Y) := by
      by_cases h : 0≤y-Y
      · exact OrderedRing.mul_nonneg h h
      · have := OrderedRing.mul_nonneg (show 0≤Y-y by grind only) (show 0≤Y-y by grind only)
        grind only
    grind only
  · have prod : g*G ≤ e*G+E*g := by
      rcases high with ⟨ha,hb⟩|pr
      · by_cases le : g≤G
        · have := OrderedRing.mul_le_mul_of_nonneg_left le en
          have := OrderedRing.mul_le_mul_of_nonneg_right hb gn; grind only
        · have := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt (Std.not_le.mp le)) En
          have := OrderedRing.mul_le_mul_of_nonneg_right ha Gn; grind only
      · by_cases ge : g≤e
        · have := OrderedRing.mul_le_mul_of_nonneg_right ge Gn
          have := OrderedRing.mul_nonneg En gn; grind only
        by_cases Ge : G≤E
        · have := OrderedRing.mul_le_mul_of_nonneg_right Ge gn
          have := OrderedRing.mul_nonneg en Gn; grind only
        have := OrderedRing.mul_le_mul_of_nonneg_right (show g-e≤v by grind only) (show 0≤G-E by grind only)
        have := OrderedRing.mul_le_mul_of_nonneg_left (show G-E≤v by grind only) vn; grind only
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg kn (show 0≤v-y by grind only)) Gn
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg kn (show 0≤v-Y by grind only)) gn
    have := OrderedRing.mul_nonneg (show 0≤1-k by grind only) (show 0≤e*G+E*g-g*G by grind only)
    have := congrArg (· * G) row; have := congrArg (· * g) row'
    have := OrderedRing.mul_lt_mul_of_pos_right bad (OrderedRing.mul_pos gp Gp); grind only

/-- Only high degree-sum edges in the residual block need extra geometry.
Use either a common physical capacity bounded by the two apex misses,
or a lower bound for their product. -/
def HiddenBlockMisses (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) (m t : F) : Prop :=
  let a := (blockMoment S c 0).mass
  let e := fun i => a-(blockMoment S c 0).val (S.W i)
  let g := fun i => (blockMoment S c 2).val (S.W i)
  ∀ i j, c i=2 → c j=2 → 0<S.W i j → m+t<S.observables.deg i+S.observables.deg j →
    (g i≤e i+e j ∧ g j≤e i+e j) ∨ (t-a)*(t-a)≤e i*e j

private theorem block_row_pos (S : Leaf4MarkedStep n k F) (c : Fin n → Fin 3) {i j : Fin n}
    (hj : c j=2) (ij : 0<S.W i j) : 0<(blockMoment S c 2).val (S.W i) := by
  change 0<fsum (fun j => (if c j=2 then S.μ j else 0)*S.W i j)
  apply (fsum_pos_iff (fun z => OrderedRing.mul_nonneg
    (show 0≤(if c z=2 then S.μ z else 0) by split <;> first | exact Std.le_of_lt (S.μ_pos z) | exact Std.le_refl _)
    (S.W_box i z).1)).2
  exact ⟨j,by rw [ite_eq_left hj]; exact OrderedRing.mul_pos (S.μ_pos j) ij⟩

private theorem spoke_pos_of_half {a l g m t ah rg : F} (lp : 0<l) (gn : 0≤g)
    (mt : m<t) (size : a+l+g=1) (cap : ah≤a*(1-a)) (res : rg≤t*g)
    (half : ah+m*l+rg=1/2) : 0<t-a := by
  apply Std.not_le.mp; intro bad
  have ml := OrderedRing.mul_lt_mul_of_pos_right mt lp
  have tg := OrderedRing.mul_le_mul_of_nonneg_right (show t≤a by grind only) gn
  have tl := OrderedRing.mul_le_mul_of_nonneg_right (show t≤a by grind only) (Std.le_of_lt lp)
  have sq : 0≤(2*a-1)*(2*a-1) := by
    by_cases nn : 0≤2*a-1
    · exact OrderedRing.mul_nonneg nn nn
    · have h : 0≤1-2*a := by grind only
      have := OrderedRing.mul_nonneg h h
      grind only
  have upper : 2*a*(1-a)≤1/2 := by
    apply leDiv (by grind only)
    rw [show 2*a*(1-a)*2 = 1-(2*a-1)*(2*a-1) by grind only]
    have subLe (b : F) (nn : 0≤b) : 1-b≤1 := by grind only
    exact subLe _ sq
  have strictSum {u v w U V W : F} (hu : u≤U) (hv : v<V) (hw : w≤W) : u+v+w<U+V+W := by grind only
  have st := strictSum cap (Std.lt_of_lt_of_le ml tl) (Std.le_trans res tg)
  have form : a*(1-a)+a*l+a*g=2*a*(1-a) := by
    rw [show a*(1-a)+a*l+a*g = a*(1-a)+a*(l+g) by grind only,
      show l+g=1-a by grind only]; grind only
  rw [half,form] at st
  exact (Std.not_lt_of_ge upper) st

private theorem count_from_surplus {a l g k t m D hl hg lg gg : F} (mass : a+l+g=1)
    (ap : a*D=hl+hg) (bot : m*l=hl+lg)
    (half : a*D+m*l+(hg+lg+gg)=1/2)
    (paid : 0≤k*(t*g-(hg+lg+gg))+(1-k)*(2*(a*g-hg)-gg)) :
    1/2 ≤ 2*a*D+k*(t-a)*(1-a-l)+(2-k)*(l*(m-a)+a*(1-a-D)) := by
  have G : g=1-a-l := by grind only
  have X : hg=a*D-hl := by grind only
  have Y : lg=m*l-hl := by grind only
  have E : gg=1/2-2*a*D-2*(m*l-hl) := by grind only
  rw [G,X,Y,E] at paid
  grind only

/-- The exact enlarged-apex count from physical block data. `0,1,2`
are the apex, bottom and remainder. Only hidden high residual edges
require an extra miss estimate; the surplus, `D'`, `z`, `k`, and the
final count are proved. The cut moments match these very finite blocks. -/
theorem enlarged_apex_from_blocks (S : Leaf4MarkedStep n k F) (x : Profile F)
    (c : Fin n → Fin 3) (H : x.star.V → Bool)
    (pos : PositiveMean x) (meas : x.measurableCut H)
    (im : x.star.μ.integrable (ind x H)) (ig : x.star.μ.integrable (degOn x H))
    (cutDeg : ∀ i, x.star.μ.typical i → H i=true → x.t≤x.degree i ∧ x.degree i≤x.D)
    (mass : x.star.μ.val (ind x H) = (blockMoment S c 0).mass)
    (degMass : x.star.μ.val (degOn x H) = (blockMoment S c 0).val S.observables.deg)
    (mt : x.m<x.t)
    (apos : 0<(blockMoment S c 0).mass) (lpos : 0<(blockMoment S c 1).mass)
    (indA : ∀ i j, c i=0 → c j=0 → S.W i j=0)
    (indL : ∀ i j, c i=1 → c j=1 → S.W i j=0)
    (bottom : ∀ i, c i=1 → S.observables.deg i=x.m)
    (resDeg : ∀ i, c i=2 → S.observables.deg i≤x.t)
    (bridgeRow : ∃ j, S.observables.deg j=x.t ∧ ∀ i, c i=2 → S.W j i=0)
    (positiveAngle : (blockMoment S c 0).mass*(1-x.t)<(blockMoment S c 0).val S.observables.deg)
    (hidden : HiddenBlockMisses S c x.m x.t) :
    EnlargedApex x := by
  let h := blockMoment S c 0
  let l := blockMoment S c 1
  let g := blockMoment S c 2
  let a := h.mass
  let ell := l.mass
  let v := x.t-a
  let D' := h.val S.observables.deg/a
  let kk := apexFraction x.m x.t a
  have ap : 0<a := apos
  have lp : 0<ell := lpos
  have gn : 0 ≤ g.mass := g.nonneg (fun _ => by grind only)
  have sum : a+ell+g.mass=1 := (split3 S c (fun _ => 1)).symm.trans S.graphRows.one
  have bot : l.val S.observables.deg = x.m*ell := by
    exact (block_congr S c 1 bottom).trans (l.constVal x.m)
  have meanD : a*D'=h.val S.observables.deg := by
    have := Field.div_mul_cancel (x := h.val S.observables.deg) (by grind only : a ≠ 0)
    dsimp only [D']; grind only
  have half : h.val S.observables.deg+l.val S.observables.deg+g.val S.observables.deg = 1/2 :=
    (split3 S c S.observables.deg).symm.trans S.graphRows.mean
  have rg : g.val S.observables.deg ≤ x.t*g.mass := by
    have b := block_mono S c 2 (g := fun _ => x.t) resDeg
    change _ ≤ g.val (fun _ => x.t) at b
    rw [g.constVal] at b; exact b
  have volH := degree_blocks S c 0
  have volL := degree_blocks S c 1
  have volR := degree_blocks S c 2
  rw [independent_block S c 0 indA] at volH
  rw [independent_block S c 1 indL,block_symm S c 1 0] at volL
  rw [block_symm S c 2 0,block_symm S c 2 1] at volR
  change h.val S.observables.deg = _ at volH
  change l.val S.observables.deg = _ at volL
  change g.val S.observables.deg = _ at volR
  have e01 : blockEdges S c 0 1 ≤ a*ell := block_edge_upper S c 0 1
  have e02 : blockEdges S c 0 2 ≤ a*g.mass := block_edge_upper S c 0 2
  have hcap : a*D' ≤ a*(1-a) := by
    have := congrArg (a * ·) sum; grind only
  have Dcap : D'≤1-a := by
    apply Std.not_lt.mp; intro bad; have := OrderedRing.mul_lt_mul_of_pos_left bad ap; grind only
  have vp : 0<v := by
    rw [← meanD,bot] at half
    exact spoke_pos_of_half lp gn mt sum hcap rg half
  have vcap : v ≤ ell := by
    obtain ⟨j,dj,miss⟩ := bridgeRow
    have s := split3 S c (S.W j)
    change S.observables.deg j = h.val (S.W j)+l.val (S.W j)+g.val (S.W j) at s
    have h₀ : h.val (S.W j) ≤ a := h.mono (fun i => (S.W_box j i).2)
    have l₀ : l.val (S.W j) ≤ ell := l.mono (fun i => (S.W_box j i).2)
    have z := (block_congr S c 2 miss).trans (g.constVal 0)
    change g.val (S.W j)=0*g.mass at z
    dsimp only [v]; grind only
  have angle : 0<D'+x.t-1 := by
    change a*(1-x.t)<h.val S.observables.deg at positiveAngle
    apply Std.not_le.mp; intro bad
    have := OrderedRing.mul_le_mul_of_nonneg_left (show D'≤1-x.t by grind only) (Std.le_of_lt ap)
    grind only
  let z := (D'+x.t-1)/v
  have zv : z*v=D'+x.t-1 := Field.div_mul_cancel (by grind only : v ≠ 0)
  have zp : 0<z := by
    apply Std.not_le.mp; intro bad
    have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg bad (Std.le_of_lt vp); grind only
  have zcap : z≤1 := divLe vp (by dsimp only [v]; grind only)
  have kb : (0≤kk ∧ kk≤1) ∧ ((kk=0 ∧ x.m+x.t≤2*a) ∨ 2*kk*v=x.m+x.t-2*a) := by
    dsimp only [kk,apexFraction]; split
    · next q => exact ⟨⟨by grind only,by grind only⟩,.inl ⟨rfl,q⟩⟩
    · next q =>
      have tw : 0<2*(x.t-a) := by change 0<x.t-a at vp; grind only
      have eq := Field.div_mul_cancel (x := x.m+x.t-2*a) (by grind only : 2*(x.t-a)≠0)
      refine ⟨⟨?_,divLe tw (by grind only)⟩,.inr (by dsimp only [v]; grind only)⟩
      apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_right neg tw; grind only
  let e := fun i => a-h.val (S.W i)
  let d := fun i => g.val (S.W i)
  let y := fun i => S.observables.deg i-a
  let f := fun i => kk*(v-y i)+(1-kk)*(2*e i-d i)
  have en (i : Fin n) : 0≤e i := by
    have cap : h.val (S.W i)≤a := h.mono (fun j => (S.W_box i j).2)
    dsimp only [e]; grind only
  have yr (i : Fin n) (hi : c i=2) : y i≤v := by
    have := resDeg i hi; dsimp only [y,v]; grind only
  have budget (i : Fin n) : d i≤y i+e i := by
    have split := split3 S c (S.W i)
    change S.observables.deg i=h.val (S.W i)+l.val (S.W i)+d i at split
    have := l.nonneg (fun j => (S.W_box i j).1); dsimp only [y,e]; grind only
  have integral := integrate_edge_surplus S c f (fun i hi hz => by
    change d i=0 at hz
    have := OrderedRing.mul_nonneg kb.1.1 (show 0≤v-y i by have := yr i hi; grind only)
    have := OrderedRing.mul_nonneg (show 0≤1-kk by have := kb.1.2; grind only) (en i)
    dsimp only [f]; rw [hz]; grind only) (fun i j hi hj ij => by
    have ji := S.W_sym j i ▸ ij
    apply residual_edge_surplus (Std.le_of_lt vp) kb.1.1 kb.1.2 (en i) (en j)
      (block_row_pos S c hj ij) (block_row_pos S c hi ji) (yr i hi) (yr j hj) (budget i) (budget j)
    by_cases low : S.observables.deg i+S.observables.deg j ≤ x.m+x.t
    · left; rcases kb.2 with ⟨eq,b⟩|eq <;> dsimp only [y] <;> grind only
    · exact .inr (hidden i j hi hj ij (Std.not_le.mp low)))
  change 0 ≤ g.val (fun i => kk*(v-(S.observables.deg i-a))+(1-kk)*
    (2*(a-h.val (S.W i))-g.val (S.W i))) at integral
  have vy (i : Fin n) : v-(S.observables.deg i-a) = x.t-S.observables.deg i := by dsimp only [v]; grind only
  simp only [vy] at integral
  change 0 ≤ g.val (fun i => kk*(x.t-S.observables.deg i)+(1-kk)*
    (2*(a-h.val (S.W i))-g.val (S.W i))) at integral
  rw [g.add,g.scale,g.sub,g.constVal,g.scale,g.sub,g.scale,g.sub,g.constVal] at integral
  change 0 ≤ kk*(x.t*g.mass-g.val S.observables.deg)+(1-kk)*
    (2*(a*g.mass-blockEdges S c 2 0)-blockEdges S c 2 2) at integral
  rw [block_symm S c 2 0] at integral
  have tally : 1/2 ≤ 2*a*D'+kk*v*(1-a-ell)+(2-kk)*(ell*(x.m-a)+a*(1-a-D')) := by
    rw [← meanD] at volH half
    rw [bot] at volL half
    rw [volR] at integral half
    apply count_from_surplus sum (hl := blockEdges S c 0 1) _ _ half integral
    · simpa only [AddCommMonoid.zero_add] using volH
    · simpa only [AddCommMonoid.add_zero] using volL
  refine ⟨pos,H,D',ell,z,kk,meas,im,ig,cutDeg,?_,?_⟩
  · rw [mass,degMass]; exact meanD
  · rw [mass]
    exact ⟨ap,vp,vcap,zp,zcap,zv,kb.1.1,kb.1.2,kb.2,tally⟩

private theorem common_bills {x : Profile F} (d : UpperCutoffAndLowerStripBridge.MarkedData x) :
    BandBills (state x) :=
  bandBillsFromMarks d.graph d.marginal d.unit d.rows d.roles d.saturated d.near d.bottomIntegral

/-- Exact low field type of `ProfileBridges`, including the closed score ceiling and
strict slope. All 12 `ProductTests` clauses are discharged internally from equal
row cost `allCost` via `wings_of_equal_row_cost`. -/
theorem tinyWings {x : Profile Real1033} (S : Leaf4MarkedStep n k Real1033)
    (align : S.state = state x) (marks : UpperCutoffAndLowerStripBridge.MarkedData x)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (mix : ∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t) :
    MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → 182/125 < x.β →
    x.β ≤ Numeric.tinyScoreCeiling → x.w < (3/500)*x.s → WingPayments (state x) := by
  intro ctx leaf _ _ _
  have bills : BandBills S.state := align.symm ▸ common_bills marks
  have ds : 0 < S.state.d ∧ 0 < S.state.s := by
    rw [align]; change 0 < 3/2 - x.β ∧ 0 < x.s
    have enc := Real1033.decimal_enclosure.2
    have lo := leaf.floor
    have upper := ctx.below
    change x.β < Real1033.rootWitness.y₀ at upper
    grind only
  have over : 1 < S.state.D + S.state.t := by
    have pos := OrderedRing.mul_pos ds.1 ds.2
    have ol := bills.overlap
    have ag := bills.interior.signs.1
    have gg : 0 < S.state.g := by
      apply Std.not_le.mp; intro bad
      have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Std.le_of_lt ag) bad; grind only
    dsimp only [State.D, State.t]; grind only
  exact align ▸ wings_of_equal_row_cost S allCost mix over bills.wingTop

/-- Direct `HalfSupport` / `EqualRowCostFaceKKT` producer of `ProfileBridges.tinyWings`:
discharges equal row cost, `Leaf4MarkedStep`, mixed middle degrees, `1 < D + t`, and all
12 `ProductTests` clauses directly from `hEq` + `E` + `marks`. -/
theorem halfSupport_tinyWings {m k : Nat} {μ : Fin m → Real1033} {one : fsum μ = 1}
    {W : Kernel m Real1033} {β : Real1033} {w : List (Real1033 × Triple m)}
    (hEq : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
      (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w))
    (hβ : β < EndToEndBridgeV3.realY0) (half : density μ W = 1 / 2)
    (E : HalfSupportLeaf4Extra k μ one W β w hEq) {x : Profile Real1033}
    (align : (halfSupport_to_leaf4MarkedStep hEq hβ half E).state = state x)
    (marks : UpperCutoffAndLowerStripBridge.MarkedData x) :
    MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → 182/125 < x.β →
    x.β ≤ Numeric.tinyScoreCeiling → x.w < (3/500)*x.s → WingPayments (state x) := by
  have facts := halfSupport_step_facts hEq hβ half E
  exact tinyWings (halfSupport_to_leaf4MarkedStep hEq hβ half E) align marks facts.1 facts.2.2.1

open Classical in
def maxPriceSlot (S : Leaf4MarkedStep n k F) (r : Fin k) : Fin n :=
  let z := S.marks r
  let p := S.observables.price
  if p z.i ≤ p z.j then (if p z.j ≤ p z.l then z.l else z.j)
  else (if p z.i ≤ p z.l then z.l else z.i)

private theorem maxSlotFacts (S : Leaf4MarkedStep n k F) (r : Fin k) :
    let m := maxPriceSlot S r
    let z := S.marks r
    let p := S.observables.price
    (m=z.i ∨ m=z.j ∨ m=z.l) ∧ p z.i ≤ p m ∧ p z.j ≤ p m ∧ p z.l ≤ p m := by
  dsimp only [maxPriceSlot]; split <;> split <;> grind only

/-- The completely missed slot is automatically cheap: its price is at
most the observed maximum and the two distinct marked slots cost at most one. -/
theorem missed_slot_cheap (S : Leaf4MarkedStep n k F) (r : Fin k) {u i : Fin n}
    (hit : 0 < S.W (maxPriceSlot S r) u) (miss : S.W u i=0)
    (mem : i=(S.marks r).i ∨ i=(S.marks r).j ∨ i=(S.marks r).l) :
    S.observables.price i≤1/2 := by
  have ne : maxPriceSlot S r ≠ i := by
    intro eq; rw [eq,S.W_sym i u,miss] at hit; grind only
  have prices := S.pairPrices r
  obtain ⟨pick,a,b,c⟩ := maxSlotFacts S r
  dsimp only at prices
  rcases pick with p|p|p <;> rcases mem with m|m|m <;> grind only

/-- Local paired-anchor incidence geometry. A completely missed slot and
a single occupied partner must work with the same prices and physical
kernel. The maximum-price choice and the price of the missed slot are not inputs. -/
def LocalAnchorPairs (S : Leaf4MarkedStep n k F) (H : Fin n → Bool) : Prop :=
  let pick := maxPriceSlot S
  (∀ i, H i=true → S.observables.price i≤S.state.A) ∧
  (∀ r, (S.marks r).kind=.mixed ∨ (S.marks r).kind=.wing → H (S.marks r).i=true) ∧
  (∀ r, (S.marks r).kind=.mixed → H (S.marks r).j=true) ∧
  (∀ r, (S.marks r).kind.w=(1:F) → rowCost S.μ S.W (price S.μ S.w) (pick r)=S.state.c) ∧
  ∀ u, H u=true → ∃ v, 0<S.W u v ∧
    S.observables.deg u+S.observables.deg v=S.state.D+S.state.t ∧
    rowCost S.μ S.W (price S.μ S.w) u=S.state.c ∧ rowCost S.μ S.W (price S.μ S.w) v=S.state.c ∧
    ∀ r, (S.marks r).kind.w=(1:F) → 0<S.W (pick r) u →
      ∃ i, (i=(S.marks r).i ∨ i=(S.marks r).j ∨ i=(S.marks r).l) ∧
        S.W u i=0 ∧ S.W v i=0

/-- Adapter for the fourth `Tiny3011Bridge` field. The strict reverse
inequality inside `UncenteredTrigger` is **never used** to prove payment. -/
theorem uncentered_from_pairs (S : Leaf4MarkedStep n k F)
    (sat : ∀ i, S.observables.deg i=S.state.m → S.observables.price i=S.state.q)
    (u : UncenteredTrigger S.state) (H : Fin n → Bool)
    (geometry : LocalAnchorPairs S H) :
    S.state.w*(S.state.T*(h0 S.state+bridge S.state)+S.state.Z-S.state.N) ≤
      (S.state.T*(h0 S.state+bridge S.state))*unseen S.state/S.state.T := by
  obtain ⟨cheap,root,mid,cost,partners⟩ := geometry
  obtain ⟨_,wp,tp,_,_,_,_,gap,positive,_⟩ := u
  apply charge_from_incidence S H (maxPriceSlot S) (anchor_mass_floor S H cheap root mid) cost
    (fun i hi => by
      obtain ⟨v,e,d,ci,cv,m⟩ := partners i hi
      apply local_anchor_budget S e d ci cv sat
      intro r one hit
      obtain ⟨j,mem,hu,hv⟩ := m r one hit
      exact ⟨j,mem,hu,hv,missed_slot_cheap S r hit hu mem⟩)
    (Std.le_of_lt wp) tp (Std.le_of_lt positive)
  dsimp only [anchorGapVal,R0] at gap
  grind only

open Classical in
/-- Canonical anchor set built directly from marked roots and mixed middle slots. -/
def markedAnchorSet (S : Leaf4MarkedStep n k F) : Fin n → Bool :=
  fun u => decide (∃ r : Fin k,
    (((S.marks r).kind = .mixed ∨ (S.marks r).kind = .wing) ∧ (S.marks r).i = u) ∨
    ((S.marks r).kind = .mixed ∧ (S.marks r).j = u))

open Classical in
private theorem markedAnchorSet_iff (S : Leaf4MarkedStep n k F) (u : Fin n) :
    markedAnchorSet S u = true ↔ ∃ r : Fin k,
      (((S.marks r).kind = .mixed ∨ (S.marks r).kind = .wing) ∧ (S.marks r).i = u) ∨
      ((S.marks r).kind = .mixed ∧ (S.marks r).j = u) := decide_eq_true_iff

theorem markedAnchorSet_root (S : Leaf4MarkedStep n k F) (r : Fin k)
    (hr : (S.marks r).kind = .mixed ∨ (S.marks r).kind = .wing) :
    markedAnchorSet S (S.marks r).i = true :=
  (markedAnchorSet_iff _ _).mpr ⟨r, .inl ⟨hr, rfl⟩⟩

theorem markedAnchorSet_mid (S : Leaf4MarkedStep n k F) (r : Fin k)
    (hm : (S.marks r).kind = .mixed) :
    markedAnchorSet S (S.marks r).j = true :=
  (markedAnchorSet_iff _ _).mpr ⟨r, .inr ⟨hm, rfl⟩⟩

/-- Every cell in `markedAnchorSet S` has price `≤ A` automatically under equal row
cost, bottom saturation, and `UncenteredTrigger` (`Q < α`). -/
theorem markedAnchorSet_cheap (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (u : UncenteredTrigger S.state) :
    ∀ i, markedAnchorSet S i = true → S.observables.price i ≤ S.state.A := by
  have hb_nn : 0 ≤ S.state.b := by
    have hbm : S.sample.ν.val (fun r => (S.marks r).kind.b) = S.state.b := S.marking.mixed
    rw [← hbm]
    exact S.sample.ν.nonneg (fun r => by cases (S.marks r).kind <;> simp only [Kind.b] <;> grind only)
  have hQa : S.state.Q < S.state.α := u.2.2.2.2.1
  have hforced : S.state.s - S.state.α < 2 * S.state.b + S.state.w := by
    dsimp only [State.Q] at hQa; grind only
  have htops := marked_tops_cheap S sat bridges (fun r _ _ => allCost (S.marks r).i) over hforced
  intro i hi
  obtain ⟨r, hr⟩ := (markedAnchorSet_iff _ _).mp hi
  rcases hr with ⟨hkind, rfl⟩ | ⟨hmix, rfl⟩
  · exact htops r (hkind.imp_right fun hw => ⟨rfl, hw⟩)
  · have supp := (S.markLaws r).support
    rw [hmix] at supp
    have hp := (S.pairPrices r).2.2
    rw [supp.2.2] at hp
    dsimp only [State.A]; grind only

/-- Under equal row cost and `Q < α`, every wing root has at least one occupied
middle-degree (`deg = t`) partner. Otherwise its paid row would be bounded by
`b + 2*Q + w = s + Q`, forcing `α ≤ Q`. -/
theorem wing_root_has_mid_partner (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (hQa : S.state.Q < S.state.α)
    (r : Fin k) (hw : (S.marks r).kind = .wing) :
    ∃ v : Fin n, 0 < S.W (S.marks r).i v ∧ S.observables.deg v = S.state.t := by
  let u := (S.marks r).i
  have du : S.observables.deg u = S.state.D := marked_top_degree S r (.inr hw)
  apply Classical.byContradiction
  intro hno
  have hmiss_ge (v : Fin n) (hv : S.state.t ≤ S.observables.deg v) : S.W u v = 0 := by
    by_cases hlt : S.state.t < S.observables.deg v
    · exact highMiss_all S over du hlt
    · have heq : S.observables.deg v = S.state.t := by grind only
      apply Std.le_antisymm _ (S.W_box u v).1
      apply Std.not_lt.mp; intro hpos
      exact hno ⟨v, hpos, heq⟩
  have hbound (r' : Fin k) :
      (S.marks r').total (S.W u) ≤
        (S.marks r').kind.b + 2 * (S.marks r').kind.Q + (S.marks r').kind.w := by
    cases hk : (S.marks r').kind with
    | mixed =>
        have di : S.observables.deg (S.marks r').i = S.state.D := marked_top_degree S r' (.inl hk)
        have supp := (S.markLaws r').support
        rw [hk] at supp
        have dj : S.observables.deg (S.marks r').j = S.state.t := bridges _ supp.2.1
        have hi0 : S.W u (S.marks r').i = 0 := hmiss_ge _ (di ▸ Std.le_of_lt S.vertexLaws.interior.tD)
        have hj0 : S.W u (S.marks r').j = 0 := hmiss_ge _ (Std.le_of_eq dj.symm)
        have hl1 := (S.W_box u (S.marks r').l).2
        simp only [Mark.total, Kind.b, Kind.Q, Kind.w, hi0, hj0]; grind only
    | wing =>
        have di : S.observables.deg (S.marks r').i = S.state.D := marked_top_degree S r' (.inr hk)
        have hi0 : S.W u (S.marks r').i = 0 := hmiss_ge _ (di ▸ Std.le_of_lt S.vertexLaws.interior.tD)
        have hj1 := (S.W_box u (S.marks r').j).2
        have hl1 := (S.W_box u (S.marks r').l).2
        simp only [Mark.total, Kind.b, Kind.Q, Kind.w, hi0]; grind only
    | center | ordinary | flat =>
        have h1 := top_hits_neither_le_one S du r' ⟨by rw [hk]; decide, by rw [hk]; decide⟩
        simp only [Kind.b, Kind.Q, Kind.w]; grind only
  have hint := S.sample.ν.mono hbound
  change S.sample.ν.val (fun r' => (S.sample.mark r').total (S.W u)) ≤
    S.sample.ν.val (fun r' => (S.sample.mark r').kind.b +
      2 * (S.sample.mark r').kind.Q + (S.sample.mark r').kind.w) at hint
  rw [S.marking.marginal, S.sample.ν.add, S.sample.ν.add, S.sample.ν.scale,
    S.marking.mixed, wingMass S.marking, S.marking.neither] at hint
  have hpaid : S.vMoment.val (fun i => S.observables.price i * S.W u i) = S.state.D - S.state.c := by
    change mean S.μ (fun i => price S.μ S.w i * S.W u i) = _
    rw [paidRow_eq_deg_sub_rowCost, allCost u]
    exact congrArg (· - S.state.c) du
  rw [hpaid] at hint
  dsimp only [State.Q, State.α] at hQa hint
  grind only

/-- Every cell in `markedAnchorSet S` unconditionally has an occupied `(D, t)` partner. -/
theorem markedAnchorSet_has_partner (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (hQa : S.state.Q < S.state.α) :
    ∀ u, markedAnchorSet S u = true →
      ∃ v, 0 < S.W u v ∧
        ((S.observables.deg u = S.state.D ∧ S.observables.deg v = S.state.t) ∨
         (S.observables.deg u = S.state.t ∧ S.observables.deg v = S.state.D)) := by
  intro u hu
  obtain ⟨r, hr⟩ := (markedAnchorSet_iff _ _).mp hu
  rcases hr with ⟨hkind, rfl⟩ | ⟨hmix, rfl⟩
  · rcases hkind with hmix | hwing
    · have supp := (S.markLaws r).support
      rw [hmix] at supp
      exact ⟨(S.marks r).j, (S.marks_occ r).1,
        .inl ⟨marked_top_degree S r (.inl hmix), bridges _ supp.2.1⟩⟩
    · obtain ⟨v, hvpos, hvdeg⟩ := wing_root_has_mid_partner S allCost bridges over hQa r hwing
      exact ⟨v, hvpos, .inl ⟨marked_top_degree S r (.inr hwing), hvdeg⟩⟩
  · have supp := (S.markLaws r).support
    rw [hmix] at supp
    exact ⟨(S.marks r).i, S.W_sym _ _ ▸ (S.marks_occ r).1,
      .inr ⟨bridges _ supp.2.1, marked_top_degree S r (.inl hmix)⟩⟩

/-- Exact boundary obstruction preventing a `(D, t)` occupied pair `(h_p, j_p)` from
having a shared completely missed slot on a neither mark `z`: `h_p` hits a unique
degree-`t` slot of `z` while `j_p` hits the other two slots of `z`. -/
def MiddleCoverContact (S : Leaf4MarkedStep n k F) (h_p j_p : Fin n) (z : Mark (Fin n)) : Prop :=
  (S.observables.deg z.i = S.state.t ∧ 0 < S.W h_p z.i ∧ 0 < S.W j_p z.j ∧ 0 < S.W j_p z.l) ∨
  (S.observables.deg z.j = S.state.t ∧ 0 < S.W h_p z.j ∧ 0 < S.W j_p z.i ∧ 0 < S.W j_p z.l) ∨
  (S.observables.deg z.l = S.state.t ∧ 0 < S.W h_p z.l ∧ 0 < S.W j_p z.i ∧ 0 < S.W j_p z.j)

/-- Minimal residual combinatorial condition for the uncentered-anchor charge:
every cell `u` in `markedAnchorSet S` has an occupied `(D, t)` partner `v`
that avoids `MiddleCoverContact` on every hit neither mark. -/
def NoMiddleCoverPartner (S : Leaf4MarkedStep n k F) : Prop :=
  ∀ u, markedAnchorSet S u = true →
    ∃ v, 0 < S.W u v ∧
      ((S.observables.deg u = S.state.D ∧ S.observables.deg v = S.state.t) ∨
       (S.observables.deg u = S.state.t ∧ S.observables.deg v = S.state.D)) ∧
      ∀ r, (S.marks r).kind.w = (1 : F) → 0 < S.W (maxPriceSlot S r) u →
        (S.observables.deg u = S.state.D → ¬ MiddleCoverContact S u v (S.marks r)) ∧
        (S.observables.deg u = S.state.t → ¬ MiddleCoverContact S v u (S.marks r))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem kind_ne_top_of_w_eq_one {q : Kind} (hw : q.w = (1 : F)) :
    q ≠ .mixed ∧ q ≠ .wing := by
  constructor <;> intro h <;> subst h <;> exact Field.zero_ne_one hw

/-- Any occupied `(D, t)` pair avoiding `MiddleCoverContact` on a neither mark `z`
automatically has a shared completely missed slot on `z` whenever `β < 3*t` and `1 < D + t`. -/
theorem shared_miss_of_not_middleCover (S : Leaf4MarkedStep n k F) {h_p j_p : Fin n}
    (dh : S.observables.deg h_p = S.state.D) (dj : S.observables.deg j_p = S.state.t)
    (hβ3t : S.state.β < 3 * S.state.t) (over : 1 < S.state.D + S.state.t)
    (r : Fin k) (hw : (S.marks r).kind.w = (1 : F))
    (hnoMC : ¬ MiddleCoverContact S h_p j_p (S.marks r)) :
    ∃ x, (x = (S.marks r).i ∨ x = (S.marks r).j ∨ x = (S.marks r).l) ∧
      S.W h_p x = 0 ∧ S.W j_p x = 0 := by
  let z := S.marks r
  obtain ⟨hij, hjl, hli⟩ := S.marks_occ r
  have htight := (S.markLaws r).tight
  dsimp only [Mark.total] at htight
  have hlt := neither_deg_lt_top S r (kind_ne_top_of_w_eq_one hw)
  have hβ := S.state_coords.1
  -- j_p cannot hit all 3 slots of z (else 3*t ≤ β)
  have hj_not_all : ¬ (0 < S.W j_p z.i ∧ 0 < S.W j_p z.j ∧ 0 < S.W j_p z.l) := by
    rintro ⟨hi, hj, hl⟩
    have c1 := S.W_cap (j_p, z.i, z.j) ⟨hi, hij, S.W_sym z.j j_p ▸ hj⟩
    have c2 := S.W_cap (j_p, z.j, z.l) ⟨hj, hjl, S.W_sym z.l j_p ▸ hl⟩
    have c3 := S.W_cap (j_p, z.l, z.i) ⟨hl, hli, S.W_sym z.i j_p ▸ hi⟩
    change S.observables.deg j_p + S.observables.deg z.i + S.observables.deg z.j ≤ S.β at c1
    change S.observables.deg j_p + S.observables.deg z.j + S.observables.deg z.l ≤ S.β at c2
    change S.observables.deg j_p + S.observables.deg z.l + S.observables.deg z.i ≤ S.β at c3
    grind only
  -- h_p cannot hit 2 distinct slots of z (else D ≤ deg(3rd slot) < D)
  have hh_not_ij : ¬ (0 < S.W h_p z.i ∧ 0 < S.W h_p z.j) := by
    rintro ⟨hi, hj⟩
    have c := S.W_cap (h_p, z.i, z.j) ⟨hi, hij, S.W_sym z.j h_p ▸ hj⟩
    change S.observables.deg h_p + S.observables.deg z.i + S.observables.deg z.j ≤ S.β at c
    grind only
  have hh_not_jl : ¬ (0 < S.W h_p z.j ∧ 0 < S.W h_p z.l) := by
    rintro ⟨hj, hl⟩
    have c := S.W_cap (h_p, z.j, z.l) ⟨hj, hjl, S.W_sym z.l h_p ▸ hl⟩
    change S.observables.deg h_p + S.observables.deg z.j + S.observables.deg z.l ≤ S.β at c
    grind only
  have hh_not_li : ¬ (0 < S.W h_p z.l ∧ 0 < S.W h_p z.i) := by
    rintro ⟨hl, hi⟩
    have c := S.W_cap (h_p, z.l, z.i) ⟨hl, hli, S.W_sym z.i h_p ▸ hi⟩
    change S.observables.deg h_p + S.observables.deg z.l + S.observables.deg z.i ≤ S.β at c
    grind only
  apply Classical.byContradiction
  intro hnoMiss
  have hcov (x : Fin n) (hx : x = z.i ∨ x = z.j ∨ x = z.l) :
      0 < S.W h_p x ∨ 0 < S.W j_p x := by
    apply Classical.byContradiction; intro hc
    have h1 : S.W h_p x = 0 := Std.le_antisymm (Std.not_lt.mp fun p => hc (.inl p)) (S.W_box h_p x).1
    have h2 : S.W j_p x = 0 := Std.le_antisymm (Std.not_lt.mp fun p => hc (.inr p)) (S.W_box j_p x).1
    exact hnoMiss ⟨x, hx, h1, h2⟩
  have hle_t (x : Fin n) (hx : 0 < S.W h_p x) : S.observables.deg x ≤ S.state.t := by
    apply Std.not_lt.mp; intro hgt
    have hz := highMiss_all S over dh hgt
    rw [hz] at hx; exact Std.lt_irrefl hx
  by_cases hji : 0 < S.W j_p z.i
  · by_cases hjj : 0 < S.W j_p z.j
    · have hjl0 : ¬ 0 < S.W j_p z.l := fun hl => hj_not_all ⟨hji, hjj, hl⟩
      have hhl : 0 < S.W h_p z.l := (hcov z.l (.inr (.inr rfl))).resolve_right hjl0
      have cap := S.W_cap (j_p, z.i, z.j) ⟨hji, hij, S.W_sym z.j j_p ▸ hjj⟩
      change S.observables.deg j_p + S.observables.deg z.i + S.observables.deg z.j ≤ S.β at cap
      have dlt := hle_t z.l hhl
      have deq : S.observables.deg z.l = S.state.t := by grind only
      exact hnoMC (.inr (.inr ⟨deq, hhl, hji, hjj⟩))
    · have hhj : 0 < S.W h_p z.j := (hcov z.j (.inr (.inl rfl))).resolve_right hjj
      have hhl0 : ¬ 0 < S.W h_p z.l := fun hl => hh_not_jl ⟨hhj, hl⟩
      have hjl' : 0 < S.W j_p z.l := (hcov z.l (.inr (.inr rfl))).resolve_left hhl0
      have cap := S.W_cap (j_p, z.l, z.i) ⟨hjl', hli, S.W_sym z.i j_p ▸ hji⟩
      change S.observables.deg j_p + S.observables.deg z.l + S.observables.deg z.i ≤ S.β at cap
      have dlt := hle_t z.j hhj
      have deq : S.observables.deg z.j = S.state.t := by grind only
      exact hnoMC (.inr (.inl ⟨deq, hhj, hji, hjl'⟩))
  · have hhi : 0 < S.W h_p z.i := (hcov z.i (.inl rfl)).resolve_right hji
    have hhj0 : ¬ 0 < S.W h_p z.j := fun hj => hh_not_ij ⟨hhi, hj⟩
    have hhl0 : ¬ 0 < S.W h_p z.l := fun hl => hh_not_li ⟨hl, hhi⟩
    have hjj' : 0 < S.W j_p z.j := (hcov z.j (.inr (.inl rfl))).resolve_left hhj0
    have hjl' : 0 < S.W j_p z.l := (hcov z.l (.inr (.inr rfl))).resolve_left hhl0
    have cap := S.W_cap (j_p, z.j, z.l) ⟨hjj', hjl, S.W_sym z.l j_p ▸ hjl'⟩
    change S.observables.deg j_p + S.observables.deg z.j + S.observables.deg z.l ≤ S.β at cap
    have dlt := hle_t z.i hhi
    have deq : S.observables.deg z.i = S.state.t := by grind only
    exact hnoMC (.inl ⟨deq, hhi, hjj', hjl'⟩)

/-- Full reduction of `LocalAnchorPairs` to `NoMiddleCoverPartner`: equal row cost,
bottom saturation, bridges, and `UncenteredTrigger` discharge every other field. -/
theorem localAnchorPairs_of_noMiddleCover (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (u : UncenteredTrigger S.state)
    (noMC : NoMiddleCoverPartner S) :
    LocalAnchorPairs S (markedAnchorSet S) := by
  have hβ3t : S.state.β < 3 * S.state.t := u.2.2.2.1
  refine ⟨markedAnchorSet_cheap S allCost sat bridges over u,
    markedAnchorSet_root S, markedAnchorSet_mid S,
    fun r _ => allCost (maxPriceSlot S r), ?_⟩
  intro x hx
  obtain ⟨v, hxv, hdeg, havoid⟩ := noMC x hx
  refine ⟨v, hxv, ?_, allCost x, allCost v, ?_⟩
  · rcases hdeg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind only
  · intro r hw hhit
    rcases hdeg with ⟨dx, dv⟩ | ⟨dx, dv⟩
    · exact shared_miss_of_not_middleCover S dx dv hβ3t over r hw ((havoid r hw hhit).1 dx)
    · obtain ⟨y, hy, hvy, hxy⟩ :=
        shared_miss_of_not_middleCover S dv dx hβ3t over r hw ((havoid r hw hhit).2 dx)
      exact ⟨y, hy, hxy, hvy⟩

/-- Global specialization: if no occupied `(D, t)` pair creates a `MiddleCoverContact`
on a hit neither mark, `NoMiddleCoverPartner S` follows automatically from
`markedAnchorSet_has_partner`. -/
theorem noMiddleCoverPartner_of_global (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (hQa : S.state.Q < S.state.α)
    (global : ∀ h_p j_p r, 0 < S.W h_p j_p →
      S.observables.deg h_p = S.state.D → S.observables.deg j_p = S.state.t →
      (S.marks r).kind.w = (1 : F) →
      (0 < S.W (maxPriceSlot S r) h_p ∨ 0 < S.W (maxPriceSlot S r) j_p) →
      ¬ MiddleCoverContact S h_p j_p (S.marks r)) :
    NoMiddleCoverPartner S := by
  intro u hu
  obtain ⟨v, huv, hdeg⟩ := markedAnchorSet_has_partner S allCost bridges over hQa u hu
  refine ⟨v, huv, hdeg, fun r hw hhit => ⟨fun du => ?_, fun du => ?_⟩⟩
  · have dv : S.observables.deg v = S.state.t := by
      rcases hdeg with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · have := S.vertexLaws.interior.tD; grind only
    exact global u v r huv du dv hw (.inl hhit)
  · have dv : S.observables.deg v = S.state.D := by
      rcases hdeg with ⟨h, _⟩ | ⟨_, h⟩
      · have := S.vertexLaws.interior.tD; grind only
      · exact h
    exact global v u r (S.W_sym v u ▸ huv) dv du hw (.inr hhit)

/-- Direct uncentered-charge adapter taking `NoMiddleCoverPartner S` instead of `LocalAnchorPairs`. -/
theorem uncentered_from_noMiddleCover (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (u : UncenteredTrigger S.state)
    (noMC : NoMiddleCoverPartner S) :
    S.state.w * (S.state.T * (h0 S.state + bridge S.state) + S.state.Z - S.state.N) ≤
      (S.state.T * (h0 S.state + bridge S.state)) * unseen S.state / S.state.T :=
  uncentered_from_pairs S sat u (markedAnchorSet S)
    (localAnchorPairs_of_noMiddleCover S allCost sat bridges over u noMC)

/-- Physical cut and high-edge miss tests used by the apex constructor.
This asks for no mean-degree witness, surplus, or density comparison. -/
def LocalApexBlocks (S : Leaf4MarkedStep n k F) (x : Profile F) (c : Fin n → Fin 3)
    (H : x.star.V → Bool) : Prop :=
  x.measurableCut H ∧ x.star.μ.integrable (ind x H) ∧ x.star.μ.integrable (degOn x H) ∧
  (∀ i, x.star.μ.typical i → H i=true → x.t≤x.degree i ∧ x.degree i≤x.D) ∧
  x.star.μ.val (ind x H)=(blockMoment S c 0).mass ∧
  x.star.μ.val (degOn x H)=(blockMoment S c 0).val S.observables.deg ∧
  0<(blockMoment S c 0).mass ∧ 0<(blockMoment S c 1).mass ∧
  (∀ i j, c i=0 → c j=0 → S.W i j=0) ∧ (∀ i j, c i=1 → c j=1 → S.W i j=0) ∧
  (∀ i, c i=1 → S.observables.deg i=x.m) ∧ (∀ i, c i=2 → S.observables.deg i≤x.t) ∧
  (∃ j, S.observables.deg j=x.t ∧ ∀ i, c i=2 → S.W j i=0) ∧
  (blockMoment S c 0).mass*(1-x.t)<(blockMoment S c 0).val S.observables.deg ∧
  HiddenBlockMisses S c x.m x.t

private theorem state_coords_eq_profile {x : Profile F} {S : Leaf4MarkedStep n k F}
    (align : S.state = state x) :
    S.state.D = x.D ∧ S.state.t = x.t ∧ S.state.m = x.m := by
  rw [align]
  dsimp only [state, State.D, State.t, State.m, State.β, MasterGlue.Profile.t]
  exact ⟨by grind only, by grind only, by grind only⟩

open Classical in
/-- Canonical 3-block colouring induced by a single apex cut `H`:
`0` = apex (`H`), `1` = bottom (`¬H ∧ deg = m`), `2` = residual (`¬H ∧ deg ≠ m`). -/
def apexColour (S : Leaf4MarkedStep n k F) (H : Fin n → Bool) (i : Fin n) : Fin 3 :=
  if H i = true then 0 else if S.observables.deg i = S.state.m then 1 else 2

/-- Under bottom price saturation and `1/2 < q` (i.e. `T > 0`), the minimum-degree
block is automatically an independent set. -/
theorem bottom_block_indep_of_strict_q (S : Leaf4MarkedStep n k F)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (hq : (1 : F) / 2 < S.state.q) {i j : Fin n}
    (hi : S.observables.deg i = S.state.m) (hj : S.observables.deg j = S.state.m) :
    S.W i j = 0 := by
  apply Std.le_antisymm _ (S.W_box i j).1
  apply Std.not_lt.mp; intro hpos
  have hp := S.edge_price_le i j hpos
  change S.observables.price i + S.observables.price j ≤ 1 at hp
  rw [sat i hi, sat j hj] at hp
  grind only

/-- Minimal geometric cut condition on the finite kernel `S` for the enlarged-apex
branch. Positive block masses (`0 < mass 0`, `0 < mass 1`), bottom degree (`deg = m`),
and residual degree (`deg ≤ t`) are discharged automatically from `S` + `aboveMid` + `geMid`. -/
def LocalApexCut (S : Leaf4MarkedStep n k F) (H : Fin n → Bool) : Prop :=
  let c := apexColour S H
  (∀ i, S.state.t < S.observables.deg i → H i = true) ∧
  (∀ i, H i = true → S.state.t ≤ S.observables.deg i) ∧
  (∀ i j, c i = 0 → c j = 0 → S.W i j = 0) ∧
  (∀ i j, c i = 1 → c j = 1 → S.W i j = 0) ∧
  (∃ j, S.observables.deg j = S.state.t ∧ ∀ i, c i = 2 → S.W j i = 0) ∧
  (blockMoment S c 0).mass * (1 - S.state.t) < (blockMoment S c 0).val S.observables.deg ∧
  HiddenBlockMisses S c S.state.m S.state.t

/-- When `1/2 < q` and bottom cells are saturated, the bottom-block independence clause
of `LocalApexCut` is discharged automatically. -/
theorem localApexCut_of_strict_q (S : Leaf4MarkedStep n k F) (H : Fin n → Bool)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (hq : (1 : F) / 2 < S.state.q)
    (aboveMid : ∀ i, S.state.t < S.observables.deg i → H i = true)
    (geMid : ∀ i, H i = true → S.state.t ≤ S.observables.deg i)
    (indA : ∀ i j, apexColour S H i = 0 → apexColour S H j = 0 → S.W i j = 0)
    (bridgeRow : ∃ j, S.observables.deg j = S.state.t ∧ ∀ i, apexColour S H i = 2 → S.W j i = 0)
    (positiveAngle : (blockMoment S (apexColour S H) 0).mass * (1 - S.state.t) <
      (blockMoment S (apexColour S H) 0).val S.observables.deg)
    (hidden : HiddenBlockMisses S (apexColour S H) S.state.m S.state.t) :
    LocalApexCut S H := by
  refine ⟨aboveMid, geMid, indA, ?_, bridgeRow, positiveAngle, hidden⟩
  intro i j hi hj
  have di : S.observables.deg i = S.state.m := by
    dsimp only [apexColour] at hi
    split at hi
    · cases hi
    · split at hi
      · assumption
      · cases hi
  have dj : S.observables.deg j = S.state.m := by
    dsimp only [apexColour] at hj
    split at hj
    · cases hj
    · split at hj
      · assumption
      · cases hj
  exact bottom_block_indep_of_strict_q S sat hq di dj

/-- Transfer between a finite cut `H : Fin n → Bool` on `S` and a cut `Hx : x.star.V → Bool`
on the abstract profile `x`. Discharged unconditionally by `faceBotProfile_cutMatch`
whenever `x` is `StepKKTToMasterSelectedBridge.faceBotProfile`. -/
def ProfileCutMatch (S : Leaf4MarkedStep n k F) (x : Profile F)
    (H : Fin n → Bool) (Hx : x.star.V → Bool) : Prop :=
  x.measurableCut Hx ∧ x.star.μ.integrable (ind x Hx) ∧ x.star.μ.integrable (degOn x Hx) ∧
  (∀ i, x.star.μ.typical i → Hx i = true → x.t ≤ x.degree i ∧ x.degree i ≤ x.D) ∧
  x.star.μ.val (ind x Hx) = (blockMoment S (apexColour S H) 0).mass ∧
  x.star.μ.val (degOn x Hx) = (blockMoment S (apexColour S H) 0).val S.observables.deg

/-- Convert `LocalApexCut` + `ProfileCutMatch` into `LocalApexBlocks`, automatically
discharging positive block masses, bottom degree equality, and residual degree cap. -/
theorem localApexBlocks_of_cut (S : Leaf4MarkedStep n k F) {x : Profile F}
    (align : S.state = state x) {H : Fin n → Bool} {Hx : x.star.V → Bool}
    (cut : LocalApexCut S H) (matchX : ProfileCutMatch S x H Hx) :
    LocalApexBlocks S x (apexColour S H) Hx := by
  obtain ⟨_, ht, hm⟩ := state_coords_eq_profile align
  obtain ⟨aboveMid, geMid, indA, indL, bridgeRow, posAngle, hidden⟩ := cut
  obtain ⟨meas, im, ig, cutDeg, massEq, degEq⟩ := matchX
  let c := apexColour S H
  have hch : c S.h = 0 := by
    have dh : S.observables.deg S.h = S.state.D := S.graphRows.topDegree
    have hH : H S.h = true := aboveMid S.h (dh ▸ S.vertexLaws.interior.tD)
    dsimp only [c, apexColour]; rw [ite_eq_left hH]
  have hcl : c S.l = 1 := by
    have dl : S.observables.deg S.l = S.state.m := S.graphRows.bottomDegree
    have hH : ¬ H S.l = true := fun hh => by
      have hge := geMid S.l hh
      have hmt := S.vertexLaws.interior.mt
      grind only
    dsimp only [c, apexColour]; rw [ite_eq_right hH, ite_eq_left dl]
  have hpos0 : 0 < (blockMoment S c 0).mass := by
    change 0 < fsum (fun i => (if c i = 0 then S.μ i else 0) * 1)
    apply (fsum_pos_iff (fun i => by
      split
      · have := S.μ_pos i; grind only
      · grind only)).2
    exact ⟨S.h, by rw [ite_eq_left hch]; have := S.μ_pos S.h; grind only⟩
  have hpos1 : 0 < (blockMoment S c 1).mass := by
    change 0 < fsum (fun i => (if c i = 1 then S.μ i else 0) * 1)
    apply (fsum_pos_iff (fun i => by
      split
      · have := S.μ_pos i; grind only
      · grind only)).2
    exact ⟨S.l, by rw [ite_eq_left hcl]; have := S.μ_pos S.l; grind only⟩
  have hbot : ∀ i, c i = 1 → S.observables.deg i = x.m := by
    intro i hi
    rw [← hm]
    dsimp only [c, apexColour] at hi
    split at hi
    · cases hi
    · split at hi
      · assumption
      · cases hi
  have hres : ∀ i, c i = 2 → S.observables.deg i ≤ x.t := by
    intro i hi
    rw [← ht]
    apply Std.not_lt.mp; intro hgt
    have hH := aboveMid i hgt
    dsimp only [c, apexColour] at hi
    rw [ite_eq_left hH] at hi
    cases hi
  refine ⟨meas, im, ig, cutDeg, massEq, degEq, hpos0, hpos1, indA, indL, hbot, hres, ?_, ?_, ?_⟩
  · rw [← ht]; exact bridgeRow
  · rw [← ht]; exact posAngle
  · rw [← hm, ← ht]; exact hidden

/-- Automatic discharge of all 6 fields of `ProfileCutMatch` on 's
canonical finite profile `StepKKTToMasterSelectedBridge.faceBotProfile`. -/
theorem faceBotProfile_cutMatch {m k : Nat} (hK : 0 < m)
    {μ : Fin m → Real1033} (one : fsum μ = 1) (W : Kernel m Real1033)
    (β : Real1033) (w : List (Real1033 × Triple m))
    (S : Leaf4MarkedStep m k Real1033)
    (hμ : S.μ = μ) (hW : S.W = W)
    (align : S.state = state (StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w))
    (H : Fin m → Bool)
    (geMid : ∀ i, H i = true → S.state.t ≤ S.observables.deg i) :
    ProfileCutMatch S (StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w) H H := by
  let x := StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w
  obtain ⟨hD, ht, _⟩ := state_coords_eq_profile align
  have hdegEq (i : Fin m) : x.degree i = S.observables.deg i := by
    change degree μ W i = degree S.μ S.W i
    rw [hμ, hW]
  have hcol0 (i : Fin m) : apexColour S H i = 0 ↔ H i = true := by
    dsimp only [apexColour]
    by_cases hh : H i = true
    · rw [ite_eq_left hh]; exact ⟨fun _ => hh, fun _ => rfl⟩
    · rw [ite_eq_right hh]
      by_cases hm : S.observables.deg i = S.state.m
      · rw [ite_eq_left hm]; exact ⟨nofun, fun h => (hh h).elim⟩
      · rw [ite_eq_right hm]; exact ⟨nofun, fun h => (hh h).elim⟩
  refine ⟨trivial, trivial, trivial, ?_, ?_, ?_⟩
  · intro i _ hi
    rw [hdegEq i, ← ht, ← hD]
    exact ⟨geMid i hi, (S.vertexLaws.degree i).2⟩
  · change fsum (fun i => μ i * ind x H i) =
      fsum (fun i => (if apexColour S H i = 0 then S.μ i else 0) * 1)
    apply fsum_congr; intro i
    rw [hμ]
    dsimp only [ind]
    by_cases hh : H i = true
    · rw [ite_eq_left hh, ite_eq_left ((hcol0 i).mpr hh)]
    · have hne : apexColour S H i ≠ 0 := fun h => hh ((hcol0 i).mp h)
      rw [ite_eq_right hh, ite_eq_right hne]; grind only
  · change fsum (fun i => μ i * degOn x H i) =
      fsum (fun i => (if apexColour S H i = 0 then S.μ i else 0) * S.observables.deg i)
    apply fsum_congr; intro i
    rw [hμ]
    dsimp only [degOn]
    rw [hdegEq i]
    by_cases hh : H i = true
    · rw [ite_eq_left hh, ite_eq_left ((hcol0 i).mpr hh)]
    · have hne : apexColour S H i ≠ 0 := fun h => hh ((hcol0 i).mp h)
      rw [ite_eq_right hh, ite_eq_right hne]; grind only

/-- Exact high field type of `ProfileBridges`. Discharges `ProductTests` from
equal row cost `allCost`, reduces `LocalAnchorPairs` to `NoMiddleCoverPartner`,
and reduces `LocalApexBlocks` to `LocalApexCut` + `ProfileCutMatch`. -/
theorem tinyHigh {x : Profile Real1033} (S : Leaf4MarkedStep n k Real1033)
    (align : S.state = state x) (marks : UpperCutoffAndLowerStripBridge.MarkedData x)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (cuts : ApexTrigger S.state → ∃ H Hx, LocalApexCut S H ∧ ProfileCutMatch S x H Hx)
    (pairs : UncenteredTrigger S.state → NoMiddleCoverPartner S) :
    MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → Numeric.tinyScoreCeiling < x.β →
    x.w < (3/500)*x.s → Tiny3011Bridge x := by
  intro ctx leaf _ _
  have bills : BandBills S.state := align.symm ▸ common_bills marks
  have mix (r : Fin k) (hm : (S.marks r).kind = .mixed) : S.observables.deg (S.marks r).j = S.state.t := by
    have supp := (S.markLaws r).support; rw [hm] at supp
    exact bridges _ supp.2.1
  have ds : 0 < S.state.d ∧ 0 < S.state.s := by
    rw [align]; change 0 < 3/2 - x.β ∧ 0 < x.s
    have enc := Real1033.decimal_enclosure.2
    have lo := leaf.floor
    have upper := ctx.below
    change x.β < Real1033.rootWitness.y₀ at upper
    grind only
  have over : 1 < S.state.D + S.state.t := by
    have pos := OrderedRing.mul_pos ds.1 ds.2
    have ol := bills.overlap
    have ag := bills.interior.signs.1
    have gg : 0 < S.state.g := by
      apply Std.not_le.mp; intro bad
      have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Std.le_of_lt ag) bad; grind only
    dsimp only [State.D, State.t]; grind only
  refine ⟨⟨align ▸ bills, align ▸ wings_of_equal_row_cost S allCost mix over bills.wingTop⟩, ?_, ?_, ?_⟩
  · dsimp only; rw [← align]; intro forced
    exact all_tops_fit S (marked_tops_cheap S sat bridges (fun r _ _ => allCost (S.marks r).i) over forced)
  · intro tr
    obtain ⟨H, Hx, cut, matchX⟩ := cuts (align.symm ▸ tr)
    obtain ⟨mCut, im, ig, deg, mass, degree, ap, lp, ih, il, bot, res, br, angle, edges⟩ :=
      localApexBlocks_of_cut S align cut matchX
    exact enlarged_apex_from_blocks S x (apexColour S H) Hx marks.positive mCut im ig deg mass degree
      leaf.interior.1 ap lp ih il bot res br angle edges
  · dsimp only; intro tr
    have charge := uncentered_from_noMiddleCover S allCost sat bridges over (align.symm ▸ tr)
      (pairs (align.symm ▸ tr))
    rw [align] at charge
    exact charge

/-- Direct `HalfSupport` / `EqualRowCostFaceKKT` producer of `ProfileBridges.tinyHigh`. -/
theorem halfSupport_tinyHigh {m k : Nat} {μ : Fin m → Real1033} {one : fsum μ = 1}
    {W : Kernel m Real1033} {β : Real1033} {w : List (Real1033 × Triple m)}
    (hEq : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
      (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w))
    (hβ : β < EndToEndBridgeV3.realY0) (half : density μ W = 1 / 2)
    (E : HalfSupportLeaf4Extra k μ one W β w hEq) {x : Profile Real1033}
    (align : (halfSupport_to_leaf4MarkedStep hEq hβ half E).state = state x)
    (marks : UpperCutoffAndLowerStripBridge.MarkedData x)
    (sat : ∀ i, (halfSupport_to_leaf4MarkedStep hEq hβ half E).observables.deg i =
      (halfSupport_to_leaf4MarkedStep hEq hβ half E).state.m →
      (halfSupport_to_leaf4MarkedStep hEq hβ half E).observables.price i =
      (halfSupport_to_leaf4MarkedStep hEq hβ half E).state.q)
    (cuts : ApexTrigger (halfSupport_to_leaf4MarkedStep hEq hβ half E).state →
      ∃ H Hx, LocalApexCut (halfSupport_to_leaf4MarkedStep hEq hβ half E) H ∧
        ProfileCutMatch (halfSupport_to_leaf4MarkedStep hEq hβ half E) x H Hx)
    (pairs : UncenteredTrigger (halfSupport_to_leaf4MarkedStep hEq hβ half E).state →
      NoMiddleCoverPartner (halfSupport_to_leaf4MarkedStep hEq hβ half E)) :
    MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → Numeric.tinyScoreCeiling < x.β →
    x.w < (3/500)*x.s → Tiny3011Bridge x := by
  have facts := halfSupport_step_facts hEq hβ half E
  exact tinyHigh (halfSupport_to_leaf4MarkedStep hEq hβ half E) align marks facts.1 facts.2.1
    sat cuts pairs

/-- Canonical `faceBotProfile` specialization of `halfSupport_tinyHigh`:
all 6 profile-cut transfer fields (`ProfileCutMatch`) are discharged unconditionally
by `faceBotProfile_cutMatch`, leaving ONLY `LocalApexCut` and `NoMiddleCoverPartner`. -/
theorem halfSupport_faceBot_tinyHigh {m k : Nat} {μ : Fin m → Real1033} {one : fsum μ = 1}
    {W : Kernel m Real1033} {β : Real1033} {w : List (Real1033 × Triple m)}
    (hEq : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
      (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w))
    (hβ : β < EndToEndBridgeV3.realY0) (half : density μ W = 1 / 2)
    (E : HalfSupportLeaf4Extra k μ one W β w hEq)
    (align : (halfSupport_to_leaf4MarkedStep hEq hβ half E).state =
      state (StepKKTToMasterSelectedBridge.faceBotProfile hEq.nonempty μ one W β w))
    (marks : UpperCutoffAndLowerStripBridge.MarkedData
      (StepKKTToMasterSelectedBridge.faceBotProfile hEq.nonempty μ one W β w))
    (sat : ∀ i, (halfSupport_to_leaf4MarkedStep hEq hβ half E).observables.deg i =
      (halfSupport_to_leaf4MarkedStep hEq hβ half E).state.m →
      (halfSupport_to_leaf4MarkedStep hEq hβ half E).observables.price i =
      (halfSupport_to_leaf4MarkedStep hEq hβ half E).state.q)
    (cuts : ApexTrigger (halfSupport_to_leaf4MarkedStep hEq hβ half E).state →
      ∃ H, LocalApexCut (halfSupport_to_leaf4MarkedStep hEq hβ half E) H)
    (pairs : UncenteredTrigger (halfSupport_to_leaf4MarkedStep hEq hβ half E).state →
      NoMiddleCoverPartner (halfSupport_to_leaf4MarkedStep hEq hβ half E)) :
    MasterContext (StepKKTToMasterSelectedBridge.faceBotProfile hEq.nonempty μ one W β w)
      EndToEndBridgeV3.realY0 →
    Leaf4 (StepKKTToMasterSelectedBridge.faceBotProfile hEq.nonempty μ one W β w) →
    Numeric.tinyScoreCeiling <
      (StepKKTToMasterSelectedBridge.faceBotProfile hEq.nonempty μ one W β w).β →
    (StepKKTToMasterSelectedBridge.faceBotProfile hEq.nonempty μ one W β w).w <
      (3/500)*(StepKKTToMasterSelectedBridge.faceBotProfile hEq.nonempty μ one W β w).s →
    Tiny3011Bridge (StepKKTToMasterSelectedBridge.faceBotProfile hEq.nonempty μ one W β w) :=
  halfSupport_tinyHigh hEq hβ half E align marks sat
    (fun tr => by
      obtain ⟨H, cut⟩ := cuts tr
      exact ⟨H, H, cut, faceBotProfile_cutMatch hEq.nonempty one W β w
        (halfSupport_to_leaf4MarkedStep hEq hβ half E) rfl rfl align H cut.2.1⟩)
    pairs

section Control
open KKTToSection.WitnessLeaf4Step
open MarkedBranch.Example (profile)

private def colour5 (i : Fin 5) : Fin 3 :=
  match i with | 0 | 4 => 0 | 2 => 1 | _ => 2
private def high5 : MarkedBranch.Example.Site → Bool
  | .H | .Z => true | _ => false

set_option maxRecDepth 8192 in
private theorem control_apex : EnlargedApex profile := by
  apply enlarged_apex_from_blocks step3 profile colour5 high5 MarkedBranch.Example.positive
    trivial trivial trivial
  · intro i _; cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨1,by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · unfold HiddenBlockMisses; decide +kernel

set_option maxRecDepth 8192 in
/-- One genuine positive-cell, two-atom section for all four fields,
outside the excluded score interval. The detached `Z` is in the apex:
it is not silently discarded and its row need not be stationary. -/
theorem five_cell_control :
    0 < (state profile).b ∧ 0 < (state profile).Q ∧ profile.w=0 ∧
    0 < step3.μ 4 ∧ profile.β=14638779/10000000 ∧
    EnlargedApex profile ∧ Tiny3011Bridge profile := by
  have hh : high (state profile)=true := by
    simp only [high,show (state profile).β < 3*(state profile).t by decide +kernel,decide_true]
  have bills : BandBills (state profile) := by
    constructor
    · constructor <;> decide +kernel
    all_goals first | decide +kernel | (rw [hh]; decide +kernel)
  have wings : WingPayments (state profile) := by
    apply wingsFromProducts MarkedBranch.Example.graphonTests _ _ MarkedBranch.Example.W _
      MarkedBranch.Example.products ((wing_base_iff _).2 bills.wingTop)
    · intro r; cases r <;> decide +kernel
    · intro r; cases r <;> decide +kernel
    · intro i j
      exact (MarkedBranch.Example.positiveGraphon.2.2.2.1 i.val j.val).2
  have fits : AllTopsFits (state profile) := by
    have t : TopCheap step3.state step3.observables step3.marks true := by
      intro r _; match r with | 0 | 1 => decide +kernel
    have f := all_tops_fit step3 t
    have h : step3.state = state profile := by
      dsimp only [Leaf4MarkedStep.state,state]
      congr 1 <;> decide +kernel
    exact h ▸ f
  refine ⟨by decide +kernel,by decide +kernel,rfl,by decide +kernel,by decide +kernel,
    control_apex,⟨⟨bills,wings⟩,fun _ => fits,fun _ => control_apex,?_⟩⟩
  dsimp only; intro trigger
  exact False.elim ((by decide +kernel : ¬(0<(state profile).w)) trigger.2.1)

end Control

/-- A physical producer of the charge cannot be replaced by the trigger.
This statement has no role in the positive constructions above. -/
theorem trigger_excludes_charge {p : State F} (tr : UncenteredTrigger p) :
    ¬p.w*(p.T*(h0 p+bridge p)+p.Z-p.N) ≤ (p.T*(h0 p+bridge p))*unseen p/p.T := by
  obtain ⟨_,_,tp,_,_,_,_,_,_,margin⟩ := tr
  intro payment
  have b := OrderedRing.mul_le_mul_of_nonneg_right payment (Std.le_of_lt tp)
  have cancel := Field.div_mul_cancel (x := p.T*(h0 p+bridge p)*unseen p) (by grind only : p.T≠0)
  rw [cancel] at b
  dsimp only [anchorGapVal,R0] at margin
  grind only


end Erdos1033.StepKKTToLeaf4TinyBills
