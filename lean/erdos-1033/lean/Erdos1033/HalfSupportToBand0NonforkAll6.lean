import Erdos1033.HalfSupportToBand0Complete

/-! Additive closure of the sixth and final nonfork Band 0 root (`high/smallH`) on top of
`Erdos1033.HalfSupportToBand0Complete` (which already excludes the other five nonfork roots),
exporting unified exclusion of all 6/6 nonfork Band 0 roots (`br.val < 3`) and the resulting
reduction of Band 0 to the six fork roots (`3 ≤ br.val`). -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
noncomputable section
namespace Erdos1033.HalfSupportToBand0NonforkAll6

open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete HalfSupportToBand0Complete
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula MarkedBranch.Remaining
open MainStripBandAssembler AllNineBandsUnifiedStripRefutation
open Leaf4Bands1To8 (middle role)

local notation "R" => Real1033

private def middleBlock (p : State R) (v : Inputs R) : List (Nat × R) :=
  let C := p.m - p.c
  let h0 := topOrdFloor p true
  let H := (p.T * p.a) / p.A
  let ell := p.b / p.q
  let Ealt := (1 + 1 / 2) * p.s + p.d * p.s + p.q * p.g + p.q * p.d - p.A / 2
  [(26, r026 C p.b p.e), (27, r027 p.b C p.e true p.s p.a), (28, r028 p.b C p.e p.Q),
   (29, r029 p.b C p.e p.Q p.α), (30, r030 p.b (v.ah + v.aj - 1) p.e), (31, r031 p.b v.ah p.α p.Q),
   (32, r032 C p.b p.e p.Q v.ah true p.w v.aj), (33, r033 p.Γ v.low),
   (34, r034 v.low p.Γ p.A H p.T p.w p.N p.Z p.q), (35, r035 v.low p.Γ p.A p.D ell v.ah true p.a p.b),
   (36, r036 p.D h0 p.w ell v.ah), (37, r037 ell h0 (p.b / p.A) p.Q), (38, r038 p.F p.Q v.pq),
   (39, r039 p.a p.s p.α p.w p.b p.F v.pq), (40, r040 p.V p.T p.F p.Q v.pq),
   (41, r041 p.V₀ p.k p.q v.low p.A p.T (p.b / p.A) p.Q p.F v.pq),
   (42, r042 p.A p.V p.q p.F p.E p.T p.Q p.w v.pq),
   (43, r043 p.A p.V p.F p.q p.Eall p.T p.s), (44, r044 p.A p.V p.q p.M p.E p.T p.F p.Q p.w),
   (45, r045 p.A p.V p.F p.q p.Eall p.T p.s p.a p.α p.w), (46, r046 p.A p.V p.T p.F p.Q p.q p.E v.pq),
   (47, r047 p.A p.V p.T p.F p.Q p.q v.pq), (48, r048 p.V p.x p.A (p.d * p.s) p.g p.Z),
   (49, r049 p.x p.A (p.d * p.s) p.g p.Z p.V), (50, r050 p.Eall Ealt), (51, r051 Ealt p.Eall)]

private def smallHBlock (p : State R) (v : Inputs R) : List (Nat × R) :=
  [(52, r052 v.low p.Γ p.a p.A p.D p.w p.α p.q), (53, r053 p.T p.Q p.w p.E),
   (54, r054 p.q (momentValue p) p.k v.low p.F p.E p.T p.w v.pq),
   (55, r055 p.A p.V₀ p.q p.M p.E p.k v.low p.T p.b p.Q p.w),
   (56, r056 p.A p.V₀ p.q p.M p.k p.E v.low p.T p.b p.Q v.pq p.w),
   (66, r066 p.α p.b p.Q), (67, r067 p.A (K p) p.T p.a)]

private theorem take51_high_smallH (p : State R) (v : Inputs R) :
    (emitted p .b0 .high .smallH v).take 51 =
      (emitted p .b0 .high .smallH v).take 25 ++ middleBlock p v := rfl

private theorem take58_high_smallH (p : State R) (v : Inputs R) :
    (emitted p .b0 .high .smallH v).take 58 =
      (emitted p .b0 .high .smallH v).take 51 ++ smallHBlock p v := rfl

private theorem high_smallH_prefix58_eq (p : State R) (u : Inputs R) :
    (emitted p .b0 .high .smallH {u with u_pr := p.T}).take 58 =
      (emitted p .b0 .high .smallH u).take 58 := by
  rw [take58_high_smallH, take58_high_smallH, take51_high_smallH, take51_high_smallH,
    HalfSupportToBand0.emitted_take25, HalfSupportToBand0.emitted_take25]
  rfl

private theorem high_smallH_read58 (p : State R) (u : Inputs R) :
    (emitted p .b0 .high .smallH {u with u_pr := p.T})[58]? =
      some (70, r070 p.N p.c p.A p.β (H₀ p) (3 - 2) (p.T * p.b / p.A)) := rfl

private theorem high_smallH_read67 (p : State R) (u : Inputs R) :
    (emitted p .b0 .high .smallH {u with u_pr := p.T})[67]? =
      some (79, r079 p.T p.T) := rfl

private theorem high_smallH_read70 (p : State R) (u : Inputs R) :
    (emitted p .b0 .high .smallH {u with u_pr := p.T})[70]? =
      some (82, r082 p.T p.s ((p.s - p.b) * p.T) (p.q * p.q / (p.A + p.T)) p.A p.q p.w p.Eall) := rfl

private theorem spare_price (p : State R) (qp : 0 < p.q) (cap : p.E ≤ 2 * p.T * p.Q + 3 * p.T * p.w) :
    0 ≤ r082 p.T p.s ((p.s - p.b) * p.T) (p.q * p.q / (p.A + p.T)) p.A p.q p.w p.Eall := by
  have nq := Ne.symm (Std.ne_of_lt qp)
  have qa : p.A + p.T = p.q := by dsimp only [State.A, State.T]; grind only
  have ident : p.q * p.q / p.q = p.q := by
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel nq, Semiring.mul_one]
  have cancel : p.b / p.q * p.q = p.b := Field.div_mul_cancel nq
  have rel : p.E = p.Eall - p.T * (p.b / p.q) := rfl
  have mass : p.q * p.Eall = p.q * p.E + p.T * p.b := calc
    _ = p.q * (p.E + p.T * (p.b / p.q)) := congrArg (p.q * ·) (by grind only)
    _ = p.q * p.E + p.T * (p.b / p.q * p.q) := by grind only
    _ = _ := by rw [cancel]
  have h := OrderedRing.mul_le_mul_of_nonneg_left cap (Std.le_of_lt qp)
  unfold r082; rw [qa, ident, mass]
  clear mass qa ident rel cancel cap nq
  dsimp only [State.A, State.T, State.Q] at h ⊢
  grind only

private theorem spare_box (p : State R) (u : Inputs R)
    (box : Leaf4Band0Emitted.PhysicalBox p u .high 2) :
    Leaf4Band0Emitted.PhysicalBox p {u with u_pr := p.T} .high 2 := by
  intro j iv hit
  by_cases k12 : j = 12
  · subst j
    change some ((0, 88000000) : Int × Int) = some iv at hit
    cases hit
    have qb := box 2 (50000000, 94000000) rfl
    change Int.cast (50000000 : Int) ≤ 100000000 * p.q ∧
      100000000 * p.q ≤ Int.cast (94000000 : Int) at qb
    change Int.cast (0 : Int) ≤ 100000000 * p.T ∧
      100000000 * p.T ≤ Int.cast (88000000 : Int)
    simp only [Ring.intCast_zero] at qb ⊢
    dsimp only [State.T]; grind only
  · have eq : Leaf4Bands1To8.assignment p {u with u_pr := p.T} .high 2 j =
        Leaf4Bands1To8.assignment p u .high 2 j := by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | _ + 13 => rfl
      | 12 => contradiction
    change Int.cast iv.1 ≤ 100000000 * Leaf4Bands1To8.assignment p {u with u_pr := p.T} .high 2 j ∧
      100000000 * Leaf4Bands1To8.assignment p {u with u_pr := p.T} .high 2 j ≤ Int.cast iv.2
    rw [eq]; exact box j iv hit

/-- Band 0 membership (`InBand 0`) immediately supplies the Band 0 slope bounds `Slopes p`. -/
theorem slopes_of_inBand0 {p : State R} (h0 : InBand 0 p.s p.w) :
    HalfSupportToBand0.Slopes p := by
  have h := h0.2
  simp only [ite_true] at h
  change (3 / 500) * p.s ≤ p.w ∧ p.w ≤ (1 / 100) * p.s
  grind only

variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
  (T : EqualRowCostFaceKKT μ one W β A₀ w (1 / 2 - β * totalMarkedMass w))

local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "pr" => price μ w
local notation "m₀" => minDeg k μ W
local notation "D₀" => maxDeg k μ W
local notation "t₀" => (β - m₀ - D₀)
local notation "q₀" => pr (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0
local notation "Sat" => BottomSaturated T

/-- In the sparse high/smallH subsystem the unused mean-rate equality is absent.
Here `u_pr = T` is an alternative witness, not a claim about the measured mean. -/
theorem high_smallH_excluded (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀)
    (wedge : HalfSupportToBand0.Slopes S) (ord : StrictOrder S .high)
    (guard : StrictRole S (blindMass T) (centerMass T) .smallH) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  let rest := forkExtras T a
  let old := observedInputs T a rest
  let v : Inputs R := {old with u_pr := (S).T}
  have box := observed_nonfork_box T leaf sat q wedge a .high 2 (by decide) rest
  apply Band0SparseTransport.highExcluded S v 2
  · exact spare_box S old box
  · have pre := emitted_through69 T leaf sat q wedge a .high ord .smallH guard rest
    have same : (emitted S .b0 .high .smallH v).take 58 =
        (emitted S .b0 .high .smallH old).take 58 := high_smallH_prefix58_eq S old
    refine ⟨by change ∀ z ∈ (emitted S .b0 .high .smallH v).take 58, _; rw [same]; exact pre, ?_⟩
    intro i hi z hz
    change (emitted S .b0 .high .smallH v)[i]? = some z at hz
    change i ∈ [58, 67, 70] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [high_smallH_read58 S old] at hz; cases hz
      exact Band0WindowGeometry.high_window T leaf sat q wedge ord guard.1
    · rw [high_smallH_read67 S old] at hz; cases hz
      change 0 ≤ (S).T - (S).T; grind only
    · rw [high_smallH_read70 S old] at hz; cases hz
      have c := cheap_excess (finiteGraphonTests T leaf sat a.top) (finitePairPrices T a.h)
        (finiteTopCheap T leaf sat a.top true (fun _ => guard.1))
      change 0 ≤ 2 * (S).T * (S).Q + 3 * (S).T * (S).w - (S).E at c
      exact spare_price S (by change 0 < q₀; grind only) (by grind only)

/-- Every one of the six physically selected nonfork Band 0 roots (`low`/`high` ×
`noncheap`/`noforkcheap`/`smallH`, i.e. `br.val < 3`) is impossible. -/
theorem nonfork_excluded (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀)
    (wedge : HalfSupportToBand0.Slopes S)
    (h : HalfIdx) (br : BranchIdx) (nonfork : br.val < 3)
    (ord : StrictOrder S (middle h))
    (guard : StrictRole S (blindMass T) (centerMass T) (role br)) : False := by
  match br with
  | 0 => exact noncheap_excluded T leaf sat q wedge h ord guard
  | 1 =>
    cases h with
    | high => exact high_noforkcheap_excluded T leaf sat q wedge ord guard
    | low => exact low_noforkcheap_excluded T leaf sat q wedge ord guard
  | 2 =>
    cases h with
    | high => exact high_smallH_excluded T leaf sat q wedge ord guard
    | low => exact low_smallH_excluded T leaf sat q wedge ord guard
  | 3 | 4 | 5 => contradiction

/-- Equivalent formulation of `nonfork_excluded` indexed directly by `MiddleOrder` and
nonfork `MainRole` (`fork r = false`). -/
theorem nonfork_mainRole_excluded (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀)
    (wedge : HalfSupportToBand0.Slopes S)
    (o : MiddleOrder) (r : MainRole) (nonfork : fork r = false)
    (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) : False := by
  cases o with
  | low =>
    cases r with
    | noncheap => exact nonfork_excluded T leaf sat q wedge .low 0 (by decide) ord guard
    | noforkcheap => exact nonfork_excluded T leaf sat q wedge .low 1 (by decide) ord guard
    | smallH => exact nonfork_excluded T leaf sat q wedge .low 2 (by decide) ord guard
    | once | empty | center => contradiction
  | high =>
    cases r with
    | noncheap => exact nonfork_excluded T leaf sat q wedge .high 0 (by decide) ord guard
    | noforkcheap => exact nonfork_excluded T leaf sat q wedge .high 1 (by decide) ord guard
    | smallH => exact nonfork_excluded T leaf sat q wedge .high 2 (by decide) ord guard
    | once | empty | center => contradiction

/-- Combining `finiteMeasuredDispatch` with `nonfork_excluded`, any finite Band 0 face
satisfying the physical Leaf 4 hypotheses must land in one of the six fork branches
(`3 ≤ br.val`). -/
theorem band0_forces_fork (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀)
    (wedge : HalfSupportToBand0.Slopes S) :
    ∃ (h : HalfIdx) (br : BranchIdx), 3 ≤ br.val ∧
      StrictOrder S (middle h) ∧
      StrictRole S (blindMass T) (centerMass T) (role br) := by
  obtain ⟨o, r, ord, guard, _, _, _⟩ := finiteMeasuredDispatch T leaf sat
  have hOf : ∃ h : HalfIdx, middle h = o := by
    cases o with
    | low => exact ⟨.low, rfl⟩
    | high => exact ⟨.high, rfl⟩
  have bOf : ∃ br : BranchIdx, role br = r := by
    cases r with
    | noncheap => exact ⟨0, rfl⟩
    | noforkcheap => exact ⟨1, rfl⟩
    | smallH => exact ⟨2, rfl⟩
    | empty => exact ⟨3, rfl⟩
    | once => exact ⟨4, rfl⟩
    | center => exact ⟨5, rfl⟩
  obtain ⟨h, rfl⟩ := hOf
  obtain ⟨br, rfl⟩ := bOf
  by_cases nf : br.val < 3
  · exact (nonfork_excluded T leaf sat q wedge h br nf ord guard).elim
  · exact ⟨h, br, by omega, ord, guard⟩

/-- Direct handoff to full Band 0 refutation: once all six fork roots (`3 ≤ br.val`) are
excluded, every Band 0 finite face satisfying `Leaf`, `BottomSaturated`, `1/2 < q₀`,
and `Slopes S` yields `False`. -/
theorem band0_refuted_of_fork_excluded (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀)
    (wedge : HalfSupportToBand0.Slopes S)
    (hFork : ∀ (h : HalfIdx) (br : BranchIdx), 3 ≤ br.val →
      StrictOrder S (middle h) →
      StrictRole S (blindMass T) (centerMass T) (role br) → False) : False := by
  obtain ⟨h, br, hge, ord, guard⟩ := band0_forces_fork T leaf sat q wedge
  exact hFork h br hge ord guard

/-- Direct handoff to full Band 0 refutation indexed by `MiddleOrder` and `MainRole`
with `fork r = true`. -/
theorem band0_refuted_of_fork_mainRole_excluded (leaf : Leaf) (sat : Sat) (q : 1 / 2 < q₀)
    (wedge : HalfSupportToBand0.Slopes S)
    (hFork : ∀ (o : MiddleOrder) (r : MainRole), fork r = true →
      StrictOrder S o →
      StrictRole S (blindMass T) (centerMass T) r → False) : False := by
  obtain ⟨o, r, ord, guard, _, _, _⟩ := finiteMeasuredDispatch T leaf sat
  cases hr : fork r with
  | false => exact nonfork_mainRole_excluded T leaf sat q wedge o r hr ord guard
  | true => exact hFork o r hr ord guard

end Erdos1033.HalfSupportToBand0NonforkAll6
