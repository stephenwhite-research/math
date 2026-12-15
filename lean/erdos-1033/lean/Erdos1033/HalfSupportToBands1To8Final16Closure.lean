import Erdos1033.HalfSupportToBands1To8All96Closure
import Erdos1033.HalfSupportToBands1To8ExtraAndR126R127
import Erdos1033.HalfSupportToBands1To8MidRows088To140
import Erdos1033.HalfSupportToBands1To8ForkRows107To140

/-! The last 16 upper-band roots use the same physical fork table in both orders. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

noncomputable section
namespace Erdos1033.HalfSupportToBands1To8Final16Closure

open Lean.Grind FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open HalfSupportToBands1To8Closure
open MarkedBranch.Formula MarkedBranch.Remaining
open Leaf4RawBills MarkedToLP MarkedBranch MainStripBandAssembler AllNineBandsUnifiedStripRefutation Leaf4Bands1To8
open HalfSupportToBands1To8MidRows088To140 (midSlice emittedMidRows)
open HalfSupportToBands1To8ForkRows107To140 (emittedForkRows)
open HalfSupportToBands1To8TailRows143To170 (tailSlice emittedTailRows)
open HalfSupportToBands1To8All96Closure (Covered)

local notation "R" => Real1033

/-- Exact 67 shared remainder occurrences on every Band 1–8 fork role
(`empty`, `once`, or `center`), in both `low` and `high` orders. -/
def sharedForkRemainder (ls : List (Nat × R)) (r : MainRole) : List (Nat × R) :=
  let first := if r = .center then 88 else 85
  let tail := if r = .center then 132 else 125
  (ls.drop 63).take 1 ++
  (ls.drop 75).take 10 ++
  (ls.drop (first + 6)).take 14 ++
  (ls.drop (first + 21)).take 2 ++
  (ls.drop (first + 24)).take 4 ++
  (ls.drop (first + 32)).take 1 ++
  (ls.drop (first + 37)).take 3 ++
  (ls.drop tail).take 27 ++
  (ls.drop (tail + 37)).take 5
/-- Tabulation lets the kernel compare row positions without expanding the physical values. -/
private theorem tabulate {X : Type} (ls : List X) {n : Nat} (h : ls.length = n) :
    ∃ f : Fin n → X, ls = List.ofFn f := by
  subst n
  exact ⟨fun i => ls[i.val], List.ofFn_getElem.symm⟩

private theorem sharedListLayout (rows : List (Nat × R)) (r : MainRole) (fr : fork r = true)
    (len : rows.length = if r = .center then 181 else 170) :
    sharedForkRemainder rows r = (midSlice rows r).take 11 ++ HalfSupportToBands1To8ForkRows107To140.forkSlice rows r ++ tailSlice rows r := by
  obtain ⟨f, rfl⟩ := tabulate rows len
  cases r <;> first | contradiction | rfl

/-- This is an equality of the original ordered pairs, not just of their row numbers.
The first 11 signs are R076 and R088–097; the other two blocks have 24 and 32 entries. -/
theorem sharedLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r = true) :
    let rows := emitted p (physicalBand b) o r v
    sharedForkRemainder rows r = (midSlice rows r).take 11 ++ HalfSupportToBands1To8ForkRows107To140.forkSlice rows r ++ tailSlice rows r := by
  apply sharedListLayout _ r fr
  rw [sameEmitted]
  cases r <;> cases o <;> first | contradiction | rfl

variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)}
variable (T : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0
local notation "q₀" => price μ w (botAnchor k μ W)

/-- The 67 signs hold for every single supplied minimizing pair on the same physical face. -/
theorem sharedRows (leaf : Leaf) (sat : BottomSaturated T) (a : ProbePair T) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r = true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z ∈ sharedForkRemainder (emitted S (physicalBand b) o r (physicalInputs T a)) r, 0 ≤ z.2 := by
  intro z hz
  rw [sharedLayout _ _ _ _ _ fr] at hz
  rcases List.mem_append.mp hz with left | tail
  · rcases List.mem_append.mp left with mid | forkRow
    · exact emittedMidRows T leaf sat a b o r fr ord guard z (List.mem_of_mem_take mid)
    · exact emittedForkRows T leaf sat a b o r fr ord guard z forkRow
  · exact emittedTailRows T leaf sat a b o r fr ord guard z tail

private theorem emitted_fork_length (p : State R) (v : Inputs R) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r = true) :
    (emitted p (physicalBand b) o r v).length = if r = .center then 181 else 170 := by
  rw [sameEmitted]; cases r <;> cases o <;> first | contradiction | rfl

private theorem emitted_fork_61_62 (p : State R) (v : Inputs R) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r = true) :
    ((emitted p (physicalBand b) o r v).drop 61).take 2 =
      [(74, r074 (p.b * (p.a + hits r o * p.w - p.F) - p.a * (p.α - p.Q))),
       (75, r075 p.b p.Q v.adj)] := by
  rw [sameEmitted]; cases r <;> cases o <;> first | contradiction | rfl

private theorem emitted_fork_64_65 (p : State R) (v : Inputs R) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r = true) :
    ((emitted p (physicalBand b) o r v).drop 64).take 2 =
      let j := p.b * (p.a + hits r o * p.w - p.F) - p.a * (p.α - p.Q)
      [(77, r077 j v.adj p.w p.Q v.pq), (78, r078 p.a p.Q j v.pq v.adj p.w)] := by
  rw [sameEmitted]; cases r <;> cases o <;> first | contradiction | rfl

private theorem drop_split {α : Type} (ls : List α) (a d : Nat) :
    ls.drop a = (ls.drop a).take d ++ ls.drop (a + d) := by
  rw [← List.drop_drop, List.take_append_drop]

private theorem mem_drop_split {α : Type} {ls : List α} {a d : Nat} {z : α}
    (hz : z ∈ ls.drop a) : z ∈ (ls.drop a).take d ∨ z ∈ ls.drop (a + d) := by
  rw [drop_split ls a d] at hz; exact List.mem_append.mp hz

private theorem mem_drop_take_one {α : Type} {ls : List α} {i : Nat} {z : α}
    (hz : z ∈ (ls.drop i).take 1) : ls[i]? = some z := by
  cases h : ls.drop i with
  | nil => rw [h] at hz; simp at hz
  | cons x xs =>
    rw [h] at hz; simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hz
    subst hz
    have eq : (ls.drop i)[0]? = some z := by rw [h]; rfl
    simpa only [List.getElem?_drop, Nat.add_zero] using eq

/-- Partition the whole emitted list before inspecting any sign. Center inserts three
rows before R101, four at the bridge, and four at the end; the other fork roles do not. -/
private theorem mem_fork_partition {ls : List (Nat × R)} {r : MainRole}
    (len : ls.length = if r = .center then 181 else 170)
    {z : Nat × R} (hz : z ∈ ls) :
    let first := if r = .center then 88 else 85
    let recOff := if r = .center then 14 else 10
    z ∈ ls.take 57 ∨
    z ∈ (ls.drop 57).take 4 ∨
    z ∈ (ls.drop 61).take 2 ∨
    z ∈ (ls.drop 64).take 2 ∨
    z ∈ (ls.drop 66).take 4 ∨
    z ∈ forkSlice ls r ∨
    z ∈ (ls.drop first).take 6 ∨
    ls[first + 20]? = some z ∨
    z ∈ (ls.drop (ls.length - recOff)).take 2 ∨
    (r = .center ∧ (z ∈ (ls.drop 85).take 3 ∨ z ∈ (ls.drop 128).take 4 ∨ z ∈ ls.drop (ls.length - 4))) ∨
    z ∈ sharedForkRemainder ls r := by
  dsimp only
  have s0 : z ∈ ls.take 57 ∨ z ∈ ls.drop 57 := by
    rw [← List.take_append_drop 57 ls] at hz; exact List.mem_append.mp hz
  rcases s0 with h | h; · exact .inl h
  rcases mem_drop_split (d := 4) h with h | h; · exact .inr (.inl h)
  rcases mem_drop_split (d := 2) h with h | h; · exact .inr (.inr (.inl h))
  rcases mem_drop_split (d := 1) h with h | h
  · right; right; right; right; right; right; right; right; right; right
    unfold sharedForkRemainder; simp only [List.mem_append]; left; left; left; left; left; left; left; left; exact h
  rcases mem_drop_split (d := 2) h with h | h; · exact .inr (.inr (.inr (.inl h)))
  rcases mem_drop_split (d := 4) h with h | h; · exact .inr (.inr (.inr (.inr (.inl h))))
  rcases mem_drop_split (d := 5) h with h | h
  · right; right; right; right; right; left
    unfold forkSlice; simp only [List.mem_append]; left; left; left; exact h
  rcases mem_drop_split (d := 10) h with h | h
  · right; right; right; right; right; right; right; right; right; right
    unfold sharedForkRemainder; simp only [List.mem_append]; left; left; left; left; left; left; left; right; exact h
  by_cases hc : r = .center
  · subst hc
    simp only [ite_true] at len ⊢
    rcases mem_drop_split (d := 3) h with h | h
    · right; right; right; right; right; right; right; right; right; left; exact ⟨trivial, .inl h⟩
    rcases mem_drop_split (d := 6) h with h | h
    · right; right; right; right; right; right; left; exact h
    rcases mem_drop_split (d := 14) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [ite_true, List.mem_append]
      left; left; left; left; left; left; right; exact h
    rcases mem_drop_split (d := 1) h with h | h
    · right; right; right; right; right; right; right; left; exact mem_drop_take_one h
    rcases mem_drop_split (d := 2) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [ite_true, List.mem_append]
      left; left; left; left; left; right; exact h
    rcases mem_drop_split (d := 1) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [ite_true, List.mem_append]; left; left; right; exact h
    rcases mem_drop_split (d := 4) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [ite_true, List.mem_append]
      left; left; left; left; right; exact h
    rcases mem_drop_split (d := 4) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [ite_true, List.mem_append]; left; right; left; exact h
    rcases mem_drop_split (d := 1) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [ite_true, List.mem_append]
      left; left; left; right; exact h
    rcases mem_drop_split (d := 4) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [ite_true, List.mem_append]; left; right; right; exact h
    rcases mem_drop_split (d := 3) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [ite_true, List.mem_append]
      left; left; right; exact h
    rcases mem_drop_split (d := 4) h with h | h
    · right; right; right; right; right; right; right; right; right; left; exact ⟨trivial, .inr (.inl h)⟩
    rcases mem_drop_split (d := 27) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [ite_true, List.mem_append]
      left; right; exact h
    rcases mem_drop_split (d := 8) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [ite_true, len, List.mem_append]; right; left; exact h
    rcases mem_drop_split (d := 2) h with h | h
    · right; right; right; right; right; right; right; right; left; rw [len]; exact h
    rcases mem_drop_split (d := 5) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [ite_true, List.mem_append]; right; exact h
    rcases mem_drop_split (d := 3) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [ite_true, len, List.mem_append]; right; right; exact h
    · right; right; right; right; right; right; right; right; right; left; rw [len]; exact ⟨trivial, .inr (.inr h)⟩
  · simp only [hc, ite_false] at len ⊢
    rcases mem_drop_split (d := 6) h with h | h
    · right; right; right; right; right; right; left; exact h
    rcases mem_drop_split (d := 14) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [hc, ite_false, List.mem_append]
      left; left; left; left; left; left; right; exact h
    rcases mem_drop_split (d := 1) h with h | h
    · right; right; right; right; right; right; right; left; exact mem_drop_take_one h
    rcases mem_drop_split (d := 2) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [hc, ite_false, List.mem_append]
      left; left; left; left; left; right; exact h
    rcases mem_drop_split (d := 1) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [hc, ite_false, List.mem_append]; left; left; right; exact h
    rcases mem_drop_split (d := 4) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [hc, ite_false, List.mem_append]
      left; left; left; left; right; exact h
    rcases mem_drop_split (d := 4) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [hc, ite_false, List.mem_append]; left; right; left; exact h
    rcases mem_drop_split (d := 1) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [hc, ite_false, List.mem_append]
      left; left; left; right; exact h
    rcases mem_drop_split (d := 4) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [hc, ite_false, List.mem_append]; left; right; right; exact h
    rcases mem_drop_split (d := 3) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [hc, ite_false, List.mem_append]
      left; left; right; exact h
    rcases mem_drop_split (d := 27) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [hc, ite_false, List.mem_append]
      left; right; exact h
    rcases mem_drop_split (d := 8) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [hc, ite_false, len, List.mem_append]; right; left; exact h
    rcases mem_drop_split (d := 2) h with h | h
    · right; right; right; right; right; right; right; right; left; rw [len]; exact h
    rcases mem_drop_split (d := 5) h with h | h
    · right; right; right; right; right; right; right; right; right; right
      unfold sharedForkRemainder; simp only [hc, ite_false, List.mem_append]; right; exact h
    rcases mem_drop_split (d := 3) h with h | h
    · right; right; right; right; right; left
      unfold forkSlice; simp only [hc, ite_false, len, List.mem_append]; right; right; exact h
    · rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h

/-- A fork proof uses the role-specific rows only in the role in which they occur. -/
theorem allForkRowsOfExtras (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2 < q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (o : MiddleOrder) (r : MainRole) (fr : fork r = true)
    (ord : StrictOrder S o) (guard : StrictRole S (blindMass T) (centerMass T) r)
    (onceRows : r = .once →
      ∀ z ∈ ((emitted S (physicalBand b) o r (physicalInputs T a)).drop 64).take 2, 0 ≤ z.2)
    (centerRows : r = .center →
      let rows := emitted S (physicalBand b) o r (physicalInputs T a)
      ∀ z, z ∈ (rows.drop 85).take 3 ∨ z ∈ (rows.drop 128).take 4 ∨ z ∈ rows.drop (rows.length-4) → 0 ≤ z.2) :
    ∀ z ∈ emitted S (physicalBand b) o r (physicalInputs T a), 0 ≤ z.2 := by
  let v := physicalInputs T a
  have bw : beforeWindow r = 57 := by cases r <;> first | contradiction | rfl
  have ch : cheap r = true := by cases r <;> first | contradiction | rfl
  have off : offset101 r = if r = .center then 88 else 85 := by cases r <;> first | contradiction | rfl
  have pre := emitted_before_window T leaf sat q b band a o ord r guard (forkExtras T a)
  have win := emittedWindowRows T leaf sat q b band a o r ord guard
  have pri := emittedCheapPrices T leaf sat q a b o r ch guard
  have fbk := emittedForkBills T leaf sat q a b o r fr ord guard
  obtain ⟨prb, c121, h121, nn121⟩ := emitted_probe_block T leaf sat q a b o r (forkExtras T a) fr ord guard
  have hrec := emitted_reciprocal T leaf sat q a b o r fr ord guard
  intro z hz
  rcases mem_fork_partition (emitted_fork_length S v b o r fr) hz with
    h | h | h | h | h | h | h | h | h | ⟨rc, h⟩ | h
  · rw [← bw] at h; exact pre z h
  · rw [← bw] at h; exact win z h
  · rw [emitted_fork_61_62 S v b o r fr] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with hh | hh <;> rw [hh]
    · exact physicalMixedRow T leaf sat q o r ord guard
    · exact (scalarRows T leaf sat q a).1
  · by_cases isOnce : r = .once
    · exact onceRows isOnce z h
    · have wide : (2 : R) ≤ hits r o := by cases o <;> simp [hits, isOnce] <;> grind only
      rw [emitted_fork_64_65 S v b o r fr] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨h77,h78⟩ := physicalSpreadRows T leaf sat q a o r wide ord guard
      rcases h with hh | hh <;> rw [hh] <;> first | exact h77 | exact h78
  · rw [show (66 : Nat) = beforeWindow r + 9 by rw [bw]] at h; exact pri z h
  · exact fbk z h
  · rw [← off] at h; exact prb z h
  · rw [← off] at h
    have e : some z = some (121,c121) := h.symm.trans h121
    cases Option.some.inj e
    exact nn121
  · exact hrec z h
  · exact centerRows rc z h
  · exact sharedRows T leaf sat a b o r fr ord guard z h

/-- Every row uses the same original variables and the same minimizing pair. -/
theorem allForkRows (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2 < q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (o : MiddleOrder) (r : MainRole) (fr : fork r = true)
    (ord : StrictOrder S o) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z ∈ emitted S (physicalBand b) o r (physicalInputs T a), 0 ≤ z.2 := by
  apply allForkRowsOfExtras T leaf sat q b band a o r fr ord guard
  · intro eq; subst r
    exact HalfSupportToBands1To8ExtraAndR126R127.emittedOnceSpread T leaf sat a b o guard
  · intro eq; subst r
    dsimp only
    intro z hz
    rcases hz with h | h | h
    · exact HalfSupportToBands1To8ExtraAndR126R127.emittedCenterOneCap T leaf sat q a b o guard z h
    · exact HalfSupportToBands1To8ExtraAndR126R127.emittedCenterBridgeRows T leaf sat q a b o ord guard z h
    · exact HalfSupportToBands1To8ExtraAndR126R127.emittedCenterBooking T leaf sat a b o ord z h

/-- Every native root is excluded: covered roots reuse the earlier result, and every
remaining root is a fork, using its own order, guard, band, and physical assignment. -/
theorem allRootsExcluded (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2 < q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (h : HalfIdx) (br : BranchIdx) (ord : StrictOrder S (middle h))
    (guard : StrictRole S (blindMass T) (centerMass T) (role br)) : False := by
  by_cases cov : Covered b h br
  · exact HalfSupportToBands1To8All96Closure.excluded T leaf sat q b band h br cov ord guard
  · have fr : fork (role br) = true := by
      match br with
      | 0 | 1 | 2 => exfalso; exact cov (.inl (.inl (by decide)))
      | 3 | 4 | 5 => rfl
    obtain ⟨a⟩ := probes_exist T leaf
    exact Leaf4Bands1To8.Closure.excluded S (physicalInputs T a) b h br
      (primitiveBox_all96 T leaf sat q b band a h br ord guard)
      (allForkRows T leaf sat q b band a (middle h) (role br) fr ord guard)

/-- The complement of the old 80 roots: once in physical Band 1, and center in low
Bands 1–6 or any high band. Band indices in this equivalence are zero based. -/
theorem finalRootsExact : ∀ (b : Fin 8) (h : HalfIdx) (br : BranchIdx),
    ¬ Covered b h br ↔
      (br = 4 ∧ b.val = 0) ∨ (br = 5 ∧ ((h = .low ∧ b.val < 6) ∨ h = .high)) := by
  intro b h br
  cases h <;> revert b br <;> decide +kernel

/-- Count native band/order/role triples once, not the overlapping row blocks. -/
theorem finalRootsCount :
    let roots := (List.finRange 8).flatMap fun b =>
      [HalfIdx.low,HalfIdx.high].flatMap fun h => (List.finRange 6).map fun br => (b,h,br)
    roots.length = 96 ∧
      (roots.filter fun (b,h,br) => !decide (Covered b h br)).length = 16 := by
  decide +kernel

/-- The master assembly's upper-band component needs no remaining-root assumption. -/
theorem hBands1To8 : EndToEndMasterAssembly.Bands1To8Residual := by
  apply HalfSupportToBands1To8All96Closure.bands1To8Residual_of_remaining
  intro F uniq lex _ top b _ band _ q h br _ ord guard
  exact allRootsExcluded F.equalRowCost top
    (HalfSupportToBands1To8Closure.selectedBottomSat F uniq lex top) q b band h br ord guard

end Erdos1033.HalfSupportToBands1To8Final16Closure
