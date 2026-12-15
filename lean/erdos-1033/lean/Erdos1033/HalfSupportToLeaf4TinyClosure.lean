import Erdos1033.HalfSupportToMasterProfileGlue
import Erdos1033.HalfSupportToMarkedInputsBridge
import Erdos1033.StepKKTToLeaf4TinyBills
import Erdos1033.SupportIndexedMarkLawsAndMoments
import Erdos1033.QHalfExclusion

/-!
# Zero-Residual Closure of `ProfileBridges.tinyWings` and `ProfileBridges.tinyHigh`

Discharges BOTH strict tiny-mass fields (`tinyWings` and `tinyHigh`) of
` MasterProfileToContradiction.ProfileBridges` and
` HalfSupportToMasterProfileGlue.HalfSupportNonMarkedBridges` directly from
`F : HalfSupportFace` and `hm : HalfSupportLeaf4MarkedResidual F` (already
present in ` HalfSupportClosureInputs.leaf4Marked`) with ZERO additional
assumptions:

1. Constructs `S : Leaf4MarkedStep F.m (posSuppList F.w).length Real1033`
   directly from `F`, `ctx : MasterContext F.profile realY0`,
   `leaf : Leaf4 F.profile`, and `bottomSat`, avoiding any multi-top or
   multi-bottom tie-breaking obstruction, with exact `S.state = state F.profile`.
2. Proves `1 / 2 < S.state.q` (hence `0 < S.state.T`) unconditionally on the
   strict high tiny regime via `QHalf.halfExcluded` without requiring `Selected`.
3. Discharges `NoMiddleCoverPartner S` from `UncenteredTrigger S.state` via
   `StepKKTToLeaf4TinyBills.noMiddleCoverPartner_of_global` and the neutral
   `(D, t)` pair-miss law (`unused_neutral_pair`).
4. Discharges `LocalApexCut S (fun i => decide (S.state.t < S.observables.deg i))`
   from `ApexTrigger S.state` via `StepKKTToLeaf4TinyBills.localApexCut_of_strict_q`
   and `NonStripWingCoverAndDispatch.hiddenEdge_quadratic`, plus
   `ProfileCutMatch` via `StepKKTToLeaf4TinyBills.faceBotProfile_cutMatch`.
5. Wires directly into `StepKKTToLeaf4TinyBills.tinyWings` and
   `StepKKTToLeaf4TinyBills.tinyHigh`, and verifies definitional (`rfl`) type
   equality against ` ProfileBridges.tinyWings`/`.tinyHigh` and
   ` HalfSupportNonMarkedBridges.tinyWings`/`.tinyHigh`.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

noncomputable section

namespace Erdos1033.HalfSupportToLeaf4TinyClosure

open Lean.Grind Classical
open FiniteGraphToStarLaws
open ExtremalKKT
open StepGraphonMaximizationToKKT
open UnconditionalAdmissibleKKT
open SimplexMassMaximizerRowCost
open HalfDensityMaximizerBridge
open SupportIndexedMarkLawsAndMoments
open EndToEndBridgeV3 (realY0)
open MasterGlue
open Leaf4RawBills
open MarkedToLP
open NonStrip NonStripPart2 NonStripPart3 NonStripWingCoverAndDispatch
open KKTToSection
open StepKKTToLeaf4TinyBills
open HalfSupportToMasterProfileGlue
open HalfSupportToMarkedInputsBridge

local notation "R" => Real1033

/-!
================================================================================
SECTION 1: GENERIC ORDERED-FIELD, `posSuppList`, AND SLOT-SORTING HELPERS
================================================================================
-/

section Helpers

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

private theorem divLe {a b c : F} (cp : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have eq := Field.div_mul_cancel (x := a) (by grind only : c ≠ 0)
  apply Std.not_lt.mp; intro opp
  have := OrderedRing.mul_lt_mul_of_pos_right opp cp; grind only

private theorem leDiv {a b c : F} (cp : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have eq := Field.div_mul_cancel (x := b) (by grind only : c ≠ 0)
  apply Std.not_lt.mp; intro opp
  have := OrderedRing.mul_lt_mul_of_pos_right opp cp; grind only

private theorem cancelPos {c a b : F} (cp : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  apply Std.not_lt.mp; intro opp
  exact (Std.not_lt_of_ge h) (OrderedRing.mul_lt_mul_of_pos_left opp cp)

private theorem cancelPosLt {c a b : F} (cp : 0 < c) (h : c * a < c * b) : a < b := by
  apply Std.not_le.mp; intro opp
  exact (Std.not_le_of_gt h) (OrderedRing.mul_le_mul_of_nonneg_left opp (Std.le_of_lt cp))

private theorem div_mul_cancel_pos (a : F) {c : F} (cp : 0 < c) : a / c * c = a :=
  Field.div_mul_cancel (by grind only : c ≠ 0)

private theorem mul_div_cancel_pos (a : F) {c : F} (cp : 0 < c) : c * (a / c) = a := by
  have := div_mul_cancel_pos a cp; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem foldr_map_sum {α β : Type} (l : List α) (e : α → β) (g : β → F) :
    (l.map e).foldr (fun x acc => g x + acc) 0 = l.foldr (fun a acc => g (e a) + acc) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.foldr_cons, ih]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem foldr_nodup_eq_fsum {n : Nat} (l : List (Fin n)) (hl : l.Nodup) (g : Fin n → F) :
    l.foldr (fun i acc => g i + acc) 0 = fsum (fun j => if j ∈ l then g j else 0) := by
  induction l with
  | nil =>
    change 0 = fsum (fun _ => (0 : F))
    rw [fsum_const]; grind only
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2]
    have hsplit : (fun j : Fin n => if j ∈ a :: as then g j else 0) =
        fun j => (if a = j then g a else 0) + (if j ∈ as then g j else 0) := by
      funext j
      by_cases h1 : a = j
      · subst h1; simp only [List.mem_cons, true_or, ite_true, hl.1, ite_false]; grind only
      · have hne : j ≠ a := fun h => h1 h.symm
        simp only [List.mem_cons, hne, false_or, h1, ite_false]; grind only
    rw [hsplit, fsum_add, fsum_indicator]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem fsum_eq_foldr {n : Nat} (g : Fin n → F) :
    fsum g = (List.finRange n).foldr (fun i acc => g i + acc) 0 := by
  rw [foldr_nodup_eq_fsum (List.finRange n) (List.nodup_finRange n) g]
  exact fsum_congr fun j => by simp only [List.mem_finRange, ite_true]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem fsum_fin_getElem_eq_foldr {α : Type} (xs : List α) (g : α → F) :
    fsum (fun r : Fin xs.length => g (xs[r])) = xs.foldr (fun x acc => g x + acc) 0 := by
  rw [fsum_eq_foldr]
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change (List.finRange (as.length + 1)).foldr (fun i acc => g ((a :: as)[i]) + acc) 0 =
      g a + as.foldr (fun x acc => g x + acc) 0
    rw [List.finRange_succ, List.foldr_cons, foldr_map_sum]
    exact congrArg (g a + ·) ih

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem fin3_sum (x : Fin 3) (v : F) :
    (if x = 0 then v else 0) + (if x = 1 then v else 0) + (if x = 2 then v else 0) = v := by
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
    rcases x with ⟨k, hk⟩
    match k with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | 2 => exact .inr (.inr rfl)
    | _ + 3 => omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rcases hx with rfl | rfl | rfl
  · simp only [ite_true, h01, h02, ite_false]; grind only
  · simp only [ite_true, h10, h12, ite_false]; grind only
  · simp only [ite_true, h20, h21, ite_false]; grind only

private theorem mean_posSuppList_eq_posSuppIntegral {m : Nat} (w : List (R × Triple m))
    (f : PosSupp w → R) :
    mean (fun r : Fin (posSuppList w).length => weightAt w ((posSuppList w)[r]).1)
      (fun r => f ((posSuppList w)[r])) = posSuppIntegral w f := by
  unfold mean
  rw [fsum_fin_getElem_eq_foldr (posSuppList w) (fun t => weightAt w t.1 * f t)]
  exact (posSuppIntegral_eq_list_sum w f).symm

private theorem fsum_posSuppList_eq_totalMarkedMass {m : Nat} {w : List (R × Triple m)}
    (hnn : ∀ t, 0 ≤ weightAt w t) :
    fsum (fun r : Fin (posSuppList w).length => weightAt w ((posSuppList w)[r]).1) =
      totalMarkedMass w := by
  have h1 : fsum (fun r : Fin (posSuppList w).length => weightAt w ((posSuppList w)[r]).1) =
      mean (fun r : Fin (posSuppList w).length => weightAt w ((posSuppList w)[r]).1)
        (fun r => (fun _ : PosSupp w => (1 : R)) ((posSuppList w)[r])) := by
    unfold mean
    exact fsum_congr fun _ => by grind only
  rw [h1, mean_posSuppList_eq_posSuppIntegral w (fun _ => (1 : R)),
    (posSuppIntegral_lift hnn (fun _ => (1 : R))).2]
  rfl

/-- Degree-sorted permutation of a triple `t` into a `Mark (Fin m)` with
`dg l ≤ dg j ≤ dg i`. -/
private def sortTriple {m : Nat} (dg : Fin m → R) (q : Kind) (t : Triple m) : Mark (Fin m) :=
  let (a, b, c) := t
  if dg a ≥ dg b ∧ dg a ≥ dg c then
    if dg b ≥ dg c then ⟨q, a, b, c⟩ else ⟨q, a, c, b⟩
  else if dg b ≥ dg a ∧ dg b ≥ dg c then
    if dg a ≥ dg c then ⟨q, b, a, c⟩ else ⟨q, b, c, a⟩
  else
    if dg a ≥ dg b then ⟨q, c, a, b⟩ else ⟨q, c, b, a⟩

private theorem occupied_of_slotPerm {m : Nat} {W : Kernel m R} (sym : Symmetric W)
    {t : Triple m} {z : Mark (Fin m)} (hp : IsSlotPerm t z) (hocc : Occupied W t) :
    Occupied W (z.i, z.j, z.l) := by
  have he := IsSlotPerm.occupied_edges sym hp hocc
  exact ⟨he.1, he.2.2, sym z.l z.i ▸ he.2.1⟩

private theorem sortTriple_spec {m : Nat} (dg : Fin m → R) (q : Kind) (t : Triple m) :
    let z := sortTriple dg q t
    z.kind = q ∧
    IsSlotPerm t z ∧
    dg z.l ≤ dg z.j ∧ dg z.j ≤ dg z.i := by
  rcases t with ⟨a, b, c⟩
  dsimp only [sortTriple, IsSlotPerm]
  by_cases h1 : dg a ≥ dg b ∧ dg a ≥ dg c
  · rw [ite_eq_left h1]
    by_cases h2 : dg b ≥ dg c
    · rw [ite_eq_left h2]; exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩, h2, h1.1⟩
    · rw [ite_eq_right h2]; exact ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩), by grind only, h1.2⟩
  · rw [ite_eq_right h1]
    by_cases h2 : dg b ≥ dg a ∧ dg b ≥ dg c
    · rw [ite_eq_left h2]
      by_cases h3 : dg a ≥ dg c
      · rw [ite_eq_left h3]
        exact ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)), h3, h2.1⟩
      · rw [ite_eq_right h3]
        exact ⟨rfl, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))), by grind only, h2.2⟩
    · rw [ite_eq_right h2]
      by_cases h3 : dg a ≥ dg b
      · rw [ite_eq_left h3]
        exact ⟨rfl, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))), h3, by grind only⟩
      · rw [ite_eq_right h3]
        exact ⟨rfl, .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))), by grind only, by grind only⟩

private theorem isSlotPerm_levels {m : Nat} (hm : 0 < m) (μ : Fin m → R) (W : Kernel m R)
    {t : Triple m} {z : Mark (Fin m)} (hp : IsSlotPerm t z)
    (hlj : degree μ W z.l ≤ degree μ W z.j) (hji : degree μ W z.j ≤ degree μ W z.i) :
    (StepKKTToMasterSelectedBridge.hasTop hm μ W t ↔
      degree μ W z.i = StepKKTToMasterSelectedBridge.maxDeg hm μ W) ∧
    (StepKKTToMasterSelectedBridge.hasBot hm μ W t ↔
      degree μ W z.l = StepKKTToMasterSelectedBridge.minDeg hm μ W) := by
  rcases t with ⟨a, b, c⟩
  have hmax_i := StepKKTToMasterSelectedBridge.le_argMax hm (degree μ W) z.i
  have hmax_j := StepKKTToMasterSelectedBridge.le_argMax hm (degree μ W) z.j
  have hmax_l := StepKKTToMasterSelectedBridge.le_argMax hm (degree μ W) z.l
  have hmin_i := StepKKTToMasterSelectedBridge.argMin_le hm (degree μ W) z.i
  have hmin_j := StepKKTToMasterSelectedBridge.argMin_le hm (degree μ W) z.j
  have hmin_l := StepKKTToMasterSelectedBridge.argMin_le hm (degree μ W) z.l
  dsimp only [IsSlotPerm, StepKKTToMasterSelectedBridge.hasTop,
    StepKKTToMasterSelectedBridge.hasBot,
    StepKKTToMasterSelectedBridge.maxDeg, StepKKTToMasterSelectedBridge.minDeg,
    StepKKTToMasterSelectedBridge.topAnchor, StepKKTToMasterSelectedBridge.botAnchor] at hp ⊢
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    (rw [h1] at hji hmax_i hmin_i ⊢; rw [h2] at hlj hji hmax_j hmin_j;
      rw [h3] at hlj hmax_l hmin_l ⊢) <;>
    exact ⟨⟨by intro h; rcases h with h | h | h <;> grind only,
      by intro h; grind only⟩,
      ⟨by intro h; rcases h with h | h | h <;> grind only,
      by intro h; grind only⟩⟩

private theorem posSupp_exists_of_tripleIntegral_pos {m : Nat} {w : List (R × Triple m)}
    (hnn : ∀ t, 0 ≤ weightAt w t) {P : Triple m → Prop} [DecidablePred P]
    (hpos : 0 < tripleIntegral (weightAt w) (fun t => if P t then 1 else 0)) :
    ∃ z : PosSupp w, P z.1 := by
  let f (i j k : Fin m) : R := weightAt w (i, j, k) * (if P (i, j, k) then 1 else 0)
  have hfn (i j k : Fin m) : 0 ≤ f i j k := by
    dsimp only [f]; split
    · simpa only [Semiring.mul_one] using hnn (i, j, k)
    · simp only [Semiring.mul_zero]; exact Std.le_refl _
  change 0 < fsum (fun i => fsum (fun j => fsum (f i j))) at hpos
  obtain ⟨i, hi⟩ := (fsum_pos_iff fun i => fsum_nonneg fun j => fsum_nonneg (hfn i j)).mp hpos
  obtain ⟨j, hj⟩ := (fsum_pos_iff fun j => fsum_nonneg (hfn i j)).mp hi
  obtain ⟨k, hk⟩ := (fsum_pos_iff (hfn i j)).mp hj
  by_cases hp : P (i, j, k)
  · simp only [f, hp, ite_true, Semiring.mul_one] at hk
    exact ⟨⟨(i, j, k), hk⟩, hp⟩
  · simp only [f, hp, ite_false, Semiring.mul_zero] at hk
    exact (Std.lt_irrefl hk).elim

private theorem posSupp_not_bot_of_massR_zero {m : Nat} (hm : 0 < m)
    {μ : Fin m → R} {W : Kernel m R} {w : List (R × Triple m)}
    (hnn : ∀ t, 0 ≤ weightAt w t)
    (hr : StepKKTToMasterSelectedBridge.massR hm μ W w = 0)
    (z : PosSupp w) (hnt : ¬ StepKKTToMasterSelectedBridge.hasTop hm μ W z.1) :
    ¬ StepKKTToMasterSelectedBridge.hasBot hm μ W z.1 := by
  intro hb
  have hpos : 0 < StepKKTToMasterSelectedBridge.massR hm μ W w := by
    unfold StepKKTToMasterSelectedBridge.massR tripleIntegral
    let f (i j k : Fin m) : R := weightAt w (i, j, k) *
      (if ¬ StepKKTToMasterSelectedBridge.hasTop hm μ W (i, j, k) ∧
          StepKKTToMasterSelectedBridge.hasBot hm μ W (i, j, k) then 1 else 0)
    have hfn (i j k : Fin m) : 0 ≤ f i j k := by
      dsimp only [f]; split
      · simpa only [Semiring.mul_one] using hnn (i, j, k)
      · simp only [Semiring.mul_zero]; exact Std.le_refl _
    change 0 < fsum (fun i => fsum (fun j => fsum (f i j)))
    rcases z with ⟨⟨a, b, c⟩, hw⟩
    refine (fsum_pos_iff fun i => fsum_nonneg fun j => fsum_nonneg (hfn i j)).mpr
      ⟨a, (fsum_pos_iff fun j => fsum_nonneg (hfn a j)).mpr
        ⟨b, (fsum_pos_iff (hfn a b)).mpr ⟨c, ?_⟩⟩⟩
    dsimp only [f]
    rw [ite_eq_left ⟨hnt, hb⟩, Semiring.mul_one]
    exact hw
  rw [hr] at hpos
  exact Std.lt_irrefl hpos

end Helpers

/-!
================================================================================
SECTION 2: DIRECT `Leaf4MarkedStep` CONSTRUCTION & STATE ALIGNMENT
================================================================================
-/

section DirectLeaf4Step

/-- Under `MasterContext` and bottom price saturation, `1 / 2 ≤ F.profile.star.q`
follows immediately from `ctx.star.filling` and `F.profile.m < 1 / 2`. -/
theorem halfSupport_q_ge_half (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0)
    (sat : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q) :
    (1 : R) / 2 ≤ F.profile.star.q := by
  have ceil : ∀ i, price F.μ F.w i ≤ price F.μ F.w F.bot :=
    ceiling_of_bottom_saturation F.hm F.hp F.feas.2.1 F.face ctx sat
  apply Std.not_lt.mp; intro hlt
  have h1 : ∀ i : Fin F.m, F.W F.bot i = 1 := fun i =>
    (ctx.star.filling i trivial).1 (by
      have hi := ceil i
      change price F.μ F.w i < 1 - F.profile.star.q
      change F.profile.star.q < 1 / 2 at hlt
      change price F.μ F.w i ≤ F.profile.star.q at hi
      grind only)
  have hm1 : F.profile.m = 1 := by
    change degree F.μ F.W F.bot = 1
    unfold degree mean
    have eq : fsum (fun i => F.μ i * F.W F.bot i) = fsum F.μ :=
      fsum_congr fun i => by rw [h1 i]; grind only
    rw [eq, F.one]
  have hmlt := (halfSupportFace_unconditional_laws F).2.2.2.2.2.2.2.2.1.1
  grind only

/-- Anchor triple `(h, j, l)` extracted from an actual occupied positive-weight
mixed triple on `F`. Avoids all multi-top / multi-bottom tie obstructions. -/
private theorem exists_mixed_anchor (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (sat : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q) :
    ∃ h j l : Fin F.m,
      Tight F.μ F.W F.β (h, j, l) ∧
      degree F.μ F.W h = F.profile.D ∧
      degree F.μ F.W j = F.profile.t ∧
      degree F.μ F.W l = F.profile.m := by
  have hq_ge := halfSupport_q_ge_half F ctx sat
  have hq_pos : 0 < price F.μ F.w F.bot := by
    change (1 : R) / 2 ≤ price F.μ F.w F.bot at hq_ge; grind only
  have hsep : 2 * StepKKTToMasterSelectedBridge.minDeg F.hm F.μ F.W +
      StepKKTToMasterSelectedBridge.maxDeg F.hm F.μ F.W < F.β := by
    have hmt : F.profile.m < F.profile.t := leaf.interior.1
    change StepKKTToMasterSelectedBridge.minDeg F.hm F.μ F.W <
      F.β - StepKKTToMasterSelectedBridge.minDeg F.hm F.μ F.W -
      StepKKTToMasterSelectedBridge.maxDeg F.hm F.μ F.W at hmt
    grind only
  have hu_pos : 0 < StepKKTToMasterSelectedBridge.massU F.hm F.μ F.W F.w :=
    StepKKTToMasterSelectedBridge.faceKKT_massU_pos_of_noBotOnly
      F.hm F.hp F.face hsep leaf.bottomOnly hq_pos
  obtain ⟨z, htop, hbot⟩ := posSupp_exists_of_tripleIntegral_pos
    (fun t => (F.face.table t).1) hu_pos
  let mk := sortTriple (degree F.μ F.W) .mixed z.1
  have hsp := sortTriple_spec (degree F.μ F.W) .mixed z.1
  have hlev := isSlotPerm_levels F.hm F.μ F.W hsp.2.1 hsp.2.2.1 hsp.2.2.2
  have hti := posSupp_tight F.face z
  have hocc := occupied_of_slotPerm F.feas.1 hsp.2.1 hti.1
  have hsum : degree F.μ F.W mk.i + degree F.μ F.W mk.j + degree F.μ F.W mk.l = F.β := by
    change mk.total (degree F.μ F.W) = F.β
    rw [IsSlotPerm.total_eq hsp.2.1 (degree F.μ F.W)]
    exact hti.2
  have hdi : degree F.μ F.W mk.i = F.profile.D := hlev.1.mp htop
  have hdl : degree F.μ F.W mk.l = F.profile.m := hlev.2.mp hbot
  have hdj : degree F.μ F.W mk.j = F.profile.t := by
    dsimp only [MasterGlue.Profile.t]
    change degree F.μ F.W mk.j = F.β - F.profile.m - F.profile.D
    grind only
  exact ⟨mk.i, mk.j, mk.l, ⟨hocc, hsum⟩, hdi, hdj, hdl⟩

/-- Direct construction of `Leaf4MarkedStep F.m (posSuppList F.w).length R`
from ANY `HalfSupportFace`, `MasterContext`, `Leaf4`, and `bottomSat`,
with zero multi-top or multi-bottom tie-breaking hypotheses. -/
def halfSupport_to_step (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (sat : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q) :
    Leaf4MarkedStep F.m (posSuppList F.w).length R := by
  have hanc := exists_mixed_anchor F ctx leaf sat
  let h := hanc.choose
  let j := hanc.choose_spec.choose
  let l := hanc.choose_spec.choose_spec.choose
  have hspec := hanc.choose_spec.choose_spec.choose_spec
  obtain ⟨htight, hdh, hdj, hdl⟩ := hspec
  have hlaws := halfSupportFace_unconditional_laws F
  have hDt : 1 < F.profile.D + F.profile.t := hlaws.2.2.2.2.2.2.2.2.2.2.2.1
  have hceil : ∀ i, price F.μ F.w i ≤ price F.μ F.w F.bot :=
    ceiling_of_bottom_saturation F.hm F.hp F.feas.2.1 F.face ctx sat
  have hq_half : (1 : R) / 2 ≤ F.profile.star.q := halfSupport_q_ge_half F ctx sat
  have hq_lt_one : F.profile.star.q < 1 := hlaws.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  let L := posSuppList F.w
  let kindOf (t : Triple F.m) : Kind :=
    if StepKKTToMasterSelectedBridge.hasTop F.hm F.μ F.W t then
      if StepKKTToMasterSelectedBridge.hasBot F.hm F.μ F.W t then .mixed else .wing
    else .ordinary
  let mkFn (r : Fin L.length) : Mark (Fin F.m) :=
    sortTriple (degree F.μ F.W) (kindOf (L[r]).1) (L[r]).1
  let mwFn (r : Fin L.length) : R := weightAt F.w (L[r]).1
  have hmissAll : ∀ a i, degree F.μ F.W a = F.profile.D → F.profile.t < degree F.μ F.W i →
      F.W a i = 0 := fun a i ha hi =>
    StepKKTToMasterSelectedBridge.highMiss_at_any_maxDeg
      F.hm F.hp F.one F.feas ha (Std.le_of_lt hDt) i hi
  exact {
    μ := F.μ
    μ_pos := F.hp
    μ_one := F.one
    W := F.W
    W_sym := F.feas.1
    W_box := F.feas.2.1
    β := F.β
    W_cap := F.feas.2.2
    w := F.w
    w_supp := F.face.support
    edge_price_le := fun i j hpos => F.face.signs.occupied i j hpos
    h := h
    j := j
    l := l
    anchor_tight := htight
    density_half := F.hdens
    q := F.profile.star.q
    q_half := hq_half
    q_lt_one := hq_lt_one
    price_le_q := hceil
    price_l := sat l hdl
    deg_range := fun i => by
      rw [hdl, hdh]
      exact ⟨StepKKTToMasterSelectedBridge.argMin_le F.hm (degree F.μ F.W) i,
        StepKKTToMasterSelectedBridge.le_argMax F.hm (degree F.μ F.W) i⟩
    deg_order := by
      rw [hdl, hdj, hdh]
      exact leaf.interior
    anchor_cost := ⟨F.hrows h, F.hrows j, F.hrows l⟩
    bridge := fun i => degree F.μ F.W i = degree F.μ F.W j ∧
      ∃ a : Fin F.m, degree F.μ F.W a = degree F.μ F.W h ∧ 0 < F.W a i
    highMiss := fun i hi => hmissAll h i hdh (hdj ▸ hi)
    tieBridge := fun i hd hpos => ⟨hd, h, rfl, hpos⟩
    bottom_filling := fun i =>
      bottom_filling_off_tie F.hm F.hp F.feas.2.1 F.hrows ctx hdl i
    mw := mwFn
    mw_nonneg := fun r => Std.le_of_lt (L[r]).2
    marks := mkFn
    marks_occ := fun r =>
      occupied_of_slotPerm F.feas.1 (sortTriple_spec (degree F.μ F.W) _ _).2.1
        (posSupp_tight F.face (L[r])).1
    marks_tight := fun r => by
      have hsp := sortTriple_spec (degree F.μ F.W) (kindOf (L[r]).1) (L[r]).1
      change (mkFn r).total (degree F.μ F.W) = F.β
      rw [IsSlotPerm.total_eq hsp.2.1 (degree F.μ F.W)]
      exact (posSupp_tight F.face (L[r])).2
    marks_marginal := fun f => by
      have h1 : mean mwFn (fun r => (mkFn r).total f) =
          mean (fun r : Fin (posSuppList F.w).length => weightAt F.w ((posSuppList F.w)[r]).1)
            (fun r => (fun z : PosSupp F.w => slots z.1 f) ((posSuppList F.w)[r])) := by
        unfold mean
        apply fsum_congr; intro r
        dsimp only [mwFn, mkFn, L]
        have hsp := sortTriple_spec (degree F.μ F.W) (kindOf ((posSuppList F.w)[r]).1)
          ((posSuppList F.w)[r]).1
        rw [IsSlotPerm.total_eq hsp.2.1 f]
      rw [h1, mean_posSuppList_eq_posSuppIntegral F.w (fun z => slots z.1 f),
        (posSuppIntegral_lift (fun t => (F.face.table t).1) (fun t => slots t f)).2]
    marks_mass := fsum_posSuppList_eq_totalMarkedMass (fun t => (F.face.table t).1)
    marks_support := fun r => by
      let z := L[r]
      have hsp := sortTriple_spec (degree F.μ F.W) (kindOf z.1) z.1
      have hlev := isSlotPerm_levels F.hm F.μ F.W hsp.2.1 hsp.2.2.1 hsp.2.2.2
      have hti := posSupp_tight F.face z
      have hocc := IsSlotPerm.occupied_edges F.feas.1 hsp.2.1 hti.1
      have hsum : degree F.μ F.W (mkFn r).i + degree F.μ F.W (mkFn r).j +
          degree F.μ F.W (mkFn r).l = F.β := by
        change (mkFn r).total (degree F.μ F.W) = F.β
        rw [IsSlotPerm.total_eq hsp.2.1 (degree F.μ F.W)]
        exact hti.2
      have hkind : (mkFn r).kind = kindOf z.1 := hsp.1
      rw [hkind]
      dsimp only [kindOf]
      by_cases ht : StepKKTToMasterSelectedBridge.hasTop F.hm F.μ F.W z.1
      · simp only [ht, ite_true]
        have hdi : degree F.μ F.W (mkFn r).i = F.profile.D := hlev.1.mp ht
        by_cases hb : StepKKTToMasterSelectedBridge.hasBot F.hm F.μ F.W z.1
        · simp only [hb, ite_true]
          have hdl' : degree F.μ F.W (mkFn r).l = F.profile.m := hlev.2.mp hb
          have hdj' : degree F.μ F.W (mkFn r).j = F.profile.t := by
            dsimp only [MasterGlue.Profile.t]
            change degree F.μ F.W (mkFn r).j = F.β - F.profile.m - F.profile.D
            grind only
          exact ⟨hdi.trans hdh.symm,
            ⟨hdj'.trans hdj.symm, (mkFn r).i, hdi.trans hdh.symm, hocc.1⟩,
            sat (mkFn r).l hdl'⟩
        · simp only [hb, ite_false]
          have hle_j : degree F.μ F.W (mkFn r).j ≤ F.profile.t := by
            apply Std.not_lt.mp; intro hgt
            have hz0 := hmissAll (mkFn r).i (mkFn r).j hdi hgt
            rw [hz0] at hocc
            exact Std.lt_irrefl hocc.1
          have hsum_jl : degree F.μ F.W (mkFn r).j + degree F.μ F.W (mkFn r).l =
              degree F.μ F.W l + degree F.μ F.W j := by
            rw [hdl, hdj]
            dsimp only [MasterGlue.Profile.t]
            change degree F.μ F.W (mkFn r).j + degree F.μ F.W (mkFn r).l =
              F.profile.m + (F.β - F.profile.m - F.profile.D)
            grind only
          exact ⟨hsum_jl, hsp.2.2.1, hdj ▸ hle_j⟩
      · simp only [ht, ite_false]
        have hlt_i : degree F.μ F.W (mkFn r).i < F.profile.D := by
          have hle := StepKKTToMasterSelectedBridge.le_argMax F.hm (degree F.μ F.W) (mkFn r).i
          have hne : degree F.μ F.W (mkFn r).i ≠ F.profile.D := fun h => ht (hlev.1.mpr h)
          change degree F.μ F.W (mkFn r).i ≤ F.profile.D at hle
          grind only
        rw [hdh]
        exact ⟨hlt_i, Std.lt_of_le_of_lt hsp.2.2.2 hlt_i,
          Std.lt_of_le_of_lt (Std.le_trans hsp.2.2.1 hsp.2.2.2) hlt_i⟩
  }

/-- Exact state alignment: `(halfSupport_to_step F ctx leaf sat).state = state F.profile`. -/
theorem halfSupport_to_step_align (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (sat : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q) :
    (halfSupport_to_step F ctx leaf sat).state = MarkedToLP.state F.profile := by
  let S := halfSupport_to_step F ctx leaf sat
  have hanc := (exists_mixed_anchor F ctx leaf sat).choose_spec.choose_spec.choose_spec
  obtain ⟨_, hdh, hdj, _⟩ := hanc
  have hSh : degree F.μ F.W S.h = F.profile.D := hdh
  have hSj : degree F.μ F.W S.j = F.profile.t := hdj
  have hb : mean S.mw (fun r => (S.marks r).kind.b) = F.profile.u := by
    have hpt (r : Fin (posSuppList F.w).length) :
        (S.marks r).kind.b =
          (if StepKKTToMasterSelectedBridge.hasTop F.hm F.μ F.W ((posSuppList F.w)[r]).1 ∧
              StepKKTToMasterSelectedBridge.hasBot F.hm F.μ F.W ((posSuppList F.w)[r]).1
           then (1 : R) else 0) := by
      change (sortTriple (degree F.μ F.W) _ _).kind.b = _
      rw [(sortTriple_spec (degree F.μ F.W) _ _).1]
      by_cases ht : StepKKTToMasterSelectedBridge.hasTop F.hm F.μ F.W ((posSuppList F.w)[r]).1
      · by_cases hb' : StepKKTToMasterSelectedBridge.hasBot F.hm F.μ F.W ((posSuppList F.w)[r]).1
        · simp only [ht, hb', and_self, ite_true, Kind.b]
        · simp only [ht, hb', and_false, ite_true, ite_false, Kind.b]
      · simp only [ht, false_and, ite_false, Kind.b]
    let gb (t : Triple F.m) : R :=
      if StepKKTToMasterSelectedBridge.hasTop F.hm F.μ F.W t ∧
          StepKKTToMasterSelectedBridge.hasBot F.hm F.μ F.W t
      then 1 else 0
    have hme : mean S.mw (fun r => (S.marks r).kind.b) =
        mean (fun r : Fin (posSuppList F.w).length => weightAt F.w ((posSuppList F.w)[r]).1)
          (fun r => (fun z : PosSupp F.w => gb z.1) ((posSuppList F.w)[r])) := by
      unfold mean
      exact fsum_congr fun r => by dsimp only [gb]; rw [hpt r]; rfl
    rw [hme, mean_posSuppList_eq_posSuppIntegral F.w (fun z : PosSupp F.w => gb z.1),
      (posSuppIntegral_lift (fun t => (F.face.table t).1) gb).1]
    rfl
  have hw : mean S.mw (fun r => (S.marks r).kind.w) = F.profile.w := by
    have hpt (r : Fin (posSuppList F.w).length) :
        (S.marks r).kind.w =
          (if ¬ StepKKTToMasterSelectedBridge.hasTop F.hm F.μ F.W ((posSuppList F.w)[r]).1 ∧
              ¬ StepKKTToMasterSelectedBridge.hasBot F.hm F.μ F.W ((posSuppList F.w)[r]).1
           then (1 : R) else 0) := by
      change (sortTriple (degree F.μ F.W) _ _).kind.w = _
      rw [(sortTriple_spec (degree F.μ F.W) _ _).1]
      by_cases ht : StepKKTToMasterSelectedBridge.hasTop F.hm F.μ F.W ((posSuppList F.w)[r]).1
      · by_cases hb' : StepKKTToMasterSelectedBridge.hasBot F.hm F.μ F.W ((posSuppList F.w)[r]).1
        · simp only [ht, hb', not_true_eq_false, false_and, ite_true, ite_false, Kind.w]
        · simp only [ht, hb', not_true_eq_false, false_and, ite_true, ite_false, Kind.w]
      · have hnb := posSupp_not_bot_of_massR_zero F.hm (fun t => (F.face.table t).1)
          leaf.bottomOnly ((posSuppList F.w)[r]) ht
        simp only [ht, hnb, not_false_eq_true, and_self, ite_false, ite_true, Kind.w]
    let gw (t : Triple F.m) : R :=
      if ¬ StepKKTToMasterSelectedBridge.hasTop F.hm F.μ F.W t ∧
          ¬ StepKKTToMasterSelectedBridge.hasBot F.hm F.μ F.W t
      then 1 else 0
    have hme : mean S.mw (fun r => (S.marks r).kind.w) =
        mean (fun r : Fin (posSuppList F.w).length => weightAt F.w ((posSuppList F.w)[r]).1)
          (fun r => (fun z : PosSupp F.w => gw z.1) ((posSuppList F.w)[r])) := by
      unfold mean
      exact fsum_congr fun r => by dsimp only [gw]; rw [hpt r]; rfl
    rw [hme, mean_posSuppList_eq_posSuppIntegral F.w (fun z : PosSupp F.w => gw z.1),
      (posSuppIntegral_lift (fun t => (F.face.table t).1) gw).1]
    rfl
  change Leaf4MarkedStep.state S = MarkedToLP.state F.profile
  unfold Leaf4MarkedStep.state MarkedToLP.state
  congr 1
  · change degree F.μ F.W S.h + degree F.μ F.W S.j - 1 = F.profile.D + F.profile.t - 1
    rw [hSh, hSj]
  · change degree F.μ F.W S.h - 1 / 2 = F.profile.D - 1 / 2
    rw [hSh]

/-- Equal row cost, bridge degree, mixed middle degree, and bottom saturation on
`halfSupport_to_step`. -/
theorem halfSupport_to_step_facts (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (sat : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q) :
    let S := halfSupport_to_step F ctx leaf sat
    S.μ = F.μ ∧ S.W = F.W ∧
    (∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c) ∧
    (∀ i, S.bridge i → S.observables.deg i = S.state.t) ∧
    (∀ r, (S.marks r).kind = .mixed → S.observables.deg (S.marks r).j = S.state.t) ∧
    (∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q) := by
  let S := halfSupport_to_step F ctx leaf sat
  have halign := halfSupport_to_step_align F ctx leaf sat
  have hcoords : S.state.m = F.profile.m ∧ S.state.t = F.profile.t ∧ S.state.c = F.profile.c := by
    rw [halign]
    dsimp only [MarkedToLP.state, State.m, State.t, State.c, State.β, MasterGlue.Profile.t,
      MasterGlue.Profile.c]
    exact ⟨by grind only, by grind only, by grind only⟩
  have hdj : degree F.μ F.W S.j = F.profile.t :=
    (exists_mixed_anchor F ctx leaf sat).choose_spec.choose_spec.choose_spec.2.2.1
  have hbr : ∀ i, S.bridge i → S.observables.deg i = S.state.t := fun i hi => by
    change degree F.μ F.W i = S.state.t
    rw [hcoords.2.1, ← hdj]
    exact hi.1
  refine ⟨rfl, rfl, ?_, hbr, ?_, ?_⟩
  · intro i
    change rowCost F.μ F.W (price F.μ F.w) i = S.state.c
    rw [hcoords.2.2]
    exact F.hrows i
  · intro r hm
    have hsup := (S.markLaws r).support
    rw [hm] at hsup
    exact hbr _ hsup.2.1
  · intro i hi
    change degree F.μ F.W i = S.state.m at hi
    rw [hcoords.1] at hi
    exact sat i hi

end DirectLeaf4Step

/-!
================================================================================
SECTION 3: UNCONDITIONAL `1 / 2 < q` EXCLUSION VIA `QHalf.halfExcluded`
================================================================================
-/

section StrictHalfPrice

/-- On any active Leaf 4 `HalfSupportFace` with `263 / 182 ≤ F.profile.β`,
bottom saturation + `BandBills` unconditionally force `1 / 2 < F.profile.star.q`
via `QHalf.halfExcluded` (no `Selected` hypothesis required). -/
theorem halfSupport_strict_q (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (sat : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q)
    (bills : BandBills (MarkedToLP.state F.profile))
    (hβ_lo : (263 : R) / 182 ≤ F.profile.β) :
    (1 : R) / 2 < F.profile.star.q := by
  have hge := halfSupport_q_ge_half F ctx sat
  apply Std.not_le.mp; intro hle
  have hq : F.profile.star.q = 1 / 2 := Std.le_antisymm hle hge
  have hceil : ∀ i, price F.μ F.w i ≤ price F.μ F.w F.bot :=
    ceiling_of_bottom_saturation F.hm F.hp F.feas.2.1 F.face ctx sat
  have hex : F.profile.c - F.profile.m / 2 + 3 * F.profile.s - 1 / 2 = 0 := by
    have h0 := ctx.star.excess
    have hzero : F.profile.star.μ.val (fun i => posPart (F.profile.star.p i - (1 - F.profile.star.q))) = 0 := by
      change mean F.μ (fun i => posPart (price F.μ F.w i - (1 - F.profile.star.q))) = 0
      unfold mean
      have eq0 : fsum (fun i => F.μ i * posPart (price F.μ F.w i - (1 - F.profile.star.q))) =
          fsum (fun _ : Fin F.m => (0 : R)) := by
        apply fsum_congr; intro i
        have hi := hceil i
        change price F.μ F.w i ≤ F.profile.star.q at hi
        rw [hq] at hi ⊢
        have hnp : price F.μ F.w i - (1 - 1 / 2) ≤ 0 := by grind only
        have hpp : posPart (price F.μ F.w i - (1 - 1 / 2)) = 0 := by
          unfold posPart; split <;> grind only
        rw [hpp, Semiring.mul_zero]
      rw [eq0, fsum_const]; grind only
    rw [hzero, hq] at h0
    grind only
  let p := MarkedToLP.state F.profile
  have hβ_hi : F.profile.β ≤ 183 / 125 := F.beta_le_masterHi
  have hpq : p.q = 1 / 2 := hq
  have hpA : p.A = 1 / 2 := by dsimp only [State.A]; rw [hpq]; grind only
  have hpm : p.m = F.profile.m := by
    dsimp only [p, MarkedToLP.state, State.m, MasterGlue.Profile.t]; grind only
  have hpc : p.c = F.profile.c := by
    dsimp only [p, MarkedToLP.state, State.c, State.β, MasterGlue.Profile.c]; grind only
  have hpβ : p.β = F.profile.β := by
    dsimp only [p, MarkedToLP.state, State.β]; grind only
  have hps : p.s = F.profile.s := rfl
  have hpb : p.b = F.profile.u := rfl
  have hpw : p.w = F.profile.w := rfl
  have hpx : p.x = F.profile.D - 1 / 2 := rfl
  have hpg : p.g = F.profile.β - 1 - F.profile.m := by
    dsimp only [p, MarkedToLP.state, MasterGlue.Profile.t]; grind only
  have hpe : p.e = p.g - 2 * (3 / 2 - F.profile.β) * F.profile.s := rfl
  have hpα : p.α = p.x + (F.profile.β - 1) * F.profile.s := by
    have hi := p.identities.2.2.2
    rw [hi]; dsimp only [p, MarkedToLP.state]; grind only
  have hslice : QHalf.HalfSlice F.profile.β F.profile.s p.x p.b p.Q
      F.profile.m F.profile.c p.g p.e := {
    betaLo := by grind only
    betaHi := by grind only
    scalePos := F.hs_pos
    cEq := rfl
    boxed := hex
    gammaEq := hpg
    eEq := hpe
    reserve := by
      have ho := bills.overlap
      rw [hpA] at ho
      change 2 * (3 / 2 - F.profile.β) * F.profile.s ≤ 1 / 2 * p.g at ho
      grind only
    massLo := bills.bottom
    massHi := by
      have hQ := bills.wing
      have hw0 := leaf.neither.1
      dsimp only [State.Q] at hQ
      rw [hps, hpw] at hQ
      grind only
    xLo := by
      have hDt := leaf.interior.2
      dsimp only [p, MarkedToLP.state] at hpg ⊢
      grind only
    qLo := bills.wing
    qAlpha := by
      have htop := bills.top
      dsimp only [State.a, State.Q] at htop ⊢
      rw [hpα] at htop
      grind only
    qHi := by
      have hw0 := leaf.neither.1
      dsimp only [State.Q]; rw [hps, hpw]; grind only
    bill := by
      have hwt := bills.wingTop
      rw [hpα, hpm, hpc] at hwt
      exact hwt
    raw := by
      have hv0 := bills.V₀
      dsimp only [State.V₀, State.N] at hv0
      rw [hpq] at hv0
      change 0 ≤ (1 / 2 - 3 * F.profile.s) * p.x - (3 / 2 - F.profile.β) * F.profile.s at hv0
      exact hv0
    corrected := by
      have hv := bills.V
      dsimp only [State.V, State.V₀, State.N, State.k, State.Z, State.D, State.t, State.c, State.β] at hv
      rw [hpq, hpA] at hv
      change 0 ≤ (1 / 2 - 3 * F.profile.s) * p.x - (3 / 2 - F.profile.β) * F.profile.s -
        (1 / 2 + p.x - (1 / 2 + p.g - p.x)) *
          (1 / 2 - (3 / 2 - (3 / 2 - F.profile.β)) * F.profile.s - 1 / 2 * (1 / 2 + p.x)) at hv
      grind only
  }
  exact QHalf.halfExcluded _ _ _ _ _ _ _ _ _ hslice

end StrictHalfPrice

/-!
================================================================================
SECTION 4: NEUTRAL-MASS, ANCHOR-SET, AND `NoMiddleCoverPartner` LAWS
================================================================================
-/

section NeutralAndPairLaws

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F] {n k : Nat}

private def isH0 (S : Leaf4MarkedStep n k F) (i : Fin n) : Prop :=
  S.observables.deg i = S.state.D ∧ S.observables.price i ≤ S.state.A

private def isJ (S : Leaf4MarkedStep n k F) (i : Fin n) : Prop :=
  S.observables.deg i = S.state.t ∧ S.observables.price i ≤ S.state.A ∧
    ∃ a : Fin n, S.observables.deg a = S.state.D ∧ 0 < S.W a i

private def isL (S : Leaf4MarkedStep n k F) (i : Fin n) : Prop :=
  S.observables.deg i = S.state.m

private def indH0 (S : Leaf4MarkedStep n k F) (i : Fin n) : F :=
  if isH0 S i then 1 else 0

private def indJ (S : Leaf4MarkedStep n k F) (i : Fin n) : F :=
  if isJ S i then 1 else 0

private def indL (S : Leaf4MarkedStep n k F) (i : Fin n) : F :=
  if isL S i then 1 else 0

private def neut (S : Leaf4MarkedStep n k F) (i : Fin n) : F :=
  S.state.q - S.observables.price i

private theorem h0_le_muH0 (S : Leaf4MarkedStep n k F)
    (cheap : TopCheap S.state S.observables S.marks true) :
    h0 S.state ≤ S.vMoment.val (indH0 S) := by
  have fn (i : Fin n) : 0 ≤ indH0 S i := by dsimp only [indH0]; split <;> grind only
  have root (r : Fin k) (hr : (S.marks r).kind = .mixed ∨ (S.marks r).kind = .wing) :
      indH0 S (S.marks r).i = 1 := by
    have c := cheap r (hr.imp_right fun h => ⟨rfl, h⟩)
    have dtop : S.observables.deg (S.marks r).i = S.state.D := by
      have sup := (S.markLaws r).support
      rcases hr with hm | hw
      · rw [hm] at sup; exact sup.1
      · rw [hw] at sup
        have hti := (S.markLaws r).tight
        have idβ := S.state.identities.1
        dsimp only [Mark.total] at hti
        grind only
    exact ite_eq_left ⟨dtop, c⟩
  have cover (r : Fin k) :
      (S.marks r).kind.b + (S.marks r).kind.Q ≤ (S.marks r).total (indH0 S) := by
    have h1 := fn (S.marks r).i; have h2 := fn (S.marks r).j; have h3 := fn (S.marks r).l
    cases h : (S.marks r).kind <;> simp only [Kind.b, Kind.Q, Mark.total]
    · rw [root r (.inl h)]; grind only
    · rw [root r (.inr h)]; grind only
    all_goals grind only
  have lower := S.sample.ν.mono cover
  change S.sample.ν.val (fun r => (S.sample.mark r).kind.b + (S.sample.mark r).kind.Q) ≤
    S.sample.ν.val (fun r => (S.sample.mark r).total (indH0 S)) at lower
  rw [S.sample.ν.add, S.marking.mixed, wingMass S.marking, S.marking.marginal] at lower
  have cost := S.vMoment.mono (f := fun i => S.observables.price i * indH0 S i)
    (g := fun i => S.state.A * indH0 S i) (fun i => by
      dsimp only [indH0]; split
      · next h => have := h.2; grind only
      · grind only)
  rw [S.vMoment.scale] at cost
  apply divLe S.vertexLaws.interior.signs.1
  dsimp only [State.Q, State.a] at lower ⊢
  grind only

private theorem bridge_le_muJ (S : Leaf4MarkedStep n k F)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t) :
    bridge S.state ≤ S.vMoment.val (indJ S) := by
  have fn (i : Fin n) : 0 ≤ indJ S i := by dsimp only [indJ]; split <;> grind only
  have cover (r : Fin k) : (S.marks r).kind.b ≤ (S.marks r).total (indJ S) := by
    have h1 := fn (S.marks r).i; have h2 := fn (S.marks r).j; have h3 := fn (S.marks r).l
    cases h : (S.marks r).kind <;> simp only [Kind.b, Mark.total]
    · have sup := (S.markLaws r).support; rw [h] at sup
      have occ := S.marks_occ r
      have ep := S.edge_price_le (S.marks r).j (S.marks r).l occ.2.1
      change S.observables.price (S.marks r).j + S.observables.price (S.marks r).l ≤ 1 at ep
      rw [sup.2.2] at ep
      have hj : isJ S (S.marks r).j :=
        ⟨bridges _ sup.2.1, by dsimp only [State.A]; grind only, (S.marks r).i, sup.1, occ.1⟩
      have hij : indJ S (S.marks r).j = 1 := ite_eq_left hj
      rw [hij]; grind only
    all_goals grind only
  have lower := S.sample.ν.mono cover
  change S.sample.ν.val (fun r => (S.sample.mark r).kind.b) ≤
    S.sample.ν.val (fun r => (S.sample.mark r).total (indJ S)) at lower
  rw [S.marking.mixed, S.marking.marginal] at lower
  have cost := S.vMoment.mono (f := fun i => S.observables.price i * indJ S i)
    (g := fun i => S.state.A * indJ S i) (fun i => by
      dsimp only [indJ]; split
      · next h => have := h.2.1; grind only
      · grind only)
  rw [S.vMoment.scale] at cost
  apply divLe S.vertexLaws.interior.signs.1
  grind only

private theorem ell_le_muL (S : Leaf4MarkedStep n k F)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q) :
    ell S.state ≤ S.vMoment.val (indL S) := by
  have fn (i : Fin n) : 0 ≤ indL S i := by dsimp only [indL]; split <;> grind only
  have cover (r : Fin k) : (S.marks r).kind.b ≤ (S.marks r).total (indL S) := by
    have h1 := fn (S.marks r).i; have h2 := fn (S.marks r).j; have h3 := fn (S.marks r).l
    cases h : (S.marks r).kind <;> simp only [Kind.b, Mark.total]
    · have sup := (S.markLaws r).support; rw [h] at sup
      have tight := (S.markLaws r).tight
      have idβ := S.state.identities.1
      have dj := bridges _ sup.2.1
      dsimp only [Mark.total] at tight
      have hl : isL S (S.marks r).l := by
        dsimp only [isL]; grind only
      have hil : indL S (S.marks r).l = 1 := ite_eq_left hl
      rw [hil]; grind only
    all_goals grind only
  have lower := S.sample.ν.mono cover
  change S.sample.ν.val (fun r => (S.sample.mark r).kind.b) ≤
    S.sample.ν.val (fun r => (S.sample.mark r).total (indL S)) at lower
  rw [S.marking.mixed, S.marking.marginal] at lower
  have cost := S.vMoment.mono (f := fun i => S.observables.price i * indL S i)
    (g := fun i => S.state.q * indL S i) (fun i => by
      dsimp only [indL]; split
      · next h => rw [sat i h]; grind only
      · grind only)
  rw [S.vMoment.scale] at cost
  apply divLe S.vertexLaws.interior.signs.2.1
  grind only

private theorem mean_neut (S : Leaf4MarkedStep n k F) :
    S.vMoment.val (neut S) = S.state.N := by
  change S.vMoment.val (fun i => S.state.q - S.observables.price i) = S.state.N
  rw [S.vMoment.sub, S.vMoment.constVal, S.graphRows.one, S.graphRows.priceMass]
  dsimp only [State.N]; grind only

private theorem h0_hit_unclipped (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (cheap : TopCheap S.state S.observables S.marks true) (u : Fin n) :
    S.state.A * (S.state.D - S.observables.deg u) - R0 S.state ≤
      S.vMoment.val (fun i => neut S i * S.W u i * indH0 S i) := by
  have hpt (i : Fin n) :
      neut S i * S.W u i + S.state.T * indH0 S i ≤
        neut S i * S.W u i * indH0 S i + neut S i := by
    have hp := (S.vertexLaws.price i).2
    have hw := S.W_box u i
    dsimp only [indH0, neut]
    split
    · next h =>
      have hA := h.2
      dsimp only [State.A, State.T] at hA ⊢
      grind only
    · have := OrderedRing.mul_nonneg (show 0 ≤ S.state.q - S.observables.price i by grind only)
        (show 0 ≤ 1 - S.W u i by grind only)
      grind only
  have hm := S.vMoment.mono hpt
  rw [S.vMoment.add, S.vMoment.add, S.vMoment.scale, mean_neut S] at hm
  dsimp only [neut] at hm ⊢
  rw [neutral_row S (allCost u)] at hm
  have hT := OrderedRing.mul_le_mul_of_nonneg_left (h0_le_muH0 S cheap)
    S.vertexLaws.interior.signs.2.2.1
  dsimp only [R0, State.Z] at *
  grind only

private theorem h0_hit_clipped (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (cheap : TopCheap S.state S.observables S.marks true) (u : Fin n) :
    S.state.A * (S.state.D - S.observables.deg u) - R0 S.state ≤
      S.state.T * S.vMoment.val (fun i => S.W u i * indH0 S i) := by
  have hpt (i : Fin n) :
      neut S i * S.W u i + S.state.T * indH0 S i ≤
        S.state.T * (S.W u i * indH0 S i) + neut S i := by
    have hp := (S.vertexLaws.price i).2
    have hw := S.W_box u i
    dsimp only [indH0, neut]
    split
    · next h =>
      have hA := h.2
      have h1 := OrderedRing.mul_nonneg
        (show 0 ≤ S.state.q - S.observables.price i - S.state.T by
          dsimp only [State.A, State.T] at hA ⊢; grind only)
        (show 0 ≤ 1 - S.W u i by grind only)
      grind only
    · have := OrderedRing.mul_nonneg (show 0 ≤ S.state.q - S.observables.price i by grind only)
        (show 0 ≤ 1 - S.W u i by grind only)
      grind only
  have hm := S.vMoment.mono hpt
  rw [S.vMoment.add, S.vMoment.add, S.vMoment.scale, S.vMoment.scale, mean_neut S] at hm
  dsimp only [neut] at hm
  rw [neutral_row S (allCost u)] at hm
  have hT := OrderedRing.mul_le_mul_of_nonneg_left (h0_le_muH0 S cheap)
    S.vertexLaws.interior.signs.2.2.1
  dsimp only [R0, State.Z] at *
  grind only

private theorem high_deg_gap_le_R0 (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (over : 1 < S.state.D + S.state.t)
    (cheap : TopCheap S.state S.observables S.marks true)
    {u : Fin n} (hu : S.state.t < S.observables.deg u) :
    S.state.A * (S.state.D - S.observables.deg u) ≤ R0 S.state := by
  have hhit := h0_hit_unclipped S allCost cheap u
  have hzero : S.vMoment.val (fun i => neut S i * S.W u i * indH0 S i) = 0 := by
    have eq : (fun i => neut S i * S.W u i * indH0 S i) = fun _ => (0 : F) := by
      funext i
      dsimp only [indH0]
      split
      · next h =>
        have h0 := highMiss_all S over h.1 hu
        rw [S.W_sym u i, h0]; grind only
      · grind only
    rw [eq, S.vMoment.constVal, S.graphRows.one]; grind only
  rw [hzero] at hhit
  grind only

/-- Master `(D, t)` pair-miss law: any cell `u` with `m < deg u` seen by a
degree-`t` partner `j_p` of a degree-`D` cell `h_p` satisfies
`A * (D - deg u) ≤ R0 + unseen`. -/
private theorem pair_miss_deg_bound (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (over : 1 < S.state.D + S.state.t)
    (cheap : TopCheap S.state S.observables S.marks true)
    {h_p j_p u : Fin n} (hhj : 0 < S.W h_p j_p)
    (dh : S.observables.deg h_p = S.state.D) (dj : S.observables.deg j_p = S.state.t)
    (hm_lt : S.state.m < S.observables.deg u) (hju : 0 < S.W j_p u) :
    S.state.A * (S.state.D - S.observables.deg u) ≤ R0 S.state + unseen S.state := by
  have hβ := S.state_coords.1
  have idβ := S.state.identities.1
  have hpt (x : Fin n) :
      neut S x * S.W u x * indH0 S x ≤ neut S x * (1 - S.W h_p x - S.W j_p x) := by
    have hp := (S.vertexLaws.price x).2
    have hnn : 0 ≤ neut S x := by dsimp only [neut]; grind only
    dsimp only [indH0]
    split
    · next h =>
      have hhx : S.W h_p x = 0 :=
        highMiss_all S over dh (h.1 ▸ S.vertexLaws.interior.tD)
      have hux : S.W u x + S.W j_p x ≤ 1 := by
        by_cases h1 : 0 < S.W u x
        · by_cases h2 : 0 < S.W j_p x
          · have hcap := S.W_cap (j_p, u, x) ⟨hju, h1, S.W_sym x j_p ▸ h2⟩
            unfold slots at hcap
            change S.observables.deg j_p + S.observables.deg u + S.observables.deg x ≤ S.β at hcap
            rw [dj, h.1, ← hβ, idβ] at hcap
            grind only
          · have := (S.W_box j_p x).1; have := (S.W_box u x).2; grind only
        · have := (S.W_box u x).1; have := (S.W_box j_p x).2; grind only
      rw [hhx]
      have := OrderedRing.mul_le_mul_of_nonneg_left (show S.W u x ≤ 1 - S.W j_p x by grind only) hnn
      grind only
    · rw [Semiring.mul_zero]
      by_cases hmx : S.observables.deg x = S.state.m
      · have hnz : neut S x = 0 := by dsimp only [neut]; rw [sat x hmx]; grind only
        rw [hnz, Semiring.zero_mul]; exact Std.le_refl _
      · have hgt : S.state.m < S.observables.deg x := by
          have := (S.vertexLaws.degree x).1; grind only
        have hsum : S.W h_p x + S.W j_p x ≤ 1 := by
          by_cases h1 : 0 < S.W h_p x
          · by_cases h2 : 0 < S.W j_p x
            · have hcap := S.W_cap (h_p, j_p, x) ⟨hhj, h2, S.W_sym x h_p ▸ h1⟩
              unfold slots at hcap
              change S.observables.deg h_p + S.observables.deg j_p + S.observables.deg x ≤ S.β at hcap
              rw [dh, dj, ← hβ, idβ] at hcap
              grind only
            · have := (S.W_box j_p x).1; have := (S.W_box h_p x).2; grind only
          · have := (S.W_box h_p x).1; have := (S.W_box j_p x).2; grind only
        exact OrderedRing.mul_nonneg hnn (by grind only)
  have hm := S.vMoment.mono hpt
  dsimp only [neut] at hm
  rw [unused_neutral_pair S (by rw [dh, dj]) (allCost h_p) (allCost j_p)] at hm
  have hlo := h0_hit_unclipped S allCost cheap u
  dsimp only [neut] at hlo
  grind only

/-- Discharges `NoMiddleCoverPartner S` directly from `UncenteredTrigger S.state`,
equal row cost, bottom saturation, and `TopCheap`. -/
theorem noMiddleCoverPartner_of_uncentered (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (cheap : TopCheap S.state S.observables S.marks true)
    (u : UncenteredTrigger S.state) :
    NoMiddleCoverPartner S := by
  have hQa : S.state.Q < S.state.α := u.2.2.2.2.1
  have h2R : 2 * (R0 S.state + unseen S.state) < S.state.A * S.state.M := u.2.2.2.2.2.2.1
  apply noMiddleCoverPartner_of_global S allCost bridges over hQa
  intro h_p j_p r hhj dh dj hw _ hmc
  have hne : (S.marks r).kind ≠ .mixed ∧ (S.marks r).kind ≠ .wing := by
    constructor <;> intro hk <;> rw [hk] at hw <;> exact Field.zero_ne_one hw
  obtain ⟨dlt_i, dlt_j, dlt_l⟩ := neither_deg_lt_top S r hne
  have htight := (S.markLaws r).tight
  dsimp only [Mark.total] at htight
  have idβ := S.state.identities.1
  have kill (y1 y2 : Fin n) (hsum : S.observables.deg y1 + S.observables.deg y2 = S.state.D + S.state.m)
      (hlt1 : S.observables.deg y1 < S.state.D) (hlt2 : S.observables.deg y2 < S.state.D)
      (h1 : 0 < S.W j_p y1) (h2 : 0 < S.W j_p y2) : False := by
    have hm1 : S.state.m < S.observables.deg y1 := by grind only
    have hm2 : S.state.m < S.observables.deg y2 := by grind only
    have b1 := pair_miss_deg_bound S allCost sat over cheap hhj dh dj hm1 h1
    have b2 := pair_miss_deg_bound S allCost sat over cheap hhj dh dj hm2 h2
    have hsumA : S.state.A * (S.state.D - S.observables.deg y1) +
        S.state.A * (S.state.D - S.observables.deg y2) =
        S.state.A * (S.state.D - S.state.m) := by
      rw [show S.state.A * (S.state.D - S.observables.deg y1) +
          S.state.A * (S.state.D - S.observables.deg y2) =
          S.state.A * ((S.state.D - S.observables.deg y1) + (S.state.D - S.observables.deg y2))
        by grind only]
      congr 1; grind only
    dsimp only [State.M] at h2R
    grind only
  rcases hmc with ⟨dti, _, hj1, hj2⟩ | ⟨dtj, _, hj1, hj2⟩ | ⟨dtl, _, hj1, hj2⟩
  · exact kill (S.marks r).j (S.marks r).l (by grind only) dlt_j dlt_l hj1 hj2
  · exact kill (S.marks r).i (S.marks r).l (by grind only) dlt_i dlt_l hj1 hj2
  · exact kill (S.marks r).i (S.marks r).j (by grind only) dlt_i dlt_j hj1 hj2

end NeutralAndPairLaws

/-!
================================================================================
SECTION 5: `LocalApexCut` CLOSURE FROM `ApexTrigger`
================================================================================
-/

section ApexCutClosure

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F] {n k : Nat}

private theorem spoke_pos_of_half_local {a l g m t ah rg : F} (lp : 0 < l) (gn : 0 ≤ g)
    (mt : m < t) (size : a + l + g = 1) (cap : ah ≤ a * (1 - a)) (res : rg ≤ t * g)
    (half : ah + m * l + rg = 1 / 2) : 0 < t - a := by
  apply Std.not_le.mp; intro bad
  have ml := OrderedRing.mul_lt_mul_of_pos_right mt lp
  have tg := OrderedRing.mul_le_mul_of_nonneg_right (show t ≤ a by grind only) gn
  have tl := OrderedRing.mul_le_mul_of_nonneg_right (show t ≤ a by grind only) (Std.le_of_lt lp)
  have sq : 0 ≤ (2 * a - 1) * (2 * a - 1) := by
    by_cases nn : 0 ≤ 2 * a - 1
    · exact OrderedRing.mul_nonneg nn nn
    · have h : 0 ≤ 1 - 2 * a := by grind only
      have := OrderedRing.mul_nonneg h h
      grind only
  have upper : 2 * a * (1 - a) ≤ 1 / 2 := by
    apply leDiv (by grind only)
    rw [show 2 * a * (1 - a) * 2 = 1 - (2 * a - 1) * (2 * a - 1) by grind only]
    grind only
  have form : a * (1 - a) + a * l + a * g = 2 * a * (1 - a) := by
    rw [show a * (1 - a) + a * l + a * g = a * (1 - a) + a * (l + g) by grind only,
      show l + g = 1 - a by grind only]; grind only
  have st : ah + m * l + rg < 2 * a * (1 - a) := by grind only
  rw [half] at st
  exact (Std.not_lt_of_ge upper) st

/-- Discharges `LocalApexCut S (fun i => decide (S.state.t < S.observables.deg i))`
directly from `ApexTrigger S.state`, `1 / 2 < S.state.q`, `0 < S.state.a`,
equal row cost, bottom saturation, and `TopCheap`. -/
theorem localApexCut_of_apexTrigger (S : Leaf4MarkedStep n k F)
    (allCost : ∀ i, rowCost S.μ S.W (price S.μ S.w) i = S.state.c)
    (sat : ∀ i, S.observables.deg i = S.state.m → S.observables.price i = S.state.q)
    (bridges : ∀ i, S.bridge i → S.observables.deg i = S.state.t)
    (over : 1 < S.state.D + S.state.t)
    (hq : (1 : F) / 2 < S.state.q)
    (ha_pos : 0 < S.state.a)
    (cheap : TopCheap S.state S.observables S.marks true)
    (tr : ApexTrigger S.state) :
    LocalApexCut S (fun i => decide (S.state.t < S.observables.deg i)) := by
  let H : Fin n → Bool := fun i => decide (S.state.t < S.observables.deg i)
  let c := apexColour S H
  obtain ⟨_, hbridge_tr, hind_tr, hangle_tr, hhidden_tr⟩ := tr
  have hA_pos : 0 < S.state.A := S.vertexLaws.interior.signs.1
  have hT_pos : 0 < S.state.T := by dsimp only [State.T]; grind only
  have hβ := S.state_coords.1
  have hdh : S.observables.deg S.h = S.state.D := S.state_coords.2.1.symm
  have hdj : S.observables.deg S.j = S.state.t := S.state_coords.2.2.1.symm
  have hdl : S.observables.deg S.l = S.state.m := S.state_coords.2.2.2.1.symm
  have idβ := S.state.identities.1
  have hmuH0 := h0_le_muH0 S cheap
  have hmuJ := bridge_le_muJ S bridges
  have hmuL := ell_le_muL S bridges sat
  have h0_pos : 0 < h0 S.state := by
    dsimp only [h0]
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos ha_pos (Field.IsOrdered.inv_pos_iff.mpr hA_pos)
  have hc0 (i : Fin n) : c i = 0 ↔ S.state.t < S.observables.deg i := by
    dsimp only [c, apexColour, H]
    by_cases h : S.state.t < S.observables.deg i
    · simp only [h, decide_true, ite_true]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      split <;> exact ⟨nofun, False.elim⟩
  have hc1 (i : Fin n) : c i = 1 ↔ S.observables.deg i = S.state.m := by
    dsimp only [c, apexColour, H]
    by_cases h : S.state.t < S.observables.deg i
    · have hne : S.observables.deg i ≠ S.state.m := by
        have := S.vertexLaws.interior.mt; grind only
      simp only [h, decide_true, ite_true, hne, iff_false]; decide
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      by_cases hm : S.observables.deg i = S.state.m
      · simp only [hm, ite_true]
      · simp only [hm, ite_false, iff_false]; decide
  have hc2 (i : Fin n) : c i = 2 ↔ S.state.m < S.observables.deg i ∧ S.observables.deg i ≤ S.state.t := by
    dsimp only [c, apexColour, H]
    by_cases h : S.state.t < S.observables.deg i
    · simp only [h, decide_true, ite_true]
      exact ⟨nofun, fun ⟨_, hle⟩ => (Std.not_le_of_gt h hle).elim⟩
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      by_cases hm : S.observables.deg i = S.state.m
      · simp only [hm, ite_true]
        exact ⟨nofun, fun ⟨hlt, _⟩ => (Std.lt_irrefl (hm ▸ hlt)).elim⟩
      · simp only [hm, ite_false]
        have hlo := (S.vertexLaws.degree i).1
        exact ⟨fun _ => ⟨by grind only, Std.not_lt.mp h⟩, fun _ => trivial⟩
  -- Step 1: `indA` (block 0 is an independent set)
  have indA : ∀ i j, c i = 0 → c j = 0 → S.W i j = 0 := by
    intro i j hi hj
    have di : S.state.t < S.observables.deg i := (hc0 i).mp hi
    have dj : S.state.t < S.observables.deg j := (hc0 j).mp hj
    apply Std.le_antisymm _ (S.W_box i j).1
    apply Std.not_lt.mp; intro hij
    have bi := high_deg_gap_le_R0 S allCost over cheap di
    have bj := high_deg_gap_le_R0 S allCost over cheap dj
    rcases hind_tr with h3a | ⟨h3b_br, h3b_M⟩
    · -- Case 3a: `2 * R0 < demand` implies `D + t < deg i + deg j`
      have hsum_gt : S.state.D + S.state.t < S.observables.deg i + S.observables.deg j := by
        dsimp only [demand, State.k] at h3a
        have h1 : S.state.A * (2 * S.state.D - S.observables.deg i - S.observables.deg j) <
            S.state.A * (S.state.D - S.state.t) := by grind only
        have h2 := cancelPosLt hA_pos h1
        grind only
      have hdisj (z : Fin n) : S.W i z + S.W j z ≤ 1 := by
        by_cases h1 : 0 < S.W i z
        · by_cases h2 : 0 < S.W j z
          · have hcap := S.W_cap (i, j, z) ⟨hij, h2, S.W_sym z i ▸ h1⟩
            unfold slots at hcap
            change S.observables.deg i + S.observables.deg j + S.observables.deg z ≤ S.β at hcap
            have hz := (S.vertexLaws.degree z).1
            rw [← hβ, idβ] at hcap
            grind only
          · have := (S.W_box j z).1; have := (S.W_box i z).2; grind only
        · have := (S.W_box i z).1; have := (S.W_box j z).2; grind only
      have hm := S.vMoment.mono hdisj
      rw [S.vMoment.add, S.vMoment.constVal, S.graphRows.one] at hm
      change S.observables.deg i + S.observables.deg j ≤ 1 * 1 at hm
      grind only
    · -- Case 3b: `2 * R0 < T * bridge ∧ 2 * R0 < A * M` forces a common `isJ` neighbor
      have hsum_gt : S.state.D + S.state.m < S.observables.deg i + S.observables.deg j := by
        dsimp only [State.M] at h3b_M
        have h1 : S.state.A * (2 * S.state.D - S.observables.deg i - S.observables.deg j) <
            S.state.A * (S.state.D - S.state.m) := by grind only
        have h2 := cancelPosLt hA_pos h1
        grind only
      have missJ (u : Fin n) (hu : S.state.t < S.observables.deg u) :
          S.state.T * S.vMoment.val (fun z => (1 - S.W u z) * indJ S z) ≤ R0 S.state := by
        have hpt (z : Fin n) :
            neut S z * S.W u z + S.state.T * indH0 S z +
              S.state.T * ((1 - S.W u z) * indJ S z) ≤ neut S z := by
          have hp := (S.vertexLaws.price z).2
          have hw := S.W_box u z
          dsimp only [indH0, indJ, neut]
          by_cases hH : isH0 S z
          · have hnotJ : ¬ isJ S z := fun hJ => by
              have := hH.1; have := hJ.1; have := S.vertexLaws.interior.tD; grind only
            rw [ite_eq_left hH, ite_eq_right hnotJ]
            have hzero := highMiss_all S over hH.1 hu
            rw [S.W_sym u z, hzero]
            have hA := hH.2
            dsimp only [State.A, State.T] at hA ⊢
            grind only
          · rw [ite_eq_right hH]
            by_cases hJ : isJ S z
            · rw [ite_eq_left hJ]
              have hA := hJ.2.1
              have h1 := OrderedRing.mul_nonneg
                (show 0 ≤ S.state.q - S.observables.price z - S.state.T by
                  dsimp only [State.A, State.T] at hA ⊢; grind only)
                (show 0 ≤ 1 - S.W u z by grind only)
              grind only
            · rw [ite_eq_right hJ]
              have := OrderedRing.mul_nonneg
                (show 0 ≤ S.state.q - S.observables.price z by grind only)
                (show 0 ≤ 1 - S.W u z by grind only)
              grind only
        have hm := S.vMoment.mono hpt
        rw [S.vMoment.add, S.vMoment.add, S.vMoment.scale, S.vMoment.scale,
          mean_neut S] at hm
        dsimp only [neut] at hm
        rw [neutral_row S (allCost u)] at hm
        have hT := OrderedRing.mul_le_mul_of_nonneg_left hmuH0 (Std.le_of_lt hT_pos)
        have hAu := OrderedRing.mul_nonneg (Std.le_of_lt hA_pos)
          (show 0 ≤ S.state.D - S.observables.deg u by have := (S.vertexLaws.degree u).2; grind only)
        dsimp only [R0, State.Z] at *
        grind only
      have mi := missJ i di
      have mj := missJ j dj
      have hTJ := OrderedRing.mul_le_mul_of_nonneg_left hmuJ (Std.le_of_lt hT_pos)
      have hpos_val : 0 < S.vMoment.val (fun z => (S.W i z + S.W j z - 1) * indJ S z) := by
        apply cancelPosLt hT_pos
        have eq : (fun z => (S.W i z + S.W j z - 1) * indJ S z) =
            fun z => indJ S z - (1 - S.W i z) * indJ S z - (1 - S.W j z) * indJ S z :=
          funext fun _ => by grind only
        rw [eq, S.vMoment.sub, S.vMoment.sub]
        grind only
      have hpos_sum : 0 < fsum (fun z => S.μ z * ((S.W i z + S.W j z - 1) * indJ S z)) := hpos_val
      have hex : ∃ z : Fin n, 0 < S.μ z * ((S.W i z + S.W j z - 1) * indJ S z) := by
        apply Classical.byContradiction; intro hno
        have hle : fsum (fun z => S.μ z * ((S.W i z + S.W j z - 1) * indJ S z)) ≤
            fsum (fun _ : Fin n => (0 : F)) :=
          fsum_mono fun z => Std.not_lt.mp fun hp => hno ⟨z, hp⟩
        rw [fsum_const] at hle
        grind only
      obtain ⟨z, hz⟩ := hex
      have hz_pos : 0 < (S.W i z + S.W j z - 1) * indJ S z :=
        cancelPosLt (S.μ_pos z) (by grind only)
      by_cases hJz : isJ S z
      · rw [indJ, ite_eq_left hJz, Semiring.mul_one] at hz_pos
        have hi_z : 0 < S.W i z := by have := (S.W_box j z).2; grind only
        have hj_z : 0 < S.W j z := by have := (S.W_box i z).2; grind only
        have hcap := S.W_cap (i, j, z) ⟨hij, hj_z, S.W_sym z i ▸ hi_z⟩
        unfold slots at hcap
        change S.observables.deg i + S.observables.deg j + S.observables.deg z ≤ S.β at hcap
        rw [hJz.1, ← hβ, idβ] at hcap
        grind only
      · rw [indJ, ite_eq_right hJz, Semiring.mul_zero] at hz_pos
        exact Std.lt_irrefl hz_pos
  -- Step 2: every `(D, t)` occupied pair misses block 2 (gives `bridgeRow` and `isJ` miss)
  have pair_miss_c2 : ∀ a x u, S.observables.deg a = S.state.D →
      S.observables.deg x = S.state.t → 0 < S.W a x → c u = 2 → S.W u x = 0 := by
    intro a x u da dx hax hu
    obtain ⟨hm_u, ht_u⟩ := (hc2 u).mp hu
    apply Std.le_antisymm _ (S.W_box u x).1
    apply Std.not_lt.mp; intro hux
    have hb := pair_miss_deg_bound S allCost sat over cheap hax da dx hm_u (S.W_sym u x ▸ hux)
    have hdem : demand S.state ≤ S.state.A * (S.state.D - S.observables.deg u) := by
      dsimp only [demand, State.k]
      exact OrderedRing.mul_le_mul_of_nonneg_left (by grind only) (Std.le_of_lt hA_pos)
    grind only
  have bridgeRow : ∃ j, S.observables.deg j = S.state.t ∧ ∀ i, c i = 2 → S.W j i = 0 :=
    ⟨S.j, hdj, fun i hi => by
      rw [S.W_sym]
      exact pair_miss_c2 S.h S.j i hdh hdj S.anchor_tight.1.1 hi⟩
  -- Step 3: `positiveAngle`
  have a_pos : 0 < (blockMoment S c 0).mass := by
    change 0 < fsum (fun i => (if c i = 0 then S.μ i else 0) * 1)
    apply (fsum_pos_iff (fun i => by
      split
      · simpa only [Semiring.mul_one] using Std.le_of_lt (S.μ_pos i)
      · simp only [Semiring.zero_mul]; exact Std.le_refl _)).mpr
    have hSh : c S.h = 0 := (hc0 S.h).mpr (hdh.symm ▸ S.vertexLaws.interior.tD)
    exact ⟨S.h, by rw [ite_eq_left hSh, Semiring.mul_one]; exact S.μ_pos S.h⟩
  have a_eq : (blockMoment S c 0).mass = S.vMoment.val (fun i => if c i = 0 then 1 else 0) := by
    change fsum (fun i => (if c i = 0 then S.μ i else 0) * 1) =
      fsum (fun i => S.μ i * (if c i = 0 then 1 else 0))
    exact fsum_congr fun i => by split <;> grind only
  have ah_eq : (blockMoment S c 0).val S.observables.deg =
      S.vMoment.val (fun i => if c i = 0 then S.observables.deg i else 0) := by
    change fsum (fun i => (if c i = 0 then S.μ i else 0) * S.observables.deg i) =
      fsum (fun i => S.μ i * (if c i = 0 then S.observables.deg i else 0))
    exact fsum_congr fun i => by split <;> grind only
  have positiveAngle :
      (blockMoment S c 0).mass * (1 - S.state.t) < (blockMoment S c 0).val S.observables.deg := by
    rcases hangle_tr with h4a | h4b
    · -- Case 4a: `R0 < A * g` implies `1 - t < deg i` on every block-0 cell
      have hgt (i : Fin n) (hi : c i = 0) : 1 - S.state.t < S.observables.deg i := by
        have bi := high_deg_gap_le_R0 S allCost over cheap ((hc0 i).mp hi)
        have hlt : S.state.A * (S.state.D - S.observables.deg i) < S.state.A * S.state.g :=
          Std.lt_of_le_of_lt bi h4a
        have hc := cancelPosLt hA_pos hlt
        dsimp only [State.D, State.t] at hc ⊢
        grind only
      have hdiff_pos : 0 < (blockMoment S c 0).val S.observables.deg -
          (blockMoment S c 0).mass * (1 - S.state.t) := by
        have eq : (blockMoment S c 0).val S.observables.deg -
            (blockMoment S c 0).mass * (1 - S.state.t) =
            fsum (fun i => if c i = 0 then S.μ i * (S.observables.deg i - (1 - S.state.t)) else 0) := by
          change fsum (fun i => (if c i = 0 then S.μ i else 0) * S.observables.deg i) -
              fsum (fun i => (if c i = 0 then S.μ i else 0) * 1) * (1 - S.state.t) = _
          rw [show fsum (fun i => (if c i = 0 then S.μ i else 0) * 1) * (1 - S.state.t) =
            (1 - S.state.t) * fsum (fun i => (if c i = 0 then S.μ i else 0) * 1) by grind only,
            ← fsum_scale, ← fsum_sub]
          exact fsum_congr fun i => by split <;> grind only
        rw [eq]
        apply (fsum_pos_iff (fun i => by
          by_cases hi : c i = 0
          · rw [ite_eq_left hi]
            exact OrderedRing.mul_nonneg (Std.le_of_lt (S.μ_pos i))
              (Std.le_of_lt (by have := hgt i hi; grind only))
          · rw [ite_eq_right hi]; exact Std.le_refl _)).mpr
        have hSh : c S.h = 0 := (hc0 S.h).mpr (hdh.symm ▸ S.vertexLaws.interior.tD)
        exact ⟨S.h, by
          rw [ite_eq_left hSh]
          exact OrderedRing.mul_pos (S.μ_pos S.h) (by have := hgt S.h hSh; grind only)⟩
      grind only
    · -- Case 4b: `1 < 2 * t + h0 * k / (1 - D)`
      have a_le_1mD : (blockMoment S c 0).mass ≤ 1 - S.state.D := by
        have hSh : c S.h = 0 := (hc0 S.h).mpr (hdh.symm ▸ S.vertexLaws.interior.tD)
        have hpt (i : Fin n) : S.W S.h i + (if c i = 0 then 1 else 0) ≤ 1 := by
          by_cases hi : c i = 0
          · rw [ite_eq_left hi, indA S.h i hSh hi]; grind only
          · rw [ite_eq_right hi]; have := (S.W_box S.h i).2; grind only
        have hm := S.vMoment.mono hpt
        rw [S.vMoment.add, S.vMoment.constVal, S.graphRows.one, ← a_eq] at hm
        change S.observables.deg S.h + (blockMoment S c 0).mass ≤ 1 * 1 at hm
        rw [hdh] at hm
        grind only
      have h1mD_pos : 0 < 1 - S.state.D := Std.lt_of_lt_of_le a_pos a_le_1mD
      have hdeg_lo : S.state.t * (blockMoment S c 0).mass + S.state.k * h0 S.state ≤
          (blockMoment S c 0).val S.observables.deg := by
        have hpt (i : Fin n) :
            S.state.t * (if c i = 0 then 1 else 0) + S.state.k * indH0 S i ≤
              (if c i = 0 then S.observables.deg i else 0) := by
          dsimp only [indH0, State.k]
          by_cases hH : isH0 S i
          · have hc0i : c i = 0 := (hc0 i).mpr (hH.1 ▸ S.vertexLaws.interior.tD)
            rw [ite_eq_left hH, ite_eq_left hc0i, hH.1]; grind only
          · rw [ite_eq_right hH]
            by_cases hc0i : c i = 0
            · rw [ite_eq_left hc0i]; have := (hc0 i).mp hc0i; grind only
            · rw [ite_eq_right hc0i]; grind only
        have hm := S.vMoment.mono hpt
        rw [S.vMoment.add, S.vMoment.scale, S.vMoment.scale, ← a_eq, ← ah_eq] at hm
        have hk := OrderedRing.mul_le_mul_of_nonneg_left hmuH0
          (Std.le_of_lt S.vertexLaws.interior.signs.2.2.2.2.1)
        grind only
      have hk_pos : 0 < S.state.k := S.vertexLaws.interior.signs.2.2.2.2.1
      by_cases h12t : 0 < 1 - 2 * S.state.t
      · have hmul := OrderedRing.mul_lt_mul_of_pos_right h4b h1mD_pos
        have hdiv := div_mul_cancel_pos (h0 S.state * S.state.k) h1mD_pos
        have hmul' : 1 - S.state.D <
            2 * S.state.t * (1 - S.state.D) + h0 S.state * S.state.k := by
          grind only
        have ha_mul := OrderedRing.mul_le_mul_of_nonneg_right a_le_1mD (Std.le_of_lt h12t)
        grind only
      · have hhk := OrderedRing.mul_pos hk_pos h0_pos
        have ha_le := OrderedRing.mul_le_mul_of_nonneg_left
          (show 1 - S.state.t ≤ S.state.t by grind only) (Std.le_of_lt a_pos)
        grind only
  -- Step 4: `HiddenBlockMisses`
  have hidden : HiddenBlockMisses S c S.state.m S.state.t := by
    intro i j hi hj hij hsum
    dsimp only
    let a := (blockMoment S c 0).mass
    let e := fun u => a - (blockMoment S c 0).val (S.W u)
    let g := fun u => (blockMoment S c 2).val (S.W u)
    have h0_sub (z : Fin n) : isH0 S z → c z = 0 := fun hH =>
      (hc0 z).mpr (hH.1 ▸ S.vertexLaws.interior.tD)
    have e_eq (u : Fin n) : e u = S.vMoment.val (fun z => if c z = 0 then 1 - S.W u z else 0) := by
      dsimp only [e, a]
      change fsum (fun z => (if c z = 0 then S.μ z else 0) * 1) -
          fsum (fun z => (if c z = 0 then S.μ z else 0) * S.W u z) =
        fsum (fun z => S.μ z * (if c z = 0 then 1 - S.W u z else 0))
      rw [← fsum_sub]
      exact fsum_congr fun z => by split <;> grind only
    have disj_H0 (z : Fin n) (hH : isH0 S z) : S.W i z + S.W j z ≤ 1 := by
      by_cases h1 : 0 < S.W i z
      · by_cases h2 : 0 < S.W j z
        · have hcap := S.W_cap (z, i, j) ⟨S.W_sym i z ▸ h1, hij, h2⟩
          unfold slots at hcap
          change S.observables.deg z + S.observables.deg i + S.observables.deg j ≤ S.β at hcap
          rw [hH.1, ← hβ, idβ] at hcap
          grind only
        · have := (S.W_box j z).1; have := (S.W_box i z).2; grind only
      · have := (S.W_box i z).1; have := (S.W_box j z).2; grind only
    have h0_le_sum : h0 S.state ≤ e i + e j := by
      have hpt (z : Fin n) :
          indH0 S z ≤ (if c z = 0 then 1 - S.W i z else 0) + (if c z = 0 then 1 - S.W j z else 0) := by
        dsimp only [indH0]
        by_cases hH : isH0 S z
        · have hc0z := h0_sub z hH
          rw [ite_eq_left hH, ite_eq_left hc0z]
          have := disj_H0 z hH; grind only
        · rw [ite_eq_right hH]
          by_cases hc0z : c z = 0
          · rw [ite_eq_left hc0z]; have := (S.W_box i z).2; have := (S.W_box j z).2; grind only
          · rw [ite_eq_right hc0z]; grind only
      have hm := S.vMoment.mono hpt
      rw [S.vMoment.add, ← e_eq i, ← e_eq j] at hm
      exact Std.le_trans hmuH0 hm
    rcases hhidden_tr with h5a | h5b
    · -- Case 5a: `1 < 2 * h0 + ell + bridge` gives `g u ≤ e i + e j` for `u ∈ {i, j}`
      left
      have g_bound (u : Fin n) (hu : c u = 2) : g u ≤ e i + e j := by
        have hpt (z : Fin n) :
            (if c z = 2 then S.W u z else 0) + indH0 S z + indL S z + indJ S z ≤ 1 := by
          dsimp only [indH0, indL, indJ]
          by_cases hH : isH0 S z
          · have hc0z := h0_sub z hH
            have hne2 : c z ≠ 2 := by rw [hc0z]; decide
            have hnotL : ¬ isL S z := fun hL => by
              dsimp only [isL] at hL
              have := hH.1; have := S.vertexLaws.interior.mt; have := S.vertexLaws.interior.tD; grind only
            have hnotJ : ¬ isJ S z := fun hJ => by
              have := hH.1; have := hJ.1; have := S.vertexLaws.interior.tD; grind only
            rw [ite_eq_right hne2, ite_eq_left hH, ite_eq_right hnotL, ite_eq_right hnotJ]; grind only
          · rw [ite_eq_right hH]
            by_cases hL : isL S z
            · have hc1z : c z = 1 := (hc1 z).mpr hL
              have hne2 : c z ≠ 2 := by rw [hc1z]; decide
              have hnotJ : ¬ isJ S z := fun hJ => by
                dsimp only [isL] at hL
                have := hJ.1; have := S.vertexLaws.interior.mt; grind only
              rw [ite_eq_right hne2, ite_eq_left hL, ite_eq_right hnotJ]; grind only
            · rw [ite_eq_right hL]
              by_cases hJ : isJ S z
              · have ⟨dx, _, a', da', hax'⟩ := hJ
                have hzero := pair_miss_c2 a' z u da' dx hax' hu
                rw [ite_eq_left hJ, hzero]
                split <;> grind only
              · rw [ite_eq_right hJ]
                split
                · have := (S.W_box u z).2; grind only
                · grind only
        have hm := S.vMoment.mono hpt
        rw [S.vMoment.add, S.vMoment.add, S.vMoment.add, S.vMoment.constVal, S.graphRows.one] at hm
        have g_eq : g u = S.vMoment.val (fun z => if c z = 2 then S.W u z else 0) := by
          change fsum (fun z => (if c z = 2 then S.μ z else 0) * S.W u z) =
            fsum (fun z => S.μ z * (if c z = 2 then S.W u z else 0))
          exact fsum_congr fun z => by split <;> grind only
        rw [← g_eq] at hm
        grind only
      exact ⟨g_bound i hi, g_bound j hj⟩
    · -- Case 5b: `HiddenEdgeSufficient S.state` via `hiddenEdge_quadratic`
      right
      have l_pos : 0 < (blockMoment S c 1).mass := by
        change 0 < fsum (fun z => (if c z = 1 then S.μ z else 0) * 1)
        apply (fsum_pos_iff (fun z => by
          split
          · simpa only [Semiring.mul_one] using Std.le_of_lt (S.μ_pos z)
          · simp only [Semiring.zero_mul]; exact Std.le_refl _)).mpr
        have hSl : c S.l = 1 := (hc1 S.l).mpr hdl
        exact ⟨S.l, by rw [ite_eq_left hSl, Semiring.mul_one]; exact S.μ_pos S.l⟩
      have g_nn : 0 ≤ (blockMoment S c 2).mass := by
        change 0 ≤ fsum (fun z => (if c z = 2 then S.μ z else 0) * 1)
        exact fsum_nonneg fun z => by
          split
          · simpa only [Semiring.mul_one] using Std.le_of_lt (S.μ_pos z)
          · simp only [Semiring.zero_mul]; exact Std.le_refl _
      have size_eq : a + (blockMoment S c 1).mass + (blockMoment S c 2).mass = 1 := by
        dsimp only [a]
        change fsum (fun z => (if c z = 0 then S.μ z else 0) * 1) +
            fsum (fun z => (if c z = 1 then S.μ z else 0) * 1) +
            fsum (fun z => (if c z = 2 then S.μ z else 0) * 1) = 1
        rw [← fsum_add, ← fsum_add]
        have eq : fsum (fun z =>
            (if c z = 0 then S.μ z else 0) * 1 + (if c z = 1 then S.μ z else 0) * 1 +
              (if c z = 2 then S.μ z else 0) * 1) = fsum S.μ := by
          apply fsum_congr; intro z
          have h1 := fin3_sum (c z) (S.μ z)
          grind only
        rw [eq, S.μ_one]
      have cap_a : (blockMoment S c 0).val S.observables.deg ≤ a * (1 - a) := by
        have hdeg_le (u : Fin n) (hu : c u = 0) : S.observables.deg u ≤ 1 - a := by
          have hpt (z : Fin n) : S.W u z + (if c z = 0 then 1 else 0) ≤ 1 := by
            by_cases hz : c z = 0
            · rw [ite_eq_left hz, indA u z hu hz]; grind only
            · rw [ite_eq_right hz]; have := (S.W_box u z).2; grind only
          have hm := S.vMoment.mono hpt
          rw [S.vMoment.add, S.vMoment.constVal, S.graphRows.one, ← a_eq] at hm
          change S.observables.deg u + a ≤ 1 * 1 at hm
          grind only
        have hval : (blockMoment S c 0).val S.observables.deg ≤
            (blockMoment S c 0).val (fun _ => 1 - a) := by
          change fsum (fun z => (if c z = 0 then S.μ z else 0) * S.observables.deg z) ≤
            fsum (fun z => (if c z = 0 then S.μ z else 0) * (1 - a))
          apply fsum_mono; intro z
          by_cases hz : c z = 0
          · rw [ite_eq_left hz]
            exact OrderedRing.mul_le_mul_of_nonneg_left (hdeg_le z hz) (Std.le_of_lt (S.μ_pos z))
          · rw [ite_eq_right hz, Semiring.zero_mul, Semiring.zero_mul]; exact Std.le_refl _
        rw [(blockMoment S c 0).constVal] at hval
        change _ ≤ (1 - a) * a at hval
        grind only
      have res_le : (blockMoment S c 2).val S.observables.deg ≤
          S.state.t * (blockMoment S c 2).mass := by
        have hval : (blockMoment S c 2).val S.observables.deg ≤
            (blockMoment S c 2).val (fun _ => S.state.t) := by
          change fsum (fun z => (if c z = 2 then S.μ z else 0) * S.observables.deg z) ≤
            fsum (fun z => (if c z = 2 then S.μ z else 0) * S.state.t)
          apply fsum_mono; intro z
          by_cases hz : c z = 2
          · rw [ite_eq_left hz]
            exact OrderedRing.mul_le_mul_of_nonneg_left ((hc2 z).mp hz).2 (Std.le_of_lt (S.μ_pos z))
          · rw [ite_eq_right hz, Semiring.zero_mul, Semiring.zero_mul]; exact Std.le_refl _
        rw [(blockMoment S c 2).constVal] at hval
        exact hval
      have half_eq : (blockMoment S c 0).val S.observables.deg +
          S.state.m * (blockMoment S c 1).mass +
          (blockMoment S c 2).val S.observables.deg = 1 / 2 := by
        have h1eq : S.state.m * (blockMoment S c 1).mass =
            (blockMoment S c 1).val S.observables.deg := by
          rw [← (blockMoment S c 1).constVal]
          change fsum (fun z => (if c z = 1 then S.μ z else 0) * S.state.m) =
            fsum (fun z => (if c z = 1 then S.μ z else 0) * S.observables.deg z)
          apply fsum_congr; intro z
          by_cases hz : c z = 1
          · rw [ite_eq_left hz, (hc1 z).mp hz]
          · rw [ite_eq_right hz, Semiring.zero_mul, Semiring.zero_mul]
        rw [h1eq]
        change fsum (fun z => (if c z = 0 then S.μ z else 0) * S.observables.deg z) +
            fsum (fun z => (if c z = 1 then S.μ z else 0) * S.observables.deg z) +
            fsum (fun z => (if c z = 2 then S.μ z else 0) * S.observables.deg z) = 1 / 2
        rw [← fsum_add, ← fsum_add]
        have eq : fsum (fun z =>
            (if c z = 0 then S.μ z else 0) * S.observables.deg z +
              (if c z = 1 then S.μ z else 0) * S.observables.deg z +
              (if c z = 2 then S.μ z else 0) * S.observables.deg z) =
            S.vMoment.val S.observables.deg := by
          apply fsum_congr; intro z
          have h1 := fin3_sum (c z) (S.μ z)
          grind only
        rw [eq, S.graphRows.mean]
      have hspoke : 0 < S.state.t - a :=
        spoke_pos_of_half_local l_pos g_nn S.vertexLaws.interior.mt size_eq cap_a res_le half_eq
      have h0_le_a : h0 S.state ≤ a := by
        have hm := S.vMoment.mono (f := indH0 S) (g := fun z => if c z = 0 then 1 else 0)
          (fun z => by
            dsimp only [indH0]
            by_cases hH : isH0 S z
            · rw [ite_eq_left hH, ite_eq_left (h0_sub z hH)]; exact Std.le_refl _
            · rw [ite_eq_right hH]; split <;> grind only)
        rw [← a_eq] at hm
        exact Std.le_trans hmuH0 hm
      have e_lo (u v : Fin n) (hv : c v = 2) (hdisj : ∀ z, isH0 S z → S.W u z + S.W v z ≤ 1) :
          (demand S.state - R0 S.state) / S.state.T ≤ e u := by
        have hhit := h0_hit_clipped S allCost cheap v
        have hdem : demand S.state ≤ S.state.A * (S.state.D - S.observables.deg v) := by
          dsimp only [demand, State.k]
          exact OrderedRing.mul_le_mul_of_nonneg_left
            (show S.state.D - S.state.t ≤ S.state.D - S.observables.deg v by
              have := ((hc2 v).mp hv).2; grind only) (Std.le_of_lt hA_pos)
        have hmiss_le : S.vMoment.val (fun z => S.W v z * indH0 S z) ≤ e u := by
          rw [e_eq u]
          apply S.vMoment.mono; intro z
          dsimp only [indH0]
          by_cases hH : isH0 S z
          · rw [ite_eq_left hH, ite_eq_left (h0_sub z hH)]
            have := hdisj z hH; grind only
          · rw [ite_eq_right hH, Semiring.mul_zero]
            split
            · have := (S.W_box u z).2; grind only
            · exact Std.le_refl _
        apply divLe hT_pos
        have := OrderedRing.mul_le_mul_of_nonneg_left hmiss_le (Std.le_of_lt hT_pos)
        grind only
      have ei_lo := e_lo i j hj disj_H0
      have ej_lo := e_lo j i hi (fun z hH => by have := disj_H0 z hH; grind only)
      let jv := if h0 S.state / 2 ≤ (demand S.state - R0 S.state) / S.state.T
        then h0 S.state / 2 else (demand S.state - R0 S.state) / S.state.T
      have hquad := hiddenEdge_quadratic h0_pos hT_pos h5b
      dsimp only at hquad
      have hta_pos : 0 ≤ S.state.t - h0 S.state := by grind only
      rw [ite_eq_left hta_pos] at hquad
      have jv_pos : 0 < jv := by
        dsimp only [jv]
        split
        · have := div_mul_cancel_pos (h0 S.state) (by grind only : (0 : F) < 2)
          apply cancelPosLt (by grind only : (0 : F) < 2); grind only
        · have h5 := h5b.2
          have hT0 := OrderedRing.mul_pos hT_pos h0_pos
          have hdR : 0 < demand S.state - R0 S.state := by grind only
          rw [Field.div_eq_mul_inv]
          exact OrderedRing.mul_pos hdR (Field.IsOrdered.inv_pos_iff.mpr hT_pos)
      have jv_le_ei : jv ≤ e i := by dsimp only [jv]; split <;> grind only
      have jv_le_ej : jv ≤ e j := by dsimp only [jv]; split <;> grind only
      have hprod : jv * (h0 S.state - jv) ≤ e i * e j := by
        have h1 := OrderedRing.mul_nonneg (show 0 ≤ e i - jv by grind only)
          (show 0 ≤ e j - jv by grind only)
        have h2 := OrderedRing.mul_le_mul_of_nonneg_left h0_le_sum (Std.le_of_lt jv_pos)
        grind only
      have hsq : (S.state.t - a) * (S.state.t - a) ≤
          (S.state.t - h0 S.state) * (S.state.t - h0 S.state) := by
        have h1 := OrderedRing.mul_le_mul_of_nonneg_left
          (show S.state.t - a ≤ S.state.t - h0 S.state by grind only) (Std.le_of_lt hspoke)
        have h2 := OrderedRing.mul_le_mul_of_nonneg_right
          (show S.state.t - a ≤ S.state.t - h0 S.state by grind only) hta_pos
        exact Std.le_trans h1 h2
      exact Std.le_trans hsq (Std.le_trans hquad hprod)
  exact localApexCut_of_strict_q S H sat hq
    (fun i hi => decide_eq_true hi)
    (fun i hi => Std.le_of_lt (of_decide_eq_true hi))
    indA bridgeRow positiveAngle hidden

end ApexCutClosure

/-!
================================================================================
SECTION 6: DIRECT CLOSURE OF `ProfileBridges.tinyWings` & `ProfileBridges.tinyHigh`
================================================================================
-/

section ProfileClosures

private theorem bandBills_of_marked {x : Profile R}
    (d : UpperCutoffAndLowerStripBridge.MarkedData x) :
    BandBills (MarkedToLP.state x) :=
  bandBillsFromMarks d.graph d.marginal d.unit d.rows d.roles d.saturated d.near d.bottomIntegral

/-- Direct discharge of `ProfileBridges.tinyWings` from `F : HalfSupportFace`,
`marks : MarkedData F.profile`, and bottom saturation `sat` (no multi-top tie
or `HalfSupportLeaf4Extra` required). -/
theorem halfSupport_tinyWings_of_marked_sat (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (marks : UpperCutoffAndLowerStripBridge.MarkedData F.profile)
    (sat : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q)
    (hlo : 182 / 125 < F.profile.β) (hhi : F.profile.β ≤ Numeric.tinyScoreCeiling)
    (hw : F.profile.w < (3 / 500) * F.profile.s) :
    WingPayments (MarkedToLP.state F.profile) := by
  let S := halfSupport_to_step F ctx leaf sat
  have halign := halfSupport_to_step_align F ctx leaf sat
  have hfacts := halfSupport_to_step_facts F ctx leaf sat
  exact StepKKTToLeaf4TinyBills.tinyWings S halign marks
    hfacts.2.2.1 hfacts.2.2.2.2.1 ctx leaf hlo hhi hw

/-- Direct discharge of `ProfileBridges.tinyHigh` from `F : HalfSupportFace`,
`marks : MarkedData F.profile`, and bottom saturation `sat` (no `Selected`, no
`HalfSupportLeaf4Extra`, and zero geometric residuals). -/
theorem halfSupport_tinyHigh_of_marked_sat (F : HalfSupportFace)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (marks : UpperCutoffAndLowerStripBridge.MarkedData F.profile)
    (sat : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q)
    (hhi : Numeric.tinyScoreCeiling < F.profile.β)
    (hw : F.profile.w < (3 / 500) * F.profile.s) :
    Tiny3011Bridge F.profile := by
  let S := halfSupport_to_step F ctx leaf sat
  have halign := halfSupport_to_step_align F ctx leaf sat
  have hfacts := halfSupport_to_step_facts F ctx leaf sat
  obtain ⟨hμ, hW, allCost, bridges, mix, satS⟩ := hfacts
  have billsX : BandBills (MarkedToLP.state F.profile) := bandBills_of_marked marks
  have billsS : BandBills S.state := halign.symm ▸ billsX
  have over : 1 < S.state.D + S.state.t := by
    have hDt := (halfSupportFace_unconditional_laws F).2.2.2.2.2.2.2.2.2.2.2.1
    rw [halign]
    dsimp only [MarkedToLP.state, State.D, State.t, MasterGlue.Profile.t] at hDt ⊢
    grind only
  have hβ_lo : (263 : R) / 182 ≤ F.profile.β := by
    dsimp only [Numeric.tinyScoreCeiling] at hhi; grind only
  have hqS : (1 : R) / 2 < S.state.q := by
    rw [halign]
    exact halfSupport_strict_q F ctx leaf sat billsX hβ_lo
  have ha_pos : 0 < S.state.a := by
    have hs := F.hs_pos
    have hws : S.state.w < (3 / 500) * S.state.s := by rw [halign]; exact hw
    have hsp : 0 < S.state.s := by rw [halign]; exact hs
    dsimp only [State.a]; grind only
  have db : Closed (361227 / 10000000) S.state.d (37 / 1000) := by
    rw [halign]
    have hlt := ctx.below
    have enc := Real1033.decimal_enclosure.2
    dsimp only [MarkedToLP.state, Numeric.tinyScoreCeiling] at hhi ⊢
    change F.profile.β < Real1033.rootWitness.y₀ at hlt
    exact ⟨by grind only, by grind only⟩
  have sb : 23 / 1000 < S.state.s ∧ S.state.s ≤ 1 / 6 := by
    rw [halign]; exact ⟨leaf.floor, leaf.size.2⟩
  have wb : Closed 0 S.state.w ((6 / 1000) * S.state.s) := by
    rw [halign]
    have h0 := leaf.neither.1
    have h35 : (3 : R) / 500 = 6 / 1000 := by
      have h1 := div_mul_cancel_pos (3 : R) (by grind only : (0 : R) < 500)
      have h2 := div_mul_cancel_pos (6 : R) (by grind only : (0 : R) < 1000)
      grind only
    exact ⟨h0, by change F.profile.w ≤ (6 / 1000) * F.profile.s; rw [← h35]; exact Std.le_of_lt hw⟩
  have wingsS : WingPayments S.state :=
    wings_of_equal_row_cost S allCost mix over billsS.wingTop
  have forced : S.state.s - S.state.α < 2 * S.state.b + S.state.w :=
    Tiny3011.allTopsForced db sb wb billsS wingsS
  have cheap : TopCheap S.state S.observables S.marks true :=
    marked_tops_cheap S satS bridges (fun r _ _ => allCost (S.marks r).i) over forced
  exact StepKKTToLeaf4TinyBills.tinyHigh S halign marks allCost bridges satS
    (fun tr =>
      let H : Fin F.m → Bool := fun i => decide (S.state.t < S.observables.deg i)
      ⟨H, H,
        localApexCut_of_apexTrigger S allCost satS bridges over hqS ha_pos cheap tr,
        faceBotProfile_cutMatch F.hm F.one F.W F.β F.w S hμ hW halign H
          (fun i hi => Std.le_of_lt (of_decide_eq_true hi))⟩)
    (fun tr => noMiddleCoverPartner_of_uncentered S allCost satS bridges over cheap tr)
    ctx leaf hhi hw

/-- **Zero-Residual Closure of `ProfileBridges.tinyWings` ( `HalfSupportNonMarkedBridges.tinyWings`)**:
discharged directly from `F : HalfSupportFace` and `hm : HalfSupportLeaf4MarkedResidual F`
alone (matching ` ProfileBridges.tinyWings` and ` HalfSupportNonMarkedBridges.tinyWings`
by `rfl`). -/
theorem halfSupport_tinyWings_of_leaf4Marked (F : HalfSupportFace)
    (hm : HalfSupportLeaf4MarkedResidual F) :
    MasterContext F.profile realY0 → Leaf4 F.profile →
    182 / 125 < F.profile.β → F.profile.β ≤ Numeric.tinyScoreCeiling →
    F.profile.w < (3 / 500) * F.profile.s → WingPayments (MarkedToLP.state F.profile) := by
  intro ctx leaf hlo hhi hw
  have sat := hm.bottomSat ctx leaf
  have ceil : ∀ i, price F.μ F.w i ≤ price F.μ F.w F.bot :=
    ceiling_of_bottom_saturation F.hm F.hp F.feas.2.1 F.face ctx sat
  obtain ⟨marks, _⟩ := halfSupport_to_marked F ceil hm ctx leaf
  exact halfSupport_tinyWings_of_marked_sat F ctx leaf marks sat hlo hhi hw

/-- **Zero-Residual Closure of `ProfileBridges.tinyHigh` ( `HalfSupportNonMarkedBridges.tinyHigh`)**:
discharged directly from `F : HalfSupportFace` and `hm : HalfSupportLeaf4MarkedResidual F`
alone (matching ` ProfileBridges.tinyHigh` and ` HalfSupportNonMarkedBridges.tinyHigh`
by `rfl`). -/
theorem halfSupport_tinyHigh_of_leaf4Marked (F : HalfSupportFace)
    (hm : HalfSupportLeaf4MarkedResidual F) :
    MasterContext F.profile realY0 → Leaf4 F.profile →
    Numeric.tinyScoreCeiling < F.profile.β →
    F.profile.w < (3 / 500) * F.profile.s → Tiny3011Bridge F.profile := by
  intro ctx leaf hhi hw
  have sat := hm.bottomSat ctx leaf
  have ceil : ∀ i, price F.μ F.w i ≤ price F.μ F.w F.bot :=
    ceiling_of_bottom_saturation F.hm F.hp F.feas.2.1 F.face ctx sat
  obtain ⟨marks, _⟩ := halfSupport_to_marked F ceil hm ctx leaf
  exact halfSupport_tinyHigh_of_marked_sat F ctx leaf marks sat hhi hw

/-- Direct ` HalfSupportLeaf4Extra` adapter closing `StepKKTToLeaf4TinyBills.halfSupport_faceBot_tinyHigh`
whenever an explicit `HalfSupportLeaf4Extra` and alignment witness are provided. -/
theorem halfSupport_faceBot_tinyHigh_from_extra {k : Nat} (F : HalfSupportFace)
    (E : HalfSupportLeaf4Extra k F.μ F.one F.W F.β F.w F.equalRowCost)
    (align : (halfSupport_to_leaf4MarkedStep F.equalRowCost F.hβ_lt F.hdens E).state =
      MarkedToLP.state F.profile)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (marks : UpperCutoffAndLowerStripBridge.MarkedData F.profile)
    (sat : ∀ i, (halfSupport_to_leaf4MarkedStep F.equalRowCost F.hβ_lt F.hdens E).observables.deg i =
      (halfSupport_to_leaf4MarkedStep F.equalRowCost F.hβ_lt F.hdens E).state.m →
      (halfSupport_to_leaf4MarkedStep F.equalRowCost F.hβ_lt F.hdens E).observables.price i =
      (halfSupport_to_leaf4MarkedStep F.equalRowCost F.hβ_lt F.hdens E).state.q)
    (hhi : Numeric.tinyScoreCeiling < F.profile.β)
    (hw : F.profile.w < (3 / 500) * F.profile.s) :
    Tiny3011Bridge F.profile := by
  let S := halfSupport_to_leaf4MarkedStep F.equalRowCost F.hβ_lt F.hdens E
  have hfacts := halfSupport_step_facts F.equalRowCost F.hβ_lt F.hdens E
  obtain ⟨allCost, bridges, mix, _⟩ := hfacts
  have billsX : BandBills (MarkedToLP.state F.profile) := bandBills_of_marked marks
  have billsS : BandBills S.state := align.symm ▸ billsX
  have over : 1 < S.state.D + S.state.t := by
    have hDt := (halfSupportFace_unconditional_laws F).2.2.2.2.2.2.2.2.2.2.2.1
    rw [align]
    dsimp only [MarkedToLP.state, State.D, State.t, MasterGlue.Profile.t] at hDt ⊢
    grind only
  have satF : ∀ i, degree F.μ F.W i = F.profile.m → price F.μ F.w i = F.profile.star.q := by
    intro i hi
    have hmEq : S.state.m = F.profile.m := by
      rw [align]
      dsimp only [MarkedToLP.state, State.m, MasterGlue.Profile.t]; grind only
    have hqEq : S.state.q = F.profile.star.q := by
      rw [align]; rfl
    have h := sat i (by change degree F.μ F.W i = S.state.m; rw [hmEq]; exact hi)
    change price F.μ F.w i = S.state.q at h
    rw [hqEq] at h
    exact h
  have hβ_lo : (263 : R) / 182 ≤ F.profile.β := by
    dsimp only [Numeric.tinyScoreCeiling] at hhi; grind only
  have hqS : (1 : R) / 2 < S.state.q := by
    rw [align]
    exact halfSupport_strict_q F ctx leaf satF billsX hβ_lo
  have ha_pos : 0 < S.state.a := by
    have hws : S.state.w < (3 / 500) * S.state.s := by rw [align]; exact hw
    have hsp : 0 < S.state.s := by rw [align]; exact F.hs_pos
    dsimp only [State.a]; grind only
  have db : Closed (361227 / 10000000) S.state.d (37 / 1000) := by
    rw [align]
    have hlt := ctx.below
    have enc := Real1033.decimal_enclosure.2
    dsimp only [MarkedToLP.state, Numeric.tinyScoreCeiling] at hhi ⊢
    change F.profile.β < Real1033.rootWitness.y₀ at hlt
    exact ⟨by grind only, by grind only⟩
  have sb : 23 / 1000 < S.state.s ∧ S.state.s ≤ 1 / 6 := by
    rw [align]; exact ⟨leaf.floor, leaf.size.2⟩
  have wb : Closed 0 S.state.w ((6 / 1000) * S.state.s) := by
    rw [align]
    have h35 : (3 : R) / 500 = 6 / 1000 := by
      have h1 := div_mul_cancel_pos (3 : R) (by grind only : (0 : R) < 500)
      have h2 := div_mul_cancel_pos (6 : R) (by grind only : (0 : R) < 1000)
      grind only
    exact ⟨leaf.neither.1, by change F.profile.w ≤ (6 / 1000) * F.profile.s; rw [← h35]; exact Std.le_of_lt hw⟩
  have wingsS : WingPayments S.state :=
    wings_of_equal_row_cost S allCost mix over billsS.wingTop
  have forced : S.state.s - S.state.α < 2 * S.state.b + S.state.w :=
    Tiny3011.allTopsForced db sb wb billsS wingsS
  have cheap : TopCheap S.state S.observables S.marks true :=
    marked_tops_cheap S sat bridges (fun r _ _ => allCost (S.marks r).i) over forced
  exact StepKKTToLeaf4TinyBills.halfSupport_faceBot_tinyHigh F.equalRowCost F.hβ_lt F.hdens E
    align marks sat
    (fun tr =>
      let H : Fin F.m → Bool := fun i => decide (S.state.t < S.observables.deg i)
      ⟨H, localApexCut_of_apexTrigger S allCost sat bridges over hqS ha_pos cheap tr⟩)
    (fun tr => noMiddleCoverPartner_of_uncentered S allCost sat bridges over cheap tr)
    ctx leaf hhi hw

/-- Definitional (`rfl`) type equality confirming that `halfSupport_tinyWings_of_leaf4Marked`
and `halfSupport_tinyHigh_of_leaf4Marked` match ` ProfileBridges.tinyWings`/`.tinyHigh`
and ` HalfSupportNonMarkedBridges.tinyWings`/`.tinyHigh` verbatim. -/
theorem profileBridges_tiny_types_rfl (F : HalfSupportFace)
    (hm : HalfSupportLeaf4MarkedResidual F) :
    ((fun (b : MasterProfileToContradiction.ProfileBridges F.profile) => b.tinyWings) =
      fun b => b.tinyWings) ∧
    ((fun (b : MasterProfileToContradiction.ProfileBridges F.profile) => b.tinyHigh) =
      fun b => b.tinyHigh) ∧
    ((fun (b : MasterProfileToContradiction.ProfileBridges F.profile) =>
      ({ b with
        tinyWings := halfSupport_tinyWings_of_leaf4Marked F hm
        tinyHigh := halfSupport_tinyHigh_of_leaf4Marked F hm } :
        MasterProfileToContradiction.ProfileBridges F.profile)) =
      fun b =>
      { b with
        tinyWings := halfSupport_tinyWings_of_leaf4Marked F hm
        tinyHigh := halfSupport_tinyHigh_of_leaf4Marked F hm }) :=
  ⟨rfl, rfl, rfl⟩

/-- Direct  residual-reduction helper: any reduced non-marked bridge package
WITHOUT `tinyWings` or `tinyHigh` immediately lifts to a full
`HalfSupportNonMarkedBridges F` using `hm : HalfSupportLeaf4MarkedResidual F`. -/
structure HalfSupportNonMarkedBridgesMinusTiny (F : HalfSupportFace) : Prop where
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
  middleShort : MasterContext F.profile realY0 → Leaf4 F.profile →
    182 / 125 < F.profile.β → F.profile.β < 14606 / 10000 →
    (3 / 500) * F.profile.s ≤ F.profile.w →
    MasterProfileToContradiction.ShortMiddle F.profile → False

/-- Lifts `HalfSupportNonMarkedBridgesMinusTiny F` + `HalfSupportLeaf4MarkedResidual F`
into the exact ` HalfSupportNonMarkedBridges F`, discharging BOTH `tinyWings`
and `tinyHigh` with zero extra hypotheses. -/
theorem halfSupport_nonMarkedBridges_of_minusTiny (F : HalfSupportFace)
    (hm : HalfSupportLeaf4MarkedResidual F)
    (rest : HalfSupportNonMarkedBridgesMinusTiny F) :
    HalfSupportNonMarkedBridges F where
  old := rest.old
  fresh := rest.fresh
  anchors := rest.anchors
  early := rest.early
  third := rest.third
  topMarks := rest.topMarks
  wings := rest.wings
  tinyWings := halfSupport_tinyWings_of_leaf4Marked F hm
  tinyHigh := halfSupport_tinyHigh_of_leaf4Marked F hm
  middleShort := rest.middleShort

end ProfileClosures

end Erdos1033.HalfSupportToLeaf4TinyClosure
