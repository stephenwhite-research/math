import Erdos1033.HalfSupportToBands1To8Complete
import Erdos1033.HalfSupportToBands1To8Refutation
import Erdos1033.HalfSupportToBand0Refutation
import Erdos1033.Leaf4RemainingBranchRows
import Erdos1033.LexSelectedToCutRemainderAndSelected
import Erdos1033.MarkedGraphonToUpperCutoffLawsV2

/-!
Unconditional Part-3 branch-scoped structural sections for Bands 1--8 of Erdos
Problem 1033 directly from `EqualRowCostFaceKKT` + `Leaf4Top` + bottom price
saturation, and lifted directly to `HalfSupportFace` via
`LexSelectedToCutRemainderAndSelected` and ` MarkedGraphonToUpperCutoffLawsV2`.

Discharges all six Part-3 structural sections and their consumers in
`Leaf4RemainingBranchRows` on all native strict fork roles. The direct cutoff
uses an active lex-selected half-support face with a unique bottom. The eight
rows below are not an all-band refutation:
1. `OnceFlat` and `neighborFloor` (plus `once` center vanishing)
2. `ReciprocalSection` (discharging `row164`, `row165`, plus upper-cutoff wiring)
3. `WingProbe` and `lost ≤ η` (discharging `row088`, `row089`, `row090`)
4. `BridgeRoles`
5. `ForkProbes` (discharging `row109`)
6. `SignedSection` on the midpoint-symmetrized support measure (discharging `row122`, `row123`)
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section

namespace Erdos1033.HalfSupportToBands1To8StructuralSections

open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT SimplexMassMaximizerRowCost
open StepKKTToMasterSelectedBridge StepKKTToSelectedExtraBridge
open Erdos1033.ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT realY0_lt_three_halves price_lt_one)
open Erdos1033.SupportIndexedMarkLawsAndMoments
open Erdos1033.HalfSupportToBands1To8
open Erdos1033.HalfSupportToBand0
open Erdos1033.MarkedBranch
open Erdos1033.MarkedBranch.Remaining
open Erdos1033.MarkedGraphonToUpperCutoffLawsV2
open Erdos1033.LexSelectedToCutRemainderAndSelected
open WeaklySafeCarrierAndMomentSelection
open Erdos1033.HalfSupportToMasterProfileGlue
open Erdos1033.HalfSupportToMarkedInputsBridge
open MasterGlue Leaf4RawBills MarkedToLP

private abbrev R := Erdos1033.Real1033

/-!
================================================================================
SECTION 0: FINITE-SUPPORT FUBINI, MIDPOINT-SYMMETRIZED MEASURE, AND 5-KIND MARKS
================================================================================
-/

section MeasureBasics

variable {n : Nat}

private theorem fsum_zero_r : fsum (n := n) (fun _ => (0 : R)) = 0 :=
  (fsum_const (n := n) (0 : R)).trans (by grind only)

private theorem mean_scale (μ : Fin n → R) (c : R) (f : Fin n → R) :
    mean μ (fun i => c * f i) = c * mean μ f := by
  unfold mean; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem mean_mono {μ f g : Fin n → R} (hp : ∀ i, 0 < μ i) (h : ∀ i, f i ≤ g i) :
    mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i))

private theorem tripleIntegral_congr {m f g : Triple n → R} (h : ∀ t, f t = g t) :
    tripleIntegral m f = tripleIntegral m g :=
  fsum_congr fun a => fsum_congr fun b => fsum_congr fun c => by rw [h (a, b, c)]

private theorem tripleIntegral_swap (w₁ w₂ : Triple n → R) (f : Triple n → Triple n → R) :
    tripleIntegral w₁ (fun t => tripleIntegral w₂ (fun u => f t u)) =
      tripleIntegral w₂ (fun u => tripleIntegral w₁ (fun t => f t u)) := by
  unfold tripleIntegral
  have step1 (a b c : Fin n) :
      w₁ (a, b, c) * (fsum fun x => fsum fun y => fsum fun z => w₂ (x, y, z) * f (a, b, c) (x, y, z)) =
        fsum fun x => fsum fun y => fsum fun z =>
          w₁ (a, b, c) * (w₂ (x, y, z) * f (a, b, c) (x, y, z)) := by
    rw [← fsum_scale]; refine fsum_congr fun x => ?_
    rw [← fsum_scale]; refine fsum_congr fun y => ?_
    rw [← fsum_scale]
  have step2 (x y z : Fin n) :
      w₂ (x, y, z) * (fsum fun a => fsum fun b => fsum fun c => w₁ (a, b, c) * f (a, b, c) (x, y, z)) =
        fsum fun a => fsum fun b => fsum fun c =>
          w₁ (a, b, c) * (w₂ (x, y, z) * f (a, b, c) (x, y, z)) := by
    rw [← fsum_scale]; refine fsum_congr fun a => ?_
    rw [← fsum_scale]; refine fsum_congr fun b => ?_
    rw [← fsum_scale]; refine fsum_congr fun c => by grind only
  have lhs :
      (fsum fun a => fsum fun b => fsum fun c =>
          w₁ (a, b, c) * (fsum fun x => fsum fun y => fsum fun z => w₂ (x, y, z) * f (a, b, c) (x, y, z))) =
        fsum fun a => fsum fun b => fsum fun c => fsum fun x => fsum fun y => fsum fun z =>
          w₁ (a, b, c) * (w₂ (x, y, z) * f (a, b, c) (x, y, z)) :=
    fsum_congr fun a => fsum_congr fun b => fsum_congr fun c => step1 a b c
  have rhs :
      (fsum fun x => fsum fun y => fsum fun z =>
          w₂ (x, y, z) * (fsum fun a => fsum fun b => fsum fun c => w₁ (a, b, c) * f (a, b, c) (x, y, z))) =
        fsum fun x => fsum fun y => fsum fun z => fsum fun a => fsum fun b => fsum fun c =>
          w₁ (a, b, c) * (w₂ (x, y, z) * f (a, b, c) (x, y, z)) :=
    fsum_congr fun x => fsum_congr fun y => fsum_congr fun z => step2 x y z
  rw [lhs, rhs]
  let g (a b c x y z : Fin n) := w₁ (a, b, c) * (w₂ (x, y, z) * f (a, b, c) (x, y, z))
  have p1 : (fsum fun a => fsum fun b => fsum fun c => fsum fun x => fsum fun y => fsum fun z => g a b c x y z) =
      fsum fun x => fsum fun a => fsum fun b => fsum fun c => fsum fun y => fsum fun z => g a b c x y z := by
    calc _ = fsum fun a => fsum fun b => fsum fun x => fsum fun c => fsum fun y => fsum fun z => g a b c x y z :=
          fsum_congr fun a => fsum_congr fun b => fsum_swap _
      _ = fsum fun a => fsum fun x => fsum fun b => fsum fun c => fsum fun y => fsum fun z => g a b c x y z :=
          fsum_congr fun a => fsum_swap _
      _ = _ := fsum_swap _
  have p2 (x : Fin n) :
      (fsum fun a => fsum fun b => fsum fun c => fsum fun y => fsum fun z => g a b c x y z) =
        fsum fun y => fsum fun a => fsum fun b => fsum fun c => fsum fun z => g a b c x y z := by
    calc _ = fsum fun a => fsum fun b => fsum fun y => fsum fun c => fsum fun z => g a b c x y z :=
          fsum_congr fun a => fsum_congr fun b => fsum_swap _
      _ = fsum fun a => fsum fun y => fsum fun b => fsum fun c => fsum fun z => g a b c x y z :=
          fsum_congr fun a => fsum_swap _
      _ = _ := fsum_swap _
  have p3 (x y : Fin n) :
      (fsum fun a => fsum fun b => fsum fun c => fsum fun z => g a b c x y z) =
        fsum fun z => fsum fun a => fsum fun b => fsum fun c => g a b c x y z := by
    calc _ = fsum fun a => fsum fun b => fsum fun z => fsum fun c => g a b c x y z :=
          fsum_congr fun a => fsum_congr fun b => fsum_swap _
      _ = fsum fun a => fsum fun z => fsum fun b => fsum fun c => g a b c x y z :=
          fsum_congr fun a => fsum_swap _
      _ = _ := fsum_swap _
  exact p1.trans (fsum_congr fun x => (p2 x).trans (fsum_congr fun y => p3 x y))

private theorem posSuppMoment_fubini (w : List (R × Triple n))
    (f : PosSupp w → PosSupp w → R) :
    (posSuppMoment w).val (fun u => (posSuppMoment w).val (fun v => f u v)) =
      (posSuppMoment w).val (fun v => (posSuppMoment w).val (fun u => f u v)) := by
  change posSuppIntegral w (fun u => posSuppIntegral w (fun v => f u v)) =
    posSuppIntegral w (fun v => posSuppIntegral w (fun u => f u v))
  unfold posSuppIntegral
  let F (t s : Triple n) : R :=
    if ht : 0 < weightAt w t then (if hs : 0 < weightAt w s then f ⟨t, ht⟩ ⟨s, hs⟩ else 0) else 0
  have lhs :
      tripleIntegral (weightAt w) (fun t => if ht : 0 < weightAt w t then
        tripleIntegral (weightAt w) (fun s => if hs : 0 < weightAt w s then f ⟨t, ht⟩ ⟨s, hs⟩ else 0) else 0) =
      tripleIntegral (weightAt w) (fun t => tripleIntegral (weightAt w) (fun s => F t s)) := by
    apply tripleIntegral_congr; intro t
    by_cases ht : 0 < weightAt w t
    · simp only [F, ht, dite_true]
    · simp only [F, ht, dite_false]
      unfold tripleIntegral
      exact (fsum_congr fun a => (fsum_congr fun b => (fsum_congr fun c => by grind only).trans fsum_zero_r).trans fsum_zero_r).trans fsum_zero_r |>.symm
  have rhs :
      tripleIntegral (weightAt w) (fun s => if hs : 0 < weightAt w s then
        tripleIntegral (weightAt w) (fun t => if ht : 0 < weightAt w t then f ⟨t, ht⟩ ⟨s, hs⟩ else 0) else 0) =
      tripleIntegral (weightAt w) (fun s => tripleIntegral (weightAt w) (fun t => F t s)) := by
    apply tripleIntegral_congr; intro s
    by_cases hs : 0 < weightAt w s
    · simp only [F, hs, dite_true]
    · simp only [F, hs, dite_false]
      have zeroT (t : Triple n) : (if ht : 0 < weightAt w t then (0 : R) else 0) = 0 := by
        split <;> rfl
      have eq0 : tripleIntegral (weightAt w) (fun t => if ht : 0 < weightAt w t then (0 : R) else 0) = 0 := by
        unfold tripleIntegral
        exact (fsum_congr fun a => (fsum_congr fun b => (fsum_congr fun c => by dsimp only; rw [zeroT]; grind only).trans fsum_zero_r).trans fsum_zero_r).trans fsum_zero_r
      exact eq0.symm
  rw [lhs, rhs]
  exact tripleIntegral_swap (weightAt w) (weightAt w) F

/-- Product moment on `PosSupp w × Bool` averaging equally over the two Boolean
orientations of every positively weighted triple. -/
def symmMoment (w : List (R × Triple n)) : Moment (PosSupp w × Bool) R where
  val f := (posSuppMoment w).val (fun u => (f (u, false) + f (u, true)) / 2)
  add f g := by
    rw [← (posSuppMoment w).add]
    exact congrArg (posSuppMoment w).val (funext fun u => by grind only)
  scale c f := by
    rw [← (posSuppMoment w).scale]
    exact congrArg (posSuppMoment w).val (funext fun u => by grind only)
  mono hfg := by
    apply (posSuppMoment w).mono; intro u
    have h0 := hfg (u, false); have h1 := hfg (u, true)
    grind only

theorem symmMoment_lift (w : List (R × Triple n)) (f : PosSupp w → R) :
    (symmMoment w).val (fun ub => f ub.1) = (posSuppMoment w).val f := by
  dsimp only [symmMoment]
  exact congrArg (posSuppMoment w).val (funext fun _ => by grind only)

theorem symmMoment_fubini (w : List (R × Triple n))
    (f : PosSupp w × Bool → PosSupp w × Bool → R) :
    (symmMoment w).val (fun x => (symmMoment w).val (fun y => f x y)) =
      (symmMoment w).val (fun y => (symmMoment w).val (fun x => f x y)) := by
  dsimp only [symmMoment]
  have stepL (u : PosSupp w) :
      ((posSuppMoment w).val (fun v => (f (u, false) (v, false) + f (u, false) (v, true)) / 2) +
       (posSuppMoment w).val (fun v => (f (u, true) (v, false) + f (u, true) (v, true)) / 2)) / 2 =
      (posSuppMoment w).val (fun v =>
        (f (u, false) (v, false) + f (u, false) (v, true) +
         f (u, true) (v, false) + f (u, true) (v, true)) / 4) := by
    rw [← (posSuppMoment w).add, Field.div_eq_mul_inv, CommSemiring.mul_comm _ (2 : R)⁻¹,
      ← (posSuppMoment w).scale]
    exact congrArg (posSuppMoment w).val (funext fun v => by grind only)
  have stepR (v : PosSupp w) :
      ((posSuppMoment w).val (fun u => (f (u, false) (v, false) + f (u, true) (v, false)) / 2) +
       (posSuppMoment w).val (fun u => (f (u, false) (v, true) + f (u, true) (v, true)) / 2)) / 2 =
      (posSuppMoment w).val (fun u =>
        (f (u, false) (v, false) + f (u, false) (v, true) +
         f (u, true) (v, false) + f (u, true) (v, true)) / 4) := by
    rw [← (posSuppMoment w).add, Field.div_eq_mul_inv, CommSemiring.mul_comm _ (2 : R)⁻¹,
      ← (posSuppMoment w).scale]
    exact congrArg (posSuppMoment w).val (funext fun u => by grind only)
  rw [congrArg (posSuppMoment w).val (funext stepL), congrArg (posSuppMoment w).val (funext stepR)]
  exact posSuppMoment_fubini w _

theorem symmMoment_double (w : List (R × Triple n))
    (f : PosSupp w × Bool → PosSupp w × Bool → R) :
    (symmMoment w).val (fun x => (symmMoment w).val (fun y => f x y)) =
      (posSuppMoment w).val (fun u => (posSuppMoment w).val (fun v =>
        (f (u, false) (v, false) + f (u, false) (v, true) +
         f (u, true) (v, false) + f (u, true) (v, true)) / 4)) := by
  dsimp only [symmMoment]
  refine congrArg (posSuppMoment w).val (funext fun u => ?_)
  rw [← (posSuppMoment w).add, Field.div_eq_mul_inv, CommSemiring.mul_comm _ (2 : R)⁻¹,
    ← (posSuppMoment w).scale]
  exact congrArg (posSuppMoment w).val (funext fun v => by grind only)

private theorem mean_add {n : Nat} (μ f g : Fin n → R) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  unfold mean
  rw [← fsum_add]
  exact fsum_congr fun i => Semiring.left_distrib (μ i) (f i) (g i)

private theorem mean_const {n : Nat} {μ : Fin n → R} (one : fsum μ = 1) (c : R) :
    mean μ (fun _ => c) = c := by
  unfold mean
  rw [show (fun i => μ i * c) = fun i => c * μ i from funext fun i => CommSemiring.mul_comm (μ i) c,
    fsum_scale, one, Semiring.mul_one]

private theorem mean_swap {n : Nat} (μ ν : Fin n → R) (f : Fin n → Fin n → R) :
    mean μ (fun i => mean ν (fun j => f i j)) =
      mean ν (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  calc
    fsum (fun i => μ i * fsum (fun j => ν j * f i j))
      = fsum (fun i => fsum (fun j => μ i * (ν j * f i j))) :=
        fsum_congr fun i => (fsum_scale (μ i) (fun j => ν j * f i j)).symm
    _ = fsum (fun j => fsum (fun i => μ i * (ν j * f i j))) := fsum_swap _
    _ = fsum (fun j => fsum (fun i => ν j * (μ i * f i j))) :=
        fsum_congr fun j => fsum_congr fun i => by grind only
    _ = fsum (fun j => ν j * fsum (fun i => μ i * f i j)) :=
        fsum_congr fun j => fsum_scale (ν j) (fun i => μ i * f i j)

end MeasureBasics

/-!
================================================================================
SECTION 1: CANONICAL 5-KIND MARKING AND MIDPOINT-SYMMETRIZED MARKING
================================================================================
-/

section MarkingDefs

variable {n : Nat}

/-- Order two vertices with the larger degree first (`d b ≤ d a`). -/
def sortPair (d : Fin n → R) (a b : Fin n) : Fin n × Fin n :=
  if d a ≤ d b then (b, a) else (a, b)

private theorem sortPair_props (d : Fin n → R) (a b : Fin n) :
    let p := sortPair d a b
    d p.2 ≤ d p.1 ∧
      ((p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)) := by
  dsimp only [sortPair]; split
  · next h => exact ⟨h, Or.inr ⟨rfl, rfl⟩⟩
  · next h => exact ⟨by grind only, Or.inl ⟨rfl, rfl⟩⟩

/-- Canonical 5-kind `Mark (Fin n)` assigning roles to any positively weighted
triple in the face support. On `.wing` and `.center`, the non-anchor slots are
sorted so `deg z.l ≤ deg z.j`. -/
def mark5 (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R)
    (u : Triple n) : Mark (Fin n) :=
  let d := degree μ W
  let D := maxDeg k μ W
  let m := minDeg k μ W
  let a := u.1; let b := u.2.1; let c := u.2.2
  if hasTop k μ W u ∧ hasBot k μ W u then
    if d a = D then
      if d b = m then ⟨.mixed, a, c, b⟩ else ⟨.mixed, a, b, c⟩
    else if d b = D then
      if d a = m then ⟨.mixed, b, c, a⟩ else ⟨.mixed, b, a, c⟩
    else
      if d a = m then ⟨.mixed, c, b, a⟩ else ⟨.mixed, c, a, b⟩
  else if hasTop k μ W u then
    if d a = D then let p := sortPair d b c; ⟨.wing, a, p.1, p.2⟩
    else if d b = D then let p := sortPair d a c; ⟨.wing, b, p.1, p.2⟩
    else let p := sortPair d a b; ⟨.wing, c, p.1, p.2⟩
  else if AnySlot u (Bridge d W D t) then
    if Bridge d W D t a then let p := sortPair d b c; ⟨.center, a, p.1, p.2⟩
    else if Bridge d W D t b then let p := sortPair d a c; ⟨.center, b, p.1, p.2⟩
    else let p := sortPair d a b; ⟨.center, c, p.1, p.2⟩
  else if AllSlots u (fun x => t ≤ d x) then
    ⟨.flat, a, b, c⟩
  else
    ⟨.ordinary, a, b, c⟩

/-- Midpoint-symmetrized 5-kind marking on `PosSupp w × Bool`: on `.wing` or
`.center` triples with tied non-anchor degrees (`deg z.j = deg z.l`), the `true`
copy swaps `z.j` and `z.l`. -/
def symmMark5 (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R)
    (w : List (R × Triple n)) (ub : PosSupp w × Bool) : Mark (Fin n) :=
  let z := mark5 k μ W t ub.1.1
  if (z.kind = .wing ∨ z.kind = .center) ∧ degree μ W z.j = degree μ W z.l ∧ ub.2 = true then
    ⟨z.kind, z.i, z.l, z.j⟩
  else
    z

/-- Standard `Observables (Fin n) R` on a finite-support face with chosen top `h`. -/
def faceObs (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (β : R) (w : List (R × Triple n))
    (h : Fin n) : Observables (Fin n) R :=
  let D := maxDeg k μ W
  let m := minDeg k μ W
  let t := β - m - D
  ⟨degree μ W, price μ w, W h, spoke μ W w m, Bridge (degree μ W) W D t⟩

/-- Boolean bottom-level indicator `degree = minDeg`. -/
def bottomLevel (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (i : Fin n) : Bool :=
  decide (degree μ W i = minDeg k μ W)

/-- Fork wing-loss parameter `η = A * K / T`. -/
def eta (p : State R) : R := p.A * MarkedBranch.K p / p.T

/-- Canonical 5-kind mark evaluated on a positive-support triple. -/
abbrev mark5Pos (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R)
    (w : List (R × Triple n)) (u : PosSupp w) : Mark (Fin n) :=
  mark5 k μ W t u.1

/-- Bottom price saturation: every minimum-degree vertex shares the anchor price. -/
abbrev BotSat (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (w : List (R × Triple n)) : Prop :=
  ∀ i : Fin n, degree μ W i = minDeg k μ W → price μ w i = price μ w (botAnchor k μ W)

end MarkingDefs

/-!
================================================================================
SECTION 2: FUNDAMENTAL PROPERTIES OF `mark5`, `symmMark5`, AND `EqualRowCostFaceKKT`
================================================================================
-/

section PhysicalSetup

variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R}
  {β : R} {w : List (R × Triple n)}
  (T : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w))

local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "D₀" => maxDeg k μ W
local notation "m₀" => minDeg k μ W
local notation "t₀" => β - m₀ - D₀
local notation "pr" => price μ w
local notation "l₀" => botAnchor k μ W
local notation "q₀" => pr l₀
local notation "c₀" => 1 / 2 - β * totalMarkedMass w
local notation "X" => faceBotProfile k μ one W β w
local notation "S" => faceState k μ one W β w
local notation "Vμ" => KKTToSection.vertexMoment μ T.pos
local notation "ν" => posSuppMoment w
local notation "ν₂" => symmMoment w
local notation "Z₁" => mark5Pos k μ W t₀ w
local notation "Z₂" => symmMark5 k μ W t₀ w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top X ExtremalPriceCeilingAndBottomLaws.realY0
local notation "Sat" => BotSat k μ W w

private theorem mark5_perm (u : Triple n) :
    let z := mark5 k μ W t₀ u
    (z.i = u.1 ∧ ((z.j = u.2.1 ∧ z.l = u.2.2) ∨ (z.j = u.2.2 ∧ z.l = u.2.1))) ∨
    (z.i = u.2.1 ∧ ((z.j = u.1 ∧ z.l = u.2.2) ∨ (z.j = u.2.2 ∧ z.l = u.1))) ∨
    (z.i = u.2.2 ∧ ((z.j = u.1 ∧ z.l = u.2.1) ∨ (z.j = u.2.1 ∧ z.l = u.1))) := by
  dsimp only [mark5]
  split
  · split
    · split <;> exact Or.inl ⟨rfl, by simp⟩
    · split
      · split <;> exact Or.inr (Or.inl ⟨rfl, by simp⟩)
      · split <;> exact Or.inr (Or.inr ⟨rfl, by simp⟩)
  · split
    · split
      · exact Or.inl ⟨rfl, (sortPair_props dg u.2.1 u.2.2).2⟩
      · split
        · exact Or.inr (Or.inl ⟨rfl, (sortPair_props dg u.1 u.2.2).2⟩)
        · exact Or.inr (Or.inr ⟨rfl, (sortPair_props dg u.1 u.2.1).2⟩)
    · split
      · split
        · exact Or.inl ⟨rfl, (sortPair_props dg u.2.1 u.2.2).2⟩
        · split
          · exact Or.inr (Or.inl ⟨rfl, (sortPair_props dg u.1 u.2.2).2⟩)
          · exact Or.inr (Or.inr ⟨rfl, (sortPair_props dg u.1 u.2.1).2⟩)
      · split <;> exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

private theorem symmMark5_basic (ub : PosSupp w × Bool) :
    (Z₂ ub).kind = (Z₁ ub.1).kind ∧
    (Z₂ ub).i = (Z₁ ub.1).i ∧
    dg (Z₂ ub).j = dg (Z₁ ub.1).j ∧
    dg (Z₂ ub).l = dg (Z₁ ub.1).l ∧
    (((Z₂ ub).j = (Z₁ ub.1).j ∧ (Z₂ ub).l = (Z₁ ub.1).l) ∨
     ((Z₂ ub).j = (Z₁ ub.1).l ∧ (Z₂ ub).l = (Z₁ ub.1).j)) := by
  dsimp only [symmMark5]
  split
  · next h => exact ⟨rfl, rfl, h.2.1.symm, h.2.1, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

private theorem mark5_total (u : Triple n) (f : Fin n → R) :
    (mark5 k μ W t₀ u).total f = slots u f := by
  have hp := mark5_perm T u
  unfold Mark.total slots
  rcases hp with ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ | ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ | ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ <;>
    (rw [hi, hj, hl]; try grind only)

private theorem symmMark5_total (ub : PosSupp w × Bool) (f : Fin n → R) :
    (Z₂ ub).total f = slots ub.1.1 f := by
  have hb := symmMark5_basic T ub
  have mt := mark5_total T ub.1.1 f
  unfold Mark.total at mt ⊢
  rcases hb.2.2.2.2 with ⟨hj, hl⟩ | ⟨hj, hl⟩ <;> (rw [hb.2.1, hj, hl]; dsimp only [mark5Pos]; grind only)

private theorem mark5_edges (u : PosSupp w) :
    let z := Z₁ u
    0 < W z.i z.j ∧ 0 < W z.j z.l ∧ 0 < W z.l z.i := by
  dsimp only [mark5Pos]
  have occ := (posSupp_tight T.face u).1
  have hp := mark5_perm T u.1
  have sym := T.symm
  rcases hp with ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ | ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ | ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hi, hj, hl] <;>
      (first | exact occ.1 | exact occ.2.1 | exact occ.2.2 |
        (rw [sym]; exact occ.1) | (rw [sym]; exact occ.2.1) | (rw [sym]; exact occ.2.2))

private theorem symmMark5_edges (ub : PosSupp w × Bool) :
    let z := Z₂ ub
    0 < W z.i z.j ∧ 0 < W z.j z.l ∧ 0 < W z.l z.i := by
  dsimp only
  have e := mark5_edges T ub.1
  have hb := symmMark5_basic T ub
  have sym := T.symm
  rcases hb.2.2.2.2 with ⟨hj, hl⟩ | ⟨hj, hl⟩
  · rw [hb.2.1, hj, hl]; exact e
  · rw [hb.2.1, hj, hl]
    exact ⟨sym _ _ ▸ e.2.2, sym _ _ ▸ e.2.1, sym _ _ ▸ e.1⟩

private theorem mark5_tight (u : PosSupp w) : (Z₁ u).total dg = β :=
  (mark5_total T u.1 dg).trans (posSupp_tight T.face u).2

private theorem symmMark5_tight (ub : PosSupp w × Bool) : (Z₂ ub).total dg = β :=
  (symmMark5_total T ub dg).trans (posSupp_tight T.face ub.1).2

private theorem mark5_pairPrices (u : PosSupp w) :
    let z := Z₁ u
    pr z.i + pr z.j ≤ 1 ∧ pr z.i + pr z.l ≤ 1 ∧ pr z.j + pr z.l ≤ 1 := by
  have e := mark5_edges T u
  exact ⟨T.face.signs.occupied _ _ e.1, T.face.signs.occupied _ _ (T.symm _ _ ▸ e.2.2),
    T.face.signs.occupied _ _ e.2.1⟩

private theorem symmMark5_pairPrices (ub : PosSupp w × Bool) :
    let z := Z₂ ub
    pr z.i + pr z.j ≤ 1 ∧ pr z.i + pr z.l ≤ 1 ∧ pr z.j + pr z.l ≤ 1 := by
  have e := symmMark5_edges T ub
  exact ⟨T.face.signs.occupied _ _ e.1, T.face.signs.occupied _ _ (T.symm _ _ ▸ e.2.2),
    T.face.signs.occupied _ _ e.2.1⟩

private theorem mark5_slot_mem {u : Triple n} {P : Fin n → Prop} :
    AnySlot u P ↔ P (mark5 k μ W t₀ u).i ∨ P (mark5 k μ W t₀ u).j ∨ P (mark5 k μ W t₀ u).l := by
  have hp := mark5_perm T u
  unfold AnySlot
  rcases hp with ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ | ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ | ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ <;>
    (rw [hi, hj, hl]; try (constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]))

private theorem mark5_all_mem {u : Triple n} {P : Fin n → Prop} :
    AllSlots u P ↔ P (mark5 k μ W t₀ u).i ∧ P (mark5 k μ W t₀ u).j ∧ P (mark5 k μ W t₀ u).l := by
  have hp := mark5_perm T u
  unfold AllSlots
  rcases hp with ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ | ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ | ⟨hi, ⟨hj, hl⟩ | ⟨hj, hl⟩⟩ <;>
    (rw [hi, hj, hl]; try (constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by assumption, by assumption, by assumption⟩))

private theorem posSupp_no_botOnly (leaf : Leaf) (u : PosSupp w) :
    ¬ (¬ hasTop k μ W u.1 ∧ hasBot k μ W u.1) := by
  intro hbot
  have zero : massR k μ W w = 0 := leaf.2.1.bottomOnly
  unfold massR at zero
  let g (t : Triple n) : R := if ¬ hasTop k μ W t ∧ hasBot k μ W t then 1 else 0
  have h0 : tripleIntegral (weightAt w) g = 0 := zero
  have hge : tripleIntegral (weightAt w) (fun t => if t = u.1 then 1 else 0) ≤
      tripleIntegral (weightAt w) g := by
    unfold tripleIntegral
    refine fsum_mono fun a => fsum_mono fun b => fsum_mono fun c => ?_
    have wnn : 0 ≤ weightAt w (a, b, c) := (T.face.table (a, b, c)).1
    by_cases he : (a, b, c) = u.1
    · rw [he]; simp only [g, hbot, ite_true]; exact Std.le_refl _
    · simp only [he, ite_false, Semiring.mul_zero]
      apply OrderedRing.mul_nonneg wnn
      dsimp only [g]; split <;> grind only
  have hval : tripleIntegral (weightAt w) (fun t => if t = u.1 then 1 else 0) = weightAt w u.1 := by
    unfold tripleIntegral
    rcases u with ⟨⟨a₁, b₁, c₁⟩, hu⟩
    have stepC (a b : Fin n) :
        (fsum fun c => weightAt w (a, b, c) * (if (a, b, c) = (a₁, b₁, c₁) then (1 : R) else 0)) =
          if a = a₁ ∧ b = b₁ then weightAt w (a₁, b₁, c₁) else 0 := by
      by_cases hab : a = a₁ ∧ b = b₁
      · rcases hab with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        have eqf : (fun c => weightAt w (a, b, c) * (if (a, b, c) = (a, b, c₁) then (1 : R) else 0)) =
            fun c => if c₁ = c then weightAt w (a, b, c₁) else 0 := by
          funext c; by_cases hc : c₁ = c
          · subst hc; simp only [ite_true, Semiring.mul_one]
          · have hne : (a, b, c) ≠ (a, b, c₁) := fun h => hc (Prod.mk.inj (Prod.mk.inj h).2).2.symm
            simp only [hc, hne, ite_false, Semiring.mul_zero]
        rw [eqf]; exact fsum_indicator c₁ (weightAt w (a, b, c₁))
      · simp only [hab, ite_false]
        refine (fsum_congr fun c => ?_).trans fsum_zero_r
        have hne : (a, b, c) ≠ (a₁, b₁, c₁) := fun h => by
          have h1 := Prod.mk.inj h; exact hab ⟨h1.1, (Prod.mk.inj h1.2).1⟩
        simp only [hne, ite_false, Semiring.mul_zero]
    have stepB (a : Fin n) :
        (fsum fun b => if a = a₁ ∧ b = b₁ then weightAt w (a₁, b₁, c₁) else 0) =
          if a₁ = a then weightAt w (a₁, b₁, c₁) else 0 := by
      by_cases ha : a₁ = a
      · subst ha; simp only [true_and, ite_true]
        refine (fsum_congr fun b => ?_).trans (fsum_indicator b₁ (weightAt w (a₁, b₁, c₁)))
        by_cases hb : b₁ = b
        · subst hb; simp only [ite_true]
        · have hb' : b ≠ b₁ := fun h => hb h.symm
          simp only [hb, hb', ite_false]
      · have ha' : a ≠ a₁ := fun h => ha h.symm
        simp only [ha, ha', false_and, ite_false]
        exact fsum_zero_r
    calc _ = fsum fun a => fsum fun b => if a = a₁ ∧ b = b₁ then weightAt w (a₁, b₁, c₁) else 0 :=
          fsum_congr fun a => fsum_congr fun b => stepC a b
      _ = fsum fun a => if a₁ = a then weightAt w (a₁, b₁, c₁) else 0 := fsum_congr stepB
      _ = weightAt w (a₁, b₁, c₁) := fsum_indicator a₁ (weightAt w (a₁, b₁, c₁))
  have hpos : 0 < weightAt w u.1 := u.2
  grind only

private theorem mark5_kind_iff (leaf : Leaf) (u : PosSupp w) :
    ((Z₁ u).kind = .mixed ↔ hasTop k μ W u.1 ∧ hasBot k μ W u.1) ∧
    ((Z₁ u).kind = .wing ↔ hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1) ∧
    ((Z₁ u).kind = .center ↔ Center k μ W t₀ u.1) ∧
    ((Z₁ u).kind = .flat ↔ Flat k μ W t₀ u.1) ∧
    ((Z₁ u).kind = .ordinary ↔
      Neither k μ W u.1 ∧ ¬ AnySlot u.1 (Bridge dg W D₀ t₀) ∧ ¬ AllSlots u.1 (fun x => t₀ ≤ dg x)) := by
  have noBot := posSupp_no_botOnly T leaf u
  have kind : (Z₁ u).kind =
      if hasTop k μ W u.1 ∧ hasBot k μ W u.1 then .mixed else
      if hasTop k μ W u.1 then .wing else
      if AnySlot u.1 (Bridge dg W D₀ t₀) then .center else
      if AllSlots u.1 (fun i => t₀ ≤ dg i) then .flat else .ordinary := by
    dsimp only [mark5Pos, mark5]
    repeat' first | rfl | split
    all_goals contradiction
  rw [kind]
  unfold Center Flat Neither
  by_cases ht : hasTop k μ W u.1 <;> by_cases hb : hasBot k μ W u.1 <;>
    simp [ht, hb] at * <;> grind only

private theorem deg_bounds (i : Fin n) : m₀ ≤ dg i ∧ dg i ≤ D₀ :=
  ⟨argMin_le k dg i, le_argMax k dg i⟩

private theorem leaf_order (leaf : Leaf) :
    m₀ < t₀ ∧ t₀ < D₀ ∧ 1 < D₀ + t₀ ∧ 1 / 2 ≤ q₀ ∧ q₀ < 1 := by
  have mt : m₀ < t₀ := leaf.2.1.interior.1
  have td : t₀ < D₀ := leaf.2.1.interior.2
  have sel := HalfSupportToBands1To8.selected T leaf
  have opp := sel.opposite leaf.2.1.interior leaf.2.1.topOnly leaf.2.1.bottomOnly
  have hβ : β < 3 / 2 := Std.lt_trans leaf.1.below realY0_lt_three_halves
  have ml := (faceKKT_minDeg_lt_half_lt_maxDeg k T.pos one T.box T.face T.mass_pos T.density_ge hβ).1
  have fill (j : Fin n) : pr j < 1 - q₀ → W l₀ j = 1 := (leaf.1.star.filling j trivial).1
  have qhalf := bottom_half T (l := l₀) (argMin_le k dg) (by change m₀ < 1; grind only) fill
  have qlt := price_lt_one T l₀
  exact ⟨mt, td, by change 0 < D₀ + t₀ - 1 at opp; grind only, qhalf, qlt⟩

private theorem top_highMiss (leaf : Leaf) {h x : Fin n} (hd : dg h = D₀) (hi : t₀ < dg x) :
    W h x = 0 := by
  apply Std.le_antisymm _ (T.box h x).1
  apply Std.not_lt.mp; intro hpos
  have ov := (leaf_order T leaf).2.2.1
  have hlt : 1 < dg h + dg x := by rw [hd]; grind only
  have hcap (y : Fin n) : W h y + W x y ≤ 1 := by
    by_cases hy : 0 < W h y
    · by_cases xy : 0 < W x y
      · have c := T.cap (h, x, y) ⟨hpos, xy, T.symm h y ▸ hy⟩
        have ym : m₀ ≤ dg y := argMin_le k dg y
        change dg h + dg x + dg y ≤ β at c
        rw [hd] at c; grind only
      · have := Std.le_antisymm (Std.not_lt.mp xy) (T.box x y).1
        have := (T.box h y).2; grind only
    · have := Std.le_antisymm (Std.not_lt.mp hy) (T.box h y).1
      have := (T.box x y).2; grind only
  have hm := mean_mono T.pos hcap
  rw [mean_add, mean_const one] at hm
  change dg h + dg x ≤ 1 at hm; grind only

private theorem mark5_placement (leaf : Leaf) (u : PosSupp w) :
    let z := Z₁ u
    (z.kind = .mixed → dg z.i = D₀ ∧ dg z.j = t₀ ∧ dg z.l = m₀ ∧ Bridge dg W D₀ t₀ z.j) ∧
    (z.kind = .wing → dg z.i = D₀ ∧ m₀ < dg z.l ∧ dg z.l ≤ dg z.j ∧ dg z.j < t₀ ∧ dg z.j + dg z.l = t₀ + m₀) ∧
    (z.kind = .center → Bridge dg W D₀ t₀ z.i ∧ m₀ < dg z.l ∧ dg z.l ≤ dg z.j ∧ dg z.j < D₀ ∧ dg z.j + dg z.l = D₀ + m₀) ∧
    (z.kind = .flat → m₀ < dg z.i ∧ m₀ < dg z.j ∧ m₀ < dg z.l ∧
      dg z.i < D₀ ∧ dg z.j < D₀ ∧ dg z.l < D₀ ∧
      t₀ ≤ dg z.i ∧ t₀ ≤ dg z.j ∧ t₀ ≤ dg z.l ∧
      ¬ Bridge dg W D₀ t₀ z.i ∧ ¬ Bridge dg W D₀ t₀ z.j ∧ ¬ Bridge dg W D₀ t₀ z.l) ∧
    (z.kind = .ordinary → m₀ < dg z.i ∧ m₀ < dg z.j ∧ m₀ < dg z.l ∧
      dg z.i < D₀ ∧ dg z.j < D₀ ∧ dg z.l < D₀ ∧
      ¬ Bridge dg W D₀ t₀ z.i ∧ ¬ Bridge dg W D₀ t₀ z.j ∧ ¬ Bridge dg W D₀ t₀ z.l ∧
      ¬ (t₀ ≤ dg z.i ∧ t₀ ≤ dg z.j ∧ t₀ ≤ dg z.l)) := by
  have ki := mark5_kind_iff T leaf u
  have tight := mark5_tight T u
  have edges := mark5_edges T u
  have ord := leaf_order T leaf
  have db := deg_bounds T
  have placement :
      ((Z₁ u).kind = .mixed → dg (Z₁ u).i = D₀ ∧ dg (Z₁ u).l = m₀) ∧
      ((Z₁ u).kind = .wing → dg (Z₁ u).i = D₀ ∧ dg (Z₁ u).l ≤ dg (Z₁ u).j) ∧
      ((Z₁ u).kind = .center → Bridge dg W D₀ t₀ (Z₁ u).i ∧ dg (Z₁ u).l ≤ dg (Z₁ u).j) := by
    have md : m₀ < D₀ := Std.lt_trans ord.1 ord.2.1
    dsimp only [mark5Pos, mark5, sortPair]
    repeat' split
    all_goals dsimp only
    all_goals grind only [hasTop, hasBot, AnySlot]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    have hi_hl := placement.1 hm
    unfold Mark.total at tight
    have hj : dg (Z₁ u).j = t₀ := by grind only
    exact ⟨hi_hl.1, hj, hi_hl.2, ⟨hj, (Z₁ u).i, hi_hl.1, edges.1⟩⟩
  · intro hw
    have htw := ki.2.1.mp hw
    have hpl := placement.2.1 hw
    have nbm : ¬ (dg (Z₁ u).i = m₀ ∨ dg (Z₁ u).j = m₀ ∨ dg (Z₁ u).l = m₀) := by
      intro h; exact htw.2 (show AnySlot u.1 (fun x => dg x = m₀) from (mark5_slot_mem T).mpr h)
    have ml : m₀ < dg (Z₁ u).l := by have := (db (Z₁ u).l).1; grind only
    unfold Mark.total at tight
    exact ⟨hpl.1, ml, hpl.2, by grind only, by grind only⟩
  · intro hc
    have hcc := ki.2.2.1.mp hc
    have hpl := placement.2.2 hc
    have nbm : ¬ (dg (Z₁ u).i = m₀ ∨ dg (Z₁ u).j = m₀ ∨ dg (Z₁ u).l = m₀) := by
      intro h; exact hcc.1.2 (show AnySlot u.1 (fun x => dg x = m₀) from (mark5_slot_mem T).mpr h)
    have ntm : ¬ (dg (Z₁ u).i = D₀ ∨ dg (Z₁ u).j = D₀ ∨ dg (Z₁ u).l = D₀) := by
      intro h; exact hcc.1.1 (show AnySlot u.1 (fun x => dg x = D₀) from (mark5_slot_mem T).mpr h)
    have ml : m₀ < dg (Z₁ u).l := by have := (db (Z₁ u).l).1; grind only
    have jd : dg (Z₁ u).j < D₀ := by have := (db (Z₁ u).j).2; grind only
    have di : dg (Z₁ u).i = t₀ := hpl.1.1
    unfold Mark.total at tight
    exact ⟨hpl.1, ml, hpl.2, jd, by grind only⟩
  · intro hf
    have hff := ki.2.2.2.1.mp hf
    have nbm : ¬ (dg (Z₁ u).i = m₀ ∨ dg (Z₁ u).j = m₀ ∨ dg (Z₁ u).l = m₀) := fun h =>
      hff.1.2 (show AnySlot u.1 (fun x => dg x = m₀) from (mark5_slot_mem T).mpr h)
    have ntm : ¬ (dg (Z₁ u).i = D₀ ∨ dg (Z₁ u).j = D₀ ∨ dg (Z₁ u).l = D₀) := fun h =>
      hff.1.1 (show AnySlot u.1 (fun x => dg x = D₀) from (mark5_slot_mem T).mpr h)
    have nb : ¬ (Bridge dg W D₀ t₀ (Z₁ u).i ∨ Bridge dg W D₀ t₀ (Z₁ u).j ∨ Bridge dg W D₀ t₀ (Z₁ u).l) := fun h =>
      hff.2.1 ((mark5_slot_mem T).mpr h)
    have all := (mark5_all_mem T).mp hff.2.2
    have di := db (Z₁ u).i; have dj := db (Z₁ u).j; have dl := db (Z₁ u).l
    exact ⟨by grind only, by grind only, by grind only, by grind only, by grind only, by grind only,
      all.1, all.2.1, all.2.2,
      fun h => nb (Or.inl h), fun h => nb (Or.inr (Or.inl h)), fun h => nb (Or.inr (Or.inr h))⟩
  · intro ho
    have hoo := ki.2.2.2.2.mp ho
    have nbm : ¬ (dg (Z₁ u).i = m₀ ∨ dg (Z₁ u).j = m₀ ∨ dg (Z₁ u).l = m₀) := fun h =>
      hoo.1.2 (show AnySlot u.1 (fun x => dg x = m₀) from (mark5_slot_mem T).mpr h)
    have ntm : ¬ (dg (Z₁ u).i = D₀ ∨ dg (Z₁ u).j = D₀ ∨ dg (Z₁ u).l = D₀) := fun h =>
      hoo.1.1 (show AnySlot u.1 (fun x => dg x = D₀) from (mark5_slot_mem T).mpr h)
    have nb : ¬ (Bridge dg W D₀ t₀ (Z₁ u).i ∨ Bridge dg W D₀ t₀ (Z₁ u).j ∨ Bridge dg W D₀ t₀ (Z₁ u).l) := fun h =>
      hoo.2.1 ((mark5_slot_mem T).mpr h)
    have nall : ¬ (t₀ ≤ dg (Z₁ u).i ∧ t₀ ≤ dg (Z₁ u).j ∧ t₀ ≤ dg (Z₁ u).l) := fun h =>
      hoo.2.2 ((mark5_all_mem T).mpr h)
    have di := db (Z₁ u).i; have dj := db (Z₁ u).j; have dl := db (Z₁ u).l
    exact ⟨by grind only, by grind only, by grind only, by grind only, by grind only, by grind only,
      fun h => nb (Or.inl h), fun h => nb (Or.inr (Or.inl h)), fun h => nb (Or.inr (Or.inr h)), nall⟩

private theorem symmMark5_placement (leaf : Leaf) (ub : PosSupp w × Bool) :
    let z := Z₂ ub
    (z.kind = .mixed → dg z.i = D₀ ∧ dg z.j = t₀ ∧ dg z.l = m₀ ∧ Bridge dg W D₀ t₀ z.j) ∧
    (z.kind = .wing → dg z.i = D₀ ∧ m₀ < dg z.l ∧ dg z.l ≤ dg z.j ∧ dg z.j < t₀ ∧ dg z.j + dg z.l = t₀ + m₀) ∧
    (z.kind = .center → Bridge dg W D₀ t₀ z.i ∧ m₀ < dg z.l ∧ dg z.l ≤ dg z.j ∧ dg z.j < D₀ ∧ dg z.j + dg z.l = D₀ + m₀) ∧
    (z.kind = .flat → m₀ < dg z.i ∧ m₀ < dg z.j ∧ m₀ < dg z.l ∧
      dg z.i < D₀ ∧ dg z.j < D₀ ∧ dg z.l < D₀ ∧
      t₀ ≤ dg z.i ∧ t₀ ≤ dg z.j ∧ t₀ ≤ dg z.l ∧
      ¬ Bridge dg W D₀ t₀ z.i ∧ ¬ Bridge dg W D₀ t₀ z.j ∧ ¬ Bridge dg W D₀ t₀ z.l) ∧
    (z.kind = .ordinary → m₀ < dg z.i ∧ m₀ < dg z.j ∧ m₀ < dg z.l ∧
      dg z.i < D₀ ∧ dg z.j < D₀ ∧ dg z.l < D₀ ∧
      ¬ Bridge dg W D₀ t₀ z.i ∧ ¬ Bridge dg W D₀ t₀ z.j ∧ ¬ Bridge dg W D₀ t₀ z.l ∧
      ¬ (t₀ ≤ dg z.i ∧ t₀ ≤ dg z.j ∧ t₀ ≤ dg z.l)) := by
  have pl := mark5_placement T leaf ub.1
  have hb := symmMark5_basic T ub
  rcases hb with ⟨hk, hi, hdj, hdl, hjl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    rw [hk] at hm
    have eq1 : Z₂ ub = Z₁ ub.1 := by
      dsimp only [symmMark5]; rw [hm]; simp
    rw [eq1]; exact pl.1 hm
  · intro hw
    rw [hk] at hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := pl.2.1 hw
    rw [hi, hdj, hdl]; exact ⟨h1, h2, h3, h4, h5⟩
  · intro hc
    rw [hk] at hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := pl.2.2.1 hc
    rw [hi, hdj, hdl]; exact ⟨h1, h2, h3, h4, h5⟩
  · intro hf
    rw [hk] at hf
    have eq1 : Z₂ ub = Z₁ ub.1 := by
      dsimp only [symmMark5]; rw [hf]; simp
    rw [eq1]; exact pl.2.2.2.1 hf
  · intro ho
    rw [hk] at ho
    have eq1 : Z₂ ub = Z₁ ub.1 := by
      dsimp only [symmMark5]; rw [ho]; simp
    rw [eq1]; exact pl.2.2.2.2 ho

/-- Paid marginal identity on `PosSupp w`: integrating slot sums against `posSuppMoment w`
equals integrating `price * f` against `vertexMoment`. -/
theorem paid_slots_eq (f : Fin n → R) :
    (posSuppMoment w).val (fun u => slots u.1 f) = (Vμ).val (fun i => pr i * f i) := by
  change posSuppIntegral w (fun u => slots u.1 f) = mean μ (fun i => pr i * f i)
  rw [(posSuppIntegral_lift (fun t => (T.face.table t).1) (fun t => slots t f)).2,
    ← marginal_test μ T.pos]

theorem paid_row_eq (i : Fin n) :
    (Vμ).val (fun a => pr a * W i a) = dg i - c₀ := by
  change mean μ (fun a => pr a * W i a) = dg i - c₀
  rw [KKTToSection.paidRow_eq_deg_sub_rowCost, T.equal_row_cost]

/-- Universal bottom-level filling: under bottom price saturation `Sat`, every
bottom vertex `j` (`dg j = m₀`) shares the exact filling law `pr i < A → W j i = 1`
and `A < pr i → W j i = 0`. -/
theorem universal_bottom_filling (leaf : Leaf) (sat : Sat) {j : Fin n} (hj : dg j = m₀)
    (i : Fin n) :
    (pr i < 1 - q₀ → W j i = 1) ∧ (1 - q₀ < pr i → W j i = 0) := by
  have hzero (x : Fin n) (hx : 1 - q₀ < pr x) : W j x = 0 := by
    apply Std.le_antisymm _ (T.box j x).1
    apply Std.not_lt.mp; intro hpos
    have hocc := T.face.signs.occupied j x hpos
    rw [sat j hj] at hocc; grind only
  refine ⟨fun hlt => ?_, hzero i⟩
  have term_nn (x : Fin n) : 0 ≤ (1 - q₀ - pr x) * (W l₀ x - W j x) := by
    by_cases h1 : pr x < 1 - q₀
    · have hl : W l₀ x = 1 := (leaf.1.star.filling x trivial).1 h1
      rw [hl]
      exact OrderedRing.mul_nonneg (by grind only) (by have := (T.box j x).2; grind only)
    · by_cases h2 : 1 - q₀ < pr x
      · have hl : W l₀ x = 0 := (leaf.1.star.filling x trivial).2 h2
        rw [hl, hzero x h2]; grind only
      · have heq : pr x = 1 - q₀ := by grind only
        rw [heq]; grind only
  have hsum : (Vμ).val (fun x => (1 - q₀ - pr x) * (W l₀ x - W j x)) = 0 := by
    have split_fn (x : Fin n) : (1 - q₀ - pr x) * (W l₀ x - W j x) =
        (1 - q₀) * W l₀ x - (1 - q₀) * W j x - (pr x * W l₀ x - pr x * W j x) := by grind only
    rw [funext split_fn, (Vμ).sub, (Vμ).sub, (Vμ).sub, (Vμ).scale, (Vμ).scale,
      paid_row_eq T l₀, paid_row_eq T j]
    change (1 - q₀) * dg l₀ - (1 - q₀) * dg j - (dg l₀ - c₀ - (dg j - c₀)) = 0
    have hl0 : dg l₀ = m₀ := rfl
    rw [hl0, hj]; grind only
  have hterm0 : (1 - q₀ - pr i) * (W l₀ i - W j i) = 0 := by
    apply Std.le_antisymm _ (term_nn i)
    have hle : μ i * ((1 - q₀ - pr i) * (W l₀ i - W j i)) ≤
        fsum (fun x => μ x * ((1 - q₀ - pr x) * (W l₀ x - W j x))) := by
      rw [← fsum_indicator i (μ i * ((1 - q₀ - pr i) * (W l₀ i - W j i)))]
      refine fsum_mono fun x => ?_
      by_cases hx : i = x
      · subst hx; simp only [ite_true]; exact Std.le_refl _
      · simp only [hx, ite_false]
        exact OrderedRing.mul_nonneg (Std.le_of_lt (T.pos x)) (term_nn x)
    change fsum (fun x => μ x * ((1 - q₀ - pr x) * (W l₀ x - W j x))) = 0 at hsum
    rw [hsum] at hle
    have hpi := T.pos i
    apply Std.not_lt.mp; intro hpos
    have := OrderedRing.mul_lt_mul_of_pos_left hpos hpi
    grind only
  have hl : W l₀ i = 1 := (leaf.1.star.filling i trivial).1 hlt
  rw [hl] at hterm0
  have hne : 1 - q₀ - pr i ≠ 0 := by grind only
  have hmul := congrArg ((1 - q₀ - pr i)⁻¹ * ·) hterm0
  rw [← Semiring.mul_assoc, Field.inv_mul_cancel hne, Semiring.one_mul, Semiring.mul_zero] at hmul
  grind only

/-- `spoke μ W w m₀` satisfies the exact mean degree `m₀` and bottom filling laws. -/
theorem spoke_graphon_laws (leaf : Leaf) (sat : Sat) :
    (Vμ).val (spoke μ W w m₀) = m₀ ∧
    (Vμ).val (fun i => pr i * spoke μ W w m₀ i) = m₀ - c₀ ∧
    ∀ i : Fin n, (pr i < 1 - q₀ → spoke μ W w m₀ i = 1) ∧
      (1 - q₀ < pr i → spoke μ W w m₀ i = 0) := by
  have ⟨hbm, hbp0⟩ := bottomMass_leaf T leaf
  have hbp : 0 < bottomMass μ W w m₀ := by rw [hbm]; exact hbp0
  have hne : bottomMass μ W w m₀ ≠ 0 := Ne.symm (Std.ne_of_lt hbp)
  have hdeg : (Vμ).val (spoke μ W w m₀) = m₀ := by
    change mean μ (fun i => (bottomMass μ W w m₀)⁻¹ *
      paidTest μ w (HalfSupportToBands1To8.onBottom dg m₀ (W i))) = m₀
    rw [mean_scale]
    have hsw : mean μ (fun i => paidTest μ w (HalfSupportToBands1To8.onBottom dg m₀ (W i))) =
        paidTest μ w (fun j => mean μ (fun i => HalfSupportToBands1To8.onBottom dg m₀ (W i) j)) :=
      mean_swap μ (fun j => μ j * pr j) (fun i j => HalfSupportToBands1To8.onBottom dg m₀ (W i) j)
    have hinn (j : Fin n) :
        mean μ (fun i => HalfSupportToBands1To8.onBottom dg m₀ (W i) j) =
          m₀ * HalfSupportToBands1To8.onBottom dg m₀ (fun _ => 1) j := by
      by_cases hj : dg j = m₀
      · have eqf : (fun i => HalfSupportToBands1To8.onBottom dg m₀ (W i) j) = W j :=
          funext fun i => by simp only [HalfSupportToBands1To8.onBottom, hj, ite_true]; exact T.symm i j
        rw [eqf]; simp only [HalfSupportToBands1To8.onBottom, hj, ite_true, Semiring.mul_one]
        change dg j = m₀; exact hj
      · have eqf : (fun i => HalfSupportToBands1To8.onBottom dg m₀ (W i) j) = fun _ => 0 :=
          funext fun i => by simp only [HalfSupportToBands1To8.onBottom, hj, ite_false]
        rw [eqf]; simp only [HalfSupportToBands1To8.onBottom, hj, ite_false, Semiring.mul_zero]
        unfold mean
        exact (fsum_congr fun _ => by grind only).trans fsum_zero_r
    rw [hsw, congrArg (paidTest μ w) (funext hinn)]
    change (bottomMass μ W w m₀)⁻¹ * mean (fun j => μ j * pr j)
      (fun j => m₀ * HalfSupportToBands1To8.onBottom dg m₀ (fun _ => 1) j) = m₀
    rw [mean_scale]
    change (bottomMass μ W w m₀)⁻¹ * (m₀ * bottomMass μ W w m₀) = m₀
    rw [CommSemiring.mul_comm m₀ _, ← Semiring.mul_assoc, Field.inv_mul_cancel hne, Semiring.one_mul]
  have hpaid : (Vμ).val (fun i => pr i * spoke μ W w m₀ i) = m₀ - c₀ := by
    have hsp := spoke_paid T hbp
    change mean (fun i => μ i * pr i) (spoke μ W w m₀) = m₀ - c₀ at hsp
    rw [← hsp]; exact fsum_congr fun _ => by grind only
  refine ⟨hdeg, hpaid, fun i => ?_⟩
  constructor
  · intro hlt
    have heq : HalfSupportToBands1To8.onBottom dg m₀ (W i) =
        HalfSupportToBands1To8.onBottom dg m₀ (fun _ => 1) := by
      funext j; unfold HalfSupportToBands1To8.onBottom
      by_cases hj : dg j = m₀
      · simp only [hj, ite_true]
        rw [T.symm i j]; exact (universal_bottom_filling T leaf sat hj i).1 hlt
      · simp only [hj, ite_false]
    unfold spoke; rw [heq]
    exact Field.inv_mul_cancel hne
  · intro hgt
    have heq : HalfSupportToBands1To8.onBottom dg m₀ (W i) = fun _ => 0 := by
      funext j; unfold HalfSupportToBands1To8.onBottom
      by_cases hj : dg j = m₀
      · simp only [hj, ite_true]
        rw [T.symm i j]; exact (universal_bottom_filling T leaf sat hj i).2 hgt
      · simp only [hj, ite_false]
    unfold spoke; rw [heq]
    have hz : paidTest μ w (fun _ => 0) = 0 := by
      unfold paidTest mean; exact (fsum_congr fun _ => by grind only).trans fsum_zero_r
    rw [hz, Semiring.mul_zero]

/-- Bridge vertices are always cheap (`pr j ≤ A`) on `Leaf4Top + Sat`. -/
theorem physical_bridge_cheap (leaf : Leaf) (sat : Sat) {j : Fin n}
    (br : Bridge dg W D₀ t₀ j) : pr j ≤ (S).A := by
  obtain ⟨mid, h, top, edge⟩ := br
  have ov := (leaf_order T leaf).2.2.1
  apply Std.not_lt.mp; intro bad
  have exp : 1 - q₀ < pr j := bad
  have cap (i : Fin n) : W h i + W j i ≤ 1 := by
    by_cases bot : dg i = m₀
    · have off : W j i = 0 := by
        apply Std.le_antisymm _ (T.box j i).1; apply Std.not_lt.mp; intro yes
        have px := T.face.signs.occupied j i yes; rw [sat i bot] at px; grind only
      rw [off, Semiring.add_zero]; exact (T.box h i).2
    · have mn : m₀ ≤ dg i := argMin_le k dg i
      exact (unconditional_off_bottom_disjoint T.symm T.box T.cap
        (show D₀ + t₀ + m₀ = β by grind only) top mid (i := i) (by grind only) edge).2
  have m := mean_mono T.pos cap
  rw [mean_add, mean_const one] at m
  change dg h + dg j ≤ 1 at m; grind only

/-- When `Q < α`, no top vertex can be blind: every vertex of degree `D₀` has at
least one bridge neighbor (`dg j = t₀` and `0 < W h j`). -/
theorem no_blind_top (leaf : Leaf) (hq : (S).Q < (S).α) {h : Fin n} (hd : dg h = D₀) :
    ∃ j : Fin n, dg j = t₀ ∧ 0 < W h j := by
  apply Classical.byContradiction; intro no
  have tmiss (j : Fin n) (jd : dg j = t₀) : W h j = 0 := by
    apply Std.le_antisymm _ (T.box h j).1; apply Std.not_lt.mp; intro pos
    exact no ⟨j, jd, pos⟩
  have hmiss {x : Fin n} (hi : t₀ < dg x) : W h x = 0 := top_highMiss T leaf hd hi
  have ord := leaf_order T leaf
  have count (u : PosSupp w) :
      slots u.1 (W h) ≤ 1 + (if hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1 then 1 else 0) := by
    let z := Z₁ u
    have pl := mark5_placement T leaf u
    have ki := mark5_kind_iff T leaf u
    rw [← mark5_total T u.1 (W h)]
    unfold Mark.total
    have b0 := (T.box h z.i).2; have b1 := (T.box h z.j).2; have b2 := (T.box h z.l).2
    have noTopCase (ntop : ¬ hasTop k μ W u.1) :
        W h z.i + W h z.j + W h z.l ≤ 1 + (if hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1 then 1 else 0) := by
      have e := mark5_edges T u
      have tight := mark5_tight T u
      unfold Mark.total at tight
      have nwing : ¬ (hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1) := fun c => ntop c.1
      simp only [nwing, ite_false]
      have ltD (x : Fin n) (hx : x = z.i ∨ x = z.j ∨ x = z.l) : dg x < D₀ := by
        have hle := (deg_bounds T x).2
        have hne : dg x ≠ D₀ := fun eq =>
          ntop (show AnySlot u.1 (fun y => dg y = D₀) from (mark5_slot_mem T).mpr (by
            rcases hx with rfl | rfl | rfl
            · exact Or.inl eq
            · exact Or.inr (Or.inl eq)
            · exact Or.inr (Or.inr eq)))
        grind only
      have pair (x y r : Fin n) (hr : dg r < D₀) (hsum : dg x + dg y + dg r = β)
          (hxy : 0 < W x y) : W h x = 0 ∨ W h y = 0 := by
        by_cases hx : 0 < W h x
        · right; apply Std.le_antisymm _ (T.box h y).1; apply Std.not_lt.mp; intro hy
          have c := T.cap (h, x, y) ⟨hx, hxy, T.symm h y ▸ hy⟩
          change dg h + dg x + dg y ≤ β at c; rw [hd] at c; grind only
        · exact Or.inl (Std.le_antisymm (Std.not_lt.mp hx) (T.box h x).1)
      have p1 := pair z.i z.j z.l (ltD z.l (Or.inr (Or.inr rfl))) (by grind only) e.1
      have p2 := pair z.j z.l z.i (ltD z.i (Or.inl rfl)) (by grind only) e.2.1
      have p3 := pair z.l z.i z.j (ltD z.j (Or.inr (Or.inl rfl))) (by grind only) e.2.2
      rcases p1 with h1 | h1 <;> rcases p2 with h2 | h2 <;> rcases p3 with h3 | h3 <;>
        (try rw [h1]) <;> (try rw [h2]) <;> (try rw [h3]) <;> grind only
    cases hk : z.kind with
    | mixed =>
      obtain ⟨di, dj, _, _⟩ := pl.1 hk
      have htb := ki.1.mp hk
      have nwing : ¬ (hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1) := fun c => c.2 htb.2
      simp only [nwing, ite_false]
      rw [hmiss (by rw [di]; exact ord.2.1), tmiss z.j dj]; grind only
    | wing =>
      obtain ⟨di, _, _, _, _⟩ := pl.2.1 hk
      have htw := ki.2.1.mp hk
      simp only [htw]
      rw [hmiss (by rw [di]; exact ord.2.1)]; grind only
    | center => exact noTopCase (ki.2.2.1.mp hk).1.1
    | flat => exact noTopCase (ki.2.2.2.1.mp hk).1.1
    | ordinary => exact noTopCase (ki.2.2.2.2.mp hk).1.1
  have bill := (ν).mono count
  rw [(ν).add, paid_slots_eq T (W h), paid_row_eq T h, hd] at bill
  have hone : (ν).val (fun _ => 1) = totalMarkedMass w := posSuppIntegral_one T.face
  have hwing : (ν).val (fun u => if hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1 then 1 else 0) =
      massQ k μ W w :=
    (posSuppIntegral_lift (fun t => (T.face.table t).1)
      (fun t => if hasTop k μ W t ∧ ¬ hasBot k μ W t then 1 else 0)).1
  rw [hone, hwing] at bill
  have sel := HalfSupportToBands1To8.selected T leaf
  have coords := faceState_coords k μ one W β w
  have pQ : (S).Q = massQ k μ W w := (MarkedToLP.selectedCoordinates sel leaf.2.1).2.2.2.2.2.1
  have pα : (S).α = D₀ - c₀ - totalMarkedMass w := by
    dsimp only [State.α]
    rw [coords.2.1, coords.2.2.2.2.2.1, coords.2.2.2.2.1]
  rw [pQ, pα] at hq
  grind only

/-- Nonnegativity of the anchor deficit `K S` on `Leaf4Top + Sat`. -/
theorem K_nonneg (leaf : Leaf) (sat : Sat) : 0 ≤ MarkedBranch.K S := by
  obtain ⟨h, j, _, _, hd, jd, hj, _⟩ := HalfSupportToBands1To8.leaf_rows101_106_121 T leaf
  have coords := faceState_coords k μ one W β w
  rw [coords.2.1] at hd; rw [coords.2.2.1] at jd
  rw [← HalfSupportToBand0.deficit_gap T hd jd]
  have hnn (i : Fin n) : 0 ≤ (q₀ - pr i) * (1 - W h i - W j i) := by
    by_cases bm : dg i = m₀
    · rw [sat i bm]; grind only
    · have gt : m₀ < dg i := by have := (deg_bounds T i).1; grind only
      have disj := (unconditional_off_bottom_disjoint T.symm T.box T.cap
        (show D₀ + t₀ + m₀ = β by grind only) hd jd gt hj).2
      have ceil := HalfSupportToBand0.ceiling_of_bottom T leaf sat i
      exact OrderedRing.mul_nonneg (by grind only) (by grind only)
  have h0 : (Vμ).val (fun _ => 0) = 0 := by rw [(Vμ).constVal]; grind only
  rw [← h0]; exact (Vμ).mono hnn

/-- On every fork branch (`2 * A * K < T * a`), `0 < T` (equivalently `1/2 < q₀`)
is automatic from `0 ≤ K` and `0 < a`. -/
theorem fork_half_lt_q (leaf : Leaf) (sat : Sat)
    (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a) :
    1 / 2 < q₀ := by
  have hK := K_nonneg T leaf sat
  have hqlt := (leaf_order T leaf).2.2.2.2
  have hA : 0 < (S).A := by change 0 < 1 - q₀; grind only
  have hAK : 0 ≤ 2 * (S).A * MarkedBranch.K S :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind only) (Std.le_of_lt hA)) hK
  have hTa : 0 < (S).T * (S).a := Std.lt_of_le_of_lt hAK fork
  have sel := HalfSupportToBands1To8.selected T leaf
  have sc := MarkedToLP.selectedCoordinates sel leaf.2.1
  have hbp : 0 < (S).b := sc.2.2.2.2.2.2
  have hQnn : 0 ≤ (S).Q := by
    have hqeq : (S).Q = massQ k μ W w := sc.2.2.2.2.2.1
    rw [hqeq]
    unfold massQ tripleIntegral
    refine fsum_nonneg fun a => fsum_nonneg fun b => fsum_nonneg fun c =>
      OrderedRing.mul_nonneg (T.face.table (a, b, c)).1 (by dsimp only; split <;> grind only)
  have hap : 0 < (S).a := by
    change 0 ≤ (S).a - (S).b at hQnn
    grind only
  have hTpos : 0 < (S).T := by
    apply Std.not_le.mp; intro hle
    have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hle (Std.le_of_lt hap)
    grind only
  change 0 < 2 * q₀ - 1 at hTpos; grind only

/-!
================================================================================
SECTION 3: `GraphonTests`, `PaidMarginal`, `PairPrices`, `TopCheap`, `bottomRoles`
================================================================================
-/

/-- Center mass `n` of the face. -/
def centerMass : R := roleMass w (Center k μ W t₀)

/-- Flat mass `φ` of the face. -/
def flatMass : R := roleMass w (Flat k μ W t₀)

/-- Wing degree spread `PQ` of the face. -/
def wingSpread : R := (ν).val (fun u => (Z₁ u).kind.Q * (Z₁ u).Δ dg)

/-- Center degree spread `Pn` of the face. -/
def centerSpread : R := (ν).val (fun u => (Z₁ u).kind.n * (Z₁ u).Δ dg)

/-- Reduced payment scalar matching `GraphonTests`. -/
def reducedPaid (h : Fin n) : R :=
  let o := faceObs k μ W β w h
  (Vμ).val (fun i => o.price i * (o.v S i * o.r S i))

theorem finiteVertexLaws (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h = D₀) :
    VertexLaws S (faceObs k μ W β w h) := by
  have ord := leaf_order T leaf
  have coords := faceState_coords k μ one W β w
  have ⟨hbm, hbp0⟩ := bottomMass_leaf T leaf
  have hbp : 0 < bottomMass μ W w m₀ := by rw [hbm]; exact hbp0
  refine {
    interior := {
      half := ord.2.2.2.1
      price := ord.2.2.2.2
      mt := by rw [coords.2.2.2.1, coords.2.2.1]; exact ord.1
      tD := by rw [coords.2.2.1, coords.2.1]; exact ord.2.1 }
    degree := fun i => by rw [coords.2.2.2.1, coords.2.1]; exact deg_bounds T i
    price := fun i => ⟨(T.face.prices i).1, HalfSupportToBand0.ceiling_of_bottom T leaf sat i⟩
    top := fun i => T.box h i
    bottom := fun i => ⟨spoke_nonneg T hbp i, spoke_le_one T hbp i⟩
    highMiss := fun i hi => by
      rw [coords.2.2.1] at hi; exact top_highMiss T leaf hd hi
    tieBridge := fun i hi hit => by
      rw [coords.2.2.1] at hi; exact ⟨hi, h, hd, hit⟩ }

theorem finiteSymmMarkLaws (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h = D₀)
    (ub : PosSupp w × Bool) :
    MarkLaws S (faceObs k μ W β w h) (Z₂ ub) := by
  have coords := faceState_coords k μ one W β w
  have pl := symmMark5_placement T leaf ub
  have e := symmMark5_edges T ub
  have pairCap (x y : Fin n) (hxy : 0 < W x y) : PairCap S (faceObs k μ W β w h) x y := by
    intro hgt
    dsimp only [faceObs] at hgt
    rw [coords.1, coords.2.1] at hgt
    by_cases hx : 0 < W h x
    · by_cases hy : 0 < W h y
      · have c := T.cap (h, x, y) ⟨hx, hxy, T.symm h y ▸ hy⟩
        change dg h + dg x + dg y ≤ β at c; rw [hd] at c; grind only
      · have hy0 := Std.le_antisymm (Std.not_lt.mp hy) (T.box h y).1
        change W h x * W h y = 0; rw [hy0, Semiring.mul_zero]
    · have hx0 := Std.le_antisymm (Std.not_lt.mp hx) (T.box h x).1
      change W h x * W h y = 0; rw [hx0, Semiring.zero_mul]
  refine {
    tight := by rw [coords.1]; exact symmMark5_tight T ub
    cap := ⟨pairCap _ _ e.1, pairCap _ _ (T.symm _ _ ▸ e.2.2), pairCap _ _ e.2.1⟩
    support := by
      cases hk : (Z₂ ub).kind with
      | mixed =>
        obtain ⟨di, _, dl, br⟩ := pl.1 hk
        dsimp only [faceObs]; rw [coords.2.1]; exact ⟨di, br, sat _ dl⟩
      | wing =>
        obtain ⟨_, _, hle, hlt, hsum⟩ := pl.2.1 hk
        dsimp only [faceObs]; rw [coords.2.2.2.1, coords.2.2.1]
        exact ⟨by grind only, hle, Std.le_of_lt hlt⟩
      | center =>
        obtain ⟨br, _, hle, hlt, hsum⟩ := pl.2.2.1 hk
        dsimp only [faceObs]; rw [coords.2.2.1, coords.2.2.2.1, coords.2.1]
        exact ⟨br.1, by grind only, hle, hlt⟩
      | ordinary =>
        obtain ⟨_, _, _, hi, hj, hl, _⟩ := pl.2.2.2.2 hk
        dsimp only [faceObs]; rw [coords.2.1]; exact ⟨hi, hj, hl⟩
      | flat =>
        obtain ⟨_, _, _, _, _, _, ti, tj, tl, bi, bj, bl⟩ := pl.2.2.2.1 hk
        dsimp only [faceObs]; rw [coords.2.2.1]; exact ⟨⟨ti, tj, tl⟩, bi, bj, bl⟩ }

theorem finiteSymmPaidMarginal (h : Fin n) :
    PaidMarginal (faceObs k μ W β w h) Z₂ (Vμ).asTests (ν₂).asTests := by
  intro f v hv
  change (ν₂).val (fun ub => (Z₂ ub).total f) = v
  have eq1 : (fun ub : PosSupp w × Bool => (Z₂ ub).total f) = fun ub => slots ub.1.1 f :=
    funext fun ub => symmMark5_total T ub f
  rw [eq1, symmMoment_lift w (fun u => slots u.1 f), paid_slots_eq T f]
  exact hv

theorem finiteSymmPairPrices (h : Fin n) :
    PairPrices (faceObs k μ W β w h) Z₂ :=
  fun ub => symmMark5_pairPrices T ub

theorem finiteSymmTopCheap (leaf : Leaf) (sat : Sat) (cheap : (S).Q < (S).α + (S).b) (h : Fin n) :
    TopCheap S (faceObs k μ W β w h) Z₂ true := by
  intro ub hk
  have pl := symmMark5_placement T leaf ub
  have di : dg (Z₂ ub).i = D₀ := by
    rcases hk with hm | ⟨_, hw⟩
    · exact (pl.1 hm).1
    · exact (pl.2.1 hw).1
  exact HalfSupportToBand0.cheap_on_top T leaf sat cheap di

theorem finiteSymmBottomRoles (leaf : Leaf) :
    bottomRoles Z₂ (bottomLevel k μ W) := by
  intro ub
  have pl := symmMark5_placement T leaf ub
  have decFalse {x : Fin n} (h : m₀ < dg x) : bottomLevel k μ W x = false := by
    unfold bottomLevel; exact _root_.decide_eq_false (by grind only)
  have decTrue {x : Fin n} (h : dg x = m₀) : bottomLevel k μ W x = true := by
    unfold bottomLevel; exact decide_eq_true h
  have ord := leaf_order T leaf
  cases hk : (Z₂ ub).kind with
  | mixed =>
    obtain ⟨di, dj, dl, _⟩ := pl.1 hk
    exact ⟨decFalse (by grind only), decFalse (by grind only), by simp [decTrue dl]⟩
  | wing =>
    obtain ⟨di, ml, hle, _, _⟩ := pl.2.1 hk
    exact ⟨decFalse (by grind only), decFalse (by grind only), by simp [decFalse ml]⟩
  | center =>
    obtain ⟨br, ml, hle, _, _⟩ := pl.2.2.1 hk
    have di := br.1
    exact ⟨decFalse (by grind only), decFalse (by grind only), by simp [decFalse ml]⟩
  | flat =>
    obtain ⟨mi, mj, ml, _⟩ := pl.2.2.2.1 hk
    exact ⟨decFalse mi, decFalse mj, by simp [decFalse ml]⟩
  | ordinary =>
    obtain ⟨mi, mj, ml, _⟩ := pl.2.2.2.2 hk
    exact ⟨decFalse mi, decFalse mj, by simp [decFalse ml]⟩

theorem finiteSymmGraphonTests (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h = D₀) :
    GraphonTests S (faceObs k μ W β w h) Z₂ (Vμ).asTests (ν₂).asTests
      (centerMass T) (flatMass T) (wingSpread T) (centerSpread T) (reducedPaid T h) := by
  have coords := faceState_coords k μ one W β w
  have sel := HalfSupportToBands1To8.selected T leaf
  have sc := MarkedToLP.selectedCoordinates sel leaf.2.1
  have sp := spoke_graphon_laws T leaf sat
  have marg := finiteSymmPaidMarginal T h
  have hkind_val (P : Triple n → Prop) (f : Kind → R)
      (hmatch : ∀ u : PosSupp w, f (Z₁ u).kind = if P u.1 then 1 else 0) :
      (ν₂).val (fun ub => f (Z₂ ub).kind) = roleMass w P := by
    have eq1 : (fun ub : PosSupp w × Bool => f (Z₂ ub).kind) = fun ub => f (Z₁ ub.1).kind :=
      funext fun ub => congrArg f (symmMark5_basic T ub).1
    rw [eq1, symmMoment_lift w (fun u => f (Z₁ u).kind)]
    unfold roleMass flag
    exact congrArg (ν).val (funext hmatch)
  have hmix : (ν₂).val (fun ub => (Z₂ ub).kind.b) = (S).b := by
    rw [hkind_val (fun t => hasTop k μ W t ∧ hasBot k μ W t) Kind.b (fun u => by
      have ki := (mark5_kind_iff T leaf u).1
      cases hk : (Z₁ u).kind <;> simp only [Kind.b, hk, ← ki] <;> simp)]
    unfold roleMass flag posSuppMoment
    dsimp only
    have h1 := (posSuppIntegral_lift (fun t => (T.face.table t).1)
      (fun t => if hasTop k μ W t ∧ hasBot k μ W t then 1 else 0)).1
    refine Eq.trans (congrArg (posSuppIntegral w) (funext fun u => ?_)) (h1.trans coords.2.2.2.2.2.2.2.1.symm)
    by_cases cond : hasTop k μ W u.1 ∧ hasBot k μ W u.1 <;> simp [cond]
  have hwing : (ν₂).val (fun ub => (Z₂ ub).kind.Q) = (S).Q := by
    rw [hkind_val (fun t => hasTop k μ W t ∧ ¬ hasBot k μ W t) Kind.Q (fun u => by
      have ki := (mark5_kind_iff T leaf u).2.1
      cases hk : (Z₁ u).kind <;> simp only [Kind.Q, hk, ← ki] <;> simp)]
    unfold roleMass flag posSuppMoment
    dsimp only
    have h1 := (posSuppIntegral_lift (fun t => (T.face.table t).1)
      (fun t => if hasTop k μ W t ∧ ¬ hasBot k μ W t then 1 else 0)).1
    refine Eq.trans (congrArg (posSuppIntegral w) (funext fun u => ?_)) (h1.trans sc.2.2.2.2.2.1.symm)
    by_cases cond : hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1 <;> simp [cond]
  have hneit : (ν₂).val (fun ub => (Z₂ ub).kind.w) = (S).w := by
    rw [hkind_val (fun t => Neither k μ W t) Kind.w (fun u => by
      have ki := mark5_kind_iff T leaf u
      cases hk : (Z₁ u).kind with
      | mixed => have := (ki.1.mp hk).1; simp only [Kind.w, Neither, this, not_true_eq_false, false_and, ite_false]
      | wing => have := (ki.2.1.mp hk).1; simp only [Kind.w, Neither, this, not_true_eq_false, false_and, ite_false]
      | center => have := (ki.2.2.1.mp hk).1; simp only [Kind.w, this, ite_true]
      | flat => have := (ki.2.2.2.1.mp hk).1; simp only [Kind.w, this, ite_true]
      | ordinary => have := (ki.2.2.2.2.mp hk).1; simp only [Kind.w, this, ite_true])]
    unfold roleMass flag posSuppMoment
    dsimp only
    have h1 := (posSuppIntegral_lift (fun t => (T.face.table t).1)
      (fun t => if Neither k μ W t then 1 else 0)).1
    have hmw : tripleIntegral (weightAt w) (fun t => if Neither k μ W t then 1 else 0) = massW k μ W w := by
      unfold Neither massW
      exact tripleIntegral_congr fun t => by
        by_cases h : ¬ hasTop k μ W t ∧ ¬ hasBot k μ W t <;> simp [h]
    exact (h1.trans hmw).trans coords.2.2.2.2.2.2.2.2.symm
  have hcent : (ν₂).val (fun ub => (Z₂ ub).kind.n) = centerMass T :=
    hkind_val (Center k μ W t₀) Kind.n (fun u => by
      have ki := (mark5_kind_iff T leaf u).2.2.1
      cases hk : (Z₁ u).kind <;> simp only [Kind.n, hk, ← ki] <;> simp)
  have hflat : (ν₂).val (fun ub => (Z₂ ub).kind.φ) = flatMass T :=
    hkind_val (Flat k μ W t₀) Kind.φ (fun u => by
      have ki := (mark5_kind_iff T leaf u).2.2.2.1
      cases hk : (Z₁ u).kind <;> simp only [Kind.φ, hk, ← ki] <;> simp)
  have hspQ : (ν₂).val (fun ub => (Z₂ ub).kind.Q * (Z₂ ub).Δ dg) = wingSpread T := by
    have eq1 : (fun ub : PosSupp w × Bool => (Z₂ ub).kind.Q * (Z₂ ub).Δ dg) =
        fun ub => (Z₁ ub.1).kind.Q * (Z₁ ub.1).Δ dg := funext fun ub => by
      have hb := symmMark5_basic T ub
      unfold Mark.Δ; rw [hb.1, hb.2.2.1, hb.2.2.2.1]
    rw [eq1, symmMoment_lift w (fun u => (Z₁ u).kind.Q * (Z₁ u).Δ dg)]; rfl
  have hspN : (ν₂).val (fun ub => (Z₂ ub).kind.n * (Z₂ ub).Δ dg) = centerSpread T := by
    have eq1 : (fun ub : PosSupp w × Bool => (Z₂ ub).kind.n * (Z₂ ub).Δ dg) =
        fun ub => (Z₁ ub.1).kind.n * (Z₁ ub.1).Δ dg := funext fun ub => by
      have hb := symmMark5_basic T ub
      unfold Mark.Δ; rw [hb.1, hb.2.2.1, hb.2.2.2.1]
    rw [eq1, symmMoment_lift w (fun u => (Z₁ u).kind.n * (Z₁ u).Δ dg)]; rfl
  refine {
    vertex := finiteVertexLaws T leaf sat hd
    marks := finiteSymmMarkLaws T leaf sat hd
    one := KKTToSection.vertexMoment_mass μ T.pos one
    price := by change mean μ pr = 3 * (S).s; rw [T.face.balance, coords.2.2.2.2.1]
    degree := by
      change mean μ dg = 1 / 2
      have hden : density μ W = 1 / 2 := by
        have hrc : mean μ (fun i => rowCost μ W pr i + mean μ (fun j => pr j * W i j)) =
            density μ W := by
          have pt (i : Fin n) : rowCost μ W pr i + mean μ (fun j => pr j * W i j) = dg i := by
            unfold rowCost degree mean
            rw [← fsum_add]
            exact fsum_congr fun j => by grind only
          rw [show (fun i => rowCost μ W pr i + mean μ (fun j => pr j * W i j)) = dg from funext pt]
          rfl
        rw [mean_add] at hrc
        have hconst : mean μ (rowCost μ W pr) = c₀ := by
          rw [show rowCost μ W pr = fun _ => c₀ from funext T.equal_row_cost, mean_const one]
        have hpaid : mean μ (fun i => mean μ (fun j => pr j * W i j)) = β * totalMarkedMass w := by
          rw [mean_swap]
          have hsym (j : Fin n) : mean μ (fun i => pr j * W i j) = pr j * dg j := by
            rw [mean_scale]
            exact congrArg (pr j * ·) (fsum_congr fun i => by dsimp only; rw [T.symm i j])
          rw [show (fun j => mean μ (fun i => pr j * W i j)) = fun j => pr j * dg j from funext hsym]
          exact T.face.paid
        rw [hconst, hpaid] at hrc; grind only
      exact hden
    paidDegree := by
      change mean μ (fun i => pr i * dg i) = (S).β * (S).s
      rw [T.face.paid, coords.1, coords.2.2.2.2.1]
    top := by change dg h = (S).D; rw [hd, coords.2.1]
    paidTop := by
      change (Vμ).val (fun i => pr i * W h i) = (S).D - (S).c
      rw [paid_row_eq T h, hd, coords.2.1, coords.2.2.2.2.2.1]
    bottom := by change (Vμ).val (spoke μ W w m₀) = (S).m; rw [sp.1, coords.2.2.2.1]
    paidBottom := by
      change (Vμ).val (fun i => pr i * spoke μ W w m₀ i) = (S).m - (S).c
      rw [sp.2.1, coords.2.2.2.1, coords.2.2.2.2.2.1]
    filling := sp.2.2
    reducedPrice := rfl
    reducedMarginal := marg _ _ rfl
    excessMarginal := fun x hx => marg _ x hx
    zero := by
      change (ν₂).val (fun _ => 0) = 0
      rw [symmMoment_lift w (fun _ => 0), (ν).constVal]; grind only
    mixed := hmix
    wing := hwing
    neither := hneit
    center := hcent
    flat := hflat
    wingSpread := hspQ
    centerSpread := hspN }

theorem finiteSymmMissSection (h : Fin n) :
    let o := faceObs k μ W β w h
    MissSection S o (Vμ).asTests ((Vμ).val (lowDensity S o)) :=
  ⟨rfl, ⟨_, rfl⟩⟩

/-!
================================================================================
SECTION 4: `OnceFlat`, `neighborFloor`, AND `once` CENTER VANISHING
================================================================================
-/

/-- Section 6a: Unconditional `neighborFloor` for every bridge's exterior neighbor. -/
theorem physical_neighborFloor (leaf : Leaf) (q : 1 / 2 < q₀) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b)
    {j x : Fin n} (br : Bridge dg W D₀ t₀ j) (out : m₀ < dg x) (hit : 0 < W j x) :
    MarkedBranch.floorH S ≤ (S).A * dg x :=
  HalfSupportToBand0.bridge_neighbor_floor T leaf q sat cheap br out hit

/-- Section 6b: Unconditional `OnceFlat` for every bridge on any `once` branch. -/
theorem physical_onceFlat (leaf : Leaf) (q : 1 / 2 < q₀) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b)
    {j : Fin n} (br : Bridge dg W D₀ t₀ j) (once : Bool)
    (onceCond : once = true → (S).A * ((S).D + (S).m) < 2 * MarkedBranch.floorH S) :
    OnceFlat k μ W w t₀ j once := by
  cases once with
  | false => intro h; cases h
  | true =>
    have coords := faceState_coords k μ one W β w
    have hA : 0 ≤ (S).A := by have := (leaf_order T leaf).2.2.2.2; change 0 ≤ 1 - q₀; grind only
    have strict : (S).A * (D₀ + m₀) < 2 * MarkedBranch.floorH S := by
      rw [← coords.2.1, ← coords.2.2.2.1]; exact onceCond rfl
    exact HalfSupportToBands1To8.onceFlat_of_neighbor_floor T br.1 (by grind only) hA strict
      (fun i hi hit => physical_neighborFloor T leaf q sat cheap br hi hit)

/-- Section 6c: On `once`, no `.center` triple can exist in `PosSupp w`, so `centerMass = 0`. -/
theorem physical_once_no_centers (leaf : Leaf) (q : 1 / 2 < q₀) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b)
    (onceCond : (S).A * ((S).D + (S).m) < 2 * MarkedBranch.floorH S) :
    (∀ ub : PosSupp w × Bool, (Z₂ ub).kind ≠ .center) ∧ centerMass T = 0 := by
  have noC (u : PosSupp w) : (Z₁ u).kind ≠ .center := by
    intro hc
    obtain ⟨br, ml, hle, _, _⟩ := (mark5_placement T leaf u).2.2.1 hc
    have e := mark5_edges T u
    exact HalfSupportToBand0.once_no_two T leaf q sat cheap onceCond br
      (by grind only) ml e.2.1 ⟨e.1, T.symm _ _ ▸ e.2.2⟩
  refine ⟨fun ub hc => noC ub.1 ((symmMark5_basic T ub).1 ▸ hc), ?_⟩
  unfold centerMass roleMass flag
  have hzero (u : PosSupp w) : (if Center k μ W t₀ u.1 then (1 : R) else 0) = 0 := by
    by_cases h : Center k μ W t₀ u.1
    · exact ((noC u) ((mark5_kind_iff T leaf u).2.2.1.mpr h)).elim
    · simp only [h, ite_false]
  rw [show (fun u : PosSupp w => if Center k μ W t₀ u.1 then (1 : R) else 0) = fun _ => 0 from
    funext hzero, (ν).constVal]; grind only

/-!
================================================================================
SECTION 5: `ReciprocalSection`, `row164`, `row165`, AND UPPER-CUTOFF WIRING
================================================================================
-/

private def takeKind (once : Bool) (kd : Kind) : R :=
  match kd with | .ordinary => 1 | .flat => if once then 1 else 0 | _ => 0

private def sort3 (a b c : R) : R × R × R :=
  if a ≤ b then
    if b ≤ c then (a, b, c)
    else if a ≤ c then (a, c, b)
    else (c, a, b)
  else
    if a ≤ c then (b, a, c)
    else if b ≤ c then (b, c, a)
    else (c, b, a)

private theorem sort3_props (a b c : R) :
    let p := sort3 a b c
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧
      ((p.1 = a ∧ p.2.1 = b ∧ p.2.2 = c) ∨ (p.1 = a ∧ p.2.1 = c ∧ p.2.2 = b) ∨
       (p.1 = b ∧ p.2.1 = a ∧ p.2.2 = c) ∨ (p.1 = b ∧ p.2.1 = c ∧ p.2.2 = a) ∨
       (p.1 = c ∧ p.2.1 = a ∧ p.2.2 = b) ∨ (p.1 = c ∧ p.2.1 = b ∧ p.2.2 = a)) := by
  dsimp only [sort3]
  repeat' split
  all_goals dsimp only
  all_goals grind only

private theorem sort3_first (a b c : R) :
    (sort3 a b c).1 ≤ a ∧ (sort3 a b c).1 ≤ b ∧ (sort3 a b c).1 ≤ c := by
  dsimp only [sort3]
  repeat' split
  all_goals dsimp only
  all_goals grind only

/-- Opposite-vertex degree floor: if a vertex `x` is adjacent to two slots of an
occupied tight triple `(a, b, c)`, the third slot has degree at least `dg x`. -/
private theorem opposite_slot_deg
    (T : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1 / 2 - β * totalMarkedMass w))
    {x a b c : Fin n}
    (tight : dg a + dg b + dg c = β) (hab : 0 < W a b)
    (hxa : 0 < W x a) (hxb : 0 < W x b) : dg x ≤ dg c := by
  have hc := T.cap (x, a, b) ⟨hxa, hab, T.symm x b ▸ hxb⟩
  change dg x + dg a + dg b ≤ β at hc
  grind only

/-- Every missed triple (`.ordinary`, or `.flat` on `once = true`) has at least
one slot with `exteriorGap h j x = 1` for any occupied `(h, j)` pair with
`OnceFlat j once`. -/
private theorem missed_has_exterior_hole (leaf : Leaf) {h j : Fin n}
    (hd : dg h = D₀) (jd : dg j = t₀) (once : Bool)
    (exc : OnceFlat k μ W w t₀ j once) (ub : PosSupp w × Bool)
    (htake : takeKind once (Z₂ ub).kind = 1) :
    ∃ x : Fin n, (x = (Z₂ ub).i ∨ x = (Z₂ ub).j ∨ x = (Z₂ ub).l) ∧
      exteriorGap μ W m₀ h j x = 1 := by
  let z := Z₂ ub
  have pl := symmMark5_placement T leaf ub
  have e := symmMark5_edges T ub
  have tight := symmMark5_tight T ub
  unfold Mark.total at tight
  have hmiss {x : Fin n} (hx : t₀ < dg x) : W h x = 0 := top_highMiss T leaf hd hx
  have holeOf {x : Fin n} (xm : m₀ < dg x) (hx : W h x = 0) (jx : W j x = 0) :
      exteriorGap μ W m₀ h j x = 1 := by
    unfold exteriorGap; simp only [show dg x ≠ m₀ by grind only, ite_false, hx, jx]; grind only
  change takeKind once z.kind = 1 at htake
  cases hk : z.kind with
  | mixed => simp [hk, takeKind] at htake <;> grind only
  | wing => simp [hk, takeKind] at htake <;> grind only
  | center => simp [hk, takeKind] at htake <;> grind only
  | flat =>
    have honce : once = true := by
      cases once with
      | false => simp [hk, takeKind] at htake <;> grind only
      | true => rfl
    obtain ⟨mi, mj, ml, _, _, _, ti, tj, tl, bi, bj, bl⟩ := pl.2.2.2.1 hk
    have hflat : Flat k μ W t₀ ub.1.1 := (mark5_kind_iff T leaf ub.1).2.2.2.1.mp
      ((symmMark5_basic T ub).1 ▸ hk)
    have hnotall : ¬ AllSlots ub.1.1 (fun x => 0 < W j x) := exc honce ub.1 hflat
    have hnotall' : ¬ (0 < W j z.i ∧ 0 < W j z.j ∧ 0 < W j z.l) := by
      intro hall; apply hnotall
      have eq1 : Z₂ ub = Z₁ ub.1 := by
        have kf : (Z₁ ub.1).kind = .flat := (symmMark5_basic T ub).1.symm.trans hk
        dsimp only [symmMark5]
        split
        · rename_i sw; exact (by have h := sw.1; change (Z₁ ub.1).kind = .wing ∨ (Z₁ ub.1).kind = .center at h; rw [kf] at h; cases h <;> contradiction)
        · rfl
      apply (mark5_all_mem T).mpr
      change 0 < W j (Z₁ ub.1).i ∧ 0 < W j (Z₁ ub.1).j ∧ 0 < W j (Z₁ ub.1).l
      rw [← eq1]; exact hall
    have noh (x : Fin n) (tx : t₀ ≤ dg x) (nbx : ¬ Bridge dg W D₀ t₀ x) : W h x = 0 := by
      by_cases hgt : t₀ < dg x
      · exact hmiss hgt
      · apply Std.le_antisymm _ (T.box h x).1; apply Std.not_lt.mp; intro hpos
        exact nbx ⟨by grind only, h, hd, hpos⟩
    have hj0 : W j z.i = 0 ∨ W j z.j = 0 ∨ W j z.l = 0 := by
      by_cases hi : 0 < W j z.i
      · by_cases hj' : 0 < W j z.j
        · by_cases hl' : 0 < W j z.l
          · exact (hnotall' ⟨hi, hj', hl'⟩).elim
          · exact Or.inr (Or.inr (Std.le_antisymm (Std.not_lt.mp hl') (T.box j z.l).1))
        · exact Or.inr (Or.inl (Std.le_antisymm (Std.not_lt.mp hj') (T.box j z.j).1))
      · exact Or.inl (Std.le_antisymm (Std.not_lt.mp hi) (T.box j z.i).1)
    rcases hj0 with h0 | h0 | h0
    · exact ⟨z.i, Or.inl rfl, holeOf mi (noh z.i ti bi) h0⟩
    · exact ⟨z.j, Or.inr (Or.inl rfl), holeOf mj (noh z.j tj bj) h0⟩
    · exact ⟨z.l, Or.inr (Or.inr rfl), holeOf ml (noh z.l tl bl) h0⟩
  | ordinary =>
    obtain ⟨mi, mj, ml, diD, djD, dlD, bi, bj, bl, nall⟩ := pl.2.2.2.2 hk
    apply Classical.byContradiction; intro nohole
    have cov (x : Fin n) (xm : m₀ < dg x) (hx : x = z.i ∨ x = z.j ∨ x = z.l) :
        0 < W h x ∨ 0 < W j x := by
      by_cases h1 : 0 < W h x
      · exact Or.inl h1
      · by_cases h2 : 0 < W j x
        · exact Or.inr h2
        · exfalso; apply nohole
          exact ⟨x, hx, holeOf xm (Std.le_antisymm (Std.not_lt.mp h1) (T.box h x).1)
            (Std.le_antisymm (Std.not_lt.mp h2) (T.box j x).1)⟩
    have hlt_t {x : Fin n} (nbx : ¬ Bridge dg W D₀ t₀ x) (hpos : 0 < W h x) : dg x < t₀ := by
      by_cases hgt : t₀ < dg x
      · have := hmiss hgt; grind only
      · by_cases heq : dg x = t₀
        · exact (nbx ⟨heq, h, hd, hpos⟩).elim
        · grind only
    have ci := cov z.i mi (Or.inl rfl)
    have cj := cov z.j mj (Or.inr (Or.inl rfl))
    have cl := cov z.l ml (Or.inr (Or.inr rfl))
    rcases ci with hi | hi <;> rcases cj with hj' | hj' <;> rcases cl with hl' | hl'
    · have := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'; rw [hd] at this; grind only
    · have := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'; rw [hd] at this; grind only
    · have := opposite_slot_deg T (c := (Z₂ ub).j) (by grind only) e.2.2 hl' hi; rw [hd] at this; grind only
    · have := opposite_slot_deg T (c := (Z₂ ub).i) (by grind only) e.2.1 hj' hl'; rw [jd] at this
      have := hlt_t bi hi; grind only
    · have := opposite_slot_deg T (c := (Z₂ ub).i) (by grind only) e.2.1 hj' hl'; rw [hd] at this; grind only
    · have := opposite_slot_deg T (c := (Z₂ ub).j) (by grind only) e.2.2 hl' hi; rw [jd] at this
      have := hlt_t bj hj'; grind only
    · have := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'; rw [jd] at this
      have := hlt_t bl hl'; grind only
    · have d1 := opposite_slot_deg T (c := (Z₂ ub).i) (by grind only) e.2.1 hj' hl'
      have d2 := opposite_slot_deg T (c := (Z₂ ub).j) (by grind only) e.2.2 hl' hi
      have d3 := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'
      rw [jd] at d1 d2 d3
      exact nall ⟨d1, d2, d3⟩

/-- Section 2a: Unconditional `ReciprocalSection` for any occupied `(h, j)` pair
with `OnceFlat j once`. -/
theorem finiteReciprocalSection (leaf : Leaf) (sat : Sat) {h j : Fin n}
    (hd : dg h = D₀) (jd : dg j = t₀) (hj : 0 < W h j)
    (once : Bool) (exc : OnceFlat k μ W w t₀ j once) :
    let o := faceObs k μ W β w h
    let r := fun ub : PosSupp w × Bool => (sort3 (o.r S (Z₂ ub).i) (o.r S (Z₂ ub).j) (o.r S (Z₂ ub).l)).1
    let s := fun ub : PosSupp w × Bool => (sort3 (o.r S (Z₂ ub).i) (o.r S (Z₂ ub).j) (o.r S (Z₂ ub).l)).2.1
    let t := fun ub : PosSupp w × Bool => (sort3 (o.r S (Z₂ ub).i) (o.r S (Z₂ ub).j) (o.r S (Z₂ ub).l)).2.2
    ReciprocalSection S o Z₂ (ν₂).asTests once r s t
      ((ν₂).val fun ub => takeKind once (Z₂ ub).kind * r ub)
      ((ν₂).val fun ub => takeKind once (Z₂ ub).kind * (r ub + s ub - 2 * (S).T))
      ((ν₂).val fun ub => takeKind once (Z₂ ub).kind * (t ub - (S).T)) := by
  let o := faceObs k μ W β w h
  let r := fun ub : PosSupp w × Bool => (sort3 (o.r S (Z₂ ub).i) (o.r S (Z₂ ub).j) (o.r S (Z₂ ub).l)).1
  let s := fun ub : PosSupp w × Bool => (sort3 (o.r S (Z₂ ub).i) (o.r S (Z₂ ub).j) (o.r S (Z₂ ub).l)).2.1
  let t := fun ub : PosSupp w × Bool => (sort3 (o.r S (Z₂ ub).i) (o.r S (Z₂ ub).j) (o.r S (Z₂ ub).l)).2.2
  have vl := finiteVertexLaws T leaf sat hd
  have r_nn (x : Fin n) : 0 ≤ o.r S x := by
    have p := priceIdentities vl.interior.signs.1 (by dsimp [State.A]; grind only)
      (by have := vl.interior.half; dsimp [State.A]; grind only) (vl.price x).1 (vl.price x).2
    exact p.1
  have pr_r_le (x : Fin n) : pr x * o.r S x ≤ q₀ - pr x := by
    have p := priceIdentities vl.interior.signs.1 (by dsimp [State.A]; grind only)
      (by have := vl.interior.half; dsimp [State.A]; grind only) (vl.price x).1 (vl.price x).2
    have hq : (S).q = q₀ := (faceState_coords k μ one W β w).2.2.2.2.2.2.1
    dsimp only [o, faceObs] at p ⊢
    rw [← hq]
    exact p.2.2.2.1
  have gap_nn (x : Fin n) : 0 ≤ exteriorGap μ W m₀ h j x := by
    unfold exteriorGap
    by_cases bm : dg x = m₀
    · simp only [bm, ite_true]; exact Std.le_refl _
    · simp only [bm, ite_false]
      have gt : m₀ < dg x := by have := (deg_bounds T x).1; grind only
      have disj := (unconditional_off_bottom_disjoint T.symm T.box T.cap
        (show D₀ + t₀ + m₀ = β by grind only) hd jd gt hj).2
      grind only
  have r_le_slot (ub : PosSupp w × Bool) :
      r ub ≤ o.r S (Z₂ ub).i ∧ r ub ≤ o.r S (Z₂ ub).j ∧ r ub ≤ o.r S (Z₂ ub).l :=
    sort3_first _ _ _
  have pt_mark (ub : PosSupp w × Bool) :
      takeKind once (Z₂ ub).kind * r ub ≤
        (Z₂ ub).total (fun x => exteriorGap μ W m₀ h j x * o.r S x) := by
    have t0 (x : Fin n) : 0 ≤ exteriorGap μ W m₀ h j x * o.r S x :=
      OrderedRing.mul_nonneg (gap_nn x) (r_nn x)
    by_cases htk : takeKind once (Z₂ ub).kind = 1
    · rw [htk, Semiring.one_mul]
      obtain ⟨x, hx, hgap⟩ := missed_has_exterior_hole T leaf hd jd once exc ub htk
      have rl := r_le_slot ub
      dsimp only [Mark.total]
      rcases hx with rfl | rfl | rfl
      · have := t0 (Z₂ ub).j; have := t0 (Z₂ ub).l; rw [hgap, Semiring.one_mul]; grind only
      · have := t0 (Z₂ ub).i; have := t0 (Z₂ ub).l; rw [hgap, Semiring.one_mul]; grind only
      · have := t0 (Z₂ ub).i; have := t0 (Z₂ ub).j; rw [hgap, Semiring.one_mul]; grind only
    · have h0 : takeKind once (Z₂ ub).kind = 0 := by
        cases hk : (Z₂ ub).kind <;> cases once <;> simp [hk, takeKind] at htk ⊢ <;> grind only
      rw [h0, Semiring.zero_mul]
      unfold Mark.total
      have := t0 (Z₂ ub).i; have := t0 (Z₂ ub).j; have := t0 (Z₂ ub).l; grind only
  have hmean : (ν₂).val (fun ub => takeKind once (Z₂ ub).kind * r ub) ≤ MarkedBranch.K S := by
    have step1 := (ν₂).mono pt_mark
    have step2 : (ν₂).val (fun ub => (Z₂ ub).total (fun x => exteriorGap μ W m₀ h j x * o.r S x)) =
        (Vμ).val (fun x => pr x * (exteriorGap μ W m₀ h j x * o.r S x)) :=
      finiteSymmPaidMarginal T h _ _ rfl
    rw [step2] at step1
    have pt_v (x : Fin n) :
        pr x * (exteriorGap μ W m₀ h j x * o.r S x) ≤ (q₀ - pr x) * (1 - W h x - W j x) := by
      by_cases bm : dg x = m₀
      · simp only [exteriorGap, bm, ite_true, Semiring.zero_mul, Semiring.mul_zero]
        rw [sat x bm]; grind only
      · simp only [exteriorGap, bm, ite_false]
        have h1 := OrderedRing.mul_le_mul_of_nonneg_left (pr_r_le x)
          (show 0 ≤ 1 - W h x - W j x by
            have := gap_nn x; simp only [exteriorGap, bm, ite_false] at this; exact this)
        grind only
    have step3 := (Vμ).mono pt_v
    rw [HalfSupportToBand0.deficit_gap T hd jd] at step3
    exact Std.le_trans step1 step3
  exact ⟨fun ub => sort3_props (o.r S (Z₂ ub).i) (o.r S (Z₂ ub).j) (o.r S (Z₂ ub).l),
    rfl, rfl, rfl, hmean⟩

/-- Section 2b: Unconditional discharge of `Leaf4RemainingBranchRows.row164`. -/
theorem physical_row164 (leaf : Leaf) (sat : Sat) (cheap : (S).Q < (S).α + (S).b)
    {h j : Fin n} (hd : dg h = D₀) (jd : dg j = t₀) (hj : 0 < W h j)
    (once : Bool) (exc : OnceFlat k μ W w t₀ j once) :
    0 ≤ MarkedBranch.Formula.r164 (S).T (S).Q (S).w ((S).w - centerMass T) (S).E (S).A
      (MarkedBranch.Remaining.J2 S (keptMass S (centerMass T) (flatMass T) once))
      (MarkedBranch.Remaining.J3 S (keptMass S (centerMass T) (flatMass T) once)) :=
  MarkedBranch.Remaining.row164 (finiteSymmGraphonTests T leaf sat hd)
    (finiteSymmPairPrices T h) (finiteSymmTopCheap T leaf sat cheap h)
    (fun ub hc => physical_bridge_cheap T leaf sat ((symmMark5_placement T leaf ub).2.2.1 hc).1)
    (finiteReciprocalSection T leaf sat hd jd hj once exc)

/-- Section 2c: Unconditional discharge of `Leaf4RemainingBranchRows.row165`. -/
theorem physical_row165 (leaf : Leaf) (sat : Sat) (cheap : (S).Q < (S).α + (S).b)
    {h j : Fin n} (hd : dg h = D₀) (jd : dg j = t₀) (hj : 0 < W h j)
    (once : Bool) (exc : OnceFlat k μ W w t₀ j once) :
    let o := faceObs k μ W β w h
    0 ≤ MarkedBranch.Formula.r165 (S).q ((Vμ).val (lowDensity S o)) (S).Γ (S).A
      (MarkedBranch.Remaining.J2 S (keptMass S (centerMass T) (flatMass T) once))
      (MarkedBranch.H₀ S) (S).T (S).w (flatMass T) (S).N (S).Z :=
  MarkedBranch.Remaining.row165 (finiteSymmGraphonTests T leaf sat hd)
    (finiteSymmPaidMarginal T h) (finiteSymmMissSection T h)
    (finiteSymmPairPrices T h) (finiteSymmTopCheap T leaf sat cheap h)
    (finiteReciprocalSection T leaf sat hd jd hj once exc)

/-- Section 2d: Direct `MarkedGraphonToUpperCutoffLawsV2.marked_missedPair`
bound on our finite-support `GraphonTests`: `α ≤ A * (1 - D - 4 * w)`. -/
theorem physical_marked_missedPair_v2 (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) :
    (S).α ≤ (S).A * (1 - (S).D - 4 * (S).w) := by
  obtain ⟨h, _, _, _, hd, _⟩ := HalfSupportToBands1To8.leaf_rows101_106_121 T leaf
  rw [(faceState_coords k μ one W β w).2.1] at hd
  exact MarkedGraphonToUpperCutoffLawsV2.marked_missedPair
    (finiteSymmGraphonTests T leaf sat hd) (finiteSymmPaidMarginal T h)
    (finiteSymmPairPrices T h) (finiteSymmTopCheap T leaf sat cheap h) ⟨_, rfl⟩

/-!
================================================================================
SECTION 6: `BridgeRoles`
================================================================================
-/

private theorem spokeNumerator {m : R} (bp : 0 < bottomMass μ W w m) (i : Fin n) :
   paidTest μ w (HalfSupportToBands1To8.onBottom (degree μ W) m (W i)) =
     bottomMass μ W w m * spoke μ W w m i := by
 unfold spoke; rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt bp)),Semiring.one_mul]

/-- Section 4: Unconditional `BridgeRoles` for every bridge `j` on fork branches. -/
theorem finiteBridgeRoles (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    (once : Bool) (onceCond : once = true → (S).A * ((S).D + (S).m) < 2 * MarkedBranch.floorH S)
    {h j : Fin n} (br : Bridge dg W D₀ t₀ j) :
    BridgeRoles S (faceObs k μ W β w h) Z₂ (W j) once := by
  have hq := fork_half_lt_q T leaf sat fork
  have pl := symmMark5_placement T leaf
  refine ⟨fun x => T.box j x, ?_, ?_, ?_, ?_⟩
  · intro ub hm
    have br2 := (pl ub).1 hm |>.2.2.2
    exact ⟨HalfSupportToBand0.bridge_independent T leaf hq sat cheap fork br br2,
      physical_bridge_cheap T leaf sat br2⟩
  · intro ub hc
    have br2 := (pl ub).2.2.1 hc |>.1
    exact ⟨HalfSupportToBand0.bridge_independent T leaf hq sat cheap fork br br2,
      physical_bridge_cheap T leaf sat br2⟩
  · intro ub htk
    change takeKind once (Z₂ ub).kind = 1 at htk
    have e := symmMark5_edges T ub
    have tight := symmMark5_tight T ub
    unfold Mark.total at tight
    cases hk : (Z₂ ub).kind with
    | mixed => simp [hk, takeKind] at htk <;> grind only
    | wing => simp [hk, takeKind] at htk <;> grind only
    | center => simp [hk, takeKind] at htk <;> grind only
    | flat =>
      have honce : once = true := by
        cases once with | false => simp [hk, takeKind] at htk <;> grind only | true => rfl
      have hflat : Flat k μ W t₀ ub.1.1 := (mark5_kind_iff T leaf ub.1).2.2.2.1.mp
        ((symmMark5_basic T ub).1 ▸ hk)
      have hnotall : ¬ AllSlots ub.1.1 (fun x => 0 < W j x) :=
        physical_onceFlat T leaf hq sat cheap br once onceCond honce ub.1 hflat
      have eq1 : Z₂ ub = Z₁ ub.1 := by
        have kf : (Z₁ ub.1).kind = .flat := (symmMark5_basic T ub).1.symm.trans hk
        dsimp only [symmMark5]
        split
        · rename_i sw; exact (by have h := sw.1; change (Z₁ ub.1).kind = .wing ∨ (Z₁ ub.1).kind = .center at h; rw [kf] at h; cases h <;> contradiction)
        · rfl
      have hnotall' : ¬ (0 < W j (Z₂ ub).i ∧ 0 < W j (Z₂ ub).j ∧ 0 < W j (Z₂ ub).l) := fun hall =>
        hnotall ((mark5_all_mem T).mpr (by
          change 0 < W j (Z₁ ub.1).i ∧ 0 < W j (Z₁ ub.1).j ∧ 0 < W j (Z₁ ub.1).l
          rw [← eq1]; exact hall))
      by_cases hi : 0 < W j (Z₂ ub).i
      · by_cases hj' : 0 < W j (Z₂ ub).j
        · by_cases hl' : 0 < W j (Z₂ ub).l
          · exact (hnotall' ⟨hi, hj', hl'⟩).elim
          · exact ⟨(Z₂ ub).l, Or.inr (Or.inr rfl), Std.le_antisymm (Std.not_lt.mp hl') (T.box j _).1⟩
        · exact ⟨(Z₂ ub).j, Or.inr (Or.inl rfl), Std.le_antisymm (Std.not_lt.mp hj') (T.box j _).1⟩
      · exact ⟨(Z₂ ub).i, Or.inl rfl, Std.le_antisymm (Std.not_lt.mp hi) (T.box j _).1⟩
    | ordinary =>
      have nall := (pl ub).2.2.2.2 hk |>.2.2.2.2.2.2.2.2.2
      by_cases hi : 0 < W j (Z₂ ub).i
      · by_cases hj' : 0 < W j (Z₂ ub).j
        · by_cases hl' : 0 < W j (Z₂ ub).l
          · exfalso
            have d1 := opposite_slot_deg T (c := (Z₂ ub).i) (by grind only) e.2.1 hj' hl'
            have d2 := opposite_slot_deg T (c := (Z₂ ub).j) (by grind only) e.2.2 hl' hi
            have d3 := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'
            rw [br.1] at d1 d2 d3
            exact nall ⟨d1, d2, d3⟩
          · exact ⟨(Z₂ ub).l, Or.inr (Or.inr rfl), Std.le_antisymm (Std.not_lt.mp hl') (T.box j _).1⟩
        · exact ⟨(Z₂ ub).j, Or.inr (Or.inl rfl), Std.le_antisymm (Std.not_lt.mp hj') (T.box j _).1⟩
      · exact ⟨(Z₂ ub).i, Or.inl rfl, Std.le_antisymm (Std.not_lt.mp hi) (T.box j _).1⟩
  · intro honce ub hor
    have hcond := onceCond honce
    have e := symmMark5_edges T ub
    have mslots : m₀ < dg (Z₂ ub).i ∧ m₀ < dg (Z₂ ub).j ∧ m₀ < dg (Z₂ ub).l := by
      rcases hor with ho | hf
      · obtain ⟨mi, mj, ml, _⟩ := (pl ub).2.2.2.2 ho; exact ⟨mi, mj, ml⟩
      · obtain ⟨mi, mj, ml, _⟩ := (pl ub).2.2.2.1 hf; exact ⟨mi, mj, ml⟩
    have n12 := HalfSupportToBand0.once_no_two T leaf hq sat cheap hcond br mslots.1 mslots.2.1 e.1
    have n23 := HalfSupportToBand0.once_no_two T leaf hq sat cheap hcond br mslots.2.1 mslots.2.2 e.2.1
    have n31 := HalfSupportToBand0.once_no_two T leaf hq sat cheap hcond br mslots.2.2 mslots.1 e.2.2
    unfold Mark.total
    have bi := T.box j (Z₂ ub).i; have bj := T.box j (Z₂ ub).j; have bl := T.box j (Z₂ ub).l
    by_cases hi : 0 < W j (Z₂ ub).i
    · have hj0 : W j (Z₂ ub).j = 0 := Std.le_antisymm (Std.not_lt.mp fun h' => n12 ⟨hi, h'⟩) bj.1
      have hl0 : W j (Z₂ ub).l = 0 := Std.le_antisymm (Std.not_lt.mp fun h' => n31 ⟨h', hi⟩) bl.1
      rw [hj0, hl0]; grind only
    · have hi0 : W j (Z₂ ub).i = 0 := Std.le_antisymm (Std.not_lt.mp hi) bi.1
      by_cases hj' : 0 < W j (Z₂ ub).j
      · have hl0 : W j (Z₂ ub).l = 0 := Std.le_antisymm (Std.not_lt.mp fun h' => n23 ⟨hj', h'⟩) bl.1
        rw [hi0, hl0]; grind only
      · have hj0 : W j (Z₂ ub).j = 0 := Std.le_antisymm (Std.not_lt.mp hj') bj.1
        rw [hi0, hj0]; grind only

/-!
================================================================================
SECTION 7: `WingProbe`, `lost ≤ η`, AND `row088`, `row089`, `row090`
================================================================================
-/

/-- General `WingProbe` core geometry for any bridge `j`: on every `.wing` triple
`z`, `W j z.i ≤ 1 - W j z.j` and `W j z.i ≤ 1 - W j z.l`. -/
theorem bridge_wing_geometry (leaf : Leaf) {j : Fin n} (br : Bridge dg W D₀ t₀ j)
    (ub : PosSupp w × Bool) (hw : (Z₂ ub).kind = .wing) :
    let z := Z₂ ub
    0 ≤ W j z.i ∧ W j z.i ≤ 1 ∧ W j z.i ≤ 1 - W j z.j ∧ W j z.i ≤ 1 - W j z.l := by
  obtain ⟨di, ml, hle, _, _⟩ := (symmMark5_placement T leaf ub).2.1 hw
  have e := symmMark5_edges T ub
  have mj : m₀ < dg (Z₂ ub).j := Std.lt_of_lt_of_le ml hle
  have pair (x : Fin n) (mx : m₀ < dg x) (hix : 0 < W (Z₂ ub).i x) :
      W j (Z₂ ub).i ≤ 1 - W j x := by
    by_cases hji : 0 < W j (Z₂ ub).i
    · by_cases hjx : 0 < W j x
      · have c := T.cap (j, (Z₂ ub).i, x) ⟨hji, hix, T.symm j x ▸ hjx⟩
        change dg j + dg (Z₂ ub).i + dg x ≤ β at c
        rw [br.1, di] at c; grind only
      · have h0 := Std.le_antisymm (Std.not_lt.mp hjx) (T.box j x).1
        have := (T.box j (Z₂ ub).i).2; grind only
    · have h0 := Std.le_antisymm (Std.not_lt.mp hji) (T.box j (Z₂ ub).i).1
      have := (T.box j x).2; grind only
  exact ⟨(T.box j _).1, (T.box j _).2, pair _ mj e.1, pair _ ml (T.symm _ _ ▸ e.2.2)⟩

private theorem ratio_bound {x d b : R} (hd : 0 < d) (h : d*x ≤ b) : x ≤ b/d := by
  have cancel : b/d*d = b := by
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt hd)), Semiring.mul_one]
  apply Std.not_lt.mp; intro hlt
  have bad := OrderedRing.mul_lt_mul_of_pos_right hlt hd
  rw [cancel] at bad; grind only

/-- Section 3a: Unconditional wing-loss cap `lost ≤ eta S` for EVERY bridge `j`! -/
theorem wing_lost_le_eta (leaf : Leaf) (q : 1 / 2 < q₀) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) {j : Fin n} (br : Bridge dg W D₀ t₀ j) :
    (ν₂).val (fun ub => (Z₂ ub).kind.Q * (1 - W j (Z₂ ub).i)) ≤ eta S := by
  obtain ⟨jd, h, hd, hj⟩ := br
  let g (x : Fin n) : R := if dg x = D₀ then 1 - W j x else 0
  have g_nn (x : Fin n) : 0 ≤ g x := by
    dsimp only [g]; split
    · have := (T.box j x).2; grind only
    · exact Std.le_refl _
  have pt_m (ub : PosSupp w × Bool) :
      (Z₂ ub).kind.Q * (1 - W j (Z₂ ub).i) ≤ (Z₂ ub).total g := by
    unfold Mark.total
    have gi := g_nn (Z₂ ub).i; have gj := g_nn (Z₂ ub).j; have gl := g_nn (Z₂ ub).l
    cases hk : (Z₂ ub).kind with
    | wing =>
      have di := (symmMark5_placement T leaf ub).2.1 hk |>.1
      simp only [Kind.Q, g, di, ite_true, Semiring.one_mul]; grind only
    | mixed | center | flat | ordinary =>
      simp only [Kind.Q, Semiring.zero_mul]; grind only
  have step1 := (ν₂).mono pt_m
  have step2 : (ν₂).val (fun ub => (Z₂ ub).total g) = (Vμ).val (fun x => pr x * g x) :=
    finiteSymmPaidMarginal T h g _ rfl
  rw [step2] at step1
  have hA_nn : 0 ≤ (S).A := by have := (leaf_order T leaf).2.2.2.2; change 0 ≤ 1 - q₀; grind only
  have ord := leaf_order T leaf
  have pt_v (x : Fin n) :
      (S).T * (pr x * g x) ≤ (S).A * ((q₀ - pr x) * (1 - W h x - W j x)) := by
    by_cases top : dg x = D₀
    · simp only [g, top, ite_true]
      have wh0 : W h x = 0 := top_highMiss T leaf hd (by rw [top]; exact ord.2.1)
      rw [wh0]
      have ch := HalfSupportToBand0.cheap_on_top T leaf sat cheap top
      have b1 : 0 ≤ 1 - W j x := by have := (T.box j x).2; grind only
      have hrate : (S).T * pr x ≤ (S).A * (q₀ - pr x) := by
        change (2 * q₀ - 1) * pr x ≤ (1 - q₀) * (q₀ - pr x)
        have hqnn : 0 ≤ q₀ := by grind only
        have hm := OrderedRing.mul_le_mul_of_nonneg_left ch hqnn
        change q₀ * pr x ≤ q₀ * (1 - q₀) at hm; grind only
      have hm := OrderedRing.mul_le_mul_of_nonneg_right hrate b1
      grind only
    · simp only [g, top, ite_false, Semiring.mul_zero]
      apply OrderedRing.mul_nonneg hA_nn
      by_cases bm : dg x = m₀
      · rw [sat x bm]; grind only
      · have gt : m₀ < dg x := by have := (deg_bounds T x).1; grind only
        have disj := (unconditional_off_bottom_disjoint T.symm T.box T.cap
          (show D₀ + t₀ + m₀ = β by grind only) hd jd gt hj).2
        have ceil := HalfSupportToBand0.ceiling_of_bottom T leaf sat x
        exact OrderedRing.mul_nonneg (by grind only) (by grind only)
  have step3 := (Vμ).mono pt_v
  rw [(Vμ).scale, (Vμ).scale, HalfSupportToBand0.deficit_gap T hd jd] at step3
  have hTpos : 0 < (S).T := by change 0 < 2 * q₀ - 1; grind only
  have hTle := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left step1 (Std.le_of_lt hTpos)) step3
  exact ratio_bound hTpos hTle

section PricePair
variable {F Y : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F] {p : State F} {o : Observables Y F}
private theorem cancel (a : F) {b : F} (hb : 0 < b) : a/b*b=a := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (show b ≠ 0 by grind only),
    Semiring.mul_one]
private theorem square (x : F) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (show 0≤ -x by grind only) (show 0≤ -x by grind only)
    grind only

private theorem wingPairCosts (v : VertexLaws p o) {i j : Y} (h : o.price i+o.price j≤1) :
    4≤invPrice p o i+invPrice p o j ∧ 2*p.T≤o.r p i+o.r p j := by
  let a := clippedPrice p o i; let b := clippedPrice p o j
  have sg := v.interior.signs
  have hi := v.price i; have hj := v.price j; have hh := v.interior.half
  have ab : a+b≤1 := by
    unfold a b clippedPrice; split <;> split <;> dsimp [State.A] at * <;> grind only
  have cp (x : Y) : 0<clippedPrice p o x := by unfold clippedPrice; split <;> grind only
  have ap : 0<a := cp _; have bp : 0<b := cp _
  have := square (a-b)
  have := OrderedRing.mul_le_mul_of_nonneg_left ab (show 0≤a+b by grind only)
  have := congrArg (b * ·) (cancel 1 ap); have := congrArg (a * ·) (cancel 1 bp)
  have inv : 4≤1/a+1/b := Std.not_lt.mp fun nlt => by
    have := OrderedRing.mul_lt_mul_of_pos_right nlt (OrderedRing.mul_pos ap bp); grind only
  have r (x : Y) : o.r p x=p.q*(1/clippedPrice p o x)-1 := by
    unfold Observables.r rate clippedPrice; split <;> simp only [Field.div_eq_mul_inv] <;> grind only
  have ri := r i; have rj := r j
  have := OrderedRing.mul_le_mul_of_nonneg_left inv (Std.le_of_lt sg.2.1)
  have pair : 2*p.T≤o.r p i+o.r p j := by dsimp [State.T]; dsimp only [a,b] at *; grind only
  exact ⟨inv,pair⟩

end PricePair

/-- Section 3b: `WingProbe` for `f = o.r S` (`root = 2*T`, `pair = 2*T`),
supplying `row088`. -/
theorem finiteWingProbe_rate (leaf : Leaf) (sat : Sat) (cheap : (S).Q < (S).α + (S).b)
    {h j : Fin n} (hd : dg h = D₀) (br : Bridge dg W D₀ t₀ j) :
    let o := faceObs k μ W β w h
    WingProbe Z₂ (ν₂).asTests (W j) (o.r S) (2 * (S).T) (2 * (S).T)
      ((ν₂).val fun ub => (Z₂ ub).kind.Q * (Z₂ ub).total (fun x => (1 - W j x) * o.r S x))
      ((ν₂).val fun ub => (Z₂ ub).kind.Q * (1 - W j (Z₂ ub).i)) := by
  let o := faceObs k μ W β w h
  have vl := finiteVertexLaws T leaf sat hd
  have sg := vl.interior.signs
  have hA_le_half : (S).A ≤ 1 / 2 := by
    have := vl.interior.half; dsimp only [State.A]; grind only
  refine ⟨rfl, rfl, fun ub hw => ?_⟩
  have geom := bridge_wing_geometry T leaf br ub hw
  have di := (symmMark5_placement T leaf ub).2.1 hw |>.1
  have ch : pr (Z₂ ub).i ≤ (S).A := HalfSupportToBand0.cheap_on_top T leaf sat cheap di
  have r_i : o.r S (Z₂ ub).i = (S).T / (S).A := by
    have ch' : o.price (Z₂ ub).i ≤ (S).A := ch
    simp only [Observables.r, rate, ch', ite_true]
    have eqT : (S).T = (S).q - (S).A := by dsimp only [State.T, State.A]; grind only
    rw [eqT, Field.div_eq_mul_inv (S).q (S).A, Field.div_eq_mul_inv ((S).q - (S).A) (S).A]
    have := Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt sg.1)); grind only
  have root_le : 2 * (S).T ≤ o.r S (Z₂ ub).i := by
    rw [r_i]
    apply Std.not_lt.mp; intro hlt
    have hm := OrderedRing.mul_lt_mul_of_pos_right hlt sg.1
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc,
      Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt sg.1)), Semiring.mul_one] at hm
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hA_le_half
      (show 0 ≤ 2 * (S).T by have := sg.2.2.1; grind only)
    grind only
  have p_j := priceIdentities sg.1 (by dsimp [State.A]; grind only)
    (by have := vl.interior.half; dsimp [State.A]; grind only)
    (vl.price (Z₂ ub).j).1 (vl.price (Z₂ ub).j).2
  have p_l := priceIdentities sg.1 (by dsimp [State.A]; grind only)
    (by have := vl.interior.half; dsimp [State.A]; grind only)
    (vl.price (Z₂ ub).l).1 (vl.price (Z₂ ub).l).2
  have pair_le := (wingPairCosts vl (i := (Z₂ ub).j) (j := (Z₂ ub).l) (symmMark5_pairPrices T ub).2.2).2
  exact ⟨geom.1, geom.2.1, geom.2.2.1, geom.2.2.2, root_le, p_j.1, p_l.1, pair_le⟩

/-- Section 3c: `WingProbe` for `f = outside (bottomLevel) (invPrice S o)`
(`root = 2`, `pair = 4`), supplying `row089`. -/
theorem finiteWingProbe_inv (leaf : Leaf) (sat : Sat) (cheap : (S).Q < (S).α + (S).b)
    {h j : Fin n} (hd : dg h = D₀) (br : Bridge dg W D₀ t₀ j) :
    let o := faceObs k μ W β w h
    let f := outside (bottomLevel k μ W) (invPrice S o)
    WingProbe Z₂ (ν₂).asTests (W j) f 2 4
      ((ν₂).val fun ub => (Z₂ ub).kind.Q * (Z₂ ub).total (fun x => (1 - W j x) * f x))
      ((ν₂).val fun ub => (Z₂ ub).kind.Q * (1 - W j (Z₂ ub).i)) := by
  let o := faceObs k μ W β w h
  let L := bottomLevel k μ W
  let f := outside L (invPrice S o)
  have vl := finiteVertexLaws T leaf sat hd
  have sg := vl.interior.signs
  have hA_le_half : (S).A ≤ 1 / 2 := by
    have := vl.interior.half; dsimp only [State.A]; grind only
  have inv_pos (x : Fin n) : 0 < invPrice S o x := by
    have cp_pos : 0 < clippedPrice S o x := by unfold clippedPrice; split <;> grind only
    unfold invPrice; rw [Field.div_eq_mul_inv, Semiring.one_mul]; exact Field.IsOrdered.inv_pos_iff.mpr cp_pos
  refine ⟨rfl, rfl, fun ub hw => ?_⟩
  have geom := bridge_wing_geometry T leaf br ub hw
  have broles := finiteSymmBottomRoles T leaf ub
  have hl_false : L (Z₂ ub).l = false := by
    cases h : L (Z₂ ub).l with
    | false => rfl
    | true => exact absurd (broles.2.2.mp h) (by rw [hw]; simp)
  have fi : f (Z₂ ub).i = invPrice S o (Z₂ ub).i := by change (if bottomLevel k μ W (Z₂ ub).i then 0 else _) = _; rw [broles.1]; rfl
  have fj : f (Z₂ ub).j = invPrice S o (Z₂ ub).j := by change (if bottomLevel k μ W (Z₂ ub).j then 0 else _) = _; rw [broles.2.1]; rfl
  have fl : f (Z₂ ub).l = invPrice S o (Z₂ ub).l := by simp [f, outside, hl_false]
  have di := (symmMark5_placement T leaf ub).2.1 hw |>.1
  have ch : pr (Z₂ ub).i ≤ (S).A := HalfSupportToBand0.cheap_on_top T leaf sat cheap di
  have root_le : 2 ≤ f (Z₂ ub).i := by
    rw [fi]; unfold invPrice clippedPrice
    have ch' : o.price (Z₂ ub).i ≤ (S).A := ch
    simp only [ch', ite_true, Field.div_eq_mul_inv, Semiring.one_mul]
    apply Std.not_lt.mp; intro hlt
    have hm := OrderedRing.mul_lt_mul_of_pos_right hlt sg.1
    rw [Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt sg.1))] at hm
    grind only
  have pair_le : 4 ≤ f (Z₂ ub).j + f (Z₂ ub).l := by
    rw [fj, fl]
    exact (wingPairCosts vl (i := (Z₂ ub).j) (j := (Z₂ ub).l) (symmMark5_pairPrices T ub).2.2).1
  exact ⟨geom.1, geom.2.1, geom.2.2.1, geom.2.2.2, root_le,
    by change 0 ≤ f (Z₂ ub).j; rw [fj]; exact Std.le_of_lt (inv_pos _),
    by change 0 ≤ f (Z₂ ub).l; rw [fl]; exact Std.le_of_lt (inv_pos _), pair_le⟩

/-- Section 3d: `WingProbe` for `f = fun _ => 1` (`root = 1`, `pair = 2`),
supplying `row090`. -/
theorem finiteWingProbe_one (leaf : Leaf) {j : Fin n} (br : Bridge dg W D₀ t₀ j) :
    WingProbe Z₂ (ν₂).asTests (W j) (fun _ => 1) 1 2
      ((ν₂).val fun ub => (Z₂ ub).kind.Q * (Z₂ ub).total (fun x => (1 - W j x) * 1))
      ((ν₂).val fun ub => (Z₂ ub).kind.Q * (1 - W j (Z₂ ub).i)) := by
  refine ⟨rfl, rfl, fun ub hw => ?_⟩
  have geom := bridge_wing_geometry T leaf br ub hw
  exact ⟨geom.1, geom.2.1, geom.2.2.1, geom.2.2.2, Std.le_refl _, by grind only, by grind only, by grind only⟩

/-- Section 3e: Unconditional discharge of `Leaf4RemainingBranchRows.row088`. -/
theorem physical_row088 (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    (once : Bool) (onceCond : once = true → (S).A * ((S).D + (S).m) < 2 * MarkedBranch.floorH S) :
    0 ≤ MarkedBranch.Formula.r088 (S).N ((S).c - (S).A * (S).t)
      ((S).T * ((S).b + centerMass T) / (S).A) (S).T (S).Q
      (if once then 2 * (S).T * (S).w else 0) := by
  obtain ⟨h, j, _, _, hd, jd, hj, _⟩ := HalfSupportToBands1To8.leaf_rows101_106_121 T leaf
  have coords := faceState_coords k μ one W β w
  rw [coords.2.1] at hd; rw [coords.2.2.1] at jd
  have br : Bridge dg W D₀ t₀ j := ⟨jd, h, hd, hj⟩
  have hq := fork_half_lt_q T leaf sat fork
  exact MarkedBranch.Remaining.row088
    (finiteSymmGraphonTests T leaf sat hd) (finiteSymmPaidMarginal T h)
    (finiteSymmPairPrices T h) (W j) once
    (finiteBridgeRoles T leaf sat cheap fork once onceCond br)
    (fun honce => (physical_once_no_centers T leaf hq sat cheap (onceCond honce)).2)
    (finiteWingProbe_rate T leaf sat cheap hd br)
    (by change dg j = (S).t; rw [jd, coords.2.2.1])
    (by change (Vμ).val (fun x => pr x * W j x) = (S).t - (S).c
        rw [paid_row_eq T j, jd, coords.2.2.1, coords.2.2.2.2.2.1])
    ⟨_, rfl⟩

/-- Section 3f: Unconditional discharge of `Leaf4RemainingBranchRows.row089`. -/
theorem physical_row089 (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    (once : Bool) (onceCond : once = true → (S).A * ((S).D + (S).m) < 2 * MarkedBranch.floorH S)
    {j : Fin n} (br : Bridge dg W D₀ t₀ j) :
    0 ≤ MarkedBranch.Formula.r089 (S).t ((S).b + centerMass T) (S).A ((S).b / (S).q)
      (spoke μ W w m₀ j) (S).Q (eta S)
      (keptMass S (centerMass T) (flatMass T) once) (S).q := by
  obtain ⟨jd, h, hd, hj⟩ := br
  have br : Bridge dg W D₀ t₀ j := ⟨jd, h, hd, hj⟩
  have coords := faceState_coords k μ one W β w
  have hq := fork_half_lt_q T leaf sat fork
  have sel := HalfSupportToBands1To8.selected T leaf
  have hbp : 0 < (S).b := (MarkedToLP.selectedCoordinates sel leaf.2.1).2.2.2.2.2.2
  have hqpos : 0 < (S).q := by change 0 < q₀; grind only
  have hbn : 0 ≤ (S).b / (S).q := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (Std.le_of_lt hbp)
      (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hqpos))
  have ⟨hbm, hbp0⟩ := bottomMass_leaf T leaf
  have hb_eq : bottomMass μ W w m₀ = (S).b := by
    rw [hbm, coords.2.2.2.2.2.2.2.1]
  have hbot_int : (Vμ).val (MarkedToLP.onBottom (bottomLevel k μ W) (fun x => 1 - W j x)) =
      ((S).b / (S).q) * (1 - spoke μ W w m₀ j) := by
    have hqne : q₀ ≠ 0 := Ne.symm (Std.ne_of_lt hqpos)
    have eq_q : q₀ * (Vμ).val (MarkedToLP.onBottom (bottomLevel k μ W) (fun x => 1 - W j x)) =
        (S).b * (1 - spoke μ W w m₀ j) := by
      rw [← (Vμ).scale]
      have eqfn : (fun x => q₀ * MarkedToLP.onBottom (bottomLevel k μ W) (fun x => 1 - W j x) x) =
          fun x => pr x * HalfSupportToBands1To8.onBottom dg m₀ (fun _ => 1) x -
                   pr x * HalfSupportToBands1To8.onBottom dg m₀ (W j) x := by
        funext x
        by_cases hx : dg x = m₀
        · have hb1 : bottomLevel k μ W x = true := by unfold bottomLevel; exact decide_eq_true hx
          simp only [MarkedToLP.onBottom, HalfSupportToBands1To8.onBottom, hb1, hx, ite_true,
            sat x hx]; grind only
        · have hb0 : bottomLevel k μ W x = false := by unfold bottomLevel; exact decide_eq_false hx
          simp only [MarkedToLP.onBottom, HalfSupportToBands1To8.onBottom, hb0, hx,
            Bool.false_eq_true, ite_false]; grind only
      rw [eqfn, (Vμ).sub]
      have h1 : (Vμ).val (fun x => pr x * HalfSupportToBands1To8.onBottom dg m₀ (fun _ => 1) x) =
          bottomMass μ W w m₀ := fsum_congr fun _ => by grind only
      have h2 : (Vμ).val (fun x => pr x * HalfSupportToBands1To8.onBottom dg m₀ (W j) x) =
          bottomMass μ W w m₀ * spoke μ W w m₀ j := by
        have := spokeNumerator (by rw [hbm]; exact hbp0) j
        rw [← this]; exact fsum_congr fun _ => by grind only
      rw [h1, h2, hb_eq]; grind only
    have hmul := congrArg (q₀⁻¹ * ·) eq_q
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel hqne, Semiring.one_mul] at hmul
    rw [hmul, Field.div_eq_mul_inv (S).b (S).q]; change q₀⁻¹ * ((S).b * (1 - spoke μ W w m₀ j)) =
      (S).b * q₀⁻¹ * (1 - spoke μ W w m₀ j); grind only
  exact MarkedBranch.Remaining.row089
    (finiteSymmGraphonTests T leaf sat hd) (finiteSymmPaidMarginal T h)
    (bottomLevel k μ W) (finiteSymmBottomRoles T leaf) once hbn
    (fun ε hε => ⟨W j, spoke μ W w m₀ j,
      (ν₂).val (fun ub => (Z₂ ub).kind.Q * (1 - W j (Z₂ ub).i)),
      (ν₂).val (fun ub => (Z₂ ub).kind.Q * (Z₂ ub).total
        (fun x => (1 - W j x) * outside (bottomLevel k μ W) (invPrice S (faceObs k μ W β w h)) x)),
      finiteWingProbe_inv T leaf sat cheap hd br,
      finiteBridgeRoles T leaf sat cheap fork once onceCond br,
      by grind only,
      wing_lost_le_eta T leaf hq sat cheap br,
      by change dg j = (S).t; rw [jd, coords.2.2.1],
      hbot_int,
      ⟨_, rfl⟩⟩)

/-- Section 3g: Unconditional discharge of `Leaf4RemainingBranchRows.row090`. -/
theorem physical_row090 (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    (once : Bool) (onceCond : once = true → (S).A * ((S).D + (S).m) < 2 * MarkedBranch.floorH S) :
    0 ≤ MarkedBranch.Formula.r090 (S).s (S).t (S).c ((S).b + centerMass T) (S).Q (eta S)
      (keptMass S (centerMass T) (flatMass T) once) := by
  obtain ⟨h, j, _, _, hd, jd, hj, _⟩ := HalfSupportToBands1To8.leaf_rows101_106_121 T leaf
  have coords := faceState_coords k μ one W β w
  rw [coords.2.1] at hd; rw [coords.2.2.1] at jd
  have br : Bridge dg W D₀ t₀ j := ⟨jd, h, hd, hj⟩
  have hq := fork_half_lt_q T leaf sat fork
  exact MarkedBranch.Remaining.row090
    (finiteSymmGraphonTests T leaf sat hd) (finiteSymmPaidMarginal T h) (W j) once
    (finiteBridgeRoles T leaf sat cheap fork once onceCond br)
    (finiteWingProbe_one T leaf br)
    (wing_lost_le_eta T leaf hq sat cheap br)
    (by change (Vμ).val (fun x => pr x * W j x) = (S).t - (S).c
        rw [paid_row_eq T j, jd, coords.2.2.1, coords.2.2.2.2.2.1])

/-!
================================================================================
SECTION 8: `ForkProbes` AND `row109`
================================================================================
-/

/-- Section 5a: Unconditional `ForkProbes` for any minimum-spoke occupied probe
pair `(h, j)` on fork branches. -/
theorem finiteForkProbes (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    {h j : Fin n} (hd : dg h = D₀) (jd : dg j = t₀) (hj : 0 < W h j)
    (sumMin : ∀ h' j', dg h' = D₀ → dg j' = t₀ → 0 < W h' j' →
      spoke μ W w m₀ h + spoke μ W w m₀ j ≤ spoke μ W w m₀ h' + spoke μ W w m₀ j') :
    ForkProbes S (faceObs k μ W β w h) Z₂ (Vμ).asTests W (bottomLevel k μ W)
      (spoke μ W w m₀ h) (spoke μ W w m₀ j) := by
  have coords := faceState_coords k μ one W β w
  have hq := fork_half_lt_q T leaf sat fork
  have br : Bridge dg W D₀ t₀ j := ⟨jd, h, hd, hj⟩
  have ⟨hbm, hbp0⟩ := bottomMass_leaf T leaf
  have hbp : 0 < bottomMass μ W w m₀ := by rw [hbm]; exact hbp0
  have hb_eq : bottomMass μ W w m₀ = (S).b := by
    rw [hbm, coords.2.2.2.2.2.2.2.1]
  have hmiss {x : Fin n} (hx : t₀ < dg x) : W h x = 0 := top_highMiss T leaf hd hx
  have onBot_paid (x : Fin n) :
      (Vμ).val (MarkedToLP.onBottom (bottomLevel k μ W) (fun y => pr y * W x y)) =
        (S).b * spoke μ W w m₀ x := by
    have eqfn : MarkedToLP.onBottom (bottomLevel k μ W) (fun y => pr y * W x y) =
        fun y => pr y * HalfSupportToBands1To8.onBottom dg m₀ (W x) y := by
      funext y
      by_cases hy : dg y = m₀
      · have ht : bottomLevel k μ W y = true := by unfold bottomLevel; exact decide_eq_true hy
        simp only [MarkedToLP.onBottom, HalfSupportToBands1To8.onBottom, ht, hy, ite_true]
      · have hf : bottomLevel k μ W y = false := by unfold bottomLevel; exact decide_eq_false hy
        simp only [MarkedToLP.onBottom, HalfSupportToBands1To8.onBottom, hf, hy,
          Bool.false_eq_true, ite_false, Semiring.mul_zero]
    rw [eqfn]
    have hnum := spokeNumerator hbp x
    rw [← hb_eq, ← hnum]; exact fsum_congr fun _ => by grind only
  intro ε hε
  refine ⟨h, j, spoke μ W w m₀ h, spoke μ W w m₀ j, hj,
    by change dg h = (S).D; rw [hd, coords.2.1],
    by change dg j = (S).t; rw [jd, coords.2.2.1],
    spoke_nonneg T hbp h, spoke_le_one T hbp h,
    spoke_nonneg T hbp j, spoke_le_one T hbp j,
    by grind only, by grind only, by grind only, by grind only,
    by change (Vμ).val (fun x => pr x * W h x) = (S).D - (S).c
       rw [paid_row_eq T h, hd, coords.2.1, coords.2.2.2.2.2.1],
    by change (Vμ).val (fun x => pr x * W j x) = (S).t - (S).c
       rw [paid_row_eq T j, jd, coords.2.2.1, coords.2.2.2.2.2.1],
    onBot_paid h, onBot_paid j,
    fun x => ?_, fun ub => ?_⟩
  · unfold offGap
    by_cases bx : dg x = m₀
    · have ht : bottomLevel k μ W x = true := by unfold bottomLevel; exact decide_eq_true bx
      simp only [ht, ite_true]; exact Std.le_refl _
    · have hf : bottomLevel k μ W x = false := by unfold bottomLevel; exact decide_eq_false bx
      simp only [hf, Bool.false_eq_true, ite_false]
      have gt : m₀ < dg x := by have := (deg_bounds T x).1; grind only
      have disj := (unconditional_off_bottom_disjoint T.symm T.box T.cap
        (show D₀ + t₀ + m₀ = β by grind only) hd jd gt hj).2
      grind only
  · let z := Z₂ ub
    have pl := symmMark5_placement T leaf ub
    have e := symmMark5_edges T ub
    have tight := symmMark5_tight T ub
    unfold Mark.total at tight
    have gap_one {x : Fin n} (xm : m₀ < dg x) (hx : W h x = 0) (jx : W j x = 0) :
        offGap (bottomLevel k μ W) (W h) (W j) x = 1 := by
      have hf : bottomLevel k μ W x = false := by
        unfold bottomLevel; exact _root_.decide_eq_false (by grind only)
      simp only [offGap, hf, Bool.false_eq_true, ite_false, hx, jx]; grind only
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      obtain ⟨di, dj, _, _⟩ := pl.1 hm
      have hmin := sumMin z.i z.j di dj e.1
      change spoke μ W w m₀ h + spoke μ W w m₀ j - ε ≤ spoke μ W w m₀ z.i + spoke μ W w m₀ z.j
      grind only
    · intro hw
      obtain ⟨di, _, _, _, _⟩ := pl.2.1 hw
      by_cases hji : 0 < W z.i j
      · left
        have hmin := sumMin z.i j di jd hji
        change spoke μ W w m₀ h - ε ≤ spoke μ W w m₀ z.i; grind only
      · right
        have hord := leaf_order T leaf
        have wh0 : W h z.i = 0 := hmiss (by rw [di]; exact hord.2.1)
        have wj0 : W j z.i = 0 := Std.le_antisymm (Std.not_lt.mp (by rwa [T.symm])) (T.box j z.i).1
        exact gap_one (by rw [di]; exact Std.lt_trans hord.1 hord.2.1) wh0 wj0
    · intro hor
      rcases hor with hc | ho
      · obtain ⟨br_i, _⟩ := pl.2.2.1 hc
        refine ⟨z.i, Or.inl rfl, ?_⟩
        by_cases hhi : 0 < W h z.i
        · left
          have hmin := sumMin h z.i hd br_i.1 hhi
          change spoke μ W w m₀ j - ε ≤ spoke μ W w m₀ z.i; grind only
        · right
          have wj0 : W j z.i = 0 := HalfSupportToBand0.bridge_independent T leaf hq sat cheap fork br br_i
          have wh0 : W h z.i = 0 := Std.le_antisymm (Std.not_lt.mp hhi) (T.box h z.i).1
          have hord := leaf_order T leaf
          exact gap_one (by rw [br_i.1]; exact hord.1) wh0 wj0
      · obtain ⟨mi, mj, ml, diD, djD, dlD, _, _, _, nall⟩ := pl.2.2.2.2 ho
        apply Classical.byContradiction; intro none_ok
        have bad (x : Fin n) (xm : m₀ < dg x) (hx : x = z.i ∨ x = z.j ∨ x = z.l) :
            spoke μ W w m₀ x < spoke μ W w m₀ j ∧ (0 < W h x ∨ 0 < W j x) := by
          have hnot : ¬ (spoke μ W w m₀ j - ε ≤ spoke μ W w m₀ x ∨
              offGap (bottomLevel k μ W) (W h) (W j) x = 1) :=
            fun ok => none_ok ⟨x, hx, ok⟩
          have hlt : spoke μ W w m₀ x < spoke μ W w m₀ j := by grind only
          refine ⟨hlt, ?_⟩
          by_cases h1 : 0 < W h x
          · exact Or.inl h1
          · by_cases h2 : 0 < W j x
            · exact Or.inr h2
            · exact (hnot (Or.inr (gap_one xm (Std.le_antisymm (Std.not_lt.mp h1) (T.box h x).1)
                (Std.le_antisymm (Std.not_lt.mp h2) (T.box j x).1)))).elim
        have hlt_t {x : Fin n} (hsp : spoke μ W w m₀ x < spoke μ W w m₀ j) (hpos : 0 < W h x) :
            dg x < t₀ := by
          by_cases hgt : t₀ < dg x
          · have := hmiss hgt; grind only
          · by_cases heq : dg x = t₀
            · have := sumMin h x hd heq hpos; grind only
            · grind only
        have bi := bad z.i mi (Or.inl rfl)
        have bj := bad z.j mj (Or.inr (Or.inl rfl))
        have bl := bad z.l ml (Or.inr (Or.inr rfl))
        rcases bi.2 with hi | hi <;> rcases bj.2 with hj' | hj' <;> rcases bl.2 with hl' | hl'
        · have := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'; rw [hd] at this; grind only
        · have := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'; rw [hd] at this; grind only
        · have := opposite_slot_deg T (c := (Z₂ ub).j) (by grind only) e.2.2 hl' hi; rw [hd] at this; grind only
        · have := opposite_slot_deg T (c := (Z₂ ub).i) (by grind only) e.2.1 hj' hl'; rw [jd] at this
          have := hlt_t bi.1 hi; grind only
        · have := opposite_slot_deg T (c := (Z₂ ub).i) (by grind only) e.2.1 hj' hl'; rw [hd] at this; grind only
        · have := opposite_slot_deg T (c := (Z₂ ub).j) (by grind only) e.2.2 hl' hi; rw [jd] at this
          have := hlt_t bj.1 hj'; grind only
        · have := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'; rw [jd] at this
          have := hlt_t bl.1 hl'; grind only
        · have d1 := opposite_slot_deg T (c := (Z₂ ub).i) (by grind only) e.2.1 hj' hl'
          have d2 := opposite_slot_deg T (c := (Z₂ ub).j) (by grind only) e.2.2 hl' hi
          have d3 := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'
          rw [jd] at d1 d2 d3
          exact nall ⟨d1, d2, d3⟩

/-- Section 5b: Unconditional discharge of `Leaf4RemainingBranchRows.row109`. -/
theorem physical_row109 (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    {h j : Fin n} (hd : dg h = D₀) (jd : dg j = t₀) (hj : 0 < W h j)
    (sumMin : ∀ h' j', dg h' = D₀ → dg j' = t₀ → 0 < W h' j' →
      spoke μ W w m₀ h + spoke μ W w m₀ j ≤ spoke μ W w m₀ h' + spoke μ W w m₀ j') :
    0 ≤ MarkedBranch.Formula.r109 ((S).m - (S).c) (S).b (S).e (S).Q
      (spoke μ W w m₀ h) (S).w (flatMass T) (spoke μ W w m₀ j) := by
  have g := finiteSymmGraphonTests T leaf sat hd
  have marg := finiteSymmPaidMarginal T h
  have hbp := MarkedToLP.bottomPaidFromMarks marg (bottomLevel k μ W)
    (finiteSymmBottomRoles T leaf) g.mixed ⟨_, rfl⟩
  exact MarkedBranch.Remaining.row109 g marg W (bottomLevel k μ W) hbp
    (finiteForkProbes T leaf sat cheap fork hd jd hj sumMin)

/-!
================================================================================
SECTION 9: `SignedSection`, `row122`, AND `row123`
================================================================================
-/

/-- Neither-block incidence functional `hit x = ∫_ν₂ kind.w * total (W x)`. -/
def signedHit (x : Fin n) : R :=
  (ν₂).val (fun ub => (Z₂ ub).kind.w * (Z₂ ub).total (W x))

/-- Positive signed-section incidence scalar `P`. -/
def signedPosInc : R :=
  (ν₂).val (fun ub =>
    ((Z₂ ub).kind.b + (Z₂ ub).kind.Q) * signedHit T (Z₂ ub).i +
    (Z₂ ub).kind.b * signedHit T (Z₂ ub).j +
    (Z₂ ub).kind.Q * signedHit T (Z₂ ub).j)

/-- Bottom-slot mixed incidence scalar `L`. -/
def signedL : R :=
  (ν₂).val (fun ub => (Z₂ ub).kind.b * signedHit T (Z₂ ub).l)

/-- Wing lower-slot incidence scalar `V`. -/
def signedV : R :=
  (ν₂).val (fun ub => (Z₂ ub).kind.Q * signedHit T (Z₂ ub).l)

/-- Top-to-top signed kernel integral `core`. -/
def signedCore : R :=
  (ν₂).val (fun u =>
    ((Z₂ u).kind.b + (Z₂ u).kind.Q) *
      (ν₂).val (fun v =>
        ((Z₂ v).kind.b + (Z₂ v).kind.Q) *
          ((Z₂ v).total (W (Z₂ u).i) + (Z₂ v).total (W (Z₂ u).j) - (Z₂ v).total (W (Z₂ u).l))))

/-- Top-slot hit bound: `hit z.i ≤ w - φ` whenever `dg z.i = D₀`. -/
private theorem top_hit_le (leaf : Leaf) (sat : Sat) {x : Fin n} (hx : dg x = D₀) :
    signedHit T x ≤ (S).w - flatMass T := by
  have hmiss {y : Fin n} (hy : t₀ < dg y) := top_highMiss T leaf hx hy
  have pt (ub : PosSupp w × Bool) :
      (Z₂ ub).kind.w * (Z₂ ub).total (W x) ≤ (Z₂ ub).kind.w - (Z₂ ub).kind.φ := by
    let z := Z₂ ub
    have pl := symmMark5_placement T leaf ub
    have e := symmMark5_edges T ub
    have tight := symmMark5_tight T ub
    unfold Mark.total at tight ⊢
    have bx0 := (T.box x z.i).2; have bx1 := (T.box x z.j).2; have bx2 := (T.box x z.l).2
    cases hk : z.kind with
    | mixed | wing => simp only [Kind.w, Kind.φ, Semiring.zero_mul]; grind only
    | flat =>
      obtain ⟨_, _, _, _, _, _, ti, tj, tl, bi, bj, bl⟩ := pl.2.2.2.1 hk
      have zeroSlot (y : Fin n) (ty : t₀ ≤ dg y) (nby : ¬ Bridge dg W D₀ t₀ y) : W x y = 0 := by
        by_cases hgt : t₀ < dg y
        · exact hmiss hgt
        · apply Std.le_antisymm _ (T.box x y).1; apply Std.not_lt.mp; intro pos
          exact nby ⟨by grind only, x, hx, pos⟩
      rw [zeroSlot z.i ti bi, zeroSlot z.j tj bj, zeroSlot z.l tl bl]
      simp only [Kind.w, Kind.φ]; grind only
    | center | ordinary =>
      simp only [Kind.w, Kind.φ, Semiring.one_mul]
      have ltD : dg z.i < D₀ ∧ dg z.j < D₀ ∧ dg z.l < D₀ := by
        by_cases hc : z.kind = .center
        · obtain ⟨br, _, hle, jD, _⟩ := pl.2.2.1 hc
          exact ⟨br.1 ▸ (leaf_order T leaf).2.1, jD, Std.lt_of_le_of_lt hle jD⟩
        · have ho : z.kind = .ordinary := by grind only
          obtain ⟨_, _, _, iD, jD, lD, _⟩ := pl.2.2.2.2 ho
          exact ⟨iD, jD, lD⟩
      have pair (a b r : Fin n) (hr : dg r < D₀) (hsum : dg a + dg b + dg r = β)
          (hab : 0 < W a b) : W x a = 0 ∨ W x b = 0 := by
        by_cases ha : 0 < W x a
        · right; apply Std.le_antisymm _ (T.box x b).1; apply Std.not_lt.mp; intro hb
          have c := T.cap (x, a, b) ⟨ha, hab, T.symm x b ▸ hb⟩
          change dg x + dg a + dg b ≤ β at c; rw [hx] at c; grind only
        · exact Or.inl (Std.le_antisymm (Std.not_lt.mp ha) (T.box x a).1)
      have p1 := pair z.i z.j z.l ltD.2.2 (by grind only) e.1
      have p2 := pair z.j z.l z.i ltD.1 (by grind only) e.2.1
      have p3 := pair z.l z.i z.j ltD.2.1 (by grind only) e.2.2
      rcases p1 with h1 | h1 <;> rcases p2 with h2 | h2 <;> rcases p3 with h3 | h3 <;>
        (try rw [h1]) <;> (try rw [h2]) <;> (try rw [h3]) <;> grind only
  have hm := (ν₂).mono pt
  have g := finiteSymmGraphonTests T leaf sat hx
  rw [(ν₂).sub, g.neither, g.flat] at hm
  exact hm

/-- Bridge hit bound: `hit j ≤ 2 * w + φ` for EVERY bridge `j` (supplies BOTH
`.mixed → hit z.j ≤ 2*w + φ` in `SignedSection` AND `centerRow` in `row123`!). -/
theorem bridge_hit_le (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b) (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    {j : Fin n} (br : Bridge dg W D₀ t₀ j) :
    signedHit T j ≤ 2 * (S).w + flatMass T := by
  have hq := fork_half_lt_q T leaf sat fork
  have pt (ub : PosSupp w × Bool) :
      (Z₂ ub).kind.w * (Z₂ ub).total (W j) ≤ 2 * (Z₂ ub).kind.w + (Z₂ ub).kind.φ := by
    let z := Z₂ ub
    have pl := symmMark5_placement T leaf ub
    have e := symmMark5_edges T ub
    have tight := symmMark5_tight T ub
    unfold Mark.total at tight ⊢
    have bj0 := (T.box j z.i).2; have bj1 := (T.box j z.j).2; have bj2 := (T.box j z.l).2
    cases hk : z.kind with
    | mixed | wing => simp only [Kind.w, Kind.φ, Semiring.zero_mul]; grind only
    | flat => simp only [Kind.w, Kind.φ, Semiring.one_mul]; grind only
    | center =>
      have br2 := (pl.2.2.1 hk).1
      have w0 := HalfSupportToBand0.bridge_independent T leaf hq sat cheap fork br br2
      rw [w0]; simp only [Kind.w, Kind.φ]; grind only
    | ordinary =>
      have nall := (pl.2.2.2.2 hk).2.2.2.2.2.2.2.2.2
      simp only [Kind.w, Kind.φ, Semiring.one_mul, Semiring.add_zero]
      by_cases hi : 0 < W j z.i
      · by_cases hj' : 0 < W j z.j
        · by_cases hl' : 0 < W j z.l
          · exfalso
            have d1 := opposite_slot_deg T (c := (Z₂ ub).i) (by grind only) e.2.1 hj' hl'
            have d2 := opposite_slot_deg T (c := (Z₂ ub).j) (by grind only) e.2.2 hl' hi
            have d3 := opposite_slot_deg T (c := (Z₂ ub).l) (by grind only) e.1 hi hj'
            rw [br.1] at d1 d2 d3
            exact nall ⟨d1, d2, d3⟩
          · have h0 := Std.le_antisymm (Std.not_lt.mp hl') (T.box j z.l).1; rw [h0]; grind only
        · have h0 := Std.le_antisymm (Std.not_lt.mp hj') (T.box j z.j).1; rw [h0]; grind only
      · have h0 := Std.le_antisymm (Std.not_lt.mp hi) (T.box j z.i).1; rw [h0]; grind only
  have hm := (ν₂).mono pt
  obtain ⟨_, h, hd, _⟩ := br
  have g := finiteSymmGraphonTests T leaf sat hd
  rw [(ν₂).add, (ν₂).scale, g.neither, g.flat] at hm
  exact hm

/-- Wing upper-slot hit bound: for a cheap fork with bridge contact at every top,
`hit z.j ≤ 2 * w + (w - n) + eta S` for every `.wing` triple `z`. -/
private theorem wing_j_hit_le (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b)
    (contact : ∀ h, dg h = D₀ → ∃ j, dg j = t₀ ∧ 0 < W h j)
    (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    (ub : PosSupp w × Bool) (hw : (Z₂ ub).kind = .wing) :
    signedHit T (Z₂ ub).j ≤ 2 * (S).w + ((S).w - centerMass T) + eta S := by
  have hq := fork_half_lt_q T leaf sat fork
  let z := Z₂ ub
  obtain ⟨di, ml, hle, _, _⟩ := (symmMark5_placement T leaf ub).2.1 hw
  have mj : m₀ < dg z.j := Std.lt_of_lt_of_le ml hle
  have ez := symmMark5_edges T ub
  obtain ⟨j', jd', hj'⟩ := contact _ di
  have br' : Bridge dg W D₀ t₀ j' := ⟨jd', z.i, di, hj'⟩
  -- Split `signedHit z.j` into `≤ 3*w - n + ∫_center W z.j z'.i`
  have pt_split (v : PosSupp w × Bool) :
      (Z₂ v).kind.w * (Z₂ v).total (W z.j) ≤
        3 * (Z₂ v).kind.w - (Z₂ v).kind.n + (Z₂ v).kind.n * W z.j (Z₂ v).i := by
    unfold Mark.total
    have b1 := (T.box z.j (Z₂ v).i).2
    have b2 := (T.box z.j (Z₂ v).j).2
    have b3 := (T.box z.j (Z₂ v).l).2
    cases (Z₂ v).kind <;> simp only [Kind.w, Kind.n] <;> grind only
  have hsp := (ν₂).mono pt_split
  have g := finiteSymmGraphonTests T leaf sat di
  rw [(ν₂).add, (ν₂).sub, (ν₂).scale, g.neither, g.center] at hsp
  -- Bound the center-bridge incidence `∫_center W z.j z'.i ≤ eta S`
  let fbr (x : Fin n) : R := if Bridge dg W D₀ t₀ x then 1 - W z.i x - W j' x else 0
  have fbr_nn (x : Fin n) : 0 ≤ fbr x := by
    dsimp only [fbr]; split
    · next bx =>
      have gt : m₀ < dg x := by rw [bx.1]; exact (leaf_order T leaf).1
      have disj := (unconditional_off_bottom_disjoint T.symm T.box T.cap
        (show D₀ + t₀ + m₀ = β by grind only) di jd' gt hj').2
      grind only
    · exact Std.le_refl _
  have pt_c (v : PosSupp w × Bool) :
      (Z₂ v).kind.n * W z.j (Z₂ v).i ≤ (Z₂ v).total fbr := by
    unfold Mark.total
    have f1 := fbr_nn (Z₂ v).i; have f2 := fbr_nn (Z₂ v).j; have f3 := fbr_nn (Z₂ v).l
    cases hkv : (Z₂ v).kind with
    | center =>
      have brv := (symmMark5_placement T leaf v).2.2.1 hkv |>.1
      simp only [Kind.n, Semiring.one_mul, fbr, brv, ite_true]
      have wj0 : W j' (Z₂ v).i = 0 :=
        HalfSupportToBand0.bridge_independent T leaf hq sat cheap fork br' brv
      have hdisj : W z.j (Z₂ v).i ≤ 1 - W z.i (Z₂ v).i := by
        by_cases h1 : 0 < W z.j (Z₂ v).i
        · by_cases h2 : 0 < W z.i (Z₂ v).i
          · have cap := T.cap (z.i, z.j, (Z₂ v).i) ⟨ez.1, h1, T.symm _ _ ▸ h2⟩
            change dg z.i + dg z.j + dg (Z₂ v).i ≤ β at cap
            rw [di, brv.1] at cap; grind only
          · have h20 := Std.le_antisymm (Std.not_lt.mp h2) (T.box z.i (Z₂ v).i).1
            have := (T.box z.j (Z₂ v).i).2; grind only
        · have h10 := Std.le_antisymm (Std.not_lt.mp h1) (T.box z.j (Z₂ v).i).1
          have := (T.box z.i (Z₂ v).i).2; grind only
      rw [wj0]; grind only
    | mixed | wing | flat | ordinary =>
      simp only [Kind.n, Semiring.zero_mul]; grind only
  have hc1 := (ν₂).mono pt_c
  have hc2 : (ν₂).val (fun v => (Z₂ v).total fbr) = (Vμ).val (fun x => pr x * fbr x) :=
    finiteSymmPaidMarginal T z.i fbr _ rfl
  rw [hc2] at hc1
  have hA_nn : 0 ≤ (S).A := by have := (leaf_order T leaf).2.2.2.2; change 0 ≤ 1 - q₀; grind only
  have pt_v (x : Fin n) :
      (S).T * (pr x * fbr x) ≤ (S).A * ((q₀ - pr x) * (1 - W z.i x - W j' x)) := by
    by_cases bx : Bridge dg W D₀ t₀ x
    · simp only [fbr, bx, ite_true]
      have ch := physical_bridge_cheap T leaf sat bx
      have b1 : 0 ≤ 1 - W z.i x - W j' x := by
        have := fbr_nn x; simp only [fbr, bx, ite_true] at this; exact this
      have hrate : (S).T * pr x ≤ (S).A * (q₀ - pr x) := by
        change (2 * q₀ - 1) * pr x ≤ (1 - q₀) * (q₀ - pr x)
        have hqnn : 0 ≤ q₀ := by grind only
        have hm := OrderedRing.mul_le_mul_of_nonneg_left ch hqnn
        change q₀ * pr x ≤ q₀ * (1 - q₀) at hm; grind only
      have hm := OrderedRing.mul_le_mul_of_nonneg_right hrate b1
      grind only
    · simp only [fbr, bx, ite_false, Semiring.mul_zero]
      apply OrderedRing.mul_nonneg hA_nn
      by_cases bm : dg x = m₀
      · rw [sat x bm]; grind only
      · have gt : m₀ < dg x := by have := (deg_bounds T x).1; grind only
        have disj := (unconditional_off_bottom_disjoint T.symm T.box T.cap
          (show D₀ + t₀ + m₀ = β by grind only) di jd' gt hj').2
        have ceil := HalfSupportToBand0.ceiling_of_bottom T leaf sat x
        exact OrderedRing.mul_nonneg (by grind only) (by grind only)
  have hc3 := (Vμ).mono pt_v
  rw [(Vμ).scale, (Vμ).scale, HalfSupportToBand0.deficit_gap T di jd'] at hc3
  have hTpos : 0 < (S).T := by change 0 < 2 * q₀ - 1; grind only
  have hTle := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hc1 (Std.le_of_lt hTpos)) hc3
  have heta : (ν₂).val (fun v => (Z₂ v).kind.n * W z.j (Z₂ v).i) ≤ eta S := by
    exact ratio_bound hTpos hTle
  change (ν₂).val (fun v => (Z₂ v).kind.w * (Z₂ v).total (W z.j)) ≤ _ at hsp
  change (ν₂).val (fun v => (Z₂ v).kind.w * (Z₂ v).total (W z.j)) ≤ _
  grind only

/-- Exact signed-section decomposition identity:
`a * (D - c) + b * F + wingSpread = core + posInc - L - V`. -/
private theorem signed_decomp (leaf : Leaf) (sat : Sat) :
    (S).a * ((S).D - (S).c) + (S).b * (S).F + wingSpread T =
      signedCore T + signedPosInc T - signedL T - signedV T := by
  obtain ⟨h, _, _, _, hd, _⟩ := HalfSupportToBands1To8.leaf_rows101_106_121 T leaf
  have coords := faceState_coords k μ one W β w
  rw [coords.2.1] at hd
  have g := finiteSymmGraphonTests T leaf sat hd
  have marg := finiteSymmPaidMarginal T h
  have row_split (x : Fin n) :
      dg x - c₀ =
        (ν₂).val (fun v => ((Z₂ v).kind.b + (Z₂ v).kind.Q) * (Z₂ v).total (W x)) +
        signedHit T x := by
    have h1 : (ν₂).val (fun v => (Z₂ v).total (W x)) = dg x - c₀ :=
      marg (W x) (dg x - c₀) (paid_row_eq T x)
    rw [← h1]; unfold signedHit; rw [← (ν₂).add]
    exact congrArg (ν₂).val (funext fun v => by
      cases (Z₂ v).kind <;> simp only [Kind.b, Kind.Q, Kind.w] <;> grind only)
  have hLHS :
      (S).a * ((S).D - (S).c) + (S).b * (S).F + wingSpread T =
        (ν₂).val (fun u => ((Z₂ u).kind.b + (Z₂ u).kind.Q) *
          ((dg (Z₂ u).i - c₀) + (dg (Z₂ u).j - c₀) - (dg (Z₂ u).l - c₀))) := by
    have eq_pt (u : PosSupp w × Bool) :
        ((Z₂ u).kind.b + (Z₂ u).kind.Q) *
            ((dg (Z₂ u).i - c₀) + (dg (Z₂ u).j - c₀) - (dg (Z₂ u).l - c₀)) =
          ((S).D - (S).c) * (Z₂ u).kind.b + ((S).D - (S).c) * (Z₂ u).kind.Q +
          (S).F * (Z₂ u).kind.b + (Z₂ u).kind.Q * (Z₂ u).Δ dg := by
      have pl := symmMark5_placement T leaf u
      unfold Mark.Δ
      cases hk : (Z₂ u).kind with
      | mixed =>
        obtain ⟨di, dj, dl, _⟩ := pl.1 hk
        simp only [Kind.b, Kind.Q, di, dj, dl]
        dsimp only [State.F]; rw [coords.2.1, coords.2.2.1, coords.2.2.2.1, coords.2.2.2.2.2.1]
        grind only
      | wing =>
        obtain ⟨di, _⟩ := pl.2.1 hk
        simp only [Kind.b, Kind.Q, di]
        rw [coords.2.1, coords.2.2.2.2.2.1]; grind only
      | center | flat | ordinary =>
        simp only [Kind.b, Kind.Q]; grind only
    have spread : (ν₂).val (fun u => (Z₂ u).kind.Q * (Z₂ u).Δ dg) = wingSpread T := g.wingSpread
    rw [congrArg (ν₂).val (funext eq_pt), (ν₂).add, (ν₂).add, (ν₂).add,
      (ν₂).scale, (ν₂).scale, (ν₂).scale, g.mixed, g.wing, spread]
    dsimp only [State.a, State.Q]; grind only
  rw [hLHS]
  unfold signedCore signedPosInc signedL signedV
  rw [← (ν₂).add, ← (ν₂).sub, ← (ν₂).sub]
  refine congrArg (ν₂).val (funext fun u => ?_)
  have ri := row_split (Z₂ u).i
  have rj := row_split (Z₂ u).j
  have rl := row_split (Z₂ u).l
  have hinner :
      (ν₂).val (fun v => ((Z₂ v).kind.b + (Z₂ v).kind.Q) *
          ((Z₂ v).total (W (Z₂ u).i) + (Z₂ v).total (W (Z₂ u).j) - (Z₂ v).total (W (Z₂ u).l))) =
      (ν₂).val (fun v => ((Z₂ v).kind.b + (Z₂ v).kind.Q) * (Z₂ v).total (W (Z₂ u).i)) +
      (ν₂).val (fun v => ((Z₂ v).kind.b + (Z₂ v).kind.Q) * (Z₂ v).total (W (Z₂ u).j)) -
      (ν₂).val (fun v => ((Z₂ v).kind.b + (Z₂ v).kind.Q) * (Z₂ v).total (W (Z₂ u).l)) := by
    rw [← (ν₂).add, ← (ν₂).sub]
    exact congrArg (ν₂).val (funext fun v => by grind only)
  rw [ri, rj, rl, hinner]; grind only

/-- Exact core quadratic upper bound `signedCore ≤ 2 * a * a` via midpoint
symmetrization over `PosSupp w × Bool` (canceling midpoint-tied `W j j' - W l l'`
identically across the 4 Boolean orientations). -/
private theorem signed_core_le (leaf : Leaf) (sat : Sat) :
    signedCore T ≤ 2 * (S).a * (S).a := by
  let α (u : PosSupp w × Bool) : R := (Z₂ u).kind.b + (Z₂ u).kind.Q
  let K (u v : PosSupp w × Bool) : R :=
    α u * α v * ((Z₂ v).total (W (Z₂ u).i) + (Z₂ v).total (W (Z₂ u).j) - (Z₂ v).total (W (Z₂ u).l))
  have hcore_eq : signedCore T = (ν₂).val (fun u => (ν₂).val (fun v => K u v)) := by
    unfold signedCore
    refine congrArg (ν₂).val (funext fun u => ?_)
    rw [← (ν₂).scale]
    exact congrArg (ν₂).val (funext fun v => by dsimp only [K, α]; grind only)
  have hsymm_eq :
      2 * signedCore T = (ν₂).val (fun u => (ν₂).val (fun v => K u v + K v u)) := by
    rw [hcore_eq]
    have hfub := symmMoment_fubini w K
    have h2 : 2 * (ν₂).val (fun u => (ν₂).val (fun v => K u v)) =
        (ν₂).val (fun u => (ν₂).val (fun v => K u v)) +
        (ν₂).val (fun u => (ν₂).val (fun v => K v u)) := by rw [← hfub]; grind only
    rw [h2, ← (ν₂).add]
    exact congrArg (ν₂).val (funext fun u => (ν₂).add _ _ |>.symm)
  let M (u v : PosSupp w × Bool) : R :=
    α u * α v * (W (Z₂ u).i (Z₂ v).j + W (Z₂ u).j (Z₂ v).i +
      W (Z₂ u).j (Z₂ v).j - W (Z₂ u).l (Z₂ v).l)
  have hK_symm (u v : PosSupp w × Bool) : K u v + K v u = 2 * M u v := by
    by_cases hu : (Z₂ u).kind = .mixed ∨ (Z₂ u).kind = .wing
    · by_cases hv : (Z₂ v).kind = .mixed ∨ (Z₂ v).kind = .wing
      · have di : dg (Z₂ u).i = D₀ := by
          rcases hu with h | h
          · exact ((symmMark5_placement T leaf u).1 h).1
          · exact ((symmMark5_placement T leaf u).2.1 h).1
        have di' : dg (Z₂ v).i = D₀ := by
          rcases hv with h | h
          · exact ((symmMark5_placement T leaf v).1 h).1
          · exact ((symmMark5_placement T leaf v).2.1 h).1
        have wii : W (Z₂ u).i (Z₂ v).i = 0 :=
          top_highMiss T leaf di (by rw [di']; exact (leaf_order T leaf).2.1)
        dsimp only [K, M, Mark.total]
        rw [wii, T.symm (Z₂ v).i (Z₂ u).i, wii,
            T.symm (Z₂ v).i (Z₂ u).j, T.symm (Z₂ v).i (Z₂ u).l,
            T.symm (Z₂ v).j (Z₂ u).i, T.symm (Z₂ v).j (Z₂ u).j, T.symm (Z₂ v).j (Z₂ u).l,
            T.symm (Z₂ v).l (Z₂ u).i, T.symm (Z₂ v).l (Z₂ u).j, T.symm (Z₂ v).l (Z₂ u).l]
        grind only
      · have hv0 : α v = 0 := by
          dsimp only [α]; cases hk : (Z₂ v).kind <;> simp [hk, Kind.b, Kind.Q] at hv ⊢ <;> grind only
        dsimp only [K, M]; rw [hv0]; grind only
    · have hu0 : α u = 0 := by
        dsimp only [α]; cases hk : (Z₂ u).kind <;> simp [hk, Kind.b, Kind.Q] at hu ⊢ <;> grind only
      dsimp only [K, M]; rw [hu0]; grind only
  have hcore_M : signedCore T = (ν₂).val (fun u => (ν₂).val (fun v => M u v)) := by
    have h2 : 2 * signedCore T = 2 * (ν₂).val (fun u => (ν₂).val (fun v => M u v)) := by
      rw [hsymm_eq]
      have eq1 : (fun u => (ν₂).val (fun v => K u v + K v u)) =
          fun u => 2 * (ν₂).val (fun v => M u v) := funext fun u => by
        rw [← (ν₂).scale]; exact congrArg (ν₂).val (funext fun v => hK_symm u v)
      rw [eq1, (ν₂).scale]
    grind only
  rw [hcore_M, symmMoment_double]
  let α₁ (u : PosSupp w) : R := (Z₁ u).kind.b + (Z₁ u).kind.Q
  have hα (u : PosSupp w) (b : Bool) : α (u, b) = α₁ u := by
    dsimp only [α, α₁]; rw [(symmMark5_basic T (u, b)).1]
  have h4 (u v : PosSupp w) :
      (M (u, false) (v, false) + M (u, false) (v, true) +
       M (u, true) (v, false) + M (u, true) (v, true)) / 4 ≤ 2 * (α₁ u * α₁ v) := by
    by_cases hu : (Z₁ u).kind = .mixed ∨ (Z₁ u).kind = .wing
    · by_cases hv : (Z₁ v).kind = .mixed ∨ (Z₁ v).kind = .wing
      · have hαu : α₁ u = 1 := by
          dsimp only [α₁]; rcases hu with h | h <;> rw [h] <;> dsimp only [Kind.b, Kind.Q] <;> grind only
        have hαv : α₁ v = 1 := by
          dsimp only [α₁]; rcases hv with h | h <;> rw [h] <;> dsimp only [Kind.b, Kind.Q] <;> grind only
        have du_info : dg (Z₁ u).i = D₀ ∧ dg (Z₁ u).l ≤ dg (Z₁ u).j ∧
            dg (Z₁ u).j + dg (Z₁ u).l = t₀ + m₀ := by
          rcases hu with h | h
          · obtain ⟨di, dj, dl, _⟩ := (mark5_placement T leaf u).1 h
            exact ⟨di, Std.le_of_lt (by rw [dl, dj]; exact (leaf_order T leaf).1), by grind only⟩
          · obtain ⟨di, _, hle, _, hsum⟩ := (mark5_placement T leaf u).2.1 h
            exact ⟨di, hle, hsum⟩
        have dv_info : dg (Z₁ v).i = D₀ ∧ dg (Z₁ v).l ≤ dg (Z₁ v).j ∧
            dg (Z₁ v).j + dg (Z₁ v).l = t₀ + m₀ := by
          rcases hv with h | h
          · obtain ⟨di, dj, dl, _⟩ := (mark5_placement T leaf v).1 h
            exact ⟨di, Std.le_of_lt (by rw [dl, dj]; exact (leaf_order T leaf).1), by grind only⟩
          · obtain ⟨di, _, hle, _, hsum⟩ := (mark5_placement T leaf v).2.1 h
            exact ⟨di, hle, hsum⟩
        by_cases hstrict : t₀ + m₀ < dg (Z₁ u).j + dg (Z₁ v).j
        · have each (b₁ b₂ : Bool) : M (u, b₁) (v, b₂) ≤ 2 := by
            dsimp only [M]; rw [hα u b₁, hα v b₂, hαu, hαv, Semiring.mul_one, Semiring.one_mul]
            have hbu := symmMark5_basic T (u, b₁)
            have hbv := symmMark5_basic T (v, b₂)
            have eu := symmMark5_edges T (u, b₁)
            have hcap : W (Z₂ (u, b₁)).i (Z₂ (v, b₂)).j + W (Z₂ (u, b₁)).j (Z₂ (v, b₂)).j ≤ 1 := by
              by_cases h1 : 0 < W (Z₂ (u, b₁)).i (Z₂ (v, b₂)).j
              · by_cases h2 : 0 < W (Z₂ (u, b₁)).j (Z₂ (v, b₂)).j
                · have c := T.cap ((Z₂ (u, b₁)).i, (Z₂ (u, b₁)).j, (Z₂ (v, b₂)).j)
                    ⟨eu.1, h2, T.symm _ _ ▸ h1⟩
                  change dg (Z₂ (u, b₁)).i + dg (Z₂ (u, b₁)).j + dg (Z₂ (v, b₂)).j ≤ β at c
                  rw [hbu.2.1, hbu.2.2.1, hbv.2.2.1, du_info.1] at c; grind only
                · have h20 := Std.le_antisymm (Std.not_lt.mp h2) (T.box _ _).1
                  have := (T.box (Z₂ (u, b₁)).i (Z₂ (v, b₂)).j).2; grind only
              · have h10 := Std.le_antisymm (Std.not_lt.mp h1) (T.box _ _).1
                have := (T.box (Z₂ (u, b₁)).j (Z₂ (v, b₂)).j).2; grind only
            have bji := (T.box (Z₂ (u, b₁)).j (Z₂ (v, b₂)).i).2
            have bll := (T.box (Z₂ (u, b₁)).l (Z₂ (v, b₂)).l).1
            grind only
          have h00 := each false false; have h01 := each false true
          have h10 := each true false; have h11 := each true true
          rw [hαu, hαv]; grind only
        · -- Both `u` and `v` are midpoint-tied `.wing` triples: `W j j' - W l l'` cancels to 0 across the 4 orientations!
          have heq_u : dg (Z₁ u).j = dg (Z₁ u).l := by grind only
          have heq_v : dg (Z₁ v).j = dg (Z₁ v).l := by grind only
          have hwu : (Z₁ u).kind = .wing := by
            rcases hu with h | h
            · obtain ⟨_, dj, dl, _⟩ := (mark5_placement T leaf u).1 h
              have := (leaf_order T leaf).1; grind only
            · exact h
          have hwv : (Z₁ v).kind = .wing := by
            rcases hv with h | h
            · obtain ⟨_, dj, dl, _⟩ := (mark5_placement T leaf v).1 h
              have := (leaf_order T leaf).1; grind only
            · exact h
          have z_u0 : Z₂ (u, false) = Z₁ u := by dsimp only [symmMark5]; simp
          have z_v0 : Z₂ (v, false) = Z₁ v := by dsimp only [symmMark5]; simp
          have z_u1 : Z₂ (u, true) = ⟨(Z₁ u).kind, (Z₁ u).i, (Z₁ u).l, (Z₁ u).j⟩ := by
            dsimp only [symmMark5]; simp [hwu, heq_u]
          have z_v1 : Z₂ (v, true) = ⟨(Z₁ v).kind, (Z₁ v).i, (Z₁ v).l, (Z₁ v).j⟩ := by
            dsimp only [symmMark5]; simp [hwv, heq_v]
          dsimp only [M]
          rw [hα u false, hα u true, hα v false, hα v true, hαu, hαv,
              z_u0, z_v0, z_u1, z_v1]
          have b1 := (T.box (Z₁ u).i (Z₁ v).j).2
          have b2 := (T.box (Z₁ u).j (Z₁ v).i).2
          have b3 := (T.box (Z₁ u).i (Z₁ v).l).2
          have b4 := (T.box (Z₁ u).l (Z₁ v).i).2
          grind only
      · have hαv : α₁ v = 0 := by
          dsimp only [α₁]; cases hk : (Z₁ v).kind <;> simp [hk, Kind.b, Kind.Q] at hv ⊢ <;> grind only
        dsimp only [M]; rw [hα v false, hα v true, hαv]; grind only
    · have hαu : α₁ u = 0 := by
        dsimp only [α₁]; cases hk : (Z₁ u).kind <;> simp [hk, Kind.b, Kind.Q] at hu ⊢ <;> grind only
      dsimp only [M]; rw [hα u false, hα u true, hαu]; grind only
  have step1 := (ν).mono fun u => (ν).mono (h4 u)
  obtain ⟨h, _, _, _, hd, _⟩ := HalfSupportToBands1To8.leaf_rows101_106_121 T leaf
  rw [(faceState_coords k μ one W β w).2.1] at hd
  have g := finiteSymmGraphonTests T leaf sat hd
  have hα_val : (ν).val α₁ = (S).a := by
    have h1 : (ν₂).val α = (S).a := by
      dsimp only [α]; rw [(ν₂).add, g.mixed, g.wing]; dsimp only [State.Q, State.a]; grind only
    rw [← h1]
    have eq1 : α = fun ub => α₁ ub.1 := funext fun ub => hα ub.1 ub.2
    rw [eq1, symmMoment_lift]
  have hRHS : (ν).val (fun u => (ν).val (fun v => 2 * (α₁ u * α₁ v))) = 2 * (S).a * (S).a := by
    have inn (u : PosSupp w) :
        (ν).val (fun v => 2 * (α₁ u * α₁ v)) = (2 * α₁ u) * (S).a := by
      rw [show (fun v => 2 * (α₁ u * α₁ v)) = fun v => (2 * α₁ u) * α₁ v from
        funext fun _ => by grind only, (ν).scale, hα_val]
    rw [congrArg (ν).val (funext inn),
      show (fun u => (2 * α₁ u) * (S).a) = fun u => (2 * (S).a) * α₁ u from
        funext fun _ => by grind only, (ν).scale, hα_val]
  rw [hRHS] at step1; exact step1

/-- Section 1a: Unconditional `SignedSection` on cheap forks with bridge contact at every top. -/
theorem finiteSignedSection (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b)
    (contact : ∀ h, dg h = D₀ → ∃ j, dg j = t₀ ∧ 0 < W h j)
    (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a) :
    SignedSection S Z₂ (ν₂).asTests W (signedHit T) (flatMass T)
      ((S).w - centerMass T) (eta S) (wingSpread T)
      (signedPosInc T) (signedL T) (signedV T) (signedCore T) := by
  refine ⟨T.box, fun _ => rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    signed_decomp T leaf sat, signed_core_le T leaf sat⟩
  · intro ub hor
    have di : dg (Z₂ ub).i = D₀ := by
      rcases hor with hm | hw
      · exact ((symmMark5_placement T leaf ub).1 hm).1
      · exact ((symmMark5_placement T leaf ub).2.1 hw).1
    exact top_hit_le T leaf sat di
  · intro ub hm
    exact bridge_hit_le T leaf sat cheap fork ((symmMark5_placement T leaf ub).1 hm).2.2.2
  · intro ub hw
    exact wing_j_hit_le T leaf sat cheap contact fork ub hw

/-- Section 1b: Unconditional discharge of `Leaf4RemainingBranchRows.row122`. -/
theorem physical_row122 (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b)
    (contact : ∀ h, dg h = D₀ → ∃ j, dg j = t₀ ∧ 0 < W h j)
    (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a)
    {h j₀ : Fin n} (hd : dg h = D₀)
    (leastJ : ∀ j', Bridge dg W D₀ t₀ j' → spoke μ W w m₀ j₀ ≤ spoke μ W w m₀ j') :
    0 ≤ MarkedBranch.Formula.r122
      (MarkedBranch.Remaining.basePQ S)
      (MarkedBranch.Remaining.upperW (S).a (S).b (S).Q (S).w (flatMass T)
        ((S).w - centerMass T) (eta S))
      (S).b (centerMass T) (spoke μ W w m₀ j₀) (wingSpread T) := by
  have g := finiteSymmGraphonTests T leaf sat hd
  have marg := finiteSymmPaidMarginal T h
  have sec := finiteSignedSection T leaf sat cheap contact fork
  have ⟨hbm, hbp0⟩ := bottomMass_leaf T leaf
  have hbp : 0 < bottomMass μ W w m₀ := by rw [hbm]; exact hbp0
  have coords := faceState_coords k μ one W β w
  have hb_eq : bottomMass μ W w m₀ = (S).b := by
    rw [hbm, coords.2.2.2.2.2.2.2.1]
  have subrole : (S).b * (ν₂).val (fun u => (Z₂ u).kind.n * spoke μ W w m₀ (Z₂ u).i) ≤
      signedL T := by
    have step1 : (ν₂).val (fun u => (Z₂ u).kind.b *
        (ν₂).val (fun v => (Z₂ v).kind.n * W (Z₂ u).l (Z₂ v).i)) ≤ signedL T := by
      refine (ν₂).mono fun u => ?_
      have hbn : (0 : R) ≤ (Z₂ u).kind.b := by cases (Z₂ u).kind <;> simp [Kind.b] <;> grind only
      apply OrderedRing.mul_le_mul_of_nonneg_left _ hbn
      refine (ν₂).mono fun v => ?_
      unfold Mark.total
      have b1 := (T.box (Z₂ u).l (Z₂ v).i).1
      have b2 := (T.box (Z₂ u).l (Z₂ v).j).1
      have b3 := (T.box (Z₂ u).l (Z₂ v).l).1
      cases (Z₂ v).kind <;> simp only [Kind.n, Kind.w] <;> grind only
    have hfub :
        (ν₂).val (fun u => (Z₂ u).kind.b * (ν₂).val (fun v => (Z₂ v).kind.n * W (Z₂ u).l (Z₂ v).i)) =
        (ν₂).val (fun v => (Z₂ v).kind.n * (ν₂).val (fun u => (Z₂ u).kind.b * W (Z₂ v).i (Z₂ u).l)) := by
      have eqL : (fun u => (Z₂ u).kind.b * (ν₂).val (fun v => (Z₂ v).kind.n * W (Z₂ u).l (Z₂ v).i)) =
          fun u => (ν₂).val (fun v => (Z₂ u).kind.b * ((Z₂ v).kind.n * W (Z₂ u).l (Z₂ v).i)) :=
        funext fun u => (ν₂).scale _ _ |>.symm
      have eqR : (fun v => (Z₂ v).kind.n * (ν₂).val (fun u => (Z₂ u).kind.b * W (Z₂ v).i (Z₂ u).l)) =
          fun v => (ν₂).val (fun u => (Z₂ u).kind.b * ((Z₂ v).kind.n * W (Z₂ u).l (Z₂ v).i)) :=
        funext fun v => by
          rw [← (ν₂).scale]
          exact congrArg (ν₂).val (funext fun u => by rw [T.symm (Z₂ v).i (Z₂ u).l]; grind only)
      rw [eqL, eqR]; exact symmMoment_fubini w _
    have hinner (y : Fin n) :
        (ν₂).val (fun u => (Z₂ u).kind.b * W y (Z₂ u).l) = (S).b * spoke μ W w m₀ y := by
      have eqslot : (fun u : PosSupp w × Bool => (Z₂ u).kind.b * W y (Z₂ u).l) =
          fun u => (Z₂ u).total (HalfSupportToBands1To8.onBottom dg m₀ (W y)) := funext fun u => by
        have broles := finiteSymmBottomRoles T leaf u
        have nbot {x : Fin n} (h : bottomLevel k μ W x = false) : dg x ≠ m₀ := by
          unfold bottomLevel at h; exact of_decide_eq_false h
        have ybot {x : Fin n} (h : bottomLevel k μ W x = true) : dg x = m₀ := by
          unfold bottomLevel at h; exact of_decide_eq_true h
        unfold Mark.total HalfSupportToBands1To8.onBottom
        simp only [nbot broles.1, nbot broles.2.1, ite_false]
        cases hk : (Z₂ u).kind with
        | mixed =>
          have hl : dg (Z₂ u).l = m₀ := ybot (broles.2.2.mpr hk)
          simp only [Kind.b, hl, ite_true]; grind only
        | wing | center | flat | ordinary =>
          have hlf : bottomLevel k μ W (Z₂ u).l = false := by
            cases h' : bottomLevel k μ W (Z₂ u).l with
            | false => rfl
            | true => exact absurd (broles.2.2.mp h') (by rw [hk]; simp)
          simp only [Kind.b, nbot hlf, ite_false]; grind only
      rw [eqslot]
      have hmarg : (ν₂).val (fun u => (Z₂ u).total (HalfSupportToBands1To8.onBottom dg m₀ (W y))) =
          (Vμ).val (fun x => pr x * HalfSupportToBands1To8.onBottom dg m₀ (W y) x) :=
        marg _ _ rfl
      rw [hmarg, ← hb_eq, ← spokeNumerator hbp y]
      exact fsum_congr fun _ => by grind only
    rw [hfub] at step1
    have hpull :
        (ν₂).val (fun v => (Z₂ v).kind.n * (ν₂).val (fun u => (Z₂ u).kind.b * W (Z₂ v).i (Z₂ u).l)) =
        (S).b * (ν₂).val (fun v => (Z₂ v).kind.n * spoke μ W w m₀ (Z₂ v).i) := by
      rw [← (ν₂).scale]
      exact congrArg (ν₂).val (funext fun v => by rw [hinner (Z₂ v).i]; grind only)
    rw [hpull] at step1; exact step1
  exact MarkedBranch.Remaining.row122 g sec rfl
    (fun ub hc => leastJ _ ((symmMark5_placement T leaf ub).2.2.1 hc).1) subrole

/-- Section 1c: Unconditional discharge of `Leaf4RemainingBranchRows.row123`. -/
theorem physical_row123 (leaf : Leaf) (sat : Sat)
    (cheap : (S).Q < (S).α + (S).b)
    (contact : ∀ h, dg h = D₀ → ∃ j, dg j = t₀ ∧ 0 < W h j)
    (fork : 2 * (S).A * MarkedBranch.K S < (S).T * (S).a) :
    0 ≤ MarkedBranch.Formula.r123
      (MarkedBranch.Remaining.basePQ S)
      (MarkedBranch.Remaining.upperW (S).a (S).b (S).Q (S).w (flatMass T)
        ((S).w - centerMass T) (eta S))
      (S).w (S).β (S).c (centerMass T) (flatMass T) (wingSpread T) := by
  obtain ⟨h, _, _, _, hd, _⟩ := HalfSupportToBands1To8.leaf_rows101_106_121 T leaf
  have coords := faceState_coords k μ one W β w
  rw [coords.2.1] at hd
  have g := finiteSymmGraphonTests T leaf sat hd
  have marg := finiteSymmPaidMarginal T h
  have sec := finiteSignedSection T leaf sat cheap contact fork
  have hq := fork_half_lt_q T leaf sat fork
  let restHit (x : Fin n) : R :=
    (ν₂).val (fun v => (Z₂ v).kind.w * (Z₂ v).total (W x) - (Z₂ v).kind.n * W x (Z₂ v).i)
  let paidΩ : R := (ν₂).val (fun u => (Z₂ u).kind.w * (Z₂ u).total (fun x => dg x - c₀))
  let self : R := (ν₂).val (fun u => (Z₂ u).kind.w * (Z₂ u).total (signedHit T))
  let cross : R := (ν₂).val (fun u => (Z₂ u).kind.n * signedHit T (Z₂ u).i)
  let rest : R := (ν₂).val (fun u => (Z₂ u).kind.w * (Z₂ u).total restHit - (Z₂ u).kind.n * restHit (Z₂ u).i)
  have hstat : paidΩ = (S).w * ((S).β - 3 * (S).c) := by
    have eq1 : (fun u : PosSupp w × Bool => (Z₂ u).kind.w * (Z₂ u).total (fun x => dg x - c₀)) =
        fun u => ((S).β - 3 * (S).c) * (Z₂ u).kind.w := funext fun u => by
      have ht := symmMark5_tight T u
      unfold Mark.total at ht ⊢
      rw [coords.1, coords.2.2.2.2.2.1]; grind only
    dsimp only [paidΩ]; rw [eq1, (ν₂).scale, g.neither]; grind only
  have hpart : paidΩ = signedPosInc T + signedL T + signedV T + self := by
    have hexp (u : PosSupp w × Bool) :
        (Z₂ u).kind.w * (Z₂ u).total (fun x => dg x - c₀) =
        (ν₂).val (fun v => (Z₂ u).kind.w * (Z₂ u).total (fun x => (Z₂ v).total (W x))) := by
      have row (x : Fin n) : dg x - c₀ = (ν₂).val (fun v => (Z₂ v).total (W x)) :=
        (marg (W x) (dg x - c₀) (paid_row_eq T x)).symm
      dsimp only [Mark.total]
      rw [row (Z₂ u).i, row (Z₂ u).j, row (Z₂ u).l, ← (ν₂).add, ← (ν₂).add, ← (ν₂).scale]
      exact congrArg (ν₂).val (funext fun _ => rfl)
    dsimp only [paidΩ]
    rw [congrArg (ν₂).val (funext hexp), symmMoment_fubini]
    have hswap (v : PosSupp w × Bool) :
        (ν₂).val (fun u => (Z₂ u).kind.w * (Z₂ u).total (fun x => (Z₂ v).total (W x))) =
        (Z₂ v).total (signedHit T) := by
      dsimp only [Mark.total, signedHit]
      rw [← (ν₂).add, ← (ν₂).add]
      exact congrArg (ν₂).val (funext fun u => by
        rw [T.symm (Z₂ u).i (Z₂ v).i, T.symm (Z₂ u).i (Z₂ v).j, T.symm (Z₂ u).i (Z₂ v).l,
            T.symm (Z₂ u).j (Z₂ v).i, T.symm (Z₂ u).j (Z₂ v).j, T.symm (Z₂ u).j (Z₂ v).l,
            T.symm (Z₂ u).l (Z₂ v).i, T.symm (Z₂ u).l (Z₂ v).j, T.symm (Z₂ u).l (Z₂ v).l]
        grind only)
    rw [congrArg (ν₂).val (funext hswap)]
    unfold signedPosInc signedL signedV; dsimp only [self]
    rw [← (ν₂).add, ← (ν₂).add, ← (ν₂).add]
    exact congrArg (ν₂).val (funext fun v => by
      unfold Mark.total
      cases (Z₂ v).kind <;> simp only [Kind.b, Kind.Q, Kind.w] <;> grind only)
  have hind : self = cross + cross + rest := by
    let centerHit (x : Fin n) : R := (ν₂).val (fun v => (Z₂ v).kind.n * W x (Z₂ v).i)
    have hsplit (x : Fin n) : signedHit T x = centerHit x + restHit x := by
      dsimp only [signedHit, centerHit, restHit]; rw [← (ν₂).add]
      exact congrArg (ν₂).val (funext fun v => by grind only)
    have hcc (u : PosSupp w × Bool) : (Z₂ u).kind.n * centerHit (Z₂ u).i = 0 := by
      cases hk : (Z₂ u).kind with
      | center =>
        simp only [Kind.n, Semiring.one_mul]
        have br1 := (symmMark5_placement T leaf u).2.2.1 hk |>.1
        dsimp only [centerHit]
        have hz : (fun v : PosSupp w × Bool => (Z₂ v).kind.n * W (Z₂ u).i (Z₂ v).i) = fun _ => 0 :=
          funext fun v => by
            cases hkv : (Z₂ v).kind with
            | center =>
              have br2 := (symmMark5_placement T leaf v).2.2.1 hkv |>.1
              rw [HalfSupportToBand0.bridge_independent T leaf hq sat cheap fork br1 br2]; grind only
            | mixed | wing | flat | ordinary => simp only [Kind.n, Semiring.zero_mul]
        rw [hz, symmMoment_lift w (fun _ => 0), (ν).constVal]; grind only
      | mixed | wing | flat | ordinary => simp only [Kind.n, Semiring.zero_mul]
    have hcross2 : (ν₂).val (fun u => (Z₂ u).kind.w * (Z₂ u).total centerHit) = cross := by
      have hexp (u : PosSupp w × Bool) :
          (Z₂ u).kind.w * (Z₂ u).total centerHit =
          (ν₂).val (fun v => (Z₂ v).kind.n * ((Z₂ u).kind.w * (Z₂ u).total (W (Z₂ v).i))) := by
        unfold Mark.total; dsimp only [centerHit]
        rw [← (ν₂).add, ← (ν₂).add, ← (ν₂).scale]
        exact congrArg (ν₂).val (funext fun v => by
          rw [T.symm (Z₂ u).i (Z₂ v).i, T.symm (Z₂ u).j (Z₂ v).i, T.symm (Z₂ u).l (Z₂ v).i]
          grind only)
      rw [congrArg (ν₂).val (funext hexp), symmMoment_fubini]
      dsimp only [cross, signedHit]
      exact congrArg (ν₂).val (funext fun v => (ν₂).scale _ _)
    dsimp only [self]
    have hdecomp :
        (ν₂).val (fun u => (Z₂ u).kind.w * (Z₂ u).total (signedHit T)) =
        cross + (ν₂).val (fun u => (Z₂ u).kind.w * (Z₂ u).total centerHit) + rest := by
      dsimp only [cross, rest]
      rw [← (ν₂).add, ← (ν₂).add]
      refine congrArg (ν₂).val (funext fun u => ?_)
      have hi := hsplit (Z₂ u).i; have hj := hsplit (Z₂ u).j; have hl := hsplit (Z₂ u).l
      have hc0 := hcc u
      unfold Mark.total; rw [hi, hj, hl]; grind only
    rw [hdecomp, hcross2]
  exact MarkedBranch.Remaining.row123 g sec hpart hstat hind rfl
    (fun ub hc => bridge_hit_le T leaf sat cheap fork ((symmMark5_placement T leaf ub).2.2.1 hc).1)
    (fun _ => rfl) rfl

end PhysicalSetup

/-!
================================================================================
SECTION 10: DIRECT LIFTING TO `HalfSupportFace` + `LexSelected` +  UPPER CUTOFF
================================================================================
-/

section HalfSupportLift

/-- Bottom-level price saturation from `UniqueBottom F`. -/
theorem halfSupportFace_bottomSat (F : HalfSupportFace) (unique : UniqueBottom F) :
    ∀ i : Fin F.m, degree F.μ F.W i = minDeg F.hm F.μ F.W →
      price F.μ F.w i = price F.μ F.w (botAnchor F.hm F.μ F.W) :=
  fun i hi => congrArg (price F.μ F.w) (unique i hi)

/-- Direct `MarkedGraphonToUpperCutoffLawsV2` wiring from
`HalfSupportFace + UniqueBottom + LexSelected`: combines 's
unconditional `selected`, `cutRemainder`, `leaf4Marked`, and `halfSupport_to_marked`
with 's `marked_missedPair` and the physical asymmetric-shore construction.
The older marked data is not a `MarkedUpperDataV2` witness. -/
theorem halfSupportFace_upperCutoff_v2_bundle (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) (active : 263 / 182 < F.β)
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0) :
    let S := faceState F.hm F.μ F.one F.W F.β F.w
    HalfSupportSelectedResidual F ∧
    MasterContext F.profile ExtremalPriceCeilingAndBottomLaws.realY0 ∧
    CutRemainder F.profile ∧
    HalfSupportLeaf4MarkedResidual F ∧
    Leaf4UpperCutoff.Laws (EndToEndBridgeV2.profileToUpperPoint F.profile) ∧
    F.profile.w < (99 : R) / 2000 ∧
    (S.Q < S.α + S.b → S.α ≤ S.A * (1 - S.D - 4 * S.w)) := by
  have hselRes := LexSelectedToCutRemainderAndSelected.selected F unique lex active
  have hctx := LexSelectedToCutRemainderAndSelected.masterContext F unique active
  have hcut := LexSelectedToCutRemainderAndSelected.cutRemainder F unique lex hctx leaf.2.1
  have hl4m := LexSelectedToCutRemainderAndSelected.leaf4Marked F unique lex
  have hmarked := halfSupport_to_marked F (LexSelectedToCutRemainderAndSelected.priceCeiling F unique) hl4m
  have hsel := halfSupport_to_selected F hselRes
  obtain ⟨data, _⟩ := hmarked hctx leaf.2.1
  have hsat := halfSupportFace_bottomSat F unique
  have missed := physical_marked_missedPair_v2 F.equalRowCost leaf hsat
  let U := EndToEndBridgeV2.profileToUpperPoint F.profile
  have base := UpperCutoffAndLowerStripBridge.markedBase data hsel leaf.2.1
  have hlaws : Leaf4UpperCutoff.Laws U := by
    refine ⟨base, fun high => ?_⟩
    obtain ⟨op, ex, top, priceRow, bq, bw, zero⟩ :=
      UpperCutoffAndLowerStripBridge.markedHighPayments data hsel leaf.2.1 high
    refine ⟨op, ex, top, priceRow, bq, bw, ?_, ?_⟩
    · intro qa
      have ids := upperPoint_state_identities F.profile
      have alpha : U.alpha = (state F.profile).α := ids.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      change U.Q < U.alpha at qa
      rw [alpha] at qa
      change (state F.profile).Q < (state F.profile).α at qa
      have bp := (MarkedToLP.selectedCoordinates hsel leaf.2.1).2.2.2.2.2.2
      change U.alpha ≤ U.A * (1 - U.D - 4*U.w)
      rw [alpha]
      apply missed
      change (state F.profile).Q < (state F.profile).α + (state F.profile).b
      grind only
    · intro qa force
      obtain ⟨z, mz, greatest⟩ := UpperCutoffAndLowerStripBridge.greatestMiss zero
      refine ⟨z, mz, fun c₁ c₂ => ?_⟩
      have signs := data.graph.vertex.interior.signs
      obtain ⟨t₁,t₂⟩ := (Leaf4UpperCutoff.cutThreshold (p := U) z signs.1 signs.2.2.2.2.2).mp ⟨c₁,c₂⟩
      obtain ⟨_, shore, faces, prices, bands⟩ := shores_of_guards F unique lex hctx leaf.2.1 high qa force z greatest t₁ t₂
      exact UpperCutoffAndLowerStripBridge.freshCut U signs.1 signs.2.1 base.price.1
        ⟨asymmetricFilled F unique lex hctx leaf.2.1 shore, fun _ => prices,
         fun _ => asymmetricWidths F unique lex hctx leaf.2.1 shore faces bands high⟩
  have hy := EndToEndBridgeV3.real1033_root_summary.2.1
  have excluded := EndToEndBridgeV2.sourceUpperCutoff_discharges_large hy leaf hlaws
  have hwlt : F.profile.w < (99 : R) / 2000 := by grind only
  exact ⟨hselRes, hctx, hcut, hl4m, hlaws, hwlt, missed⟩

/-- The six finite physical structures and all eight row inequalities, for a single
symmetrized support and actual minimizing vertices. The two separate minimizers
are not required to form an edge. -/
def StructuralConclusions (F : HalfSupportFace) (once : Bool) : Prop :=
    let T := F.equalRowCost
    let S := faceState F.hm F.μ F.one F.W F.β F.w
    let dg := degree F.μ F.W
    let D₀ := maxDeg F.hm F.μ F.W
    let m₀ := minDeg F.hm F.μ F.W
    let t₀ := F.β - m₀ - D₀
    let Vμ := KKTToSection.vertexMoment F.μ F.hp
    let ν₂ := symmMoment F.w
    let Z₂ := symmMark5 F.hm F.μ F.W t₀ F.w
    ∃ (h j h₀ j₀ : Fin F.m),
      dg h = D₀ ∧ dg j = t₀ ∧ 0 < F.W h j ∧ Bridge dg F.W D₀ t₀ j ∧
      dg h₀ = D₀ ∧ Bridge dg F.W D₀ t₀ j₀ ∧
      (∀ a b, dg a = D₀ → dg b = t₀ → 0 < F.W a b →
        spoke F.μ F.W F.w m₀ h + spoke F.μ F.W F.w m₀ j ≤
        spoke F.μ F.W F.w m₀ a + spoke F.μ F.W F.w m₀ b) ∧
      (∀ a, dg a = D₀ → spoke F.μ F.W F.w m₀ h₀ ≤ spoke F.μ F.W F.w m₀ a) ∧
      (∀ b, Bridge dg F.W D₀ t₀ b → spoke F.μ F.W F.w m₀ j₀ ≤ spoke F.μ F.W F.w m₀ b) ∧
      -- (6) `OnceFlat` & `neighborFloor` (plus `once` center vanishing)
      (∀ x, m₀ < dg x → 0 < F.W j x → MarkedBranch.floorH S ≤ S.A * dg x) ∧
      OnceFlat F.hm F.μ F.W F.w t₀ j once ∧
      (once = true → centerMass T = 0) ∧
      -- (2) `ReciprocalSection` + `row164` + `row165` +  upper-cutoff (`w < 99/2000`, `missedPair`)
      (∃ r s t mean u v,
        ReciprocalSection S (faceObs F.hm F.μ F.W F.β F.w h) Z₂ ν₂.asTests once r s t mean u v) ∧
      0 ≤ MarkedBranch.Formula.r164 S.T S.Q S.w (S.w - centerMass T) S.E S.A
            (MarkedBranch.Remaining.J2 S (keptMass S (centerMass T) (flatMass T) once))
            (MarkedBranch.Remaining.J3 S (keptMass S (centerMass T) (flatMass T) once)) ∧
      0 ≤ MarkedBranch.Formula.r165 S.q (Vμ.val (lowDensity S (faceObs F.hm F.μ F.W F.β F.w h)))
            S.Γ S.A (MarkedBranch.Remaining.J2 S (keptMass S (centerMass T) (flatMass T) once))
            (MarkedBranch.H₀ S) S.T S.w (flatMass T) S.N S.Z ∧
      F.profile.w < (99 : R) / 2000 ∧
      S.α ≤ S.A * (1 - S.D - 4 * S.w) ∧
      -- (4) `BridgeRoles`
      BridgeRoles S (faceObs F.hm F.μ F.W F.β F.w h) Z₂ (F.W j) once ∧
      -- (3) `WingProbe` + `lost ≤ η` + `row088`, `row089`, `row090`
      (∃ cost lost,
        WingProbe Z₂ ν₂.asTests (F.W j) (fun _ => 1) 1 2 cost lost ∧ lost ≤ eta S) ∧
      0 ≤ MarkedBranch.Formula.r088 S.N (S.c - S.A * S.t) (S.T * (S.b + centerMass T) / S.A)
            S.T S.Q (if once then 2 * S.T * S.w else 0) ∧
      0 ≤ MarkedBranch.Formula.r089 S.t (S.b + centerMass T) S.A (S.b / S.q)
            (spoke F.μ F.W F.w m₀ j) S.Q (eta S)
            (keptMass S (centerMass T) (flatMass T) once) S.q ∧
      0 ≤ MarkedBranch.Formula.r090 S.s S.t S.c (S.b + centerMass T) S.Q (eta S)
            (keptMass S (centerMass T) (flatMass T) once) ∧
      -- (5) `ForkProbes` + `row109`
      ForkProbes S (faceObs F.hm F.μ F.W F.β F.w h) Z₂ Vμ.asTests F.W (bottomLevel F.hm F.μ F.W)
        (spoke F.μ F.W F.w m₀ h) (spoke F.μ F.W F.w m₀ j) ∧
      0 ≤ MarkedBranch.Formula.r109 (S.m - S.c) S.b S.e S.Q
            (spoke F.μ F.W F.w m₀ h) S.w (flatMass T) (spoke F.μ F.W F.w m₀ j) ∧
      -- (1) `SignedSection` + `row122` + `row123`
      SignedSection S Z₂ ν₂.asTests F.W (signedHit T) (flatMass T)
        (S.w - centerMass T) (eta S) (wingSpread T)
        (signedPosInc T) (signedL T) (signedV T) (signedCore T) ∧
      0 ≤ MarkedBranch.Formula.r122
            (MarkedBranch.Remaining.basePQ S)
            (MarkedBranch.Remaining.upperW S.a S.b S.Q S.w (flatMass T) (S.w - centerMass T) (eta S))
            S.b (centerMass T) (spoke F.μ F.W F.w m₀ j₀) (wingSpread T) ∧
      0 ≤ MarkedBranch.Formula.r123
            (MarkedBranch.Remaining.basePQ S)
            (MarkedBranch.Remaining.upperW S.a S.b S.Q S.w (flatMass T) (S.w - centerMass T) (eta S))
            S.w S.β S.c (centerMass T) (flatMass T) (wingSpread T)

private theorem sectionBundle_of_contact (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) (active : 263 / 182 < F.β)
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0)
    (hcheap : (faceState F.hm F.μ F.one F.W F.β F.w).Q <
      (faceState F.hm F.μ F.one F.W F.β F.w).α + (faceState F.hm F.μ F.one F.W F.β F.w).b)
    (contact : ∀ h, degree F.μ F.W h = maxDeg F.hm F.μ F.W →
      ∃ j, degree F.μ F.W j = F.β - minDeg F.hm F.μ F.W - maxDeg F.hm F.μ F.W ∧ 0 < F.W h j)
    (fork : 2 * (faceState F.hm F.μ F.one F.W F.β F.w).A *
              MarkedBranch.K (faceState F.hm F.μ F.one F.W F.β F.w) <
            (faceState F.hm F.μ F.one F.W F.β F.w).T *
              (faceState F.hm F.μ F.one F.W F.β F.w).a)
    (once : Bool)
    (onceCond : once = true →
      (faceState F.hm F.μ F.one F.W F.β F.w).A *
        ((faceState F.hm F.μ F.one F.W F.β F.w).D +
         (faceState F.hm F.μ F.one F.W F.β F.w).m) <
      2 * MarkedBranch.floorH (faceState F.hm F.μ F.one F.W F.β F.w)) :
    StructuralConclusions F once := by
  let T := F.equalRowCost
  have hsat := halfSupportFace_bottomSat F unique
  have hq := fork_half_lt_q T leaf hsat fork
  obtain ⟨h, j, h₀, j₀, hd, jd, hj, topMin, bridgeMin, sumMin, leastH, leastJ, _⟩ :=
    HalfSupportToBands1To8.leaf_rows101_106_121 T leaf
  have coords := faceState_coords F.hm F.μ F.one F.W F.β F.w
  rw [coords.2.1] at hd; rw [coords.2.2.1] at jd
  rw [coords.2.1] at topMin
  rw [coords.2.1, coords.2.2.1] at bridgeMin
  rw [coords.2.1, coords.2.2.2.1] at leastH
  have hbr : Bridge (degree F.μ F.W) F.W (maxDeg F.hm F.μ F.W)
      (F.β - minDeg F.hm F.μ F.W - maxDeg F.hm F.μ F.W) j := ⟨jd, h, hd, hj⟩
  have hsumMin : ∀ h' j', degree F.μ F.W h' = maxDeg F.hm F.μ F.W →
      degree F.μ F.W j' = F.β - minDeg F.hm F.μ F.W - maxDeg F.hm F.μ F.W → 0 < F.W h' j' →
      spoke F.μ F.W F.w (minDeg F.hm F.μ F.W) h + spoke F.μ F.W F.w (minDeg F.hm F.μ F.W) j ≤
      spoke F.μ F.W F.w (minDeg F.hm F.μ F.W) h' + spoke F.μ F.W F.w (minDeg F.hm F.μ F.W) j' := by
    intro h' j' hd' jd' hj'
    rw [← coords.2.1] at hd'; rw [← coords.2.2.1] at jd'
    have hsm := sumMin h' j' hd' jd' hj'
    rw [coords.2.2.2.1] at hsm; exact hsm
  have hleastJ : ∀ j', Bridge (degree F.μ F.W) F.W (maxDeg F.hm F.μ F.W)
      (F.β - minDeg F.hm F.μ F.W - maxDeg F.hm F.μ F.W) j' →
      spoke F.μ F.W F.w (minDeg F.hm F.μ F.W) j₀ ≤ spoke F.μ F.W F.w (minDeg F.hm F.μ F.W) j' := by
    simpa only [coords.2.1, coords.2.2.1, coords.2.2.2.1] using leastJ
  have hexc := physical_onceFlat T leaf hq hsat hcheap hbr once onceCond
  have huc := halfSupportFace_upperCutoff_v2_bundle F unique lex active leaf
  refine ⟨h, j, h₀, j₀, hd, jd, hj, hbr, topMin, bridgeMin, hsumMin, leastH, hleastJ,
    fun x hx hhit => physical_neighborFloor T leaf hq hsat hcheap hbr hx hhit,
    hexc,
    fun honce => (physical_once_no_centers T leaf hq hsat hcheap (onceCond honce)).2,
    ⟨_, _, _, _, _, _, finiteReciprocalSection T leaf hsat hd jd hj once hexc⟩,
    physical_row164 T leaf hsat hcheap hd jd hj once hexc,
    physical_row165 T leaf hsat hcheap hd jd hj once hexc,
    huc.2.2.2.2.2.1,
    huc.2.2.2.2.2.2 hcheap,
    finiteBridgeRoles T leaf hsat hcheap fork once onceCond hbr,
    ⟨_, _, finiteWingProbe_one T leaf hbr, wing_lost_le_eta T leaf hq hsat hcheap hbr⟩,
    physical_row088 T leaf hsat hcheap fork once onceCond,
    physical_row089 T leaf hsat hcheap fork once onceCond hbr,
    physical_row090 T leaf hsat hcheap fork once onceCond,
    finiteForkProbes T leaf hsat hcheap fork hd jd hj hsumMin,
    physical_row109 T leaf hsat hcheap fork hd jd hj hsumMin,
    finiteSignedSection T leaf hsat hcheap contact fork,
    physical_row122 T leaf hsat hcheap contact fork hd hleastJ,
    physical_row123 T leaf hsat hcheap contact fork⟩

/-- The strict `Q < α` case implies top contact without a separate blind-mass
hypothesis. -/
theorem halfSupportFace_allSixStructuralSections (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) (active : 263 / 182 < F.β)
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0)
    (hq_alpha : (faceState F.hm F.μ F.one F.W F.β F.w).Q <
                (faceState F.hm F.μ F.one F.W F.β F.w).α)
    (fork : 2 * (faceState F.hm F.μ F.one F.W F.β F.w).A *
              MarkedBranch.K (faceState F.hm F.μ F.one F.W F.β F.w) <
            (faceState F.hm F.μ F.one F.W F.β F.w).T *
              (faceState F.hm F.μ F.one F.W F.β F.w).a)
    (once : Bool)
    (onceCond : once = true →
      (faceState F.hm F.μ F.one F.W F.β F.w).A *
        ((faceState F.hm F.μ F.one F.W F.β F.w).D +
         (faceState F.hm F.μ F.one F.W F.β F.w).m) <
      2 * MarkedBranch.floorH (faceState F.hm F.μ F.one F.W F.β F.w)) :
    StructuralConclusions F once := by
  let T := F.equalRowCost
  have hsel := HalfSupportToBands1To8.selected T leaf
  have hbp : 0 < (faceState F.hm F.μ F.one F.W F.β F.w).b :=
    (MarkedToLP.selectedCoordinates hsel leaf.2.1).2.2.2.2.2.2
  have hcheap : (faceState F.hm F.μ F.one F.W F.β F.w).Q <
      (faceState F.hm F.μ F.one F.W F.β F.w).α + (faceState F.hm F.μ F.one F.W F.β F.w).b := by
    grind only
  exact sectionBundle_of_contact F unique lex active leaf hcheap
    (fun _ hd => no_blind_top T leaf hq_alpha hd) fork once onceCond

/-- All native strict fork roles (`once`, `empty`, `center`) give the six sections
on the full cheap domain `Q < α+b`. Top contact follows from their zero blind mass. -/
theorem halfSupportFace_allSixStructuralSections_of_strictFork (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ, F.W)) (active : 263 / 182 < F.β)
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0)
    (r : MainStripBandAssembler.MainRole) (fr : MarkedBranch.fork r = true)
    (guard : StrictRole (faceState F.hm F.μ F.one F.W F.β F.w)
      (HalfSupportToBands1To8Complete.blindMass F.equalRowCost) (centerMass F.equalRowCost) r) :
    StructuralConclusions F (r == .once) := by
  let T := F.equalRowCost
  let S := faceState F.hm F.μ F.one F.W F.β F.w
  have ch : S.Q < S.α + S.b := by cases r <;> first | contradiction | exact guard.1
  have z : HalfSupportToBands1To8Complete.blindMass T = 0 := by
    cases r <;> first | contradiction | exact guard.2.1
  have strict : 2*S.A*MarkedBranch.K S < S.T*S.a := by
    cases r <;> first | contradiction | exact guard.2.2.1
  refine sectionBundle_of_contact F unique lex active leaf ch ?_ strict (r == .once) ?_
  · intro h hd
    obtain ⟨j, br, hj⟩ := HalfSupportToBands1To8Complete.zeroBlind_neighbors T z hd
    exact ⟨j, br.1, hj⟩
  · intro once
    have eq : r = .once := by simpa only [beq_iff_eq] using once
    subst r; exact guard.2.2.2

end HalfSupportLift

end Erdos1033.HalfSupportToBands1To8StructuralSections
