import Erdos1033.HalfSupportToBands1To8Refutation
import Erdos1033.Leaf4RemainingBranchRows
import Erdos1033.MarkedGraphonToUpperCutoffLawsV2
import Erdos1033.HalfSupportToBand0Refutation
import Erdos1033.Leaf4MiddleShortRemainder

/-! Physical finite-support inputs for the eight upper bands. One occupied pair, its
bottom-level averaged spokes, and a slot-sorted five-kind marking give the actual graph
tests, universal signed rows, blind-branch rows, and reciprocal section. Midpoint
symmetrization is used for the wing spread only; the paid table is never replaced.
`primitiveBox_all96` proves every native primitive box on its domain, and
`negative_remaining_occurrence` uses the native closure to locate a negative row after the
proved prefix. This is not a proof that every row is nonnegative, or a full refutation. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section

namespace Erdos1033.HalfSupportToBands1To8Complete

open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost
open StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppIntegral posSuppMoment posSuppIntegral_lift posSupp_tight)
open HalfSupportToBands1To8
open Leaf4RawBills MarkedToLP MarkedBranch
open MainStripBandAssembler AllNineBandsUnifiedStripRefutation Leaf4Bands1To8

local notation "R" => Real1033

/-! ### Part 1: Finite-Support Moments, 5-Kind Marking, and Unconditional Laws -/

private theorem mulNN {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

private theorem mulL {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc

private theorem mulR {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  OrderedRing.mul_le_mul_of_nonneg_right h hc

private theorem fsum_mono_le {m : Nat} {f g : Fin m → R} (h : ∀ i, f i ≤ g i) :
    fsum f ≤ fsum g := by
  have h0 : 0 ≤ fsum (fun i => g i - f i) := fsum_nonneg fun i => by have := h i; grind only
  have ha := fsum_add (f := fun i => g i - f i) (g := f)
  have heq : fsum (fun i => (g i - f i) + f i) = fsum g := fsum_congr fun i => by grind only
  grind only

private theorem mean_mono {n : Nat} {μ f g : Fin n → R} (hp : ∀ i, 0 < μ i)
    (h : ∀ i, f i ≤ g i) : mean μ f ≤ mean μ g := by
  unfold mean
  exact fsum_mono_le fun i => mulL (h i) (Std.le_of_lt (hp i))

private theorem mean_add {n : Nat} (μ f g : Fin n → R) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  unfold mean; rw [← fsum_add]; exact fsum_congr fun _ => by grind only

private theorem mean_smul {n : Nat} (μ : Fin n → R) (c : R) (f : Fin n → R) :
    mean μ (fun i => c * f i) = c * mean μ f := by
  unfold mean
  have h : (fsum fun i => μ i * (c * f i)) = fsum fun i => c * (μ i * f i) :=
    fsum_congr fun _ => by grind only
  rw [h, fsum_scale]

private theorem mean_const {n : Nat} {μ : Fin n → R} (one : fsum μ = 1) (c : R) :
    mean μ (fun _ => c) = c := by
  unfold mean
  rw [show (fun i => μ i * c) = fun i => c * μ i from funext fun _ => CommSemiring.mul_comm _ _,
    fsum_scale, one, Semiring.mul_one]

private theorem zero_each_pos {n : Nat} {μ f : Fin n → R} (hp : ∀ i, 0 < μ i)
    (nn : ∀ i, 0 ≤ f i) (z : mean μ f = 0) : ∀ i, f i = 0 := by
  have zero := (fsum_eq_zero_iff fun i => mulNN (Std.le_of_lt (hp i)) (nn i)).mp z
  intro i
  apply Std.le_antisymm _ (nn i)
  apply Std.not_lt.mp; intro h
  exact (Std.ne_of_lt (OrderedRing.mul_pos (hp i) h)) (zero i).symm

/-- Finite-support vertex moment from `mean μ`. -/
def vertMoment {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i) : Moment (Fin n) R :=
  SupportIndexedMarkLawsAndMoments.vertexMoment μ hp

def vertTest {n : Nat} {μ : Fin n → R} (hp : ∀ i, 0 < μ i) : TestIntegral (Fin n) R :=
  (vertMoment hp).asTests

private def weightedMoment {X : Type} (m : Moment X R) (η : X → R) (hn : ∀ i, 0 ≤ η i) :
    Moment X R where
  val f := m.val (fun i => η i * f i)
  mono h := m.mono fun i => mulL (h i) (hn i)
  add f g := by rw [← m.add]; exact congrArg m.val (funext fun _ => by grind only)
  scale c f := by rw [← m.scale]; exact congrArg m.val (funext fun _ => by grind only)

private def productMoment {X Y : Type} (m : Moment X R) (n : Moment Y R) :
    Moment (X × Y) R where
  val f := m.val (fun x => n.val (fun y => f (x,y)))
  mono h := m.mono fun x => n.mono fun y => h (x,y)
  add f g := by rw [← m.add]; exact congrArg m.val (funext fun _ => n.add ..)
  scale c f := by rw [← m.scale]; exact congrArg m.val (funext fun _ => n.scale ..)

/-- Weighted finite-support test integral on `Fin n` with weight `η ≥ 0`. -/
def weightedFinTest {n : Nat} (μ η : Fin n → R) (hμ : ∀ i, 0 < μ i) (hη : ∀ i, 0 ≤ η i) :
    TestIntegral (Fin n) R := (weightedMoment (vertMoment hμ) η hη).asTests

/-- Product weighted finite-support test integral on `Fin n × Fin n`. -/
def weightedProdTest {n : Nat} (μ η₁ η₂ : Fin n → R) (hμ : ∀ i, 0 < μ i)
    (h₁ : ∀ i, 0 ≤ η₁ i) (h₂ : ∀ i, 0 ≤ η₂ i) : TestIntegral (Fin n × Fin n) R :=
  (productMoment (weightedMoment (vertMoment hμ) η₁ h₁)
    (weightedMoment (vertMoment hμ) η₂ h₂)).asTests

/-- Restricted test integral on `PosSupp w` with nonnegative mask `M : PosSupp w → R`. -/
def maskedSuppTest {n : Nat} (w : List (R × Triple n)) (M : PosSupp w → R)
    (hM : ∀ u, 0 ≤ M u) : TestIntegral (PosSupp w) R :=
  (weightedMoment (posSuppMoment w) M hM).asTests

section FiniteSupportSetup

variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)}

private theorem triple_pos_edges {A : _}
    (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
    (u : PosSupp w) :
    0 < W u.1.1 u.1.2.1 ∧ 0 < W u.1.2.1 u.1.2.2 ∧ 0 < W u.1.2.2 u.1.1 :=
  (posSupp_tight T.face u).1

/-- Every vertex satisfies `price i * deg i ≤ c` unconditionally from `occupied` + `paidRow`. -/
theorem price_mul_deg_le_c {A : _}
    (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
    (i : Fin n) : price μ w i * degree μ W i ≤ 1/2 - β * totalMarkedMass w := by
  have pr := paidRow T i
  have hle : mean μ (fun j => price μ w i * W i j) ≤ mean μ (fun j => (1 - price μ w j) * W i j) := by
    apply mean_mono T.pos; intro j
    by_cases hw : 0 < W i j
    · have occ := T.face.signs.occupied i j hw
      exact mulR (by grind only) (Std.le_of_lt hw)
    · have hw0 : W i j = 0 := Std.le_antisymm (Std.not_lt.mp hw) (T.box i j).1
      rw [hw0]; grind only
  rw [mean_smul] at hle
  have hsub : mean μ (fun j => (1 - price μ w j) * W i j) =
      degree μ W i - mean μ (fun j => price μ w j * W i j) := by
    have : (fun j => (1 - price μ w j) * W i j) = fun j => W i j + (-1) * (price μ w j * W i j) :=
      funext fun _ => by grind only
    rw [this, mean_add, mean_smul]; unfold degree; grind only
  rw [hsub, pr] at hle; unfold degree at *; grind only

/-- Helper: ordering two vertices so the first has `≥` degree. -/
def sortPair {n : Nat} (d : Fin n → R) (a b : Fin n) : Fin n × Fin n :=
  if d b ≤ d a then (a, b) else (b, a)

/-- Canonical 5-kind marking of every positive-weight tight triple `u : PosSupp w`. -/
def mark5 (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R) (u : PosSupp w) :
    Mark (Fin n) :=
  let d := degree μ W
  let D := maxDeg k μ W
  let m := minDeg k μ W
  let a := u.1.1; let b := u.1.2.1; let c := u.1.2.2
  if hasTop k μ W u.1 ∧ hasBot k μ W u.1 then
    if d a = D then
      if d b = m then ⟨.mixed, a, c, b⟩ else ⟨.mixed, a, b, c⟩
    else if d b = D then
      if d a = m then ⟨.mixed, b, c, a⟩ else ⟨.mixed, b, a, c⟩
    else
      if d a = m then ⟨.mixed, c, b, a⟩ else ⟨.mixed, c, a, b⟩
  else if hasTop k μ W u.1 then
    if d a = D then
      let s := sortPair d b c; ⟨.wing, a, s.1, s.2⟩
    else if d b = D then
      let s := sortPair d a c; ⟨.wing, b, s.1, s.2⟩
    else
      let s := sortPair d a b; ⟨.wing, c, s.1, s.2⟩
  else if AnySlot u.1 (Bridge d W D t) then
    if Bridge d W D t a then
      let s := sortPair d b c; ⟨.center, a, s.1, s.2⟩
    else if Bridge d W D t b then
      let s := sortPair d a c; ⟨.center, b, s.1, s.2⟩
    else
      let s := sortPair d a b; ⟨.center, c, s.1, s.2⟩
  else if AllSlots u.1 (fun x => t ≤ d x) then
    ⟨.flat, a, b, c⟩
  else
    ⟨.ordinary, a, b, c⟩

/-- The permutation is literal, including when a vertex is repeated. -/
theorem mark5_perm (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R)
    (u : PosSupp w) : SupportIndexedMarkLawsAndMoments.IsSlotPerm u.val (mark5 k μ W t u) := by
  dsimp only [mark5, sortPair]
  repeat' split
  all_goals simp [SupportIndexedMarkLawsAndMoments.IsSlotPerm]

private theorem mark5_total (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R)
    (u : PosSupp w) (f : Fin n → R) :
    (mark5 k μ W t u).total f = f u.1.1 + f u.1.2.1 + f u.1.2.2 :=
  (mark5_perm k μ W t u).total_eq f

/-- Every `mark5` triple carries positive edge weights on all three pairs of slots. -/
theorem mark5_edges {A : _} (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
    (t : R) (u : PosSupp w) :
    let z := mark5 T.nonempty μ W t u
    0 < W z.i z.j ∧ 0 < W z.j z.l ∧ 0 < W z.l z.i := by
  obtain ⟨e1, e2, e3⟩ := triple_pos_edges T u
  have s1 : 0 < W u.1.2.1 u.1.1 := by rw [T.symm]; exact e1
  have s2 : 0 < W u.1.2.2 u.1.2.1 := by rw [T.symm]; exact e2
  have s3 : 0 < W u.1.1 u.1.2.2 := by rw [T.symm]; exact e3
  dsimp only [mark5, sortPair]
  repeat (first | split | exact ⟨by assumption, by assumption, by assumption⟩)

private theorem mark5_kind (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R)
    (u : PosSupp w) : (mark5 k μ W t u).kind =
      if hasTop k μ W u.1 ∧ hasBot k μ W u.1 then .mixed else
      if hasTop k μ W u.1 then .wing else
      if AnySlot u.1 (Bridge (degree μ W) W (maxDeg k μ W) t) then .center else
      if AllSlots u.1 (fun i => t ≤ degree μ W i) then .flat else .ordinary := by
  dsimp only [mark5]
  repeat' first | rfl | split
  all_goals contradiction

/-- Classification on the leaf's actual support: a bottom-only triple must first be ruled out. -/
theorem mark5_kinds (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R)
    (u : PosSupp w) (botTop : hasBot k μ W u.1 → hasTop k μ W u.1) :
    ((mark5 k μ W t u).kind = .mixed ↔ hasTop k μ W u.1 ∧ hasBot k μ W u.1) ∧
    ((mark5 k μ W t u).kind = .wing ↔ hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1) ∧
    ((mark5 k μ W t u).kind = .center ↔ HalfSupportToBands1To8.Center k μ W t u.1) ∧
    ((mark5 k μ W t u).kind = .flat ↔ HalfSupportToBands1To8.Flat k μ W t u.1) ∧
    ((mark5 k μ W t u).kind = .ordinary ↔
      Neither k μ W u.1 ∧ ¬ AnySlot u.1 (Bridge (degree μ W) W (maxDeg k μ W) t) ∧
        ¬ AllSlots u.1 (fun x => t ≤ degree μ W x)) := by
  rw [mark5_kind]
  unfold HalfSupportToBands1To8.Center HalfSupportToBands1To8.Flat Neither
  grind only

private theorem paidTest_eq_lift {A : _}
    (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
    (f : Fin n → R) :
    (posSuppMoment w).val (fun u => slots u.1 f) = paidTest μ w f := by
  have h1 : paidTest μ w f = mean μ (fun i => price μ w i * f i) :=
    fsum_congr fun _ => by grind only
  rw [h1, marginal_test μ T.pos]
  exact (posSuppIntegral_lift (fun t => (T.face.table t).1) (fun u => slots u f)).2

/-- If a nonnegative function on `PosSupp w` has zero positive-support integral,
it vanishes at every `u : PosSupp w`. -/
theorem posSupp_zero_each {f : PosSupp w → R} (nn : ∀ u, 0 ≤ f u)
    (z : (posSuppMoment w).val f = 0) (u : PosSupp w) : f u = 0 := by
  let g : Triple n → R := fun t => if h : 0 < weightAt w t then f ⟨t, h⟩ else 0
  have gnn (t : Triple n) : 0 ≤ weightAt w t * g t := by
    dsimp only [g]
    split
    · next h => exact mulNN (Std.le_of_lt h) (nn ⟨t, h⟩)
    · grind only
  have h1 : fsum (fun i => fsum (fun j => fsum (fun l => weightAt w (i, j, l) * g (i, j, l)))) = 0 := z
  have s1 := (fsum_eq_zero_iff fun i => fsum_nonneg fun j => fsum_nonneg fun l => gnn (i, j, l)).mp h1 u.1.1
  have s2 := (fsum_eq_zero_iff fun j => fsum_nonneg fun l => gnn (u.1.1, j, l)).mp s1 u.1.2.1
  have s3 := (fsum_eq_zero_iff fun l => gnn (u.1.1, u.1.2.1, l)).mp s2 u.1.2.2
  have hu : 0 < weightAt w (u.1.1, u.1.2.1, u.1.2.2) := u.2
  dsimp only [g] at s3
  simp only [hu, dite_true] at s3
  apply Std.le_antisymm _ (nn u)
  apply Std.not_lt.mp; intro hpos
  exact (Std.ne_of_lt (OrderedRing.mul_pos hu hpos)) s3.symm

/-- Bottom vertices appear ONLY in `.mixed` triples (from `bottomMass_leaf`). -/
theorem no_bottom_outside_mixed {A : _}
    (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
    (leaf : EndToEndBridgeV2.Leaf4Top (faceBotProfile T.nonempty μ one W β w)
      ExtremalPriceCeilingAndBottomLaws.realY0)
    (u : PosSupp w) (hb : hasBot T.nonempty μ W u.1) : hasTop T.nonempty μ W u.1 := by
  let F (z : Triple n) := if ¬hasTop T.nonempty μ W z ∧ hasBot T.nonempty μ W z then (1:R) else 0
  have zero : (posSuppMoment w).val (fun v => F v.val) = 0 :=
    ((posSuppIntegral_lift (fun t => (T.face.table t).1) F).1).trans leaf.2.1.bottomOnly
  have nn (v : PosSupp w) : 0 ≤ F v.val := by dsimp only [F]; split <;> grind only
  have ez := posSupp_zero_each nn zero u
  apply Classical.byContradiction; intro nt
  change (if ¬hasTop T.nonempty μ W u.val ∧ hasBot T.nonempty μ W u.val then (1:R) else 0)=0 at ez
  rw [ite_eq_left ⟨nt,hb⟩] at ez; grind only

end FiniteSupportSetup

section Geometry
variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
variable (T : EqualRowCostFaceKKT μ one W β A₀ w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "pr" => price μ w
local notation "m₀" => minDeg k μ W
local notation "D₀" => maxDeg k μ W
local notation "t₀" => (β-m₀-D₀)
local notation "q₀" => pr (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "X" => faceBotProfile k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top X ExtremalPriceCeilingAndBottomLaws.realY0
abbrev BottomSaturated := ∀ i, dg i=m₀ → pr i=q₀
local notation "Sat" => BottomSaturated T
local notation "Z" => mark5 (w := w) k μ W t₀
local notation "Vμ" => vertMoment T.pos
local notation "ν" => posSuppMoment w

theorem price_ceiling_and_bottom (leaf : Leaf) (sat : Sat) :
    (∀ i, 0 ≤ pr i ∧ pr i ≤ q₀) ∧ (∀ i, dg i=m₀ → pr i=q₀) :=
  ⟨fun i => ⟨(T.face.prices i).1,HalfSupportToBand0.ceiling_of_bottom T leaf sat i⟩,sat⟩

include T in
private theorem actualHalf : density μ W=1/2 := by
  have eq := ExtremalPriceCeilingAndBottomLaws.equalRowCost_value T
  grind only

/-- The same paid bottom average is used both in the graph tests and in the minimizing probes. -/
def observations (h : Fin n) : Observables (Fin n) R :=
  ⟨dg, pr, W h, spoke μ W w m₀, Bridge dg W D₀ t₀⟩

def sample : Sample (PosSupp w) (Fin n) R := ⟨ν, Z⟩

private theorem botMassPos (leaf : Leaf) : 0 < bottomMass μ W w m₀ := by
  obtain ⟨e,pos⟩ := bottomMass_leaf T leaf
  exact e ▸ pos

private theorem mean_swap_weights {f : Fin n → Fin n → R} (a b : Fin n → R) :
    mean a (fun i => mean b (f i)) = mean b (fun j => mean a (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (a i) (fun j => b j * f i j)).symm),fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem spoke_degree (leaf : Leaf) : mean μ (spoke μ W w m₀) = m₀ := by
  let bm := bottomMass μ W w m₀
  have bp := botMassPos T leaf
  let onB := HalfSupportToBands1To8.onBottom dg m₀
  have sw : mean μ (fun i => paidTest μ w (onB (W i))) =
      paidTest μ w (fun j => mean μ (fun i => onB (W i) j)) := mean_swap_weights _ _
  have inn (j) : mean μ (fun i => onB (W i) j) = m₀ * onB (fun _ => 1) j := by
    by_cases hj : dg j=m₀
    · have eq : (fun i => onB (W i) j) = W j :=
        funext fun i => by simp only [onB, HalfSupportToBands1To8.onBottom,hj,ite_true]; exact T.symm i j
      rw [eq]; simp only [onB,HalfSupportToBands1To8.onBottom,hj,ite_true,Semiring.mul_one]; exact hj
    · simp only [onB,HalfSupportToBands1To8.onBottom,hj,ite_false,mean_const one,Semiring.mul_zero]
  rw [funext inn] at sw
  change _ = mean _ (fun j => m₀ * onB (fun _ => 1) j) at sw
  rw [mean_smul] at sw
  change mean μ (fun i => bm⁻¹ * paidTest μ w (onB (W i))) = _
  rw [mean_smul,sw]
  change bm⁻¹ * (m₀ * bm) = m₀
  have can := Field.inv_mul_cancel (a := bm) (Ne.symm (Std.ne_of_lt bp)); grind only

private theorem spoke_filling (leaf : Leaf) (i : Fin n) :
    (pr i < 1-q₀ → spoke μ W w m₀ i=1) ∧ (1-q₀ < pr i → spoke μ W w m₀ i=0) := by
  let l := botAnchor k μ W
  have fill := fun j => leaf.1.star.filling j trivial
  have f (j : Fin n) (dj : dg j=m₀) :=
    bottomClass_filling T (l := l) (i := j) fill dj i
  have bp := botMassPos T leaf
  have low (v : pr i < 1-q₀) :
      HalfSupportToBands1To8.onBottom dg m₀ (W i) =
        HalfSupportToBands1To8.onBottom dg m₀ (fun _ => 1) := by
    funext j; by_cases e : dg j=m₀
    · simp only [HalfSupportToBands1To8.onBottom,e,ite_true]; exact (T.symm i j).trans ((f j e).1 v)
    · simp only [HalfSupportToBands1To8.onBottom,e,ite_false]
  have high (v : 1-q₀ < pr i) :
      HalfSupportToBands1To8.onBottom dg m₀ (W i) = fun _ => 0 := by
    funext j; by_cases e : dg j=m₀
    · simp only [HalfSupportToBands1To8.onBottom,e,ite_true]; exact (T.symm i j).trans ((f j e).2 v)
    · simp only [HalfSupportToBands1To8.onBottom,e,ite_false]
  constructor
  · intro h; unfold spoke; rw [low h]; exact Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt bp))
  · intro h; unfold spoke; rw [high h]
    have z : paidTest μ w (fun _ => 0)=0 := by
      unfold paidTest mean; simp only [Semiring.mul_zero,fsum_const]
    rw [z,Semiring.mul_zero]

private theorem interior (leaf : Leaf) : (S).Interior := by
  obtain ⟨_,d,t,m,_,_,q,_,_⟩ := faceState_coords k μ one W β w
  have fill := fun j => (leaf.1.star.filling j trivial).1
  have hb : β<3/2 := Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  have dm := (faceKKT_minDeg_lt_half_lt_maxDeg k T.pos one T.box T.face T.mass_pos T.density_ge hb).1
  exact ⟨q ▸ bottom_half T (argMin_le k dg) (by change m₀<1; grind only) fill,
    q ▸ ExtremalPriceCeilingAndBottomLaws.price_lt_one T _,by rw [m,t]; exact leaf.2.1.interior.1,
    by rw [t,d]; exact leaf.2.1.interior.2⟩

theorem finiteGraphRows (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀) :
    GraphRows S (observations T h) Vμ := by
  obtain ⟨yb,d,t,m,s,c,q,_,_⟩ := faceState_coords k μ one W β w
  have bp := botMassPos T leaf
  have opp := (HalfSupportToBands1To8.selected T leaf).opposite leaf.2.1.interior
    leaf.2.1.topOnly leaf.2.1.bottomOnly
  have opp' : 1 ≤ D₀+t₀ := by change 0<D₀+t₀-1 at opp; grind only
  have feas : FeasibleStep n μ β W := ⟨T.symm,T.box,T.cap⟩
  have vtx : VertexLaws S (observations T h) := by
    refine ⟨interior T leaf,?_,?_,T.box h,fun i => ⟨spoke_nonneg T bp i,spoke_le_one T bp i⟩,?_,?_⟩
    · intro i; rw [m,d]; exact ⟨argMin_le k dg i,le_argMax k dg i⟩
    · rw [q]; exact (price_ceiling_and_bottom T leaf sat).1
    · intro i hi; rw [t] at hi; exact highMiss_at_any_maxDeg k T.pos one feas hd opp' i hi
    · intro i eq hit; rw [t] at eq; exact ⟨eq,h,hd,hit⟩
  refine ⟨vtx,mean_const one 1,actualHalf T,?_,?_,?_,?_,?_,?_,spoke_filling T leaf⟩
  · rw [s]; exact T.face.balance
  · rw [yb,s]; exact T.face.paid
  · rw [d]; exact hd
  · rw [d,c,← hd]; exact paidRow T h
  · rw [m]; exact spoke_degree T leaf
  · rw [m,c]; exact (show mean μ (fun i => pr i*spoke μ W w m₀ i)=paidTest μ w _ from
      fsum_congr fun _ => by grind only).trans (spoke_paid T bp)

private theorem mark5_placement (leaf : Leaf) (u : PosSupp w) :
    let z := Z u
    (z.kind=.mixed → dg z.i=D₀ ∧ dg z.l=m₀) ∧
    (z.kind=.wing → dg z.i=D₀ ∧ dg z.l≤dg z.j) ∧
    (z.kind=.center → Bridge dg W D₀ t₀ z.i ∧ dg z.l≤dg z.j) := by
  have md : m₀<D₀ := Std.lt_trans leaf.2.1.interior.1 leaf.2.1.interior.2
  dsimp only [mark5, sortPair]
  repeat' split
  all_goals dsimp only
  all_goals grind only [hasTop,hasBot,AnySlot]

private theorem perm_all {z : Mark (Fin n)} {u : Triple n}
    (e : SupportIndexedMarkLawsAndMoments.IsSlotPerm u z) (P : Fin n → Prop) :
    AllSlots u P ↔ P z.i ∧ P z.j ∧ P z.l := by
  unfold SupportIndexedMarkLawsAndMoments.IsSlotPerm at e
  unfold AllSlots; grind only

private theorem not_top_slots (u : PosSupp w) (nt : ¬hasTop k μ W u.val) :
    dg (Z u).i<D₀ ∧ dg (Z u).j<D₀ ∧ dg (Z u).l<D₀ := by
  apply (perm_all (mark5_perm k μ W t₀ u) (fun i => dg i<D₀)).mp
  have ub (i : Fin n) : dg i≤D₀ := le_argMax k dg i
  have := ub u.val.1; have := ub u.val.2.1; have := ub u.val.2.2
  unfold AllSlots hasTop at *; grind only

theorem finiteMarkLaws (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀) (u : PosSupp w) :
    MarkLaws S (observations T h) (Z u) := by
  let z := Z u
  obtain ⟨y,d,t,m,_,_,q,_,_⟩ := faceState_coords k μ one W β w
  have score : z.total dg=β := (mark5_perm k μ W t₀ u).total_eq dg |>.trans (posSupp_tight T.face u).2
  obtain ⟨eij,ejl,eli⟩ := mark5_edges T t₀ u
  have cap {a b : Fin n} (ab : 0<W a b) : PairCap S (observations T h) a b :=
    SupportIndexedMarkLawsAndMoments.unconditional_pairCap T.symm T.box T.cap y rfl rfl (hd.trans d.symm) ab
  refine ⟨score.trans y.symm,⟨cap eij,cap ((T.symm ..) ▸ eli),cap ejl⟩,?_⟩
  obtain ⟨zm,zw,zc⟩ := mark5_placement T leaf u
  obtain ⟨_,_,ck,fk,ok⟩ := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
  change z.total dg=β at score
  dsimp only [Mark.total] at score
  cases e : (Z u).kind with
  | mixed =>
    obtain ⟨di,dl⟩ := zm e
    change dg z.i=(S).D ∧ Bridge dg W D₀ t₀ z.j ∧ pr z.l=(S).q
    refine ⟨di.trans d.symm,⟨?_,z.i,di,eij⟩,(sat _ dl).trans q.symm⟩
    change dg z.i=D₀ at di; change dg z.l=m₀ at dl; grind only
  | wing =>
    obtain ⟨di,ord⟩ := zw e
    change dg z.j+dg z.l=(S).m+(S).t ∧ dg z.l≤dg z.j ∧ dg z.j≤(S).t
    have lo : m₀≤dg z.l := argMin_le k dg z.l
    rw [m,t]; change dg z.i=D₀ at di; grind only
  | center =>
    obtain ⟨br,ord⟩ := zc e
    have nt := not_top_slots T u (ck.mp e).1.1
    change dg z.i=(S).t ∧ dg z.j+dg z.l=(S).m+(S).D ∧ dg z.l≤dg z.j ∧ dg z.j<(S).D
    have di : dg z.i=t₀ := br.1
    rw [m,d,t]; exact ⟨di,by grind only,ord,nt.2.1⟩
  | ordinary =>
    rw [d]; exact not_top_slots T u (ok.mp e).1.1
  | flat =>
    have ⟨_,nb,high⟩ := fk.mp e
    have lows := (perm_all (mark5_perm k μ W t₀ u) _).mp high
    have none : AllSlots u.val (fun i => ¬ Bridge dg W D₀ t₀ i) := by unfold AnySlot at nb; unfold AllSlots; grind only
    rw [t]; exact ⟨lows,(perm_all (mark5_perm k μ W t₀ u) _).mp none⟩

theorem finiteMarking (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀) :
    Marking S (observations T h) Vμ (sample T) := by
  let fm (z : Triple n) := if hasTop k μ W z ∧ hasBot k μ W z then (1:R) else 0
  let fw (z : Triple n) := if ¬hasTop k μ W z ∧ ¬hasBot k μ W z then (1:R) else 0
  have eqs (u : PosSupp w) : (Z u).kind.b = fm u.val ∧ (Z u).kind.w = fw u.val := by
    have bt := no_bottom_outside_mixed T leaf u
    rw [mark5_kind]
    dsimp only [fm,fw]
    repeat' split
    all_goals first | exact ⟨rfl,rfl⟩ | grind only
  refine ⟨finiteMarkLaws T leaf sat hd,?_,SupportIndexedMarkLawsAndMoments.posSuppIntegral_one T.face,?_,?_⟩
  · intro f
    change (ν).val (fun u => (Z u).total f) = mean μ (fun i => pr i*f i)
    rw [show (fun u => (Z u).total f) = (fun u => slots u.val f) from funext fun u => mark5_total ..,
      paidTest_eq_lift T]
    exact fsum_congr fun _ => by grind only
  · change (ν).val (fun u => (Z u).kind.b) = massU k μ W w
    rw [funext fun u => (eqs u).1]
    exact (posSuppIntegral_lift (fun z => (T.face.table z).1) fm).1
  · change (ν).val (fun u => (Z u).kind.w) = massW k μ W w
    rw [funext fun u => (eqs u).2]
    exact (posSuppIntegral_lift (fun z => (T.face.table z).1) fw).1

theorem finiteGraphonTests (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀) :
    let o := observations T h
    let a := sample T
    GraphonTests S o a.mark (Vμ).asTests (ν).asTests a.n a.φ (a.PQ dg) (a.Pn dg)
      ((Vμ).val fun i => pr i*(o.v S i*o.r S i)) :=
  graphonTestsOfMoments (finiteGraphRows T leaf sat hd) (finiteMarking T leaf sat hd)

theorem finitePaidMarginal (h : Fin n) : PaidMarginal (observations T h) Z (Vμ).asTests (ν).asTests := by
  intro f v hv
  change (ν).val (fun u => (Z u).total f)=v
  rw [show (fun u => (Z u).total f) = (fun u => slots u.val f) from funext fun u => mark5_total ..,
    paidTest_eq_lift T]
  exact (show paidTest μ w f=mean μ (fun i => pr i*f i) from fsum_congr fun _ => by grind only).trans hv

theorem finitePairPrices (h : Fin n) : PairPrices (observations T h) Z := by
  intro u
  have ⟨e1,e2,e3⟩ := mark5_edges T t₀ u
  exact ⟨T.face.signs.occupied _ _ e1,T.face.signs.occupied _ _ ((T.symm ..) ▸ e3),
    T.face.signs.occupied _ _ e2⟩

def bottomLevel (i : Fin n) : Bool := decide (dg i=m₀)

theorem finiteBottomRoles (leaf : Leaf) : bottomRoles Z (bottomLevel T) := by
  intro u
  let z := Z u
  have bt := no_bottom_outside_mixed T leaf u
  have mk := (mark5_kinds k μ W t₀ u bt).1
  have md : m₀<D₀ := Std.lt_trans leaf.2.1.interior.1 leaf.2.1.interior.2
  by_cases mx : z.kind=.mixed
  · have ⟨di,dl⟩ := (mark5_placement T leaf u).1 mx
    have sc := (mark5_perm k μ W t₀ u).total_eq dg |>.trans (posSupp_tight T.face u).2
    change dg z.i+dg z.j+dg z.l=β at sc
    change dg z.i=D₀ at di; change dg z.l=m₀ at dl
    have mt : m₀<t₀ := leaf.2.1.interior.1
    change decide (dg z.i=m₀)=false ∧ decide (dg z.j=m₀)=false ∧ (decide (dg z.l=m₀)=true ↔ z.kind=.mixed)
    simp only [decide_eq_false_iff_not,decide_eq_true_eq]; grind only
  · have nb : ¬hasBot k μ W u.val := fun h => mx (mk.mpr ⟨bt h,h⟩)
    have ns : AllSlots u.val (fun i => dg i≠m₀) := by unfold hasBot at nb; unfold AllSlots; grind only
    have rem := (perm_all (mark5_perm k μ W t₀ u) _).mp ns
    change (dg z.i≠m₀ ∧ dg z.j≠m₀ ∧ dg z.l≠m₀) at rem
    change decide (dg z.i=m₀)=false ∧ decide (dg z.j=m₀)=false ∧ (decide (dg z.l=m₀)=true ↔ z.kind=.mixed)
    simp only [decide_eq_false_iff_not,decide_eq_true_eq]; grind only

theorem mixedBridgeCheap (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀)
    (u : PosSupp w) (mx : (Z u).kind=.mixed) :
    dg (Z u).j=(S).t ∧ pr (Z u).j≤(S).A := by
  have s := (finiteMarkLaws T leaf sat hd u).support
  rw [mx] at s
  have prl : pr (Z u).l=(S).q := s.2.2
  have prj := (finitePairPrices T h u).2.2
  change pr (Z u).j+pr (Z u).l≤1 at prj
  have t := (faceState_coords k μ one W β w).2.2.1
  exact ⟨s.2.1.1.trans t.symm,by dsimp only [State.A]; grind only⟩

theorem finiteTopCheap (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀)
    (cheapFlag : Bool) (guard : cheapFlag=true → (S).Q<(S).α+(S).b) :
    TopCheap S (observations T h) Z cheapFlag := by
  intro u ru
  rcases ru with mx | ⟨ch,wing⟩
  · have s := (finiteMarkLaws T leaf sat hd u).support
    rw [mx] at s
    have prl : pr (Z u).l=(S).q := s.2.2
    have pi := (finitePairPrices T h u).2.1
    change pr (Z u).i+pr (Z u).l≤1 at pi
    change pr (Z u).i≤1-(S).q; grind only
  · exact HalfSupportToBand0.cheap_on_top T leaf sat (guard ch) ((mark5_placement T leaf u).2.1 wing).1

open MarkedBranch.Remaining

def lowValue (h : Fin n) := (Vμ).val (lowDensity S (observations T h))

theorem finiteRawSection (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀) :
    RawSection S (observations T h) Z (Vμ).asTests (lowValue T h) :=
  ⟨rfl,⟨_,rfl⟩,mixedBridgeCheap T leaf sat hd⟩

theorem finiteMomentSection (h : Fin n) :
    MomentSection S (observations T h) (Vμ).asTests (lowValue T h) := ⟨rfl,⟨_,rfl⟩⟩

theorem finiteMissSection (h : Fin n) :
    MissSection S (observations T h) (Vμ).asTests (lowValue T h) := ⟨rfl,⟨_,rfl⟩⟩

theorem finitePairExcess (h : Fin n) :
    ∃ eq ec, PairExcessTests S (observations T h) Z (ν).asTests eq ec :=
  ⟨_,_,rfl,rfl⟩

theorem finiteLeastTests (h : Fin n) :
    ∃ xc xu, LeastTests S (observations T h) Z (ν).asTests xc xu :=
  ⟨_,_,rfl,rfl⟩

/-- Ordinary, not paid, bridge-contact mass and the ordinary mass of blind tops. -/
def bridgeMass (h : Fin n) := (Vμ).val (masked (Bridge dg W D₀ t₀) (W h))
def blindMass := (Vμ).val (indicator (fun h => dg h=D₀ ∧ bridgeMass T h=0))

theorem noContact_iff (h : Fin n) : bridgeMass T h=0 ↔
    ∀ j, Bridge dg W D₀ t₀ j → W h j=0 := by
  constructor
  · intro hm j bj
    have nn (i : Fin n) : 0≤masked (Bridge dg W D₀ t₀) (W h) i := by
      unfold masked; split <;> first | exact (T.box h i).1 | exact Std.le_refl _
    have e := zero_each_pos T.pos nn hm j
    simpa only [masked,bj,ite_true] using e
  · intro eq
    have f : masked (Bridge dg W D₀ t₀) (W h) = fun _ => 0 := by
      funext i; unfold masked; split
      · next bi => exact eq i bi
      · rfl
    change mean μ _=0; rw [f,mean_const one]

private theorem indNN (P : Fin n → Prop) (i : Fin n) : (0:R)≤indicator P i := by
  dsimp only [indicator,masked]; split <;> grind only

theorem zeroBlind_neighbors (zero : blindMass T=0) {h : Fin n} (hd : dg h=D₀) :
    ∃ j, Bridge dg W D₀ t₀ j ∧ 0<W h j := by
  apply byContradiction; intro no
  have z : bridgeMass T h=0 := (noContact_iff T h).mpr (fun j bj =>
    Std.le_antisymm (Std.not_lt.mp (fun pos => no ⟨j,bj,pos⟩)) (T.box h j).1)
  have e := zero_each_pos T.pos (indNN (fun i => dg i=D₀ ∧ bridgeMass T i=0)) zero h
  simp only [indicator,masked,hd,z,and_self,ite_true] at e
  grind only

theorem positiveBlind_witness (posB : 0<blindMass T) :
    ∃ h, dg h=D₀ ∧ ∀ j, Bridge dg W D₀ t₀ j → W h j=0 := by
  apply byContradiction; intro no
  have empty (h : Fin n) : ¬(dg h=D₀ ∧ bridgeMass T h=0) :=
    fun ⟨hd,hz⟩ => no ⟨h,hd,(noContact_iff T h).mp hz⟩
  have f : (indicator (F := R) (fun h => dg h=D₀ ∧ bridgeMass T h=0)) = fun _ => 0 := by
    funext h; simp only [indicator,masked,empty h,ite_false]
  change 0<mean μ _ at posB; rw [f,mean_const one] at posB; exact Std.lt_irrefl posB

theorem finiteBlindBridge (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀)
    (blind : bridgeMass T h=0) : BlindBridge S (observations T h) Z := by
  intro u mx
  have e := (finiteMarkLaws T leaf sat hd u).support
  rw [mx] at e
  exact ⟨(mixedBridgeCheap T leaf sat hd u mx).1,(mixedBridgeCheap T leaf sat hd u mx).2,
    (noContact_iff T h).mp blind _ e.2.1⟩

def centerMass := roleMass w (HalfSupportToBands1To8.Center k μ W t₀)
def flatMass := roleMass w (HalfSupportToBands1To8.Flat k μ W t₀)

theorem finiteRoleMasses (leaf : Leaf) : (sample T).n=centerMass T ∧ (sample T).φ=flatMass T := by
  have f (u : PosSupp w) := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
  have pe (u : PosSupp w) : (Z u).kind.n=flag (HalfSupportToBands1To8.Center k μ W t₀ u.val) ∧
      (Z u).kind.φ=flag (HalfSupportToBands1To8.Flat k μ W t₀ u.val) := by
    rw [← (f u).2.2.1,← (f u).2.2.2.1]
    cases (Z u).kind <;> simp only [Kind.n,Kind.φ,flag,reduceCtorEq,ite_true,ite_false,and_self]
  exact ⟨congrArg (ν).val (funext fun u => (pe u).1),congrArg (ν).val (funext fun u => (pe u).2)⟩

theorem once_no_centers (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (cheapSide : (S).Q<(S).α+(S).b) (once : (S).A*((S).D+(S).m)<2*floorH S) : centerMass T=0 := by
  let h := topAnchor k μ W
  have hd : dg h=D₀ := rfl
  rw [← (finiteRoleMasses T leaf).1]
  apply once_means_no_centers (finiteGraphonTests T leaf sat hd) once
  intro u ce
  have ⟨br,_⟩ := (mark5_placement T leaf u).2.2 ce
  have nb := ((mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.2.1.mp ce).1.2
  have no : AllSlots u.val (fun i => dg i≠m₀) := by unfold hasBot at nb; unfold AllSlots; grind only
  have all := (perm_all (mark5_perm k μ W t₀ u) _).mp no
  have lo (i : Fin n) (e : dg i≠m₀) : m₀<dg i := by have mn : m₀≤dg i := argMin_le k dg i; grind only
  have occ := mark5_edges T t₀ u
  exact ⟨HalfSupportToBand0.bridge_neighbor_floor T leaf q sat cheapSide br (lo _ all.2.1) occ.1,
    HalfSupportToBand0.bridge_neighbor_floor T leaf q sat cheapSide br (lo _ all.2.2) ((T.symm ..) ▸ occ.2.2)⟩

theorem physicalOnceFlat (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    {j : Fin n} (br : Bridge dg W D₀ t₀ j) {r : MainRole}
    (guard : StrictRole S (blindMass T) (centerMass T) r) : OnceFlat k μ W w t₀ j (r==.once) := by
  intro yes
  have er : r=.once := by simpa only [beq_iff_eq] using yes
  subst r
  have eq := faceState_coords k μ one W β w
  have strict := guard.2.2.2
  rw [eq.2.1,eq.2.2.2.1] at strict
  apply onceFlat_of_neighbor_floor T br.1 (by grind only) (Std.le_of_lt (interior T leaf).signs.1) strict
    (fun _ ex hit => HalfSupportToBand0.bridge_neighbor_floor T leaf q sat guard.1 br ex hit) rfl

private theorem physical_noCenter (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) {r : MainRole}
    (fr : fork r=true) (guard : StrictRole S (blindMass T) (centerMass T) r) (ne : r≠.center) :
    centerMass T=0 := by
  cases r <;> first | contradiction | exact guard.2.2.2.2 |
    exact once_no_centers T leaf sat q guard.1 guard.2.2.2

private theorem forkBlind {r : MainRole} (fr : fork r=true)
    (guard : StrictRole S (blindMass T) (centerMass T) r) : blindMass T=0 := by
  cases r <;> first | contradiction | exact guard.2.1

open MarkedBranch.Formula

structure ProbePair where
  h : Fin n
  j : Fin n
  hmin : Fin n
  jmin : Fin n
  top : dg h=D₀
  mid : dg j=t₀
  hit : 0<W h j
  topMin : dg hmin=D₀
  bridgeMin : Bridge dg W D₀ t₀ jmin
  sumMin : ∀ a b, dg a=D₀ → dg b=t₀ → 0<W a b → spoke μ W w m₀ h+spoke μ W w m₀ j≤
    spoke μ W w m₀ a+spoke μ W w m₀ b
  leastH : ∀ a, dg a=D₀ → spoke μ W w m₀ hmin≤spoke μ W w m₀ a
  leastJ : ∀ a, Bridge dg W D₀ t₀ a → spoke μ W w m₀ jmin≤spoke μ W w m₀ a
  topBill : 0≤r106 (S).b (spoke μ W w m₀ hmin) (S).α (S).Q (flatMass T)
  booked : ∀ once, OnceFlat k μ W w t₀ j once →
    0≤r101 (S).b (spoke μ W w m₀ h+spoke μ W w m₀ j-1) (S).e (roleMass w (Missed k μ W t₀ once)) ∧
    0≤r121 ((S).m-(S).c) (S).b (S).e (roleMass w (Missed k μ W t₀ once))
      (S).Q (spoke μ W w m₀ hmin) (centerMass T) (spoke μ W w m₀ jmin)

theorem probes_exist (leaf : Leaf) : Nonempty (ProbePair T) := by
  have p := leaf_rows101_106_121 T leaf
  unfold PriorityRows at p
  dsimp only at p
  obtain ⟨_,d,t,m,_,_,_,_,_⟩ := faceState_coords k μ one W β w
  rw [d,t,m] at p
  obtain ⟨h,j,h₀,j₀,hd,jd,edge,td,jb,pairs,tops,bridges,bill,gaps⟩ := p
  exact ⟨⟨h,j,h₀,j₀,hd,jd,edge,td,jb,pairs,tops,bridges,bill,by rw [m]; exact gaps⟩⟩

private theorem outside_pair (a : ProbePair T) {i : Fin n} (outside : dg i≠m₀) :
    W a.h i + W a.j i≤1 := by
  have mn : m₀≤dg i := argMin_le k dg i
  exact (SupportIndexedMarkLawsAndMoments.unconditional_off_bottom_disjoint T.symm T.box T.cap
    (by change D₀+t₀+m₀=β; grind only) a.top a.mid (by grind only) a.hit).2

private def charge (a : ProbePair T) (i : Fin n) :=
  spoke μ W w m₀ i+offGap (bottomLevel T) (W a.h) (W a.j) i

private theorem charge_bounds (leaf : Leaf) (a : ProbePair T) (i : Fin n) :
    0≤spoke μ W w m₀ i ∧ spoke μ W w m₀ i≤charge T a i := by
  refine ⟨spoke_nonneg T (botMassPos T leaf) i,?_⟩
  unfold charge offGap bottomLevel
  by_cases e : dg i=m₀
  · simp only [e,decide_true,ite_true,Semiring.add_zero]; exact Std.le_refl _
  · have := outside_pair T a e; simp only [e,decide_false,Bool.false_eq_true,ite_false]; grind only

include T in
private theorem opposite_vertex (v x y z : Fin n) (xy : 0<W x y) (sc : dg x+dg y+dg z=β)
    (vx : 0<W v x) (vy : 0<W v y) : dg v≤dg z := by
  have t := T.cap (v,x,y) ⟨vx,xy,by rw [T.symm]; exact vy⟩
  change dg v+dg x+dg y≤β at t; grind only

private theorem blind_slots (leaf : Leaf) (sat : Sat) {h : Fin n} (hd : dg h=D₀)
    (blind : bridgeMass T h=0) (u : PosSupp w) :
    (Z u).total (W h)≤(if (Z u).kind=.wing then 2 else 1) := by
  let z := Z u
  have gr := finiteGraphRows T leaf sat hd
  have ij := (mark5_edges T t₀ u).1
  have jl := (mark5_edges T t₀ u).2.1
  have li := (mark5_edges T t₀ u).2.2
  have sum : dg z.i+dg z.j+dg z.l=β :=
    ((mark5_perm k μ W t₀ u).total_eq dg).trans (posSupp_tight T.face u).2
  have zz (i : Fin n) (di : dg i=D₀) : W h i=0 := by
    apply gr.vertex.highMiss i
    change (S).t<dg i
    rw [(faceState_coords k μ one W β w).2.2.1,di]; exact leaf.2.1.interior.2
  have bi := T.box h z.i; have bj := T.box h z.j; have bl := T.box h z.l
  change W h z.i+W h z.j+W h z.l≤_
  by_cases mx : (Z u).kind=.mixed
  · have wi := zz _ ((mark5_placement T leaf u).1 mx).1
    have wj := (finiteBlindBridge T leaf sat hd blind u mx).2.2
    change W h z.j=0 at wj
    simp only [mx,reduceCtorEq,ite_false]; grind only
  by_cases wg : (Z u).kind=.wing
  · have wi := zz _ ((mark5_placement T leaf u).2.1 wg).1
    rw [ite_eq_left wg]; grind only
  rw [ite_eq_right wg]
  have nt : ¬hasTop k μ W u.val := by
    intro ht
    have ks := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
    by_cases bot : hasBot k μ W u.val
    · exact mx (ks.1.mpr ⟨ht,bot⟩)
    · exact wg (ks.2.1.mpr ⟨ht,bot⟩)
  have ⟨ni,nj,nl⟩ := not_top_slots T u nt
  have ij0 : 0<W h z.i → 0<W h z.j → False := fun x y =>
    (Std.not_le.mpr nl) (Std.le_trans (Std.le_of_eq hd.symm) (opposite_vertex T h z.i z.j z.l ij sum x y))
  have jl0 : 0<W h z.j → 0<W h z.l → False := fun x y =>
    (Std.not_le.mpr ni) (Std.le_trans (Std.le_of_eq hd.symm) (opposite_vertex T h z.j z.l z.i jl (by grind only) x y))
  have li0 : 0<W h z.l → 0<W h z.i → False := fun x y =>
    (Std.not_le.mpr nj) (Std.le_trans (Std.le_of_eq hd.symm) (opposite_vertex T h z.l z.i z.j li (by grind only) x y))
  grind only

/-- The measured branch is unique; positive blind mass pays the additional nofork guard. -/
theorem finiteMeasuredDispatch (leaf : Leaf) (sat : Sat) :
    ∃ o r, StrictOrder S o ∧ StrictRole S (blindMass T) (centerMass T) r ∧
      (∀ o' r', StrictOrder S o' → StrictRole S (blindMass T) (centerMass T) r' → o'=o ∧ r'=r) ∧
      (r=.noforkcheap → (S).α≤(S).Q) ∧ (o=.high → flatMass T=0) := by
  let h₀ := topAnchor k μ W
  have g := finiteGraphonTests T leaf sat (h := h₀) rfl
  have de := (faceState_coords k μ one W β w).2.1
  have hh (h : Fin n) : JBlind S (observations T h₀) (bridgeMass T) h ↔ dg h=D₀ ∧ bridgeMass T h=0 := by
    unfold JBlind; rw [de]; rfl
  have hb : (Vμ).asTests.has (indicator (JBlind S (observations T h₀) (bridgeMass T))) (blindMass T) := by
    apply congrArg (Vμ).val; funext h
    simp only [indicator,masked,hh]
  have row (h : Fin n) (blind : JBlind S (observations T h₀) (bridgeMass T) h) :
      (ν).asTests.has (fun u => (Z u).total (W h)) ((S).D-(S).c) := by
    apply finitePaidMarginal T h
    rw [de,(faceState_coords k μ one W β w).2.2.2.2.2.1,← ((hh h).mp blind).1]
    exact paidRow T h
  have d := measured_dispatch g W (Bridge dg W D₀ t₀) (bridgeMass T) (fun _ => rfl) hb row
    (fun h z => blind_slots T leaf sat ((hh h).mp z).1 ((hh h).mp z).2)
  rwa [(finiteRoleMasses T leaf).1,(finiteRoleMasses T leaf).2] at d

/-- Every occupied top/bridge pair overlaps the bottom level, since its degrees sum
to more than one while its two rows are disjoint at every exterior vertex. -/
theorem physical_bridge_cheap (leaf : Leaf) (sat : Sat) {j : Fin n} (br : Bridge dg W D₀ t₀ j) :
    pr j≤(S).A := by
  obtain ⟨mid,h,top,edge⟩ := br
  have opp := (HalfSupportToBands1To8.selected T leaf).opposite leaf.2.1.interior
    leaf.2.1.topOnly leaf.2.1.bottomOnly
  have ov : 1<D₀+t₀ := by change 0<D₀+t₀-1 at opp; grind only
  apply Std.not_lt.mp; intro bad
  have exp : 1-q₀<pr j := bad
  have cap (i : Fin n) : W h i+W j i≤1 := by
    by_cases bot : dg i=m₀
    · have off : W j i=0 := by
        apply Std.le_antisymm _ (T.box j i).1; apply Std.not_lt.mp; intro yes
        have px := T.face.signs.occupied j i yes; rw [sat i bot] at px; grind only
      rw [off,Semiring.add_zero]; exact (T.box h i).2
    · have mn : m₀≤dg i := argMin_le k dg i
      exact (SupportIndexedMarkLawsAndMoments.unconditional_off_bottom_disjoint
        T.symm T.box T.cap (show D₀+t₀+m₀=β by grind only) top mid (i:=i) (by grind only) edge).2
  have m := mean_mono T.pos cap
  rw [mean_add,mean_const one] at m
  change dg h+dg j≤1 at m; grind only

private theorem missed_hole (leaf : Leaf) (sat : Sat) (a : ProbePair T) {once : Bool}
    (exc : OnceFlat k μ W w t₀ a.j once) (u : PosSupp w) (miss : Missed k μ W t₀ once u.val) :
    AnySlot u.val (fun i => exteriorGap μ W m₀ a.h a.j i=1) := by
  obtain ⟨ne,nb,rr⟩ := miss
  let x := u.val.1; let y := u.val.2.1; let z := u.val.2.2
  obtain ⟨⟨xy,yz,zx⟩,s⟩ := posSupp_tight T.face u
  change dg x+dg y+dg z=β at s
  have N : dg x≠D₀ ∧ dg y≠D₀ ∧ dg z≠D₀ := by have := ne.1; unfold hasTop at this; grind only
  have B : dg x≠m₀ ∧ dg y≠m₀ ∧ dg z≠m₀ := by have := ne.2; unfold hasBot at this; grind only
  have J : ¬Bridge dg W D₀ t₀ x ∧ ¬Bridge dg W D₀ t₀ y ∧ ¬Bridge dg W D₀ t₀ z := by
    unfold AnySlot at nb; grind only
  have ht := a.top; have jt := a.mid
  have topcap (i : Fin n) (bh : ¬Bridge dg W D₀ t₀ i) (hit : 0<W a.h i) : dg i<t₀ := by
    apply Std.not_le.mp; intro le
    have eq : dg i=t₀ := by
      apply Std.le_antisymm _ le; apply Std.not_lt.mp; intro gt
      have kill := (finiteGraphRows T leaf sat ht).vertex.highMiss i
        (by rw [(faceState_coords k μ one W β w).2.2.1]; exact gt)
      exact (Std.ne_of_lt hit) kill.symm
    exact bh ⟨eq,a.h,ht,hit⟩
  have noThree : ¬(0<W a.j x ∧ 0<W a.j y ∧ 0<W a.j z) := by
    intro ⟨ex,ey,ez⟩
    have xle := opposite_vertex T a.j y z x yz (by grind only) ey ez
    have yle := opposite_vertex T a.j z x y zx (by grind only) ez ex
    have zle := opposite_vertex T a.j x y z xy s ex ey
    have all : AllSlots u.val (fun i => t₀≤dg i) := by change t₀≤dg x ∧ t₀≤dg y ∧ t₀≤dg z; grind only
    exact rr.elim (fun yes => exc yes u ⟨ne,nb,all⟩ ⟨ex,ey,ez⟩) (fun no => no all)
  have cx := topcap x J.1; have cy := topcap y J.2.1; have cz := topcap z J.2.2
  have hx := opposite_vertex T a.h y z x yz (by grind only)
  have hy := opposite_vertex T a.h z x y zx (by grind only)
  have hz := opposite_vertex T a.h x y z xy s
  have jx := opposite_vertex T a.j y z x yz (by grind only)
  have jy := opposite_vertex T a.j z x y zx (by grind only)
  have jz := opposite_vertex T a.j x y z xy s
  have le (i : Fin n) : dg i≤D₀ := le_argMax k dg i
  have lx := le x; have ly := le y; have lz := le z
  have cover (i : Fin n) (out : dg i≠m₀) (nz : exteriorGap μ W m₀ a.h a.j i≠1) :
      0<W a.h i ∨ 0<W a.j i := by
    have bh := (T.box a.h i).1; have bj := (T.box a.j i).1
    simp only [exteriorGap,out,ite_false] at nz; grind only
  apply byContradiction; intro none
  have ex := cover x B.1 (fun eq => none (.inl eq))
  have ey := cover y B.2.1 (fun eq => none (.inr (.inl eq)))
  have ez := cover z B.2.2 (fun eq => none (.inr (.inr eq)))
  grind only

private def threeRates (x y z : R) : R×R×R :=
  if x≤y then if y≤z then (x,y,z) else if x≤z then (x,z,y) else (z,x,y)
  else if x≤z then (y,x,z) else if y≤z then (y,z,x) else (z,y,x)

private theorem threeRates_spec (x y z : R) :
    let b := threeRates x y z
    b.1≤b.2.1 ∧ b.2.1≤b.2.2 ∧
      (b=(x,y,z) ∨ b=(x,z,y) ∨ b=(y,x,z) ∨ b=(y,z,x) ∨ b=(z,x,y) ∨ b=(z,y,x)) := by
  by_cases xy : x≤y <;> by_cases yz : y≤z <;> by_cases xz : x≤z <;> simp [threeRates, *] <;> grind only

/-- Every truly missed marked triangle has an uncovered slot. Multiplying its least rate
by the exterior gap and integrating charges it to the occupied pair's deficit `K`. -/
theorem finiteReciprocalSection (leaf : Leaf) (sat : Sat) (a : ProbePair T) {once : Bool}
    (exc : OnceFlat k μ W w t₀ a.j once) :
    ∃ r s t mean u v, ReciprocalSection S (observations T a.h) Z (ν).asTests once r s t mean u v := by
  let o := observations T a.h
  let f := o.r S
  let sort (u : PosSupp w) := threeRates (f (Z u).i) (f (Z u).j) (f (Z u).l)
  let G := exteriorGap μ W m₀ a.h a.j
  let g := (finiteGraphRows T leaf sat a.top).vertex
  have P (i : Fin n) : 0≤f i ∧ pr i*f i≤q₀-pr i := by
    have ix := priceIdentities g.interior.signs.1 (show (S).A+(S).q=1 by dsimp [State.A]; grind only)
      (show (S).A≤(S).q by have := g.interior.half; dsimp [State.A]; grind only)
      (g.price i).1 (g.price i).2
    exact ⟨ix.1,ix.2.2.2.1⟩
  have nn (i : Fin n) : 0≤G i := by
    dsimp only [G,exteriorGap]; split
    · exact Std.le_refl _
    · rename_i e; have := outside_pair T a e; grind only
  have chargeCap : (ν).val (fun u => (Z u).total (fun i => G i*f i))≤K S := by
    have pm := finitePaidMarginal T a.h (fun i => G i*f i) _ rfl
    change (ν).val _=(Vμ).val (fun i => pr i*(G i*f i)) at pm
    rw [pm,← HalfSupportToBand0.deficit_gap T a.top a.mid]
    apply (Vμ).mono; intro i
    by_cases bot : dg i=m₀
    · simp only [G,exteriorGap,bot,ite_true,sat i bot]; grind only
    · have paid := mulR (P i).2 (nn i)
      simp only [G,exteriorGap,bot,ite_false] at paid ⊢; grind only
  have minR (u : PosSupp w) : 0≤(sort u).1 ∧ AllSlots u.val (fun i => (sort u).1≤f i) := by
    rw [perm_all (mark5_perm k μ W t₀ u)]
    have x := (P (Z u).i).1; have y := (P (Z u).j).1; have z := (P (Z u).l).1
    obtain ⟨le,le',perm⟩ := threeRates_spec (f (Z u).i) (f (Z u).j) (f (Z u).l)
    dsimp only [sort]; rcases perm with e|e|e|e|e|e <;> rw [e] at le le' ⊢ <;> dsimp only at * <;> grind only
  refine ⟨fun i => (sort i).1,fun i => (sort i).2.1,fun i => (sort i).2.2,_,_,_,?_,rfl,rfl,rfl,?_⟩
  · intro i
    obtain ⟨le,le',perm⟩ := threeRates_spec (f (Z i).i) (f (Z i).j) (f (Z i).l)
    refine ⟨le,le',?_⟩; dsimp only [sort]; rcases perm with e|e|e|e|e|e <;> rw [e]
    all_goals first | exact .inl ⟨rfl,rfl,rfl⟩ | exact .inr (.inl ⟨rfl,rfl,rfl⟩) |
      exact .inr (.inr (.inl ⟨rfl,rfl,rfl⟩)) | exact .inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))) |
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))) | exact .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩))))
  · apply Std.le_trans _ chargeCap
    apply (ν).mono; intro i
    rw [mark5_total]
    let b := (sort i).1
    have marks := mark5_kinds k μ W t₀ i (no_bottom_outside_mixed T leaf i)
    have pos (x : Fin n) : 0≤G x*f x := mulNN (nn x) (P x).1
    have xx := pos i.val.1; have yy := pos i.val.2.1; have zz := pos i.val.2.2
    have ⟨_,lx,ly,lz⟩ := minR i
    have cover (miss : Missed k μ W t₀ once i.val) : b≤G i.val.1*f i.val.1+
        G i.val.2.1*f i.val.2.1+G i.val.2.2*f i.val.2.2 := by
      rcases missed_hole T leaf sat a exc i miss with e|e|e
      all_goals change G _=1 at e; rw [e,Semiring.one_mul]; dsimp only [b]; grind only
    cases e : (Z i).kind with
    | ordinary =>
      have ⟨ne,nj,up⟩ := marks.2.2.2.2.mp e
      change 1*b≤_; rw [Semiring.one_mul]; exact cover ⟨ne,nj,Or.inr up⟩
    | flat =>
      have ⟨ne,nj,_⟩ := marks.2.2.2.1.mp e
      cases once
      · change 0*b≤_; grind only
      · change 1*b≤_; rw [Semiring.one_mul]; exact cover ⟨ne,nj,Or.inl rfl⟩
    | mixed | wing | center => change 0*b≤_; grind only

/-- In high order a neither triangle pays the entire bridge spoke. If all slots paid less,
each would be covered. A top-covered slot must be strictly below `t` by pair minimality,
but the two other slots are bridge-covered and force it to be at least `t`. -/
private theorem neither_charge_high (leaf : Leaf) (sat : Sat) (a : ProbePair T) (u : PosSupp w)
    (neither : Neither k μ W u.val) (high : β<3*t₀) :
    spoke μ W w m₀ a.j ≤ (Z u).total (charge T a) := by
  let z := Z u
  let C := charge T a
  let f := spoke μ W w m₀
  have g := (finiteGraphRows T leaf sat a.top).vertex
  have td := (faceState_coords k μ one W β w).2.2.1
  have sc := (posSupp_tight T.face u).2
  have scor : dg z.i+dg z.j+dg z.l=β := (mark5_perm k μ W t₀ u).total_eq dg |>.trans sc
  have ⟨ab,bc,ca⟩ := mark5_edges T t₀ u
  have ns : AllSlots u.val (fun i => dg i≠m₀) := by
    have nb := neither.2; unfold hasBot at nb; unfold AllSlots; grind only
  have ⟨na,nb,nc⟩ := (perm_all (mark5_perm k μ W t₀ u) _) |>.mp ns
  have ⟨da,db,dc⟩ := not_top_slots T u neither.1
  have nn (x : Fin n) : 0≤C x := Std.le_trans (charge_bounds T leaf a x).1 (charge_bounds T leaf a x).2
  have v₁ : f a.j≤1 := spoke_le_one T (botMassPos T leaf) _
  have cover (x : Fin n) (out : dg x≠m₀) (low : C x<f a.j) : 0<W a.h x ∨ 0<W a.j x := by
    apply byContradiction; intro no
    have h0 := Std.le_antisymm (Std.not_lt.mp (fun h => no (.inl h))) (T.box a.h x).1
    have j0 := Std.le_antisymm (Std.not_lt.mp (fun h => no (.inr h))) (T.box a.j x).1
    have bound : C x=f x+1 := by
      simp only [C,f,charge,offGap,bottomLevel,out,decide_false,Bool.false_eq_true,ite_false,h0,j0]; grind only
    have fx : 0≤f x := (charge_bounds T leaf a x).1
    grind only
  have below (x : Fin n) (ex : 0<W a.h x) (low : C x<f a.j) : dg x<t₀ := by
    apply Std.not_le.mp; intro ge
    have dx : dg x=t₀ := by
      apply Std.le_antisymm _ ge; apply Std.not_lt.mp; intro gt
      have kill := g.highMiss x (by rw [td]; exact gt)
      change W a.h x=0 at kill; grind only
    have pay := a.sumMin a.h x a.top dx ex
    have fx : f x≤C x := (charge_bounds T leaf a x).2
    change f a.h+f a.j≤f a.h+f x at pay; grind only
  have opH := opposite_vertex T a.h
  have opJ := opposite_vertex T a.j
  have h12 := opH z.i z.j z.l ab scor
  have h23 := opH z.j z.l z.i bc (by grind only)
  have h31 := opH z.l z.i z.j ca (by grind only)
  have j12 := opJ z.i z.j z.l ab scor
  have j23 := opJ z.j z.l z.i bc (by grind only)
  have j31 := opJ z.l z.i z.j ca (by grind only)
  apply Std.not_lt.mp; intro fail
  change C z.i+C z.j+C z.l<f a.j at fail
  have n1 := nn z.i; have n2 := nn z.j; have n3 := nn z.l
  have ca' := cover z.i na (by grind only); have cb' := cover z.j nb (by grind only)
  have cc' := cover z.l nc (by grind only)
  have ba (hx : 0<W a.h z.i) := below z.i hx (by grind only)
  have bb (hx : 0<W a.h z.j) := below z.j hx (by grind only)
  have bd (hx : 0<W a.h z.l) := below z.l hx (by grind only)
  have ht := a.top; have jt := a.mid
  change dg z.i<D₀ at da; change dg z.j<D₀ at db; change dg z.l<D₀ at dc
  grind only

theorem finiteSpokeSlotFloor (leaf : Leaf) (sat : Sat) (a : ProbePair T) {δ : R} (dpos : 0<δ) :
    SpokeSlotFloor S (observations T a.h) Z (ν).asTests (bottomLevel T) (W a.j)
      (spoke μ W w m₀ a.h) (spoke μ W w m₀ a.j) δ := by
  refine ⟨fun _ => True,KKTToSection.moment_nullComplement_true _,?_⟩
  intro u _
  let z := Z u
  let f := spoke μ W w m₀
  let C := charge T a
  have nn (x : Fin n) : 0≤C x := Std.le_trans (charge_bounds T leaf a x).1 (charge_bounds T leaf a x).2
  have fn (x : Fin n) : f x≤C x := (charge_bounds T leaf a x).2
  have n1 := nn z.i; have n2 := nn z.j; have n3 := nn z.l
  have f1 := fn z.i; have f2 := fn z.j
  have ki := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
  have g := (finiteGraphRows T leaf sat a.top).vertex
  obtain ⟨βe,de,te,_,_,_,_,_,_⟩ := faceState_coords k μ one W β w
  have pl := mark5_placement T leaf u
  change (f a.h+f a.j)*z.kind.b+f a.h*z.kind.Q+(if high S then f a.j else 0)*z.kind.w-δ≤C z.i+C z.j+C z.l
  cases e : z.kind with
  | mixed =>
    have top := (pl.1 e).1
    have s := (finiteMarkLaws T leaf sat a.top u).support
    rw [show (Z u).kind=.mixed from e] at s
    have edge := (mark5_edges T t₀ u).1
    have p : f a.h+f a.j≤f z.i+f z.j := a.sumMin _ _ top s.2.1.1 edge
    dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
  | wing =>
    have top := (pl.2.1 e).1
    have target : f a.h≤C z.i := by
      by_cases ji : 0<W z.i a.j
      · have p : f a.h+f a.j≤f z.i+f a.j := a.sumMin _ _ top a.mid ji
        grind only
      · have miss := Std.le_antisymm (Std.not_lt.mp ji) (T.box z.i a.j).1
        have tj : W a.j z.i=0 := (T.symm ..).trans miss
        have th := g.highMiss z.i (by rw [te]; change t₀<dg z.i; rw [top]; exact leaf.2.1.interior.2)
        change W a.h z.i=0 at th
        have out : dg z.i≠m₀ := by
          rw [top]; exact (Std.ne_of_lt (show m₀<D₀ from Std.lt_trans leaf.2.1.interior.1 leaf.2.1.interior.2)).symm
        have eq : C z.i=f z.i+1 := by
          simp only [C,f,charge,offGap,bottomLevel,out,decide_false,Bool.false_eq_true,ite_false,th,tj]; grind only
        have lo : 0≤f z.i := spoke_nonneg T (botMassPos T leaf) _
        have hi : f a.h≤1 := spoke_le_one T (botMassPos T leaf) _
        grind only
    dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
  | center | flat | ordinary =>
    all_goals
      have neither : Neither k μ W u.val := by
        first | exact (ki.2.2.1.mp e).1 | exact (ki.2.2.2.1.mp e).1 | exact (ki.2.2.2.2.mp e).1
      dsimp only [Kind.b,Kind.Q,Kind.w]
      split
      · next h =>
        have hh : (S).β<3*(S).t := of_decide_eq_true h
        rw [βe,te] at hh
        have paid : f a.j≤C z.i+C z.j+C z.l := neither_charge_high T leaf sat a u neither hh
        grind only
      · grind only

private theorem bottomNumerator (leaf : Leaf) (i : Fin n) :
    (Vμ).asTests.has (MarkedToLP.onBottom (bottomLevel T) (fun x => pr x*W i x)) ((S).b*spoke μ W w m₀ i) := by
  have ⟨mb,p⟩ := bottomMass_leaf T leaf
  have bp := botMassPos T leaf
  have eq : mean μ (MarkedToLP.onBottom (bottomLevel T) (fun x => pr x*W i x)) =
      paidTest μ w (HalfSupportToBands1To8.onBottom dg m₀ (W i)) := by
    apply fsum_congr; intro x
    by_cases bot : dg x=m₀ <;>
      simp only [MarkedToLP.onBottom,bottomLevel,HalfSupportToBands1To8.onBottom,bot,decide_true,
        decide_false,Bool.false_eq_true,ite_true,ite_false] <;> grind only
  change mean μ _=_
  rw [eq,show (S).b=bottomMass μ W w m₀ from mb.symm]
  unfold spoke; rw [← Semiring.mul_assoc,Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt bp)),Semiring.one_mul]

/-- Genuine approaching probes: all accuracies use the same attained joint minimum,
with bottom *averages* and actual marked graphon sections, not a named bottom edge. -/
theorem finiteApproachingProbes (leaf : Leaf) (sat : Sat) (a : ProbePair T) (g₀ : Fin n) :
    ApproachingProbes S (observations T g₀) Z (Vμ).asTests (ν).asTests W (bottomLevel T)
      (spoke μ W w m₀ a.h) (spoke μ W w m₀ a.j) := by
  intro δ dpos
  let f := spoke μ W w m₀
  have bp := botMassPos T leaf
  obtain ⟨_,de,te,_,_,ce,_,_,_⟩ := faceState_coords k μ one W β w
  refine ⟨a.h,a.j,f a.h,f a.j,_,_,_,_,_,finiteGraphonTests T leaf sat a.top,a.hit,
    a.top.trans de.symm,a.mid.trans te.symm,⟨spoke_nonneg T bp _,spoke_le_one T bp _,spoke_nonneg T bp _,spoke_le_one T bp _⟩,
    by grind only,bottomNumerator T leaf _,bottomNumerator T leaf _,?_,fun _ => True,
    KKTToSection.moment_nullComplement_true _,?_,finiteSpokeSlotFloor T leaf sat a dpos⟩
  · rw [te,ce,← a.mid]; exact paidRow T _
  · intro i _ ne
    apply outside_pair T a
    simpa only [bottomLevel,decide_eq_false_iff_not] using ne

/-- Every field common to the roles comes from the same support. Unused fork columns are untouched. -/
def observedInputs (a : ProbePair T) (rest : Inputs R) : Inputs R :=
  {rest with
    ah := spoke μ W w m₀ a.h
    aj := spoke μ W w m₀ a.j
    lh := spoke μ W w m₀ a.hmin
    lj := spoke μ W w m₀ a.jmin
    pq := (sample T).PQ dg
    pn := (sample T).Pn dg
    n := centerMass T
    phi := flatMass T
    low := lowValue T a.h
    adj := HalfSupportToBand0.mixedWingContact T
    u_pr := HalfSupportToBand0.meanRate T}

open StepKKTToLeaf4MiddleShort (StepKKTMiddleShortContext)

private def spreadContext (leaf : Leaf) (sat : Sat) : StepKKTMiddleShortContext n where
  hK := k
  μ := μ
  hp := T.pos
  one := one
  W := W
  β := β
  feas := ⟨T.symm,T.box,T.cap⟩
  A_mask := A₀
  w := w
  face := T.face
  rows i := (T.equal_row_cost i).trans (ExtremalPriceCeilingAndBottomLaws.equalRowCost_value T)
  half_le := T.density_ge
  β_lt := Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  hs := T.mass_pos
  m := m₀
  D := D₀
  q := q₀
  hD_ge := le_argMax k dg
  hm_le := argMin_le k dg
  botAnchor := botAnchor k μ W
  hbot_deg := rfl
  hbot_price := rfl
  hD_attained := ⟨topAnchor k μ W,rfl⟩
  hord := by
    have mt : m₀<t₀ := leaf.2.1.interior.1
    have td : t₀<D₀ := leaf.2.1.interior.2
    grind only
  hq_bounds := ⟨(interior T leaf).half,ExtremalPriceCeilingAndBottomLaws.price_lt_one T _⟩
  hp_le := fun i => ((price_ceiling_and_bottom T leaf sat).1 i).2
  hL_sat := sat
  hbot_mixed := by
    intro i j l pos di
    let u : PosSupp w := ⟨(i,j,l),pos⟩
    have top := no_bottom_outside_mixed T leaf u (Or.inl di)
    change dg i=D₀ ∨ dg j=D₀ ∨ dg l=D₀ at top
    have e : dg i+dg j+dg l=β := (posSupp_tight T.face u).2
    have md : m₀<D₀ := Std.lt_trans leaf.2.1.interior.1 leaf.2.1.interior.2
    grind only

private theorem width_at (leaf : Leaf) (sat : Sat) (u : PosSupp w) :
    let C := spreadContext T leaf sat
    (Z u).kind.Q*(Z u).Δ dg=C.indT C.isQ u.val*C.qWingDiff u.val := by
  let C := spreadContext T leaf sat
  have wing := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.1
  have isQ : C.isQ u.val ↔ hasTop k μ W u.val ∧ ¬hasBot k μ W u.val := by
    change (¬hasBot k μ W u.val ∧ hasTop k μ W u.val) ↔ _; exact and_comm
  change _=C.indT C.isQ u.val*C.qWingDiff u.val
  by_cases qv : hasTop k μ W u.val ∧ ¬hasBot k μ W u.val
  · have kw := wing.mpr qv
    have nm : ¬(hasTop k μ W u.val ∧ hasBot k μ W u.val) := fun h => qv.2 h.2
    rw [kw,show C.indT C.isQ u.val=1 from ite_eq_left (isQ.mpr qv)]
    simp only [Kind.Q,Semiring.one_mul,mark5,qv.1,ite_true,sortPair,Mark.Δ,
      StepKKTMiddleShortContext.qWingDiff,StepKKTToLeaf4MiddleShort.absR]
    dsimp only [StepKKTMiddleShortContext.isH,StepKKTMiddleShortContext.d,C,spreadContext]
    repeat' split
    all_goals dsimp only; grind only
  · have nk := fun e => qv (wing.mp e)
    rw [show C.indT C.isQ u.val=0 from ite_eq_right (fun h => qv (isQ.mp h)),Semiring.zero_mul]
    cases e : (Z u).kind <;> first | exact False.elim (nk e) | exact Semiring.zero_mul _

/-- Midpoint symmetrization is confined to the spread calculation; swapping tied partners
preserves the physical width of each wing of our original five-kind sample. -/
theorem physical_product_spread (leaf : Leaf) (sat : Sat) :
    (sample T).PQ dg≤(S).a*((S).s-(S).α+(S).w)-(S).b*(S).F := by
  let C := spreadContext T leaf sat
  have hD : dg (topAnchor k μ W)=D₀ := rfl
  have M := finiteMarking T leaf sat hD
  have bMeas (u : PosSupp w) : (Z u).kind.b=C.indT C.isU u.val := by
    have bt := no_bottom_outside_mixed T leaf u
    have mx := (mark5_kinds k μ W t₀ u bt).1
    by_cases bot : hasBot k μ W u.val
    · rw [mx.mpr ⟨bt bot,bot⟩]; exact (ite_eq_left bot).symm
    · have nb : ¬(Z u).kind=.mixed := fun e => bot (mx.mp e).2
      rw [show C.indT C.isU u.val=0 from ite_eq_right bot]
      cases e : (Z u).kind <;> first | rfl | exact False.elim (nb e)
  have qMeas (u : PosSupp w) : (Z u).kind.Q=C.indT C.isQ u.val := by
    have wing := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.1
    have eq : C.isQ u.val ↔ hasTop k μ W u.val ∧ ¬hasBot k μ W u.val := by
      change (¬hasBot k μ W u.val ∧ hasTop k μ W u.val) ↔ _; exact and_comm
    by_cases wq : hasTop k μ W u.val ∧ ¬hasBot k μ W u.val
    · rw [wing.mpr wq]; exact (ite_eq_left (eq.mpr wq)).symm
    · have nw : ¬(Z u).kind=.wing := fun e => wq (wing.mp e)
      rw [show C.indT C.isQ u.val=0 from ite_eq_right (fun h => wq (eq.mp h))]
      cases e : (Z u).kind <;> first | rfl | exact False.elim (nw e)
  have lift (f : Triple n → R) := (posSuppIntegral_lift (fun u => (T.face.table u).1) f).1
  have bEq : C.b=(S).b := (lift (C.indT C.isU)).symm.trans ((congrArg (ν).val (funext bMeas)).symm.trans M.mixed)
  have qEq : C.Q=(S).Q := (lift (C.indT C.isQ)).symm.trans ((congrArg (ν).val (funext qMeas)).symm.trans (wingMass M))
  have wEq : C.P_Q=(sample T).PQ dg :=
    (lift (fun u => C.indT C.isQ u*C.qWingDiff u)).symm.trans
      (congrArg (ν).val (funext (width_at T leaf sat))).symm
  have hh : C.ρ=1/2 := actualHalf T
  have fill : Leaf4MiddleShortRemainder.BottomFilling C := fun i => (leaf.1.star.filling i trivial).1
  have s := Leaf4MiddleShortRemainder.upper_product_spread C hh fill
  obtain ⟨_,de,te,me,se,ce,_,_,_⟩ := faceState_coords k μ one W β w
  have aEq : C.a=(S).a := by change C.b+C.Q=_; rw [bEq,qEq]; dsimp only [State.a,State.Q]; grind only
  have tEq : C.t=(S).t := by rw [te]; change β-D₀-m₀=t₀; grind only
  have cEq : C.c=(S).c := by rw [ce]; change C.ρ-β*totalMarkedMass w=_; rw [hh]
  have al : C.α_phys=(S).α := by change D₀-C.c-C.s=(S).D-(S).c-(S).s; rw [cEq,de,se]; rfl
  rw [aEq,wEq,bEq,tEq,al,show C.m=(S).m from me.symm,show C.s=(S).s from se.symm] at s
  have id : 2*(S).s-(S).α-(S).a=(S).s-(S).α+(S).w := by dsimp only [State.a]; grind only
  rw [id] at s; exact s

private def actualN (p : State R) (v : Inputs R) (r : MainRole) := if r=.center then v.n else 0*p.w
private def actualPhi (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :=
  if fork r && !o.toBool then v.phi else 0*p.w
private def actualMiss (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :=
  if r==.once then p.w-actualN p v r else p.w-actualN p v r-actualPhi p v o r

private def probeBlock (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) : List (Nat × R) :=
  let psi := v.ah+v.aj-1
  [(101,r101 p.b psi p.e (actualMiss p v o r)),(102,r102 v.lh psi),(103,r103 v.lj psi),
   (104,r104 v.ah v.lh),(105,r105 v.aj v.lj),(106,r106 p.b v.lh p.α p.Q (actualPhi p v o r))]

set_option maxRecDepth 8192 in
private theorem probe_layout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    let rows := emitted p (physicalBand b) o r v
    (rows.drop (offset101 r)).take 6=probeBlock p v o r ∧
    rows[offset101 r+20]?=some (121,r121 (p.m-p.c) p.b p.e (actualMiss p v o r)
      p.Q v.lh (actualN p v r) v.lj) := by
  dsimp only; rw [sameEmitted]; cases r <;> cases o <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- R101–106 and R121 are nonnegative actual occurrences. No extra once or no-center
side condition is imposed; coverage of the separate minima follows from the measured blind set. -/
theorem emitted_probe_block (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole) (rest : Inputs R) (fr : fork r=true)
    (ord : StrictOrder S o) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let rows := emitted S (physicalBand b) o r (observedInputs T a rest)
    (∀ z∈(rows.drop (offset101 r)).take 6, 0≤z.2) ∧
    ∃ c : R, rows[offset101 r+20]?=some (121,c) ∧ 0≤c := by
  let v := observedInputs T a rest
  let f := spoke μ W w m₀
  have jb : Bridge dg W D₀ t₀ a.j := ⟨a.mid,a.h,a.top,a.hit⟩
  have ex := physicalOnceFlat T leaf sat q jb guard
  obtain ⟨left,right⟩ := a.booked _ ex
  obtain ⟨k',bk,hk⟩ := zeroBlind_neighbors T (forkBlind T fr guard) a.topMin
  obtain ⟨_,h',hd,hit⟩ := a.bridgeMin
  have s1 := a.sumMin _ _ a.topMin bk.1 hk
  have s2 := a.sumMin _ _ hd a.bridgeMin.1 hit
  have bp := botMassPos T leaf
  have u1 := spoke_le_one T bp k'; have u2 := spoke_le_one T bp h'
  have h4 := a.leastH a.h a.top; have h5 := a.leastJ a.j jb
  have eN : actualN S v r=centerMass T := by
    by_cases c : r=.center
    · simp only [actualN,c,ite_true]; rfl
    · rw [actualN,ite_eq_right c,Semiring.zero_mul,physical_noCenter T leaf sat q fr guard c]
  have eF : actualPhi S v o r=flatMass T := by
    cases o with
    | low => simp only [actualPhi,fr,MiddleOrder.toBool]; rfl
    | high =>
      have h := high_means_no_flat (finiteGraphonTests T leaf sat a.top) ord
      rw [(finiteRoleMasses T leaf).2] at h
      simp only [actualPhi,fr,MiddleOrder.toBool,h,Semiring.zero_mul]; rfl
  have eM : actualMiss S v o r=roleMass w (Missed k μ W t₀ (r==.once)) := by
    rw [missed_mass T]; unfold actualMiss; rw [eN,eF]
    change (if r==.once then (S).w-centerMass T else (S).w-centerMass T-flatMass T) =
      (S).w-centerMass T-(if r==.once then 0 else flatMass T)
    split <;> grind only
  obtain ⟨lay,idx⟩ := probe_layout S v b o r fr
  refine ⟨?_,_,idx,?_⟩
  · intro z hz
    rw [lay] at hz
    simp only [probeBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with hh|hh|hh|hh|hh|hh <;> rw [hh]
    · rw [eM]; exact left
    · change 0≤f a.hmin-(f a.h+f a.j-1); dsimp only [f]; grind only
    · change 0≤f a.jmin-(f a.h+f a.j-1); dsimp only [f]; grind only
    · change 0≤f a.h-f a.hmin; dsimp only [f]; grind only
    · change 0≤f a.j-f a.jmin; dsimp only [f]; grind only
    · rw [eF]; exact a.topBill
  · rw [eM,eN]; exact right

private def prefix24 (p : State R) (o : MiddleOrder) : List (Nat × R) :=
  [(1,r001 p.w (1/100) p.s),(3,r003 p.s p.w),(4,r004 p.g p.s),(5,r005 p.s p.g),
   (6,r006 p.x p.s),(7,r007 p.s p.x),(8,r008 p.b p.s),(9,r009 p.Q),(10,r010 (K p)),
   (11,r011 p.e),(12,r012 p.k),(13,r013 p.F),(14,r014 p.M),(15,r015 p.N),
   (16,r016 p.Z),(17,r017 p.V),(18,r018 p.V₀),(19,r019 o.toBool p.t p.β),
   (20,r020 p.a p.α),(21,r021 p.b p.e),(22,r022 p.Γ),(23,r023 p.A p.s p.q p.Γ),
   (24,r024 p.E),(25,r025 p.M p.Γ p.A (1/2) p.m p.s p.β)]

set_option maxRecDepth 8192 in
private theorem prefix_layout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) (r : MainRole) :
    (emitted p (physicalBand b) o r v).take 24=prefix24 p o := by
  rw [sameEmitted]; cases r <;> cases o <;> rfl

theorem emitted_first24 (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (b : Fin 8)
    (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (o : MiddleOrder) (ord : StrictOrder S o) (r : MainRole) (v : Inputs R) :
    ∀ z∈(emitted S (physicalBand b) o r v).take 24, 0≤z.2 := by
  let a := topAnchor k μ W
  have mx : dg a=D₀ := rfl
  have g := finiteGraphonTests T leaf sat mx
  obtain ⟨ds,_,_,slope⟩ := score_mass_band T leaf b band
  obtain ⟨K0,pay⟩ := HalfSupportToBand0.anchor_payments T leaf q sat
  have K1 : 2*(S).d*(S).s≤(S).A*(S).g := by dsimp only [K] at K0; grind only
  have dlo : 35/1000 ≤ (S).d := by have := ds.1; grind only
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := physicalRows g (finitePaidMarginal T a) dlo ds.2 K1 pay
  obtain ⟨_,_,_,_⟩ := densityRows g
  obtain ⟨_,_,_,_⟩ := HalfSupportToBand0.cheap_moment_bills T leaf q sat
  have mid : 0≤r019 o.toBool (S).t (S).β := by
    cases o <;> dsimp only [StrictOrder] at ord <;> dsimp only [r019,MiddleOrder.toBool] <;> grind only
  intro z hz; rw [prefix_layout] at hz
  simp only [prefix24,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh]
  all_goals dsimp only [r001,r003,r004,r005,r006,r007,r008,r009,r010,r011,r012,r013,r014,r015,
    r016,r017,r018,r020,r021,r022,r023,r024,r025]
  all_goals grind only

private theorem guardCheap {r : MainRole} (hr : StrictRole S (blindMass T) (centerMass T) r)
    (yes : cheap r=true) : (S).Q<(S).α+(S).b := by
  cases r <;> first | exact hr.1 | contradiction

/-- Every universal LP inequality is derived from one finite table, without product-test
assumptions on its unsymmetrized deterministic marking. -/
theorem finiteUniversalRows (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (r : MainRole) (hr : StrictRole S (blindMass T) (centerMass T) r) :
    UniversalRows S (cheap r) (spoke μ W w m₀ a.h) (spoke μ W w m₀ a.j)
      ((sample T).PQ dg) (lowValue T a.h) := by
  let g := finiteGraphonTests T leaf sat a.top
  let marg := finitePaidMarginal T a.h
  let roles := finiteBottomRoles T leaf
  let pairs := finitePairPrices T a.h
  let tc := finiteTopCheap T leaf sat a.top (cheap r) (guardCheap T hr)
  let mix := mixedBridgeCheap T leaf sat a.top
  let near := finiteApproachingProbes T leaf sat a a.h
  obtain ⟨_,_,_,me,_,_,qe,_,_⟩ := faceState_coords k μ one W β w
  have bd (i : Fin n) (bi : bottomLevel T i=true) : (observations T a.h).deg i=(S).m :=
    (_root_.of_decide_eq_true bi).trans me.symm
  have bs (i : Fin n) (bi : bottomLevel T i=true) : (observations T a.h).price i=(S).q :=
    (sat i (_root_.of_decide_eq_true bi)).trans qe.symm
  have bm := bottomPaidFromMarks (p := S) marg (bottomLevel T) roles g.mixed ⟨_,rfl⟩
  have low : (Vμ).asTests.has (lowDensity S (observations T a.h)) (lowValue T a.h) := rfl
  obtain ⟨K0,pay⟩ := HalfSupportToBand0.anchor_payments T leaf q sat
  have K1 : 2*(S).d*(S).s≤(S).A*(S).g := by dsimp only [K] at K0; grind only
  have sc := leaf.2.2
  obtain ⟨r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r20,r21⟩ := physicalRows g marg
    (by change 35/1000≤3/2-β; have := sc.2; change β<_ at this; grind only)
    (by change 3/2-β≤394/10000; have := sc.1; change _≤β at this; grind only) K1 pay
  obtain ⟨r15,r16,r17,r18⟩ := densityRows g
  obtain ⟨r22,r23,r25⟩ := gammaRows g
  obtain ⟨uv,r30,r31,r32⟩ := spokeLimitRows g marg W (bottomLevel T) (fun u e => (roles u).2.2.mpr e) bm near
  obtain ⟨r26,r27,r28,r29⟩ := spokeConsequences g uv r30 r31 r32
  obtain ⟨r35,r36,r37⟩ := ordinaryLimitRows g marg (cheap r) tc pairs (fun u e => (mix u e).2)
    W (bottomLevel T) roles bd bs bm low near ⟨_,rfl⟩ ⟨_,rfl⟩ (fun _ => ⟨_,rfl⟩)
  have wing (u : PosSupp w) (_ : (Z u).kind=.wing) := (pairs u).2.2
  have r39 := physical_product_spread T leaf sat
  have all := fullClipRows g
  exact ⟨r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,
    (middleRow S).1,r20,r21,r22,r23,excessRow g,r25,r26,r27,r28,r29,r30,r31,r32,(lowRows g low).2.1,
    missRateRow g marg pairs (cheap r) tc low ⟨_,rfl⟩,r35,r36,r37,(wingRows g).2.2,r39,wingDeficitRow g wing,
    rawWingRow g marg low ⟨_,rfl⟩ mix wing,(halfClipRows g).2,all.2.1,all.2.2,spreadClipRow g r39⟩

private def middleBlock (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :
    List (Nat × R) :=
  let C := p.m-p.c
  let h0 := topOrdFloor p (cheap r)
  let H := (if cheap r then p.T*p.a else p.T*p.b)/p.A
  let ell := p.b/p.q
  let Ealt := (1+1/2)*p.s+p.d*p.s+p.q*p.g+p.q*p.d-p.A/2
  [(26,r026 C p.b p.e),(27,r027 p.b C p.e o.toBool p.s p.a),(28,r028 p.b C p.e p.Q),
   (29,r029 p.b C p.e p.Q p.α),(30,r030 p.b (v.ah+v.aj-1) p.e),(31,r031 p.b v.ah p.α p.Q),
   (32,r032 C p.b p.e p.Q v.ah o.toBool p.w v.aj),(33,r033 p.Γ v.low),
   (34,r034 v.low p.Γ p.A H p.T p.w p.N p.Z p.q),(35,r035 v.low p.Γ p.A p.D ell v.ah (cheap r) p.a p.b),
   (36,r036 p.D h0 p.w ell v.ah),(37,r037 ell h0 (p.b/p.A) p.Q),(38,r038 p.F p.Q v.pq),
   (39,r039 p.a p.s p.α p.w p.b p.F v.pq),(40,r040 p.V p.T p.F p.Q v.pq),
   (41,r041 p.V₀ p.k p.q v.low p.A p.T (p.b/p.A) p.Q p.F v.pq),(42,r042 p.A p.V p.q p.F p.E p.T p.Q p.w v.pq),
   (43,r043 p.A p.V p.F p.q p.Eall p.T p.s),(44,r044 p.A p.V p.q p.M p.E p.T p.F p.Q p.w),
   (45,r045 p.A p.V p.F p.q p.Eall p.T p.s p.a p.α p.w),(46,r046 p.A p.V p.T p.F p.Q p.q p.E v.pq),
   (47,r047 p.A p.V p.T p.F p.Q p.q v.pq),(48,r048 p.V p.x p.A (p.d*p.s) p.g p.Z),
   (49,r049 p.x p.A (p.d*p.s) p.g p.Z p.V),(50,r050 p.Eall Ealt),(51,r051 Ealt p.Eall)]

set_option maxRecDepth 8192 in
private theorem middle_layout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) (r : MainRole) :
    (emitted p (physicalBand b) o r v).take 50=(emitted p (physicalBand b) o r v).take 24++middleBlock p v o r := by
  rw [sameEmitted]; cases r <;> cases o <;> rfl

private theorem middleBlock_sign {p : State R} {v : Inputs R} {o : MiddleOrder} {r : MainRole}
    (ord : StrictOrder p o) (base : UniversalRows p (cheap r) v.ah v.aj v.pq v.low)
    (wing : 0≤2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*p.E+p.T*v.pq ∧
      0≤2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*(2*p.T*p.Q)+p.T*v.pq) :
    ∀ z∈middleBlock p v o r, 0≤z.2 := by
  have oo : o.toBool=high p := by
    cases o with
    | low => exact (decide_eq_false (Std.not_lt.mpr ord)).symm
    | high => exact (decide_eq_true ord).symm
  have ch : (if high p then p.w*v.aj else 0)=charged p*v.aj := by
    unfold charged; split <;> grind only
  have fl : (if cheap r then p.T*p.a else p.T*p.b)=p.T*topPaidFloor p (cheap r) := by
    unfold topPaidFloor; split <;> rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45⟩ := base
  obtain ⟨r46,r47⟩ := wing
  obtain ⟨vEq,eEq⟩ := alternateFactors p
  intro z hz
  simp only [middleBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh]
  all_goals dsimp only [r026,r027,r028,r029,r030,r031,r032,r033,r034,r035,r036,r037,r038,r039,r040,r041,
    r042,r043,r044,r045,r046,r047,r048,r049,r050,r051]
  all_goals try rw [oo]
  all_goals try rw [ch]
  all_goals try rw [fl]
  all_goals first | assumption | grind only [topPaidFloor]

/-- Literal emitted prefix: row 2 is absent in all upper bands, hence 50 entries through R051. -/
theorem emitted_first50 (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (b : Fin 8)
    (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w) (a : ProbePair T)
    (o : MiddleOrder) (ord : StrictOrder S o) (r : MainRole) (hr : StrictRole S (blindMass T) (centerMass T) r)
    (rest : Inputs R) : ∀ z∈(emitted S (physicalBand b) o r (observedInputs T a rest)).take 50, 0≤z.2 := by
  intro z hz; rw [middle_layout,List.mem_append] at hz
  exact hz.elim (emitted_first24 T leaf sat q b band o ord r _ z)
    (middleBlock_sign ord (finiteUniversalRows T leaf sat q a r hr)
      (wingExcessRows (finiteGraphonTests T leaf sat a.top) (finitePairPrices T a.h)) z)

private def cheapBlock (p : State R) (v : Inputs R) : List (Nat × R) :=
  [(52,r052 v.low p.Γ p.a p.A p.D p.w p.α p.q),(53,r053 p.T p.Q p.w p.E),
   (54,r054 p.q (momentValue p) p.k v.low p.F p.E p.T p.w v.pq),
   (55,r055 p.A p.V₀ p.q p.M p.E p.k v.low p.T p.b p.Q p.w),
   (56,r056 p.A p.V₀ p.q p.M p.k p.E v.low p.T p.b p.Q v.pq p.w)]

private def guardBlock (p : State R) (v : Inputs R) : MainRole → List (Nat × R)
  | .noncheap => [(57,r057 p.Q p.α p.b)]
  | .noforkcheap => [(58,r058 p.α p.b p.Q),(59,r059 p.Q p.α),
    (60,r060 p.N p.Z (H₀ p) p.T (p.b/p.A) p.w),(61,r061 p.D (p.a/p.A) (p.b/p.A) p.w),
    (62,r062 p.q v.low p.Γ p.A (H₀ p) p.T (p.b/p.A) p.w p.N p.Z),
    (63,r063 p.A p.V p.T p.k p.b p.F p.Q v.pq),(64,r064 p.A p.V p.F p.q p.Eall p.T p.s p.k p.b),
    (65,r065 p.A p.V p.q p.F p.E p.T p.k p.b p.Q p.w v.pq)]
  | .smallH => [(66,r066 p.α p.b p.Q),(67,r067 p.A (K p) p.T p.a)]
  | _ => [(68,r068 p.α p.b p.Q),(69,r069 p.T p.a p.A (K p))]

def beforeWindow : MainRole → Nat
  | .noncheap => 51
  | .noforkcheap => 63
  | _ => 57

set_option maxRecDepth 8192 in
private theorem guard_layout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder) (r : MainRole) :
    (emitted p (physicalBand b) o r v).take (beforeWindow r)=
      ((emitted p (physicalBand b) o r v).take 50++(if cheap r then cheapBlock p v else []))++guardBlock p v r := by
  rw [sameEmitted]; cases r <;> cases o <;> rfl

private theorem cheapBlock_sign (leaf : Leaf) (sat : Sat) (a : ProbePair T) (rest : Inputs R)
    (cheapSide : (S).Q<(S).α+(S).b) : ∀ z∈cheapBlock S (observedInputs T a rest), 0≤z.2 := by
  let g := finiteGraphonTests T leaf sat a.top
  let marg := finitePaidMarginal T a.h
  let pairs := finitePairPrices T a.h
  let tc := finiteTopCheap T leaf sat a.top true (fun _ => cheapSide)
  let raw := finiteRawSection T leaf sat a.top
  obtain ⟨eq,ec,ee⟩ := finitePairExcess T a.h
  have low : (Vμ).asTests.has (lowDensity S (observations T a.h)) (lowValue T a.h) := rfl
  have c52 := cheapMissRewrite g marg pairs tc low ⟨_,rfl⟩
  have c53 := cheap_excess g pairs tc
  have c54 := row054 g marg (finiteMomentSection T a.h) pairs tc ee
  have c55 := row055 g marg raw
  have c56 := row056 g marg raw
  intro z hz; simp only [cheapBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh|hh <;> rw [hh]
  all_goals first | exact c52 | exact c53 | exact c54 | exact c55 | exact c56

private theorem guardBlock_sign (leaf : Leaf) (sat : Sat) (a : ProbePair T) (rest : Inputs R)
    (o : MiddleOrder) (ord : StrictOrder S o) (r : MainRole) (hr : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z∈guardBlock S (observedInputs T a rest) r, 0≤z.2 := by
  obtain ⟨u,s,_,_,unique,blind,_⟩ := finiteMeasuredDispatch T leaf sat
  have req := (unique o r ord hr).2
  have guards := closed_role_guards hr (fun e => blind (req ▸ e))
  intro z hz
  cases r with
  | noforkcheap =>
    obtain ⟨h,hd,van⟩ := positiveBlind_witness T hr.2
    let g := finiteGraphonTests T leaf sat hd
    let pairs := finitePairPrices T h
    let marg := finitePaidMarginal T h
    let tc := finiteTopCheap T leaf sat hd true (fun _ => hr.1)
    let bb := finiteBlindBridge T leaf sat hd ((noContact_iff T h).mpr van)
    let ms := finiteMissSection T h
    obtain ⟨c58,c59⟩ := guards
    have c60 := row060 g marg ms pairs tc bb
    have c61 := row061 g marg pairs tc bb ⟨_,rfl⟩
    have c62 := row062 g marg ms pairs tc bb
    have c63 := row063 g pairs bb
    have c64 := row064 g bb
    have c65 := row065 g bb
    simp only [guardBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh]
    all_goals first | exact c58 | exact c59 | exact c60 | exact c61 | exact c62 | exact c63 | exact c64 | exact c65
  | noncheap =>
    simp only [guardBlock,List.mem_singleton] at hz; rw [hz]; exact guards
  | smallH | once | empty | center =>
    simp only [guardBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with hh|hh <;> rw [hh]
    all_goals first | exact guards.1 | exact guards.2 | exact guards.2.1

/-- Every actual row before R070, including all six bills at the physically blind top. -/
theorem emitted_before_window (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (b : Fin 8)
    (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w) (a : ProbePair T)
    (o : MiddleOrder) (ord : StrictOrder S o) (r : MainRole) (hr : StrictRole S (blindMass T) (centerMass T) r)
    (rest : Inputs R) :
    ∀ z∈(emitted S (physicalBand b) o r (observedInputs T a rest)).take (beforeWindow r), 0≤z.2 := by
  intro z hz; rw [guard_layout,List.mem_append,List.mem_append] at hz
  rcases hz with (hz|hz)|hz
  · exact emitted_first50 T leaf sat q b band a o ord r hr rest z hz
  · split at hz
    · rename_i yes; exact cheapBlock_sign T leaf sat a rest (guardCheap T hr yes) z hz
    · contradiction
  · exact guardBlock_sign T leaf sat a rest o ord r hr z hz

attribute [local instance] Ring.intCast Semiring.natCast

private def decodeInterval (sz data j : Nat) : Option (Int × Int) :=
  if j<sz then
    let v := (data >>> (96*j)) &&& 0xffffffffffffffffffffffff
    if v=0 then none else some ((Int.ofNat (v &&& 0xffffffffffff))-140737488355328,
      (Int.ofNat (v >>> 48))-140737488355328)
  else none

private theorem packed_interval {r : AllNineBands.Root} {d : Leaf4Bands1To8.Wire.Data}
    (present : Leaf4Bands1To8.packed r=some d) (j : Nat) :
    primitiveInterval r j=decodeInterval d.boxSize d.boxData j := by
  cases r <;> simp only [Leaf4Bands1To8.packed,Option.some.injEq,reduceCtorEq] at present
  all_goals subst d
  all_goals rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The native interval lookup equals the small physical interval list, including its endpoint. -/
theorem primitiveInterval_eq (b : Fin 8) (h : HalfIdx) (br : BranchIdx) (j : Nat) :
    primitiveInterval (nativeRoot b.succ h br) j=(Leaf4Bands1To8.bounds b h br)[j]? := by
  rw [packed_interval (Leaf4Bands1To8.selected_present b h br) j]
  obtain ⟨size,data⟩ := Leaf4Bands1To8.allPrimitiveBoxes b h br
  by_cases sm : j<36
  · have all : ∀ i : Fin 36, decodeInterval (Leaf4Bands1To8.selected b h br).boxSize
        (Leaf4Bands1To8.selected b h br).boxData i.val =
        (Leaf4Bands1To8.bounds b h br)[i.val]? := by
      rw [size,data]; clear size data sm j
      cases h <;> revert b br <;> decide +kernel
    exact all ⟨j,sm⟩
  · have lim : (Leaf4Bands1To8.bounds b h br).length ≤ 36 := by
      clear size data sm j
      cases h <;> revert b br <;> decide +kernel
    have ge : (Leaf4Bands1To8.bounds b h br).length ≤ j := by omega
    rw [size,List.getElem?_eq_none ge]
    exact ite_eq_right (Nat.not_lt.mpr ge)

private def Fits (bs : List (Int × Int)) (xs : List R) : Prop :=
  bs.rec (motive := fun _ => List R → Prop) (fun _ => True) (fun iv _ tail ys =>
    match ys with
    | [] => False
    | x::zs => (Int.cast iv.1≤100000000*x ∧ 100000000*x≤Int.cast iv.2) ∧ tail zs) xs

private theorem fits_at {bs : List (Int × Int)} {xs : List R} (f : Fits bs xs)
    (j : Nat) (i : Int × Int) (hit : bs[j]?=some i) :
    Int.cast i.1≤100000000*xs[j]?.getD 0 ∧ 100000000*xs[j]?.getD 0≤Int.cast i.2 := by
  induction bs generalizing j xs with
  | nil => simp at hit
  | cons b bs ih =>
    cases xs with
    | nil => exact False.elim f
    | cons x xs =>
      cases j with
      | zero => cases hit; exact f.1
      | succ j => exact ih f.2 j hit

private def sharedBounds (b : Fin 8) : List (Int × Int) :=
  [(3612270,3940000),(2300000,16666670),(50000000,94000000),(161000,18500100),
   (80500,9250100),(161000,16666670),massWindow b.succ,(0,100000000),(0,100000000),
   (0,5000000),(0,50000000)]
private def sharedValues (p : State R) (v : Inputs R) :=
  [p.d,p.s,p.q,p.g,p.x,p.b,p.w,v.ah,v.aj,v.pq,v.low]

private theorem physical_bounds (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (b : Fin 8)
    (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w) (a : ProbePair T) (rest : Inputs R)
    {tail : List (Int × Int)} {xs : List R} (ft : Fits tail xs) :
    let v := observedInputs T a rest
    Fits (sharedBounds b++tail) (sharedValues S v++xs) ∧
      (0≤100000000*v.adj ∧ 100000000*v.adj≤3000000) ∧ (0≤100000000*v.u_pr ∧ 100000000*v.u_pr≤88000000) := by
  let g := finiteGraphonTests T leaf sat a.top
  obtain ⟨ds,ss,win,_⟩ := score_mass_band T leaf b band
  obtain ⟨K0,pay⟩ := HalfSupportToBand0.anchor_payments T leaf q sat
  obtain ⟨qq,gg,xx,bb,pq⟩ := rootBoxes g (finitePaidMarginal T a.h)
    (by have := ds.1; grind only) ds.2 ss.1 leaf.2.1.size.2 (by dsimp only [K] at K0; grind only) pay
  have bp := botMassPos T leaf
  have hnn := spoke_nonneg T bp a.h; have hle := spoke_le_one T bp a.h
  have jnn := spoke_nonneg T bp a.j; have jle := spoke_le_one T bp a.j
  obtain ⟨ln,_,lu⟩ := lowRows g (low := lowValue T a.h) rfl
  obtain ⟨ra,ru⟩ := HalfSupportToBand0.meanRate_bounds T leaf q sat
  obtain ⟨ca,cu⟩ := HalfSupportToBand0.mixedWingContact_bounds T leaf
  have qn := (wingRows g).1
  have wn : 0≤(S).w := (faceKKT_mass_partition k T.face).2.2.2.1
  have su : (S).s≤1/6 := leaf.2.1.size.2
  have bn : 0≤(S).b := by have := bb.1; grind only
  have qhi : (S).Q≤1/6 := by dsimp only [State.Q]; grind only
  have cq := mulL qhi bn
  have cb := mulR bb.2 (show (0:R)≤1/6 by grind only)
  have cap := qq.2
  refine ⟨⟨?_,?_,?_,?_,?_,?_,win,?_,?_,?_,?_,ft⟩,?_,?_⟩
  · change (3612270:R)≤100000000*(S).d ∧ _≤3940000; grind only
  · change (2300000:R)≤100000000*(S).s ∧ _≤16666670; grind only
  · change (50000000:R)≤100000000*(S).q ∧ _≤94000000; grind only
  · change (161000:R)≤100000000*(S).g ∧ _≤18500100; grind only
  · change (80500:R)≤100000000*(S).x ∧ _≤9250100; grind only
  · change (161000:R)≤100000000*(S).b ∧ _≤16666670; grind only
  · change (0:R)≤100000000*spoke μ W w m₀ a.h ∧ 100000000*spoke μ W w m₀ a.h≤100000000; grind only
  · change (0:R)≤100000000*spoke μ W w m₀ a.j ∧ 100000000*spoke μ W w m₀ a.j≤100000000; grind only
  · change (0:R)≤100000000*(sample T).PQ dg ∧ 100000000*(sample T).PQ dg≤5000000; grind only
  · change (0:R)≤100000000*lowValue T a.h ∧ 100000000*lowValue T a.h≤50000000; grind only
  · change (0:R)≤100000000*HalfSupportToBand0.mixedWingContact T ∧ 100000000*HalfSupportToBand0.mixedWingContact T≤3000000; grind only
  · change (0:R)≤100000000*HalfSupportToBand0.meanRate T ∧ 100000000*HalfSupportToBand0.meanRate T≤88000000
    dsimp only [State.T] at ru; grind only

private theorem shared_layout (p : State R) (v : Inputs R) (b : Fin 8) (h : HalfIdx) (br : BranchIdx) :
    (Leaf4Bands1To8.bounds b h br).take 11=sharedBounds b ∧
    (coordinates p v (middle h) (role br)).take 11=sharedValues p v := by
  cases h <;> match br with | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨rfl,rfl⟩

theorem primitive_first11_all96 (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (rest : Inputs R) (h : HalfIdx) (br : BranchIdx) (j : Nat) (lt : j<11)
    (i : Int × Int) (hit : primitiveInterval (nativeRoot b.succ h br) j=some i) :
    Int.cast i.1≤100000000*assignment S (observedInputs T a rest) h br j ∧
      100000000*assignment S (observedInputs T a rest) h br j≤Int.cast i.2 := by
  let v := observedInputs T a rest
  obtain ⟨hb,hx⟩ := shared_layout S v b h br
  have fits := (physical_bounds T leaf sat q b band a rest (tail:=[]) (xs:=[]) trivial).1
  simp only [List.append_nil] at fits
  rw [primitiveInterval_eq] at hit
  have pre {α : Type} (l : List α) : (l.take 11)[j]?=l[j]? := by
    simp only [List.getElem?_take,lt,ite_true]
  have z := fits_at fits j i (by rw [← hb,pre]; exact hit)
  rw [← hx,pre] at z; exact z

private theorem nonfork_layout (p : State R) (v : Inputs R) (b : Fin 8) (h : HalfIdx) (br : BranchIdx)
    (nr : br.val<3) :
    Leaf4Bands1To8.bounds b h br=sharedBounds b++((if cheap (role br) then [(0,3000000)] else [])++[(0,88000000)]) ∧
      coordinates p v (middle h) (role br)=sharedValues p v++((if cheap (role br) then [v.adj] else [])++[v.u_pr]) := by
  cases h <;> match br with
    | 0 | 1 | 2 => exact ⟨rfl,rfl⟩
    | 3 | 4 | 5 => contradiction

/-- Every primitive column in all 48 nonfork roots; no bound on unused columns. -/
theorem primitiveBox_nonfork (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (rest : Inputs R) (h : HalfIdx) (br : BranchIdx) (nr : br.val<3) :
    PrimitiveBox (nativeRoot b.succ h br) (assignment S (observedInputs T a rest) h br) := by
  let v := observedInputs T a rest
  let c := cheap (role br)
  let bs : List (Int × Int) := (if c then [(0,3000000)] else [])++[(0,88000000)]
  let xs := (if c then [v.adj] else [])++[v.u_pr]
  obtain ⟨_,adj,rate⟩ := physical_bounds T leaf sat q b band a rest (tail:=[]) (xs:=[]) trivial
  have tail : Fits bs xs := by
    dsimp only [bs,xs]; cases c
    · exact ⟨rate,trivial⟩
    · exact ⟨adj,rate,trivial⟩
  have layout : Leaf4Bands1To8.bounds b h br=sharedBounds b++bs ∧
      coordinates S v (middle h) (role br)=sharedValues S v++xs := nonfork_layout S v b h br nr
  intro j i hit; rw [primitiveInterval_eq,layout.1] at hit
  change _≤100000000*(coordinates S v (middle h) (role br))[j]?.getD 0 ∧
      100000000*(coordinates S v (middle h) (role br))[j]?.getD 0≤_
  rw [layout.2]; exact fits_at (physical_bounds T leaf sat q b band a rest tail).1 j i hit

/-- The two paid spoke columns count projected marked slots (not all bridge vertices).
The active union, in contrast, is an ordinary vertex set, measured with and without price. -/
def forkExtras (a : ProbePair T) : Inputs R :=
  let o := observations T a.h
  let f := spoke μ W w m₀
  let g (u : PosSupp w) := o.G S (Z u).j+o.G S (Z u).l
  let ind := indicator (F := R) (fun i => dg i=D₀ ∨ Bridge dg W D₀ t₀ i)
  let ec := (ν).val fun u => (Z u).kind.n*g u
  {ah:=0,aj:=0,pq:=0,low:=0,adj:=0,u_pr:=0,n:=0,phi:=0,lh:=0,lj:=0,pn:=0,
   hp:=(ν).val (fun u => ((Z u).kind.b+(Z u).kind.Q)*f (Z u).i),
   jp:=(ν).val (fun u => (Z u).kind.b*f (Z u).j+(Z u).kind.n*f (Z u).i),
   used:=(ν).val (fun u => (Z u).kind.Q*g u)+ec,extra_e:=ec,
   R_act:=(Vμ).val (fun i => pr i*ind i),O_act:=(Vμ).val ind,
   xc:=(ν).val (fun u => (Z u).kind.n*leastRate S o (Z u)),
   xu:=(ν).val (fun u => ((Z u).kind.w-(Z u).kind.n-(Z u).kind.φ)*leastRate S o (Z u)),rate:=0}

def physicalInputs (a : ProbePair T) := observedInputs T a (forkExtras T a)

private def Bdd (v bound : R) := 0≤v ∧ v≤bound

private theorem monoBox {Y : Type} (τ : Moment Y R) {s b : R} {f : Y → R}
    (mass : τ.mass=s) (bound : ∀ i, Bdd (f i) b) : Bdd (τ.val f) (b*s) := by
  refine ⟨τ.nonneg (fun i => (bound i).1),?_⟩
  have h := τ.mono (fun i => (bound i).2)
  rw [τ.constVal,mass] at h; exact h

private theorem window_upper (b : Fin 8) {w : R} (win : InMassWindow b.succ w) : w≤1/20 := by
  have hi := win.2
  have table : (Int.cast (massWindow b.succ).2 : R)≤5000000 := by
    match b with
    | 0 => change (300000:R)≤5000000; grind only
    | 1 => change (600000:R)≤5000000; grind only
    | 2 => change (1000000:R)≤5000000; grind only
    | 3 => change (1800000:R)≤5000000; grind only
    | 4 => change (2700000:R)≤5000000; grind only
    | 5 => change (3400000:R)≤5000000; grind only
    | 6 => change (4000000:R)≤5000000; grind only
    | 7 => change (4950000:R)≤5000000; grind only
  grind only

private theorem extra_bounds (leaf : Leaf) (sat : Sat) (a : ProbePair T)
    (qq : (S).q≤94/100) (ww : (S).w≤1/20) : let v := physicalInputs T a
    Bdd v.hp (1/6) ∧ Bdd v.jp (1/6) ∧ Bdd v.used (1/2) ∧ Bdd v.extra_e (1/2) ∧
      Bdd v.R_act (1/2) ∧ Bdd v.O_act 1 ∧ Bdd v.xc 1 ∧ Bdd v.xu 1 ∧ Bdd v.rate 1 := by
  let o := observations T a.h
  let f := spoke μ W w m₀
  let z := Z
  let G (u : PosSupp w) := o.G S (z u).j+o.G S (z u).l
  let I := indicator (F := R) (fun i => dg i=D₀ ∨ Bridge dg W D₀ t₀ i)
  have g := finiteGraphonTests T leaf sat a.top
  have m : (ν).mass=(S).s := SupportIndexedMarkLawsAndMoments.posSuppIntegral_one T.face
  have vm : (Vμ).mass=1 := KKTToSection.vertexMoment_mass μ T.pos one
  have su : (S).s≤1/6 := leaf.2.1.size.2
  have ub (i : Fin n) : Bdd (f i) 1 := ⟨spoke_nonneg T (botMassPos T leaf) i,spoke_le_one T (botMassPos T leaf) i⟩
  have hp := monoBox (ν) m (f:=fun u => ((z u).kind.b+(z u).kind.Q)*f (z u).i) (b:=1) (fun u => by
    have h := ub (z u).i; cases (z u).kind <;> dsimp only [Kind.b,Kind.Q,Bdd] at * <;> grind only)
  have jp := monoBox (ν) m (f:=fun u => (z u).kind.b*f (z u).j+(z u).kind.n*f (z u).i) (b:=1) (fun u => by
    have h := ub (z u).i; have jh := ub (z u).j; cases (z u).kind <;> dsimp only [Kind.b,Kind.n,Bdd] at * <;> grind only)
  have Apos := g.vertex.interior.signs.1
  have AT : 3/50≤(S).A ∧ (S).T≤1 := by dsimp [State.A,State.T]; grind only
  have rates (i : Fin n) : Bdd (o.r S i) 17 ∧ Bdd (o.G S i) 1 := by
    obtain ⟨rn,en,eq,_,_⟩ := priceIdentities Apos (show (S).A+(S).q=1 by dsimp [State.A]; grind only)
      (show (S).A≤(S).q by have := g.vertex.interior.half; dsimp [State.A]; grind only)
      (g.vertex.price i).1 (g.vertex.price i).2
    change 0≤o.r S i at rn; change 0≤o.G S i at en
    change (S).A*o.r S i+(S).q*o.G S i=(S).T at eq
    have rg := mulL (show 3/50≤(S).A from AT.1) rn
    have eq1 := mulNN (Std.le_of_lt g.vertex.interior.signs.2.1) en
    have r0 := mulNN (Std.le_of_lt Apos) rn
    have tu : (S).T≤(S).q := by dsimp [State.T]; grind only
    exact ⟨⟨rn,by grind only⟩,⟨en,by
      apply Std.not_lt.mp; intro no
      have := OrderedRing.mul_lt_mul_of_pos_left no g.vertex.interior.signs.2.1; grind only⟩⟩
  have cap (u : PosSupp w) : Bdd (G u) 2 := by
    have ⟨x,y⟩ := (rates (z u).j).2; have ⟨x',y'⟩ := (rates (z u).l).2
    dsimp only [G,Bdd]; grind only
  have plus := (ν).add (fun u => (z u).kind.Q*G u) (fun u => (z u).kind.n*G u)
  have used := monoBox (ν) m (f:=fun u => (z u).kind.Q*G u+(z u).kind.n*G u) (b:=2) (fun u => by
    have h := cap u; cases (z u).kind <;> dsimp only [Kind.Q,Kind.n,Bdd] at * <;> grind only)
  have ec := monoBox (ν) m (f:=fun u => (z u).kind.n*G u) (b:=2) (fun u => by
    have h := cap u; cases (z u).kind <;> dsimp only [Kind.n,Bdd] at * <;> grind only)
  have ic (i : Fin n) : Bdd (I i) 1 := by unfold I indicator masked; split <;> constructor <;> grind only
  have oo := monoBox (Vμ) vm ic
  have rr := (Vμ).mono (fun i => mulL (ic i).2 (T.face.prices i).1)
  have pay : (Vμ).val pr=3*(S).s := T.face.balance
  have rr' : (Vμ).val (fun i => pr i*I i)≤3*(S).s := by
    simpa only [Semiring.mul_one,pay] using rr
  have r0 := (Vμ).nonneg (fun i => mulNN (T.face.prices i).1 (ic i).1)
  have lx (u : PosSupp w) : Bdd (leastRate S o (z u)) 17 := by
    have p := (rates (z u).i).1; have p' := (rates (z u).j).1; have p'' := (rates (z u).l).1
    unfold leastRate clip; dsimp only [Bdd] at *; grind only
  have least (kindW : Kind → R) (test : ∀ c, 0≤kindW c ∧ kindW c≤c.w) :
      Bdd ((ν).val (fun u => kindW (z u).kind*leastRate S o (z u))) 1 := by
    have ucap := (ν).mono (fun u =>
      Std.le_trans (mulL (lx u).2 (test (z u).kind).1) (mulR (test (z u).kind).2 (show (0:R)≤17 by grind only)))
    have e : (ν).val (fun u => (z u).kind.w*17)=17*(S).w := by
      rw [show (fun u : PosSupp w => (z u).kind.w*(17:R))=fun u => (17:R)*(z u).kind.w from
        funext fun _ => CommSemiring.mul_comm _ _,(ν).scale]
      exact congrArg (17*·) (finiteMarking T leaf sat a.top).neither
    rw [e] at ucap
    exact ⟨(ν).nonneg fun u => mulNN (test (z u).kind).1 (lx u).1,by grind only⟩
  have xc := least (fun c => c.n) (fun c => by cases c <;> dsimp [Kind.n,Kind.w] <;> grind only)
  have xu := least (fun c => c.w-c.n-c.φ) (fun c => by cases c <;> dsimp [Kind.n,Kind.w,Kind.φ] <;> grind only)
  refine ⟨?_,?_,?_,?_,?_,?_,xc,xu,?_,?_⟩
  · exact ⟨hp.1,Std.le_trans hp.2 (by grind only)⟩
  · exact ⟨jp.1,Std.le_trans jp.2 (by grind only)⟩
  · have u₀ := used.1; have u₁ := used.2
    rw [plus] at u₀ u₁
    exact ⟨u₀,Std.le_trans u₁ (by grind only)⟩
  · exact ⟨ec.1,Std.le_trans ec.2 (by grind only)⟩
  · exact ⟨r0,by change (Vμ).val _≤1/2; grind only⟩
  · exact ⟨oo.1,by change (Vμ).val I≤1; have := oo.2; grind only⟩
  · exact Std.le_refl _
  · change (0:R)≤1; grind only

private theorem posBox {x hi : R} (ub : x≤hi) (hi0 : 0≤hi) : Bdd (pos x) hi := by
  unfold pos Bdd; split <;> grind only

private theorem divBox {x d : R} (x0 : 0≤x) (cap : x≤d) : Bdd (x/d) 1 := by
  by_cases dp : 0<d
  · have eq : x/d*d=x := by rw [Field.div_eq_mul_inv,Semiring.mul_assoc,
      Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt dp)),Semiring.mul_one]
    exact ⟨Std.not_lt.mp (fun h => by have := OrderedRing.mul_lt_mul_of_pos_right h dp; grind only),
      Std.not_lt.mp (fun h => by have := OrderedRing.mul_lt_mul_of_pos_right h dp; grind only)⟩
  · have xz : x=0 := by grind only
    rw [xz,Field.div_eq_mul_inv,Semiring.zero_mul]; constructor <;> grind only

private def forkBody (p : State R) (v : Inputs R) (l : R) :=
  let den := p.A*l+K p
  let rp := fun an diff xi => pos (p.T*l*(diff+an)+xi*(l*p.Eall-p.c*K p))
  [eta p,v.lh,v.lj,v.hp,v.jp,(p.e+l)/p.b,v.pn,v.used,v.extra_e,v.R_act,v.O_act,
   larger (p.T*den) (p.q*p.q*l-p.A*den),rp (v.O_act-v.R_act) (p.c-1+3*p.s) p.A,
   rp v.R_act (p.m-p.c-3*p.s) p.q,rp v.O_act (p.m-1) 1,J2 p l,J3 p l,v.xc,v.xu]

private def forkIntervals : List (Int×Int) :=
  [(0,8400000),(0,100000000),(0,100000000),(0,16666670),(0,16666670),(0,100000000),
   (0,5000000),(0,50000000),(0,50000000),(0,50000000),(0,100000000),(0,100000000),
   (0,100000000),(0,100000000),(0,100000000),(0,100000000),(0,100000000),(0,100000000),(0,100000000)]

private theorem perspectiveBox {p : State R} {l : R} (lo : Bdd l (1/20)) (qq : Bdd p.q (94/100))
    (qpos : 0<p.q) (tn : 0≤p.T) (kk : Bdd (K p) (1/4)) :
    Bdd (J2 p l) 1 ∧ Bdd (J3 p l) 1 ∧ Bdd (larger (p.T*(p.A*l+K p)) (p.q*p.q*l-p.A*(p.A*l+K p))) 1 := by
  let D := p.A*l+K p
  let dx := pos (p.T*l-K p)
  have ⟨ln,lh⟩ := lo; have ⟨qn,qh⟩ := qq; have ⟨kn,kh⟩ := kk
  have ar : 3/50≤p.A ∧ p.A≤1 := by dsimp [State.A]; grind only
  have tq : p.T≤p.q := by dsimp [State.T]; grind only
  have ql := mulR (show p.q≤1 by grind only) ln
  have tl := mulR tq ln
  have al := mulR ar.2 ln
  have an := mulNN (show 0≤p.A by grind only) ln
  have dn : 0≤D := by dsimp only [D]; grind only
  have dh : D≤1 := by dsimp only [D]; grind only
  have qln := mulNN qn ln
  have xx : Bdd dx (p.q*l) := posBox (by grind only) qln
  have xa : dx≤p.A := by have := xx.2; grind only
  have sq := Std.le_trans (mulR xx.2 xx.1) (mulL xa qln)
  have den := mulL (show p.A*l≤D by dsimp only [D]; grind only) qn
  have j2 := divBox (mulNN xx.1 xx.1) (show dx*dx≤p.q*D by grind only)
  have conc := mulR (show p.q*l≤p.A by grind only) ln
  have j3 := divBox (mulNN qln ln) (show p.q*l*l≤D by dsimp only [D]; grind only)
  refine ⟨j2,posBox (by change p.q*l*l/D-l≤1; have := j3.2; grind only) (by grind only),?_⟩
  have td := mulR (show p.T≤1 by grind only) dn
  have td0 := mulNN tn dn
  have aa := mulNN (show 0≤p.A by grind only) dn
  have qr := mulL (show p.q*l≤l by grind only) qn
  change Bdd (larger (p.T*D) (p.q*p.q*l-p.A*D)) 1; unfold larger Bdd; split <;> grind only

private theorem anchorPosBox {p : State R} {l a xi : R} (lm : Bdd l (1/20)) (tm : Bdd p.T 1)
    (am : a≤2) (xm : Bdd xi 1) (ee : p.Eall≤1) (cn : 0≤p.c) (kn : 0≤K p) :
    Bdd (pos (p.T*l*a+xi*(l*p.Eall-p.c*K p))) 1 := by
  have tl := mulR tm.2 lm.1
  have aa := mulL am (mulNN tm.1 lm.1)
  have ck := mulNN cn kn
  have le := mulL ee lm.1
  have ex := mulL (show l*p.Eall-p.c*K p≤l by grind only) xm.1
  have xl := mulR xm.2 lm.1
  apply posBox _ (by grind only); have := lm.2; grind only

private theorem modeMasses (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T) (rest : Inputs R)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let v := observedInputs T a rest
    actualN S v r=(sample T).n ∧ actualPhi S v o r=(sample T).φ ∧
      actualMiss S v o r=roleMass w (Missed k μ W t₀ (r==.once)) := by
  let v := observedInputs T a rest
  have f := finiteRoleMasses T leaf
  have eN : actualN S v r=centerMass T := by
    by_cases c : r=.center
    · simp only [actualN,c,ite_true]; rfl
    · rw [actualN,ite_eq_right c,Semiring.zero_mul,physical_noCenter T leaf sat q fr guard c]
  have eF : actualPhi S v o r=flatMass T := by
    cases o with
    | low => simp only [actualPhi,fr,MiddleOrder.toBool]; rfl
    | high =>
      have h := high_means_no_flat (finiteGraphonTests T leaf sat a.top) ord
      rw [f.2] at h; simp only [actualPhi,fr,MiddleOrder.toBool,h,Semiring.zero_mul]; rfl
  refine ⟨eN.trans f.1.symm,eF.trans f.2.symm,?_⟩
  change actualMiss S v o r=_
  rw [missed_mass T]; unfold actualMiss; rw [eN,eF]
  change (if r==.once then (S).w-centerMass T else (S).w-centerMass T-flatMass T) =
    (S).w-centerMass T-(if r==.once then 0 else flatMass T)
  split <;> grind only

private theorem forkFits (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o) (guard : StrictRole S (blindMass T) (centerMass T) r)
    {tail : List (Int×Int)} {ys : List R} (ft : Fits tail ys) :
    let v := physicalInputs T a
    Fits (forkIntervals++tail) (forkBody S v (actualMiss S v o r)++ys) := by
  let v := physicalInputs T a
  let l := actualMiss S v o r
  have g := finiteGraphonTests T leaf sat a.top
  obtain ⟨ds,ss,win,_⟩ := score_mass_band T leaf b band
  obtain ⟨kn,eb⟩ := HalfSupportToBand0.anchor_payments T leaf q sat
  obtain ⟨qq,gg,xx,bb,_⟩ := rootBoxes g (finitePaidMarginal T a.h)
    (by have := ds.1; grind only) ds.2 ss.1 leaf.2.1.size.2 (by dsimp only [K] at kn; grind only) eb
  have wh := window_upper b win
  obtain ⟨ph,pj,used,ec,rr,oo,xc,xu,rate⟩ := extra_bounds T leaf sat a qq.2 wh
  obtain ⟨nn,ff,nf,pn,pu⟩ := markedAuxiliaryBounds g
  obtain ⟨en,ef,em⟩ := modeMasses T leaf sat q a (forkExtras T a) o r fr ord guard
  change actualN S v r=_ at en; change actualPhi S v o r=_ at ef; change l=_ at em
  have lc : Bdd l (1/20) := by
    dsimp only [l,actualMiss]; rw [en,ef]; split <;> constructor <;> grind only
  have su : (S).s≤1/6 := leaf.2.1.size.2
  have dt0 := ds.1; have dt1 := ds.2; have sn := ss.1; have qlo := qq.1; have qu := qq.2
  have gl := gg.1; have gh := gg.2; have xlo := xx.1; have xhi := xx.2; have bp := bb.1
  have ww : 0≤(S).w := by grind only
  have ap : 0<(S).A := g.vertex.interior.signs.1
  have tp : 0<(S).T := by change 0<2*q₀-1; grind only
  have tq : (S).T≤1 := by dsimp [State.T]; grind only
  have a1 : (S).A≤1 := by dsimp [State.A]; grind only
  have gr := mulR a1 (show 0≤(S).g by grind only)
  have ds0 := mulNN (show 0≤(S).d by grind only) (show 0≤(S).s by grind only)
  have kh : K S≤1/4 := by dsimp only [K]; grind only
  have qq' : Bdd (S).q (94/100) := ⟨by grind only,qu⟩
  obtain ⟨j2,j3,jnum⟩ := perspectiveBox lc qq' (by grind only) (Std.le_of_lt tp) ⟨kn,kh⟩
  have forkEq : 2*(S).A*K S<(S).T*(S).a := by cases r <;> first | contradiction | exact guard.2.2.1
  obtain ⟨eq,eq2⟩ := forkEtaRows S tp forkEq
  change (S).T*eta S=(S).A*K S at eq; change 2*eta S≤(S).a at eq2
  have eta0 : 0≤eta S := Std.not_lt.mp fun neg => by
    have := OrderedRing.mul_lt_mul_of_pos_left neg tp; have := mulNN (Std.le_of_lt ap) kn; grind only
  have au : (S).a≤1/6 := by dsimp [State.a]; grind only
  have bpos := botMassPos T leaf
  have lhb : Bdd v.lh 1 := ⟨spoke_nonneg T bpos a.hmin,spoke_le_one T bpos a.hmin⟩
  have ljb : Bdd v.lj 1 := ⟨spoke_nonneg T bpos a.jmin,spoke_le_one T bpos a.jmin⟩
  have jb : Bridge dg W D₀ t₀ a.j := ⟨a.mid,a.h,a.top,a.hit⟩
  have r101 := (a.booked _ (physicalOnceFlat T leaf sat q jb guard)).1
  have epos : 0≤(S).e := (finiteUniversalRows T leaf sat q a r guard).2.2.2.2.2.2.2.2.1
  have projBound : (S).e+l≤(S).b*(v.ah+v.aj-1) := by
    dsimp only [Formula.r101] at r101; change _≤(S).b*(spoke μ W w m₀ a.h+spoke μ W w m₀ a.j-1); rw [em]; grind only
  obtain ⟨pf0,_,_,pfu⟩ := shared_fraction (show 0<(S).b by grind only) epos lc.1 projBound
  have ah1 : v.ah≤1 := spoke_le_one T bpos _
  have aj1 : v.aj≤1 := spoke_le_one T bpos _
  have mm : 0≤(S).m ∧ (S).m≤1 := by dsimp [State.m]; grind only
  have mhi : (S).M≤1 := by dsimp [State.M,State.D,State.m]; grind only
  have np := mulR mhi nn
  have be : (S).β≤3/2 ∧ 0≤(S).β := by dsimp [State.β]; grind only
  have cs := mulR be.1 (show 0≤(S).s by grind only); have cz := mulNN be.2 (show 0≤(S).s by grind only)
  have c : 0≤(S).c ∧ (S).c≤1/2 := by dsimp [State.c]; grind only
  have ee : (S).Eall≤1 := by have := mulNN qq'.1 mm.1; dsimp [State.Eall,State.Γ]; grind only
  have rp₁ := anchorPosBox (p:=S) lc ⟨Std.le_of_lt tp,tq⟩
    (show (S).c-1+3*(S).s+(v.O_act-v.R_act)≤2 by have := oo.2; have := rr.1; grind only)
    ⟨Std.le_of_lt ap,a1⟩ ee c.1 kn
  have rp₂ := anchorPosBox (p:=S) lc ⟨Std.le_of_lt tp,tq⟩
    (show (S).m-(S).c-3*(S).s+v.R_act≤2 by have := rr.2; grind only)
    ⟨qq'.1,by grind only⟩ ee c.1 kn
  have rp₃ := anchorPosBox (p:=S) lc ⟨Std.le_of_lt tp,tq⟩
    (show (S).m-1+v.O_act≤2 by have := oo.2; grind only) (show Bdd (1:R) 1 by constructor <;> grind only) ee c.1 kn
  change 0≤v.ah+v.aj-1-((S).e+l)/(S).b at pfu
  change Fits (forkIntervals++tail) (forkBody S v l++ys)
  let cv {x : R} (h : Bdd x 1) : Int.cast (0:Int)≤100000000*x ∧ 100000000*x≤Int.cast (100000000:Int) := by
    obtain ⟨_,_⟩ := h; change (0:R)≤100000000*x ∧ 100000000*x≤100000000; grind only
  let hf {x : R} (h : Bdd x (1/2)) : Int.cast (0:Int)≤100000000*x ∧ 100000000*x≤Int.cast (50000000:Int) := by
    obtain ⟨_,_⟩ := h; change (0:R)≤100000000*x ∧ 100000000*x≤50000000; grind only
  let fee {x : R} (h : Bdd x (1/6)) : Int.cast (0:Int)≤100000000*x ∧ 100000000*x≤Int.cast (16666670:Int) := by
    obtain ⟨_,_⟩ := h; change (0:R)≤100000000*x ∧ 100000000*x≤16666670; grind only
  refine ⟨?_,cv lhb,cv ljb,fee ph,fee pj,cv ⟨pf0,by grind only⟩,?_,hf used,hf ec,hf rr,
    cv oo,cv jnum,cv rp₁,cv rp₂,cv rp₃,cv j2,cv j3,cv xc,cv xu,ft⟩
  · change (0:R)≤100000000*eta S ∧ 100000000*eta S≤8400000; grind only
  · change (0:R)≤100000000*(sample T).Pn dg ∧ 100000000*(sample T).Pn dg≤5000000; grind only

private def prepend {α : Type} (flag : Bool) (x : α) (xs : List α) := if flag then x::xs else xs

private theorem fits_prepend (flag : Bool) {i : Int×Int} {x : R} {bs : List (Int×Int)} {xs : List R}
    (now : Int.cast i.1≤100000000*x ∧ 100000000*x≤Int.cast i.2) (later : Fits bs xs) :
    Fits (prepend flag i bs) (prepend flag x xs) := by cases flag <;> first | exact later | exact ⟨now,later⟩

private def forkTailBounds (b : Fin 8) (h : HalfIdx) (br : BranchIdx) :=
  let ctr := role br == .center
  let iv := (0,(massWindow b.succ).2)
  prepend ctr iv (prepend (h==.low) iv ([(0,3000000),(0,88000000)]++
    (forkIntervals++prepend ctr (0,100000000) [])))
private def forkTailValues (p : State R) (v : Inputs R) (h : HalfIdx) (br : BranchIdx) :=
  let ctr := role br == .center
  prepend ctr v.n (prepend (h==.low) v.phi ([v.adj,v.u_pr]++
    (forkBody p v (actualMiss p v (middle h) (role br))++prepend ctr v.rate [])))

set_option maxRecDepth 8192 in
private theorem fork_layout (p : State R) (v : Inputs R) (b : Fin 8) (h : HalfIdx) (br : BranchIdx)
    (fr : fork (role br)=true) :
    Leaf4Bands1To8.bounds b h br=sharedBounds b++forkTailBounds b h br ∧
      coordinates p v (middle h) (role br)=sharedValues p v++forkTailValues p v h br := by
  cases h <;> match br with
    | 0 | 1 | 2 => contradiction
    | 3 | 4 | 5 => exact ⟨rfl,rfl⟩

/-- Every primitive, including the actual Jensen numerator, perspective costs and positive
parts, on any of the 96 native roots when its physical order, role and band hold. -/
theorem primitiveBox_all96 (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (h : HalfIdx) (br : BranchIdx) (ord : StrictOrder S (middle h))
    (guard : StrictRole S (blindMass T) (centerMass T) (role br)) :
    PrimitiveBox (nativeRoot b.succ h br) (assignment S (physicalInputs T a) h br) := by
  by_cases nr : br.val<3
  · exact primitiveBox_nonfork T leaf sat q b band a (forkExtras T a) h br nr
  have fr : fork (role br)=true := by match br with | 0 | 1 | 2 => contradiction | 3 | 4 | 5 => rfl
  let v := physicalInputs T a
  let ctr := role br == .center
  have rm := finiteRoleMasses T leaf
  obtain ⟨nn,ff,nf,_⟩ := markedAuxiliaryBounds (finiteGraphonTests T leaf sat a.top)
  have ne : v.n=(sample T).n := rm.1.symm
  have fe : v.phi=(sample T).φ := rm.2.symm
  have win := band.1.2
  have N : Int.cast (0:Int)≤100000000*v.n ∧ 100000000*v.n≤Int.cast (massWindow b.succ).2 := by
    rw [ne]; change (0:R)≤_ ∧ _; grind only
  have F : Int.cast (0:Int)≤100000000*v.phi ∧ 100000000*v.phi≤Int.cast (massWindow b.succ).2 := by
    rw [fe]; change (0:R)≤_ ∧ _; grind only
  have rate : Int.cast (0:Int)≤100000000*v.rate ∧ 100000000*v.rate≤Int.cast (100000000:Int) := by
    change (0:R)≤100000000*0 ∧ 100000000*0≤100000000; grind only
  have last : Fits (prepend ctr (0,100000000) []) (prepend ctr v.rate []) :=
    fits_prepend ctr rate (show Fits [] [] from trivial)
  have body := forkFits T leaf sat q a b band (middle h) (role br) fr ord guard last
  obtain ⟨_,adj,up⟩ := physical_bounds T leaf sat q b band a (forkExtras T a) (tail:=[]) (xs:=[]) trivial
  have tail : Fits (forkTailBounds b h br) (forkTailValues S v h br) :=
    fits_prepend ctr N (fits_prepend (h==.low) F ⟨adj,up,body⟩)
  obtain ⟨bl,vl⟩ := fork_layout S v b h br fr
  intro j i hi; rw [primitiveInterval_eq,bl] at hi
  change _≤100000000*(coordinates S v (middle h) (role br))[j]?.getD 0 ∧
    100000000*(coordinates S v (middle h) (role br))[j]?.getD 0≤_
  rw [vl]; exact fits_at (physical_bounds T leaf sat q b band a (forkExtras T a) tail).1 j i hi

private def reciprocalBlock (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :=
  let l := actualMiss p v o r
  [(164,r164 p.T p.Q p.w (p.w-actualN p v r) p.E p.A (J2 p l) (J3 p l)),
   (165,r165 p.q v.low p.Γ p.A (J2 p l) (H₀ p) p.T p.w (actualPhi p v o r) p.N p.Z)]

set_option maxRecDepth 8192 in
private theorem reciprocal_layout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    let rows := emitted p (physicalBand b) o r v
    (rows.drop (rows.length-(if r=.center then 14 else 10))).take 2=reciprocalBlock p v o r := by
  dsimp only; rw [sameEmitted]; cases r <;> cases o <;> first | rfl | contradiction

/-- R164 and R165 themselves, without a separate `ReciprocalSection` hypothesis. -/
theorem emitted_reciprocal (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let rows := emitted S (physicalBand b) o r (physicalInputs T a)
    ∀ z∈(rows.drop (rows.length-(if r=.center then 14 else 10))).take 2, 0≤z.2 := by
  let v := physicalInputs T a
  let g := finiteGraphonTests T leaf sat a.top
  let pairs := finitePairPrices T a.h
  have cs : (S).Q<(S).α+(S).b := guardCheap T guard (by cases r <;> first | rfl | contradiction)
  let tc := finiteTopCheap T leaf sat a.top true (fun _ => cs)
  have cc (i : PosSupp w) (c : (Z i).kind=.center) : (observations T a.h).price (Z i).i≤(S).A :=
    physical_bridge_cheap T leaf sat ((mark5_placement T leaf i).2.2 c).1
  have jb : Bridge dg W D₀ t₀ a.j := ⟨a.mid,a.h,a.top,a.hit⟩
  obtain ⟨rr,rs,rt,m,u,w',sec⟩ := finiteReciprocalSection T leaf sat a (physicalOnceFlat T leaf sat q jb guard)
  have first := row164 g pairs tc cc sec
  have second := row165 g (finitePaidMarginal T a.h) (finiteMissSection T a.h) pairs tc sec
  obtain ⟨en,ef,_⟩ := modeMasses T leaf sat q a (forkExtras T a) o r fr ord guard
  change actualN S v r=_ at en; change actualPhi S v o r=_ at ef
  have mass : actualMiss S v o r=keptMass S (sample T).n (sample T).φ (r==.once) := by
    unfold actualMiss keptMass; rw [en,ef]
  dsimp only; intro z hz; rw [reciprocal_layout S v b o r fr] at hz
  change z∈reciprocalBlock S v o r at hz
  simp only [reciprocalBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh <;> rw [hh]
  · dsimp only; rw [mass,en]; exact first
  · dsimp only; rw [mass,ef]; exact second

/-- The native exclusion forces a genuinely negative remaining occurrence on this physical
point. This locates the missing contradiction, without assuming that any pending row is paid. -/
theorem negative_remaining_occurrence (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (a : ProbePair T) (h : HalfIdx) (br : BranchIdx) (ord : StrictOrder S (middle h))
    (guard : StrictRole S (blindMass T) (centerMass T) (role br)) :
    let rows := emitted S (physicalBand b) (middle h) (role br) (physicalInputs T a)
    ∃ z∈rows.drop (beforeWindow (role br)), z.2<0 := by
  let v := physicalInputs T a
  let rows := emitted S (physicalBand b) (middle h) (role br) v
  let stop := beforeWindow (role br)
  have pre := emitted_before_window T leaf sat q b band a (middle h) ord (role br) guard (forkExtras T a)
  apply byContradiction; intro none
  apply Leaf4Bands1To8.Closure.excluded S v b h br (primitiveBox_all96 T leaf sat q b band a h br ord guard)
  intro z hz
  have mem : z∈rows.take stop++rows.drop stop := by rw [List.take_append_drop]; exact hz
  rcases List.mem_append.mp mem with l|r
  · exact pre z l
  · exact Std.not_lt.mp (fun neg => none ⟨z,r,neg⟩)

/-- On each occupied upper band the physical order/role exists and the native checker
forces a negative occurrence beyond the prefix on that same observed table. -/
def UpperBandProgress : Prop :=
  Leaf → Sat → 1/2<q₀ →
  ∀ b : Fin 8, AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w →
    ∃ (a : ProbePair T) (h : HalfIdx) (br : BranchIdx),
      StrictOrder S (middle h) ∧ StrictRole S (blindMass T) (centerMass T) (role br) ∧
      PrimitiveBox (nativeRoot b.succ h br) (assignment S (physicalInputs T a) h br) ∧
      ∃ z∈(emitted S (physicalBand b) (middle h) (role br) (physicalInputs T a)).drop
        (beforeWindow (role br)), z.2<0

theorem finite_upper_band_progress : UpperBandProgress T := by
  intro leaf sat q b band
  obtain ⟨a⟩ := probes_exist T leaf
  obtain ⟨o,r,ord,guard,_⟩ := finiteMeasuredDispatch T leaf sat
  obtain ⟨h,hh⟩ : ∃ h, middle h=o := by
    cases o <;> first | exact ⟨.low,rfl⟩ | exact ⟨.high,rfl⟩
  obtain ⟨br,hbr⟩ : ∃ br, role br=r := by
    cases r with
    | noncheap => exact ⟨0,rfl⟩
    | noforkcheap => exact ⟨1,rfl⟩
    | smallH => exact ⟨2,rfl⟩
    | empty => exact ⟨3,rfl⟩
    | once => exact ⟨4,rfl⟩
    | center => exact ⟨5,rfl⟩
  subst o; subst r
  exact ⟨a,h,br,ord,guard,primitiveBox_all96 T leaf sat q b band a h br ord guard,
    negative_remaining_occurrence T leaf sat q b band a h br ord guard⟩

end Geometry

/-- Pull back only the proved upper-band conclusion to the original positive support. -/
theorem halfSupport_upper_band_progress {n : Nat} {β B : R} {Y : Step n}
    (half : HalfDensityMaximizerBridge.HalfSupport β B Y) :
    ∃ (k : Nat) (e : Fin k → Fin n), (∀ a b, e a=e b → a=b) ∧
      (∀ i, 0<Y.1 i ↔ ∃ a, e a=i) ∧
      let μ := fun a => Y.1 (e a)
      let W := fun a b => Y.2 (e a) (e b)
      ∃ (best : JointMax β (μ,W)) (w : List (R × Triple k))
        (T : EqualRowCostFaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w
          (1/2-β*totalMarkedMass w)), density μ W=1/2 ∧ UpperBandProgress T := by
  obtain ⟨k,e,inj,sur,best,w,den,_,T,_⟩ := halfSupport_table half
  exact ⟨k,e,inj,sur,best,w,T,den,finite_upper_band_progress T⟩

end Erdos1033.HalfSupportToBands1To8Complete
