import Erdos1033.UnconditionalAdmissibleKKT
import Erdos1033.FiniteGraphToPositiveMassKKT
import Erdos1033.KKTMarkedGraphonToSectionData

/-!
# Step KKT to Master Selected Bridge

This module is a direct adapter from finite-step `FaceKKT` data to
`MasterGlue.Selected`, `Leaf4RawBills`, `MarkedToLP`, and
`KKTMarkedGraphonToSectionData.Leaf4MarkedStep`.

The bridge deliberately avoids all-pair complementarity. It proves the required
second-moment and price-mass bounds from occupied-edge signs, indexes marked
integrals only by positive-weight support triples, supplies the compatible
bottom-edge opening mask, and aligns the resulting data with the section-level
KKT interfaces. Explicit finite examples record the non-vacuity of the weaker
`FaceKKT` hypotheses and the failure of stronger all-pair alternatives.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace Erdos1033.StepKKTToMasterSelectedBridge

open Lean.Grind Classical
open Erdos1033.FiniteGraphToStarLaws
open Erdos1033.ExtremalKKT
open Erdos1033.StepGraphonMaximizationToKKT
open Erdos1033.UnconditionalAdmissibleKKT
open Erdos1033.FiniteGraphToPositiveMassKKT
open Erdos1033.KKTToSection
open EndToEndBridgeV3 (realY0)

local notation "R" => Erdos1033.Real1033

/-!
================================================================================
SECTION 0: PRIVATE ALGEBRAIC & INTEGRAL HELPERS OVER `Real1033`
================================================================================
-/

section Helpers

variable {K : Nat}

private theorem mean_const_r (μ : Fin K → R) (one : fsum μ = 1) (c : R) :
    mean μ (fun _ => c) = c := by
  unfold mean
  rw [fsum_congr (g := fun i => c * μ i) (fun _ => by grind only), fsum_scale, one]
  grind only

private theorem mean_add_r (μ f g : Fin K → R) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => μ i * f i + μ i * g i) (fun _ => by grind only), fsum_add]

private theorem mean_sub_r (μ f g : Fin K → R) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => μ i * f i + (-1 : R) * (μ i * g i)) (fun _ => by grind only),
    fsum_add, fsum_scale]
  grind only

private theorem mean_scale_r (μ : Fin K → R) (a : R) (f : Fin K → R) :
    mean μ (fun i => a * f i) = a * mean μ f := by
  unfold mean
  rw [fsum_congr (g := fun i => a * (μ i * f i)) (fun _ => by grind only), fsum_scale]

private theorem mean_mono_r {μ f g : Fin K → R} (hp : ∀ i, 0 < μ i) (h : ∀ i, f i ≤ g i) :
    mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i))

private theorem mean_nonneg_r {μ f : Fin K → R} (hp : ∀ i, 0 < μ i) (h : ∀ i, 0 ≤ f i) :
    0 ≤ mean μ f := by
  have h0 : mean μ (fun _ => (0 : R)) ≤ mean μ f := mean_mono_r hp h
  have hz : mean μ (fun _ => (0 : R)) = 0 := by
    unfold mean; simp only [Semiring.mul_zero, fsum_const]
  rw [hz] at h0
  exact h0

private theorem mean_swap_r (μ : Fin K → R) (f : Fin K → Fin K → R) :
    mean μ (fun i => mean μ (f i)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (μ i) (fun j => μ j * f i j)).symm), fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem exists_of_mean_lt_r {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (f : Fin K → R) (c : R) (hlt : mean μ f < c) : ∃ i, f i < c := by
  apply Classical.byContradiction
  intro hno
  have hge : ∀ i, c ≤ f i := fun i => Std.not_lt.mp fun h => hno ⟨i, h⟩
  have hle := mean_mono_r hp hge
  rw [mean_const_r μ one c] at hle
  exact Std.not_lt_of_ge hle hlt

private theorem sq_nonneg_r (x : R) : 0 ≤ x * x := by
  rcases Std.le_total (a := (0 : R)) (b := x) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind only
    have hp := OrderedRing.mul_nonneg hn hn
    grind only

private theorem sq_pos_of_ne_zero_r {x : R} (hne : x ≠ 0) : 0 < x * x := by
  rcases Std.lt_trichotomy x 0 with hlt | heq | hgt
  · have hn : 0 < -x := by grind only
    have hp := OrderedRing.mul_pos hn hn
    grind only
  · exact (hne heq).elim
  · exact OrderedRing.mul_pos hgt hgt

private theorem tripleIntegral_congr_r (m : Triple K → R) {f g : Triple K → R}
    (h : ∀ t, f t = g t) : tripleIntegral m f = tripleIntegral m g := by
  unfold tripleIntegral
  refine fsum_congr fun i => fsum_congr fun j => fsum_congr fun k => ?_
  rw [h (i, j, k)]

private theorem tripleIntegral_add_r (m f g : Triple K → R) :
    tripleIntegral m (fun t => f t + g t) = tripleIntegral m f + tripleIntegral m g := by
  unfold tripleIntegral
  have step (i j : Fin K) :
      (fsum fun k => m (i, j, k) * (f (i, j, k) + g (i, j, k))) =
      (fsum fun k => m (i, j, k) * f (i, j, k)) +
      (fsum fun k => m (i, j, k) * g (i, j, k)) := by
    rw [fsum_congr (g := fun k => m (i, j, k) * f (i, j, k) + m (i, j, k) * g (i, j, k))
      (fun _ => by grind only), fsum_add]
  rw [fsum_congr fun i => fsum_congr fun j => step i j]
  rw [fsum_congr fun i => fsum_add _ _, fsum_add]

private theorem tripleIntegral_sub_r (m f g : Triple K → R) :
    tripleIntegral m (fun t => f t - g t) = tripleIntegral m f - tripleIntegral m g := by
  unfold tripleIntegral
  have step (i j : Fin K) :
      (fsum fun k => m (i, j, k) * (f (i, j, k) - g (i, j, k))) =
      (fsum fun k => m (i, j, k) * f (i, j, k)) +
      (-1 : R) * (fsum fun k => m (i, j, k) * g (i, j, k)) := by
    rw [← fsum_scale, ← fsum_add]
    exact fsum_congr fun _ => by grind only
  rw [fsum_congr fun i => fsum_congr fun j => step i j]
  rw [fsum_congr fun i => by rw [fsum_add, fsum_scale]]
  rw [fsum_add, fsum_scale]
  grind only

private theorem tripleIntegral_scale_r (m : Triple K → R) (c : R) (f : Triple K → R) :
    tripleIntegral m (fun t => c * f t) = c * tripleIntegral m f := by
  unfold tripleIntegral
  rw [fsum_congr fun i => fsum_congr fun j =>
    (fsum_congr (g := fun k => c * (m (i, j, k) * f (i, j, k))) fun _ => by grind only).trans
      (fsum_scale c _)]
  rw [fsum_congr fun i => fsum_scale c _, fsum_scale c _]

private theorem tripleIntegral_const_r (m : Triple K → R) (c : R) :
    tripleIntegral m (fun _ => c) = c * tripleIntegral m (fun _ => 1) := by
  rw [← tripleIntegral_scale_r]
  exact tripleIntegral_congr_r m fun _ => by grind only

private theorem tripleIntegral_nonneg_r {m f : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (hf : ∀ t, 0 ≤ f t) : 0 ≤ tripleIntegral m f := by
  unfold tripleIntegral
  exact fsum_nonneg fun i => fsum_nonneg fun j => fsum_nonneg fun k =>
    OrderedRing.mul_nonneg (hm (i, j, k)) (hf (i, j, k))

private theorem tripleIntegral_mono_on_supp_r {m f g : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (h : ∀ t, 0 < m t → f t ≤ g t) :
    tripleIntegral m f ≤ tripleIntegral m g := by
  unfold tripleIntegral
  refine fsum_mono fun i => fsum_mono fun j => fsum_mono fun k => ?_
  by_cases hp : 0 < m (i, j, k)
  · exact OrderedRing.mul_le_mul_of_nonneg_left (h (i, j, k) hp) (Std.le_of_lt hp)
  · have hz : m (i, j, k) = 0 := Std.le_antisymm (Std.not_lt.mp hp) (hm (i, j, k))
    rw [hz, Semiring.zero_mul, Semiring.zero_mul]
    exact Std.le_refl _

private theorem tripleIntegral_congr_on_supp_r {m f g : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (h : ∀ t, 0 < m t → f t = g t) :
    tripleIntegral m f = tripleIntegral m g :=
  Std.le_antisymm
    (tripleIntegral_mono_on_supp_r hm fun t ht => Std.le_of_eq (h t ht))
    (tripleIntegral_mono_on_supp_r hm fun t ht => Std.le_of_eq (h t ht).symm)

private theorem exists_of_tripleIntegral_pos_r {m f : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (hf : ∀ t, 0 ≤ f t) (hpos : 0 < tripleIntegral m f) :
    ∃ t, 0 < m t ∧ 0 < f t := by
  have hnn1 : ∀ i : Fin K, 0 ≤ fsum fun j => fsum fun k => m (i, j, k) * f (i, j, k) :=
    fun i => fsum_nonneg fun j => fsum_nonneg fun k =>
      OrderedRing.mul_nonneg (hm (i, j, k)) (hf (i, j, k))
  obtain ⟨i, hi⟩ := (fsum_pos_iff hnn1).mp hpos
  have hnn2 : ∀ j : Fin K, 0 ≤ fsum fun k => m (i, j, k) * f (i, j, k) :=
    fun j => fsum_nonneg fun k => OrderedRing.mul_nonneg (hm (i, j, k)) (hf (i, j, k))
  obtain ⟨j, hj⟩ := (fsum_pos_iff hnn2).mp hi
  have hnn3 : ∀ k : Fin K, 0 ≤ m (i, j, k) * f (i, j, k) :=
    fun k => OrderedRing.mul_nonneg (hm (i, j, k)) (hf (i, j, k))
  obtain ⟨k, hk⟩ := (fsum_pos_iff hnn3).mp hj
  have hmp : 0 < m (i, j, k) := by
    apply Std.not_le.mp; intro hle
    have hz : m (i, j, k) = 0 := Std.le_antisymm hle (hm (i, j, k))
    rw [hz, Semiring.zero_mul] at hk; exact Std.lt_irrefl hk
  have hfp : 0 < f (i, j, k) := by
    apply Std.not_le.mp; intro hle
    have hz : f (i, j, k) = 0 := Std.le_antisymm hle (hf (i, j, k))
    rw [hz, Semiring.mul_zero] at hk; exact Std.lt_irrefl hk
  exact ⟨(i, j, k), hmp, hfp⟩

private theorem multiplicity_nonneg_r (a : Fin K) (t : Triple K) :
    0 ≤ (multiplicity a t : R) := by
  unfold multiplicity slots
  have h1 : 0 ≤ (if a = t.1 then (1 : R) else 0) := by split <;> grind only
  have h2 : 0 ≤ (if a = t.2.1 then (1 : R) else 0) := by split <;> grind only
  have h3 : 0 ≤ (if a = t.2.2 then (1 : R) else 0) := by split <;> grind only
  change 0 ≤ (if a = t.1 then (1 : R) else 0) + (if a = t.2.1 then (1 : R) else 0) +
    (if a = t.2.2 then (1 : R) else 0)
  grind only

private theorem multiplicity_pos_iff_r (a : Fin K) (t : Triple K) :
    0 < (multiplicity a t : R) ↔ t.1 = a ∨ t.2.1 = a ∨ t.2.2 = a := by
  unfold multiplicity slots
  change 0 < (if a = t.1 then (1 : R) else 0) + (if a = t.2.1 then (1 : R) else 0) +
    (if a = t.2.2 then (1 : R) else 0) ↔ _
  by_cases h1 : a = t.1 <;> by_cases h2 : a = t.2.1 <;> by_cases h3 : a = t.2.2
  all_goals simp only [h1, h2, h3, ite_true, ite_false]
  all_goals constructor
  all_goals intro h
  all_goals first
    | exact Or.inl h1.symm
    | exact Or.inr (Or.inl h2.symm)
    | exact Or.inr (Or.inr h3.symm)
    | grind only
    | (rcases h with rfl | rfl | rfl <;> contradiction)

private theorem tight_of_face_weight_pos {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) {t : Triple K} (ht : 0 < weightAt w t) :
    Tight μ W β t := by
  apply Classical.byContradiction
  intro hnt
  have hz := (face.table t).2 hnt
  rw [hz] at ht
  exact Std.lt_irrefl ht

private theorem realY0_lt_1463878 : realY0 < (1463878 : R) / 1000000 := by
  have hc := EndToEndBridgeV3.real1033_cutoff_chain
  exact Std.lt_trans hc.2.2.2.2.1 (Std.lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1)

private theorem realY0_le_183_div_125 : realY0 ≤ (183 : R) / 125 := by
  have h := realY0_lt_1463878; grind only

private theorem realY0_lt_three_halves : realY0 < (3 : R) / 2 := by
  have h := realY0_lt_1463878; grind only

end Helpers

/-!
================================================================================
SECTION 1: FINITE EXTREMIZERS, `botStrictMask`, & EXACT MEASURE/PRICE NORMALIZATION
================================================================================
-/

section AnchorsMasksAndNormalization

variable {K : Nat}

/-- Any normalized distribution `fsum μ = 1` on `Fin K` forces `0 < K`. -/
theorem pos_of_fsum_one {μ : Fin K → R} (one : fsum μ = 1) : 0 < K := by
  cases K with
  | zero =>
      change (0 : R) = 1 at one
      grind only
  | succ _ => omega

/-- Exact argmin of a real-valued function on nonempty `Fin K`. -/
def argMinAux : (n : Nat) → 0 < n → (Fin n → R) → Fin n
  | 0, h, _ => (Nat.lt_irrefl 0 h).elim
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | m + 2, _, f =>
      let prev := argMinAux (m + 1) (Nat.succ_pos m) (fun i => f i.castSucc)
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      if f last < f prev.castSucc then last else prev.castSucc

theorem argMin_le : ∀ {n : Nat} (hn : 0 < n) (f : Fin n → R) (i : Fin n),
    f (argMinAux n hn f) ≤ f i
  | 0, h, _, _ => (Nat.lt_irrefl 0 h).elim
  | 1, _, _, ⟨0, _⟩ => Std.le_refl _
  | m + 2, _, f, i => by
      dsimp only [argMinAux]
      have hprev : ∀ j : Fin (m + 1),
          f (argMinAux (m + 1) (Nat.succ_pos m) (fun k => f k.castSucc)).castSucc ≤
            f j.castSucc :=
        fun j => argMin_le (Nat.succ_pos m) (fun k => f k.castSucc) j
      split
      · rename_i hlt
        by_cases hi : i.val < m + 1
        · exact Std.le_trans (Std.le_of_lt hlt) (hprev ⟨i.val, hi⟩)
        · have heq : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
            Fin.ext (by change i.val = m + 1; have := i.isLt; omega)
          rw [heq]; exact Std.le_refl _
      · rename_i hge
        by_cases hi : i.val < m + 1
        · exact hprev ⟨i.val, hi⟩
        · have heq : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
            Fin.ext (by change i.val = m + 1; have := i.isLt; omega)
          rw [heq]; exact Std.not_lt.mp hge

/-- Exact argmax of a real-valued function on nonempty `Fin K`. -/
def argMaxAux (hn : 0 < K) (f : Fin K → R) : Fin K :=
  argMinAux K hn (fun i => -f i)

theorem le_argMax (hn : 0 < K) (f : Fin K → R) (i : Fin K) :
    f i ≤ f (argMaxAux hn f) := by
  have h := argMin_le hn (fun j => -f j) i
  unfold argMaxAux
  grind only

/-- Canonical minimum-degree cell, maximum-degree cell, and extremal degrees. -/
def botAnchor (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : Fin K :=
  argMinAux K hK (degree μ W)

def topAnchor (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : Fin K :=
  argMaxAux hK (degree μ W)

def minDeg (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : R :=
  degree μ W (botAnchor hK μ W)

def maxDeg (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) : R :=
  degree μ W (topAnchor hK μ W)

/-- Degree-class incidence predicates and the four-way marked-mass decomposition
`(u, q_m, r, w)` of `totalMarkedMass w`. -/
def hasTop (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (t : Triple K) : Prop :=
  degree μ W t.1 = maxDeg hK μ W ∨
  degree μ W t.2.1 = maxDeg hK μ W ∨
  degree μ W t.2.2 = maxDeg hK μ W

def hasBot (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (t : Triple K) : Prop :=
  degree μ W t.1 = minDeg hK μ W ∨
  degree μ W t.2.1 = minDeg hK μ W ∨
  degree μ W t.2.2 = minDeg hK μ W

def massU (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (w : List (R × Triple K)) : R :=
  tripleIntegral (weightAt w) (fun t => if hasTop hK μ W t ∧ hasBot hK μ W t then 1 else 0)

def massQ (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (w : List (R × Triple K)) : R :=
  tripleIntegral (weightAt w) (fun t => if hasTop hK μ W t ∧ ¬ hasBot hK μ W t then 1 else 0)

def massR (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (w : List (R × Triple K)) : R :=
  tripleIntegral (weightAt w) (fun t => if ¬ hasTop hK μ W t ∧ hasBot hK μ W t then 1 else 0)

def massW (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (w : List (R × Triple K)) : R :=
  tripleIntegral (weightAt w) (fun t => if ¬ hasTop hK μ W t ∧ ¬ hasBot hK μ W t then 1 else 0)

/-- The strict-below-`t` bottom-star zero mask: all zero edges incident to `botAnchor`
whose other endpoint has degree strictly below `t := β - minDeg - maxDeg`. -/
def botStrictMask (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (β : R) : Mask K :=
  fun i j =>
    W i j = 0 ∧
      ((i = botAnchor hK μ W ∧ degree μ W j < β - minDeg hK μ W - maxDeg hK μ W) ∨
       (j = botAnchor hK μ W ∧ degree μ W i < β - minDeg hK μ W - maxDeg hK μ W))

/-- **Unconditional Joint Compatibility of `botStrictMask`**:
For EVERY symmetric kernel `W` and EVERY real cap `β`, opening ALL zero edges
incident to `botAnchor` with other-endpoint degree `< t` at once is jointly
compatible (`Compatible μ W β (botStrictMask ...)`), because any newly formed
triangle uses an edge `(botAnchor, b)` with `deg b < t` and a third vertex `c`
with `deg c ≤ maxDeg`, forcing `minDeg + deg b + deg c < β`. -/
theorem botStrictMask_compatible (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R)
    (sym : Symmetric W) (β : R) :
    Compatible μ W β (botStrictMask hK μ W β) := by
  let l := botAnchor hK μ W
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  let t := β - m - D
  have deg_l : degree μ W l = m := rfl
  refine ⟨?_, fun _ _ h => h.1, ?_⟩
  · rintro i j ⟨hz, hor⟩
    exact ⟨(sym i j).symm.trans hz, hor.symm⟩
  · rintro ⟨a, b, c⟩ ⟨hab, hbc, hca⟩
    have edge_lt : ∀ x y z : Fin K, botStrictMask hK μ W β x y →
        degree μ W x + degree μ W y + degree μ W z < β := by
      rintro x y z ⟨_, ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩⟩
      · have hdz : degree μ W z ≤ D := le_argMax hK (degree μ W) z
        change degree μ W l + degree μ W y + degree μ W z < β
        rw [deg_l]; change degree μ W y < t at hlt; grind only
      · have hdz : degree μ W z ≤ D := le_argMax hK (degree μ W) z
        change degree μ W x + degree μ W l + degree μ W z < β
        rw [deg_l]; change degree μ W x < t at hlt; grind only
    rcases hab with hab | hab
    · rcases hbc with hbc | hbc
      · rcases hca with hca | hca
        · exact Or.inl ⟨hab, hbc, hca⟩
        · right; have h := edge_lt c a b hca; unfold slots; grind only
      · right; have h := edge_lt b c a hbc; unfold slots; grind only
    · right; have h := edge_lt a b c hab; unfold slots; grind only

/-- Direct instantiation of `FiniteGraphToPositiveMassKKT.maximizer_above_half_to_positive_mass_kkt`
on `botStrictMask`, yielding a strictly positive-mass `FaceKKT` witness whose
bottom star is unconditionally allowed on `{i | deg i < t}`. -/
theorem maximizer_above_half_botStrict_positive_mass {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {β : R} {W : Kernel K R}
    (best : IsMaximizer μ (FeasibleStep K μ β) W) (high : 1 / 2 < density μ W) :
    let hK := pos_of_fsum_one one
    let β' := tightenedCap μ W
    0 < β' ∧ β' ≤ β ∧ IsMaximizer μ (FeasibleStep K μ β') W ∧
    ∃ w : List (R × Triple K),
      FaceKKT μ one W β' (botStrictMask hK μ W β') w ∧
      0 < totalMarkedMass w := by
  obtain ⟨hpos, hle, hmax, _, _, hall⟩ :=
    maximizer_above_half_to_positive_mass_kkt hp one best high
  obtain ⟨w, face, hm, _, _⟩ :=
    hall (botStrictMask (pos_of_fsum_one one) μ W (tightenedCap μ W))
      (botStrictMask_compatible (pos_of_fsum_one one) μ W best.1.1 (tightenedCap μ W))
  exact ⟨hpos, hle, hmax, w, face, hm⟩

/-- Rescale every atom weight of a finite marked measure `w` by scalar `c`. -/
def scaleMarks (c : R) (w : List (R × Triple K)) : List (R × Triple K) :=
  w.map fun z => (c * z.1, z.2)

/-- Normalized probability marked measure `λ_norm` (`totalMarkedMass = 1`). -/
def normMarks (w : List (R × Triple K)) : List (R × Triple K) :=
  scaleMarks (totalMarkedMass w)⁻¹ w

/-- Normalized vertex price `p_norm i = s⁻¹ * price μ w i` (`mean μ p_norm = 3`,
`mean μ (p_norm * deg) = β`). -/
def normPrice (μ : Fin K → R) (w : List (R × Triple K)) (i : Fin K) : R :=
  price μ (normMarks w) i

theorem atoms_scaleMarks (c : R) (w : List (R × Triple K)) (f : Triple K → R) :
    atoms (scaleMarks c w) f = c * atoms w f := by
  induction w with
  | nil =>
      change (0 : R) = c * 0; grind only
  | cons z zs ih =>
      change (c * z.1) * f z.2 + atoms (scaleMarks c zs) f = c * (z.1 * f z.2 + atoms zs f)
      rw [ih]; grind only

theorem weightAt_scaleMarks (c : R) (w : List (R × Triple K)) (t : Triple K) :
    weightAt (scaleMarks c w) t = c * weightAt w t :=
  atoms_scaleMarks c w _

theorem totalMarkedMass_scaleMarks (c : R) (w : List (R × Triple K)) :
    totalMarkedMass (scaleMarks c w) = c * totalMarkedMass w :=
  atoms_scaleMarks c w _

theorem marginal_scaleMarks (c : R) (w : List (R × Triple K)) (i : Fin K) :
    marginal (scaleMarks c w) i = c * marginal w i :=
  atoms_scaleMarks c w _

theorem price_scaleMarks (μ : Fin K → R) (c : R) (w : List (R × Triple K)) (i : Fin K) :
    price μ (scaleMarks c w) i = c * price μ w i := by
  unfold price
  rw [marginal_scaleMarks, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind only

/-- **Exact Normalization of Positive-Mass `FaceKKT` Output**:
Given `FaceKKT μ one W β A w` with `s := totalMarkedMass w > 0`, the normalized
measure `w_norm := normMarks w` and normalized prices `p_norm := normPrice μ w`
satisfy probability normalization (`total = 1`), tight occupied support, cyclic
invariance, `mean μ p_norm = 3`, `mean μ (p_norm * deg) = β`, and exact
`s⁻¹`-scaled pair signs on `Allowed W A`. -/
theorem faceKKT_normalized_measure_and_prices {μ : Fin K → R}
    {one : fsum μ = 1} {W : Kernel K R} {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) :
    let s := totalMarkedMass w
    let w_norm := normMarks w
    let p_norm := normPrice μ w
    (∀ z ∈ w_norm, 0 ≤ z.1 ∧ Tight μ W β z.2) ∧
    (∀ t, 0 ≤ weightAt w_norm t ∧ (¬ Tight μ W β t → weightAt w_norm t = 0)) ∧
    (∀ t, weightAt w_norm (rotate t) = weightAt w_norm t) ∧
    totalMarkedMass w_norm = 1 ∧
    tripleIntegral (weightAt w_norm) (fun _ => 1) = 1 ∧
    (∀ i, 0 ≤ p_norm i ∧ p_norm i = s⁻¹ * price μ w i) ∧
    (∀ i, p_norm i = (μ i)⁻¹ * tripleIntegral (weightAt w_norm) (multiplicity i)) ∧
    (∀ i, p_norm i = (3 / μ i) * (fsum fun j => fsum fun k => weightAt w_norm (i, j, k))) ∧
    mean μ p_norm = 3 ∧
    mean μ (fun i => p_norm i * degree μ W i) = β ∧
    (∀ i j, 0 < W i j → p_norm i + p_norm j ≤ s⁻¹) ∧
    (∀ i j, Allowed W A i j → W i j < 1 → s⁻¹ ≤ p_norm i + p_norm j) ∧
    (∀ i j, 0 < W i j → W i j < 1 → p_norm i + p_norm j = s⁻¹) := by
  let s := totalMarkedMass w
  have hs_ne : s ≠ 0 := by grind only
  have hinv_pos : 0 < s⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hs
  have hinv_nn : 0 ≤ s⁻¹ := Std.le_of_lt hinv_pos
  have hinv_mul : s⁻¹ * s = 1 := Field.inv_mul_cancel hs_ne
  have hsupp : ∀ z ∈ normMarks w, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact ⟨OrderedRing.mul_nonneg hinv_nn (face.support v hv).1, (face.support v hv).2⟩
  have htot : totalMarkedMass (normMarks w) = 1 := by
    unfold normMarks; rw [totalMarkedMass_scaleMarks]; exact hinv_mul
  have hp_eq : ∀ i, normPrice μ w i = s⁻¹ * price μ w i := fun i =>
    price_scaleMarks μ s⁻¹ w i
  have hmean3 : mean μ (normPrice μ w) = 3 := by
    rw [show normPrice μ w = fun i => s⁻¹ * price μ w i from funext hp_eq,
      mean_scale_r, face.balance]
    calc
      s⁻¹ * (3 * s) = 3 * (s⁻¹ * s) := by grind only
      _ = 3 := by rw [hinv_mul]; grind only
  have hmeanβ : mean μ (fun i => normPrice μ w i * degree μ W i) = β := by
    rw [show (fun i => normPrice μ w i * degree μ W i) =
      fun i => s⁻¹ * (price μ w i * degree μ W i) from funext fun i => by rw [hp_eq i]; grind only,
      mean_scale_r, face.paid]
    calc
      s⁻¹ * (β * s) = β * (s⁻¹ * s) := by grind only
      _ = β := by rw [hinv_mul]; grind only
  refine ⟨hsupp, table_support μ W β (normMarks w) hsupp, ?_, htot, ?_, ?_, ?_, ?_,
    hmean3, hmeanβ, ?_, ?_, ?_⟩
  · intro t
    unfold normMarks
    rw [weightAt_scaleMarks, weightAt_scaleMarks, face.rotation t]
  · rw [table_test]; exact htot
  · intro i
    exact ⟨by rw [hp_eq i]; exact OrderedRing.mul_nonneg hinv_nn (face.prices i).1, hp_eq i⟩
  · intro i
    exact price_as_table μ (normMarks w) i
  · intro i
    rw [hp_eq i, (face.prices i).2]
    unfold normMarks
    rw [fsum_congr fun j => fsum_congr fun k => weightAt_scaleMarks s⁻¹ w (i, j, k)]
    rw [fsum_congr fun j => fsum_scale s⁻¹ _, fsum_scale]
    grind only
  · intro i j hpos
    rw [hp_eq i, hp_eq j]
    have hle := OrderedRing.mul_le_mul_of_nonneg_left (face.signs.occupied i j hpos) hinv_nn
    grind only
  · intro i j hall hnf
    rw [hp_eq i, hp_eq j]
    have hle := OrderedRing.mul_le_mul_of_nonneg_left (face.signs.nonfull i j hall hnf) hinv_nn
    grind only
  · intro i j hpos hnf
    rw [hp_eq i, hp_eq j]
    have heq := face.signs.fractional hpos hnf
    grind only

/-- **Exact Round-Trip Rescaling**:
Multiplying the normalized probability measure `normMarks w` back by `s := totalMarkedMass w`
recovers the exact raw-scale weights, total mass `s`, and raw prices `price μ w`
used by `MasterGlue.Profile`, `Leaf4RawBills`, `MarkedToLP`, and `KKTToSection`. -/
theorem normMarks_rescale_roundtrip (μ : Fin K → R) (w : List (R × Triple K))
    (hs : 0 < totalMarkedMass w) :
    let s := totalMarkedMass w
    (∀ t, weightAt (scaleMarks s (normMarks w)) t = weightAt w t) ∧
    totalMarkedMass (scaleMarks s (normMarks w)) = s ∧
    (∀ i, price μ (scaleMarks s (normMarks w)) i = price μ w i) := by
  let s := totalMarkedMass w
  have hs_ne : s ≠ 0 := by grind only
  have hmul : s * s⁻¹ = 1 := Field.mul_inv_cancel hs_ne
  refine ⟨fun t => ?_, ?_, fun i => ?_⟩
  · unfold normMarks
    rw [weightAt_scaleMarks, weightAt_scaleMarks]
    calc s * (s⁻¹ * weightAt w t) = (s * s⁻¹) * weightAt w t := by grind only
      _ = weightAt w t := by rw [hmul]; grind only
  · unfold normMarks
    rw [totalMarkedMass_scaleMarks, totalMarkedMass_scaleMarks]
    calc s * (s⁻¹ * s) = (s * s⁻¹) * s := by grind only
      _ = s := by rw [hmul]; grind only
  · unfold normMarks
    rw [price_scaleMarks, price_scaleMarks]
    calc s * (s⁻¹ * price μ w i) = (s * s⁻¹) * price μ w i := by grind only
      _ = price μ w i := by rw [hmul]; grind only

end AnchorsMasksAndNormalization

/-!
================================================================================
SECTION 2: WHY ALL-PAIR CALIBRATION IS TOO STRONG, AND THE
UNCONDITIONAL `FaceKKT` STRUCTURAL ENGINE
================================================================================
-/

section StructuralEngine

variable {K : Nat}

/-- **Why the bridge does not route through `ExtremalKKT.Calibrated`**:
All-pair `Complementary W p` (including diagonal loops) together with `Box W` and
`Capped μ W β` forces `3 * density μ W ≤ β` (no symmetry assumption needed!).
Consequently, any bridge requiring `Calibrated` with `density ≥ 1/2` and `β < 3/2`
is provably vacuous. -/
theorem all_pair_complementary_forces_three_density_le_beta {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} (box : Box W)
    {β : R} (cap : Capped μ W β) {w : List (R × Triple K)}
    (cal : Calibrated μ one W β w) :
    3 * density μ W ≤ β := by
  let p := price μ w
  have hcomp : Complementary W p := cal.2.2.2.1
  have hlow_deg : ∀ i, p i < 1 / 2 → 3 * degree μ W i ≤ β := fun i hlt => by
    have hfull : W i i = 1 := by
      apply Std.le_antisymm (box i i).2
      apply Std.not_lt.mp; intro hnf
      have := (hcomp i i).1 hnf; grind only
    have hocc : Occupied W (i, i, i) := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [hfull] <;> exact OrderedRing.zero_lt_one
    have hc := cap (i, i, i) hocc
    unfold slots at hc; grind only
  have hdom : ∀ l h, p l < p h → degree μ W h ≤ degree μ W l := fun l h hlt => by
    refine mean_mono_r hp fun j => ?_
    by_cases hpos : 0 < W h j
    · have hle1 := (hcomp h j).2 hpos
      have hlj : W l j = 1 := by
        apply Std.le_antisymm (box l j).2
        apply Std.not_lt.mp; intro hnf
        have := (hcomp l j).1 hnf; grind only
      rw [hlj]; exact (box h j).2
    · have hz : W h j = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (box h j).1
      rw [hz]; exact (box l j).1
  by_cases hex : ∃ i, p i < 1 / 2
  · obtain ⟨i0, hi0⟩ := hex
    have hbound : ∀ h, 3 * degree μ W h ≤ β := fun h => by
      by_cases hh : p h < 1 / 2
      · exact hlow_deg h hh
      · have hle := hdom i0 h (by grind only)
        have hi := hlow_deg i0 hi0
        grind only
    have havg := mean_mono_r hp (fun h => show degree μ W h ≤ β / 3 by
      have := hbound h; rw [Field.div_eq_mul_inv]; grind only)
    rw [mean_const_r μ one (β / 3)] at havg
    change density μ W ≤ β / 3 at havg
    have h3 : (3 : R) * (β / 3) = β := by rw [Field.div_eq_mul_inv]; grind only
    have hm := OrderedRing.mul_le_mul_of_nonneg_left havg (show (0 : R) ≤ 3 by grind only)
    rw [h3] at hm; exact hm
  · have hall_ge : ∀ i, 1 / 2 ≤ p i := fun i => Std.not_lt.mp fun h => hex ⟨i, h⟩
    have hall_eq : ∀ i, p i = 1 / 2 := fun i => by
      have hpi_pos : 0 < p i := by have := hall_ge i; grind only
      have hinv : 0 < (μ i)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr (hp i)
      have hpt : p i = (μ i)⁻¹ * tripleIntegral (weightAt w) (multiplicity i) := (cal.2.1 i).2
      have hint : 0 < tripleIntegral (weightAt w) (multiplicity i) := by
        apply Std.not_le.mp; intro hle
        have := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hinv)
        rw [Semiring.mul_zero, ← hpt] at this
        exact Std.not_lt_of_ge this hpi_pos
      obtain ⟨t, ht_pos, hm_pos⟩ :=
        exists_of_tripleIntegral_pos_r (fun u => (cal.1 u).1) (multiplicity_nonneg_r i) hint
      have htight : Tight μ W β t := by
        apply Classical.byContradiction; intro hnt
        have hz := (cal.1 t).2 hnt; rw [hz] at ht_pos; exact Std.lt_irrefl ht_pos
      have hocc := htight.1
      have eq_half : ∀ a b : R, 1 / 2 ≤ a → 1 / 2 ≤ b → a + b ≤ 1 → a = 1 / 2 :=
        fun a b ha hb hab => Std.le_antisymm (by grind only) ha
      rcases (multiplicity_pos_iff_r i t).mp hm_pos with h1 | h2 | h3
      · exact eq_half (p i) (p t.2.1) (hall_ge i) (hall_ge t.2.1)
          ((hcomp i t.2.1).2 (h1 ▸ hocc.1))
      · exact eq_half (p i) (p t.2.2) (hall_ge i) (hall_ge t.2.2)
          ((hcomp i t.2.2).2 (h2 ▸ hocc.2.1))
      · have hle : p i + p t.1 ≤ 1 := h3 ▸ (hcomp t.2.2 t.1).2 hocc.2.2
        exact eq_half (p i) (p t.1) (hall_ge i) (hall_ge t.1) hle
    have hbal := cal.2.2.2.2.2.1
    have hpaid := cal.2.2.2.2.2.2.1
    have hm1 : mean μ p = 1 / 2 := by
      rw [show p = fun _ => (1 / 2 : R) from funext hall_eq, mean_const_r μ one]
    have hm2 : mean μ (fun i => p i * degree μ W i) = (1 / 2) * density μ W := by
      rw [show (fun i => p i * degree μ W i) = fun i => (1 / 2) * degree μ W i
        from funext fun i => by rw [hall_eq i], mean_scale_r]; rfl
    change mean μ p = 3 * totalMarkedMass w at hbal
    change mean μ (fun i => p i * degree μ W i) = β * totalMarkedMass w at hpaid
    rw [hm1] at hbal; rw [hm2] at hpaid
    grind only

/-- Corollary: `Calibrated` + `Capped` + `1/2 ≤ density` + `β < 3/2` is vacuous (`False`). -/
theorem calibrated_vacuous_below_three_halves {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} (box : Box W)
    {β : R} (cap : Capped μ W β) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2)
    {w : List (R × Triple K)} (cal : Calibrated μ one W β w) : False := by
  have h := all_pair_complementary_forces_three_density_le_beta hp one box cap cal
  grind only

/-- Basic degree bounds on a finite weighted `Box` kernel: `0 ≤ m ≤ deg i ≤ D ≤ 1`. -/
theorem faceKKT_degree_bounds (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} (box : Box W) (i : Fin K) :
    0 ≤ minDeg hK μ W ∧ minDeg hK μ W ≤ degree μ W i ∧
    degree μ W i ≤ maxDeg hK μ W ∧ maxDeg hK μ W ≤ 1 := by
  have hdeg : ∀ u, 0 ≤ degree μ W u ∧ degree μ W u ≤ 1 := fun u => by
    constructor
    · exact mean_nonneg_r hp fun j => (box u j).1
    · have hle := mean_mono_r hp fun j => (box u j).2
      rw [mean_const_r μ one 1] at hle; exact hle
  exact ⟨(hdeg (botAnchor hK μ W)).1, argMin_le hK (degree μ W) i,
    le_argMax hK (degree μ W) i, (hdeg (topAnchor hK μ W)).2⟩

/-- Basic density bounds: `0 ≤ m ≤ density ≤ D ≤ 1`. -/
theorem faceKKT_density_bounds (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} (box : Box W) :
    0 ≤ minDeg hK μ W ∧ minDeg hK μ W ≤ density μ W ∧
    density μ W ≤ maxDeg hK μ W ∧ maxDeg hK μ W ≤ 1 := by
  have hlo := mean_mono_r hp fun i => argMin_le hK (degree μ W) i
  have hhi := mean_mono_r hp fun i => le_argMax hK (degree μ W) i
  rw [mean_const_r μ one] at hlo hhi
  have hb := faceKKT_degree_bounds hK hp one box (botAnchor hK μ W)
  exact ⟨hb.1, hlo, hhi, hb.2.2.2⟩

/-- **Unconditional `p i < 1` from `FaceKKT` Alone** (zero all-pair `Complementary`). -/
theorem faceKKT_price_lt_one {μ : Fin K → R} (hp : ∀ i, 0 < μ i) {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w) (i : Fin K) :
    price μ w i < 1 := by
  have hpi_nn : 0 ≤ price μ w i := (face.prices i).1
  by_cases hpos : 0 < price μ w i
  · have hinv : 0 < (μ i)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr (hp i)
    have hpt : price μ w i = (μ i)⁻¹ * tripleIntegral (weightAt w) (multiplicity i) :=
      price_as_table μ w i
    have hint : 0 < tripleIntegral (weightAt w) (multiplicity i) := by
      apply Std.not_le.mp; intro hle
      have := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hinv)
      rw [Semiring.mul_zero, ← hpt] at this
      exact Std.not_lt_of_ge this hpos
    obtain ⟨t, ht_pos, hmult_pos⟩ :=
      exists_of_tripleIntegral_pos_r (fun u => (face.table u).1) (multiplicity_nonneg_r i) hint
    have hocc : Occupied W t := (tight_of_face_weight_pos face ht_pos).1
    have hmem := (multiplicity_pos_iff_r i t).mp hmult_pos
    have hprice_pos_of_slot : ∀ j : Fin K, (t.1 = j ∨ t.2.1 = j ∨ t.2.2 = j) →
        0 < price μ w j := fun j hj => by
      have hmj : 0 < (multiplicity j t : R) := (multiplicity_pos_iff_r j t).mpr hj
      have hterm : 0 < weightAt w t * multiplicity j t := OrderedRing.mul_pos ht_pos hmj
      have hsum_pos : 0 < tripleIntegral (weightAt w) (multiplicity j) := by
        unfold tripleIntegral
        have hnn1 : ∀ a : Fin K, 0 ≤ fsum fun b => fsum fun c =>
            weightAt w (a, b, c) * multiplicity j (a, b, c) := fun a =>
          fsum_nonneg fun b => fsum_nonneg fun c =>
            OrderedRing.mul_nonneg (face.table (a, b, c)).1 (multiplicity_nonneg_r j (a, b, c))
        refine (fsum_pos_iff hnn1).mpr ⟨t.1, ?_⟩
        have hnn2 : ∀ b : Fin K, 0 ≤ fsum fun c =>
            weightAt w (t.1, b, c) * multiplicity j (t.1, b, c) := fun b =>
          fsum_nonneg fun c =>
            OrderedRing.mul_nonneg (face.table (t.1, b, c)).1 (multiplicity_nonneg_r j (t.1, b, c))
        refine (fsum_pos_iff hnn2).mpr ⟨t.2.1, ?_⟩
        have hnn3 : ∀ c : Fin K, 0 ≤ weightAt w (t.1, t.2.1, c) * multiplicity j (t.1, t.2.1, c) :=
          fun c => OrderedRing.mul_nonneg (face.table (t.1, t.2.1, c)).1
            (multiplicity_nonneg_r j (t.1, t.2.1, c))
        exact (fsum_pos_iff hnn3).mpr ⟨t.2.2, hterm⟩
      rw [price_as_table μ w j]
      exact OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr (hp j)) hsum_pos
    rcases hmem with h1 | h2 | h3
    · have hw : 0 < W i t.2.1 := by rw [← h1]; exact hocc.1
      have hle := face.signs.occupied i t.2.1 hw
      have hpj := hprice_pos_of_slot t.2.1 (Or.inr (Or.inl rfl))
      grind only
    · have hw : 0 < W i t.2.2 := by rw [← h2]; exact hocc.2.1
      have hle := face.signs.occupied i t.2.2 hw
      have hpj := hprice_pos_of_slot t.2.2 (Or.inr (Or.inr rfl))
      grind only
    · have hw : 0 < W i t.1 := by rw [← h3]; exact hocc.2.2
      have hle := face.signs.occupied i t.1 hw
      have hpj := hprice_pos_of_slot t.1 (Or.inl rfl)
      grind only
  · have hz : price μ w i = 0 := Std.le_antisymm (Std.not_lt.mp hpos) hpi_nn
    rw [hz]; exact OrderedRing.zero_lt_one

/-- Unconditional pointwise bounds `0 ≤ rowCost μ W p a ≤ degree μ W a` directly from `FaceKKT`. -/
theorem faceKKT_rowCost_bounds {μ : Fin K → R} (hp : ∀ i, 0 < μ i) {one : fsum μ = 1}
    {W : Kernel K R} (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w) (a : Fin K) :
    0 ≤ rowCost μ W (price μ w) a ∧ rowCost μ W (price μ w) a ≤ degree μ W a := by
  constructor
  · refine mean_nonneg_r hp fun j =>
      OrderedRing.mul_nonneg (box a j).1 (by have := faceKKT_price_lt_one hp face j; grind only)
  · refine mean_mono_r hp fun j => ?_
    have h1 := OrderedRing.mul_nonneg (box a j).1 (face.prices j).1
    grind only

/-- Exact four-way nonnegative mass partition `u + q_m + r + w = s` directly from `FaceKKT`. -/
theorem faceKKT_mass_partition (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) :
    0 ≤ massU hK μ W w ∧ 0 ≤ massQ hK μ W w ∧ 0 ≤ massR hK μ W w ∧ 0 ≤ massW hK μ W w ∧
    massU hK μ W w + massQ hK μ W w + massR hK μ W w + massW hK μ W w = totalMarkedMass w := by
  have hm : ∀ t, 0 ≤ weightAt w t := fun t => (face.table t).1
  have hnn : ∀ (P : Triple K → Prop) [DecidablePred P],
      0 ≤ tripleIntegral (weightAt w) (fun t => if P t then (1 : R) else 0) :=
    fun _ _ => tripleIntegral_nonneg_r hm fun _ => by split <;> grind only
  unfold massU massQ massR massW
  refine ⟨hnn _, hnn _, hnn _, hnn _, ?_⟩
  rw [← tripleIntegral_add_r, ← tripleIntegral_add_r, ← tripleIntegral_add_r, face.total]
  refine tripleIntegral_congr_r (weightAt w) fun t => ?_
  by_cases ht : hasTop hK μ W t <;> by_cases hb : hasBot hK μ W t <;>
    simp only [ht, hb, and_true, and_false, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false] <;> grind only

/-- **Unconditional second-moment bound from `FaceKKT` alone**:
On every positive-weight tight occupied triple `(a, b, c)`, the three occupied-edge
price inequalities sum to `slots (a, b, c) p ≤ 3/2`. Integrating against `weightAt w`
via `marginal_test` with test `p` yields `mean μ (p^2) ≤ (3/2) * totalMarkedMass w`
with ZERO extra hypotheses. -/
theorem faceKKT_secondMoment_unconditional {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w) :
    mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2) * totalMarkedMass w := by
  let p := price μ w
  have hident : mean μ (fun i => p i * p i) = tripleIntegral (weightAt w) (fun t => slots t p) := by
    rw [marginal_test μ hp w p, ← table_test]
  rw [hident]
  have hpt : ∀ t : Triple K, 0 < weightAt w t → slots t p ≤ 3 / 2 := fun t ht => by
    have hocc := (tight_of_face_weight_pos face ht).1
    have h1 := face.signs.occupied t.1 t.2.1 hocc.1
    have h2 := face.signs.occupied t.2.1 t.2.2 hocc.2.1
    have h3 := face.signs.occupied t.2.2 t.1 hocc.2.2
    unfold slots; grind only
  have hle := tripleIntegral_mono_on_supp_r (fun t => (face.table t).1) hpt
  rw [tripleIntegral_const_r, ← face.total] at hle
  exact hle

/-- **Unconditional `Selected.priceMass` (`0 < 3 * s ∧ 3 * s < 1/2`) from `FaceKKT` Alone**:
Follows unconditionally from `faceKKT_secondMoment_unconditional`, Cauchy-Schwarz
`0 ≤ E[(p - 3s)^2]`, `1/2 ≤ density`, and `β < 3/2` — NO `secondMoment` parameter and
NO all-pair `Complementary`! -/
theorem faceKKT_priceMass_unconditional {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2) :
    0 < 3 * totalMarkedMass w ∧ 3 * totalMarkedMass w < 1 / 2 := by
  let p := price μ w
  let s := totalMarkedMass w
  have hsm := faceKKT_secondMoment_unconditional hp face
  have hvar_nn : 0 ≤ mean μ (fun i => (p i - 3 * s) * (p i - 3 * s)) :=
    mean_nonneg_r hp fun i => sq_nonneg_r (p i - 3 * s)
  have hvar_eq : mean μ (fun i => (p i - 3 * s) * (p i - 3 * s)) =
      mean μ (fun i => p i * p i) - 9 * s * s := by
    have hexp : (fun i => (p i - 3 * s) * (p i - 3 * s)) =
        (fun i => (p i * p i - (6 * s) * p i) + 9 * s * s) := funext fun _ => by grind only
    rw [hexp, mean_add_r, mean_sub_r, mean_scale_r, mean_const_r μ one, face.balance]
    grind only
  have hcs : 9 * s * s ≤ (3 / 2) * s := by rw [hvar_eq] at hvar_nn; grind only
  have hle_sixth : s ≤ 1 / 6 := by
    apply Classical.byContradiction; intro hgt
    have hpos := OrderedRing.mul_pos (show 0 < 9 * s - 3 / 2 by grind only) hs
    grind only
  have hne_sixth : s ≠ 1 / 6 := by
    intro heq
    have hvar0 : mean μ (fun i => (p i - 1 / 2) * (p i - 1 / 2)) = 0 := by
      have h3 : 3 * s = 1 / 2 := by rw [heq]; grind only
      have hsub : (fun i => (p i - 1 / 2) * (p i - 1 / 2)) =
          (fun i => (p i - 3 * s) * (p i - 3 * s)) := funext fun _ => by rw [h3]
      rw [hsub]
      apply Std.le_antisymm _ hvar_nn
      rw [hvar_eq, heq]
      change mean μ (fun i => p i * p i) ≤ (3 / 2) * s at hsm
      rw [heq] at hsm; grind only
    have hall_half : ∀ i, p i = 1 / 2 := fun i => by
      have hnn : ∀ j, 0 ≤ μ j * ((p j - 1 / 2) * (p j - 1 / 2)) := fun j =>
        OrderedRing.mul_nonneg (Std.le_of_lt (hp j)) (sq_nonneg_r (p j - 1 / 2))
      have hterm0 : μ i * ((p i - 1 / 2) * (p i - 1 / 2)) = 0 :=
        (fsum_eq_zero_iff hnn).mp hvar0 i
      apply Classical.byContradiction; intro hne
      have hpos := OrderedRing.mul_pos (hp i) (sq_pos_of_ne_zero_r (show p i - 1 / 2 ≠ 0 by grind only))
      grind only
    have hpd := face.paid
    have hlhs : mean μ (fun i => p i * degree μ W i) = (1 / 2) * density μ W := by
      rw [show (fun i => p i * degree μ W i) = fun i => (1 / 2) * degree μ W i
        from funext fun i => by rw [hall_half i], mean_scale_r]; rfl
    change mean μ (fun i => p i * degree μ W i) = β * s at hpd
    rw [hlhs, heq] at hpd
    grind only
  have hlt_sixth : s < 1 / 6 := Std.lt_of_le_of_ne hle_sixth hne_sixth
  exact ⟨by grind only, by grind only⟩

/-- Exact pair-price weighted sum `mean (mean ((p i + p j) * W i j)) = 2 * β * s`
and unconditional bound `2 * β * s ≤ density μ W` directly from `FaceKKT`. -/
theorem faceKKT_two_beta_s_le_density {μ : Fin K → R} (hp : ∀ i, 0 < μ i) {one : fsum μ = 1}
    {W : Kernel K R} (sym : Symmetric W) (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w) :
    mean μ (fun i => mean μ (fun j => (price μ w i + price μ w j) * W i j)) =
      2 * β * totalMarkedMass w ∧
    2 * β * totalMarkedMass w ≤ density μ W := by
  have hpair : mean μ (fun i => mean μ (fun j => (price μ w i + price μ w j) * W i j)) =
      2 * β * totalMarkedMass w := by
    have hrow : ∀ i, mean μ (fun j => (price μ w i + price μ w j) * W i j) =
        price μ w i * degree μ W i + mean μ (fun j => price μ w j * W i j) := fun i => by
      rw [show (fun j => (price μ w i + price μ w j) * W i j) =
        (fun j => price μ w i * W i j + price μ w j * W i j) from funext fun _ => by grind only,
        mean_add_r, mean_scale_r]
      rfl
    rw [funext hrow, mean_add_r, mean_swap_r]
    have hrev : ∀ j, mean μ (fun i => price μ w j * W i j) = price μ w j * degree μ W j := fun j => by
      rw [show (fun i => price μ w j * W i j) = (fun i => price μ w j * W j i)
        from funext fun i => by rw [sym i j], mean_scale_r]
      rfl
    rw [funext hrev, face.paid]; grind only
  have hle : mean μ (fun i => mean μ (fun j => (price μ w i + price μ w j) * W i j)) ≤
      density μ W := by
    refine mean_mono_r hp fun i => mean_mono_r hp fun j => ?_
    by_cases hpos : 0 < W i j
    · have h := OrderedRing.mul_le_mul_of_nonneg_right (face.signs.occupied i j hpos) (Std.le_of_lt hpos)
      grind only
    · have hz : W i j = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (box i j).1
      rw [hz]; grind only
  exact ⟨hpair, hpair ▸ hle⟩

/-- Unconditional `3 * minDeg ≤ β` from any positive-mass `FaceKKT` witness. -/
theorem faceKKT_three_minDeg_le_beta (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w) :
    3 * minDeg hK μ W ≤ β := by
  obtain ⟨⟨h, j, l⟩, _, htight, _⟩ :=
    KKTToSection.exists_occupied_tight_triple μ W β w face.table hs
  have h1 : minDeg hK μ W ≤ degree μ W h := argMin_le hK (degree μ W) h
  have h2 : minDeg hK μ W ≤ degree μ W j := argMin_le hK (degree μ W) j
  have h3 : minDeg hK μ W ≤ degree μ W l := argMin_le hK (degree μ W) l
  have hsum := htight.2; unfold slots at hsum; grind only

/-- **Unconditional Strict Degree Separation `m < 1/2 < D`** (hence `m ≠ D`)
directly from `FaceKKT` + `0 < totalMarkedMass w` + `1/2 ≤ density μ W` + `β < 3/2`. -/
theorem faceKKT_minDeg_lt_half_lt_maxDeg (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2) :
    minDeg hK μ W < 1 / 2 ∧ 1 / 2 < maxDeg hK μ W := by
  have hm : minDeg hK μ W < 1 / 2 := by
    have h3 := faceKKT_three_minDeg_le_beta hK face hs; grind only
  have hDge : 1 / 2 ≤ maxDeg hK μ W :=
    Std.le_trans hdens (faceKKT_density_bounds hK hp one box).2.2.1
  have hDgt : 1 / 2 < maxDeg hK μ W := by
    apply Std.lt_of_le_of_ne hDge
    intro heq
    have hle : ∀ i, degree μ W i ≤ 1 / 2 := fun i => by
      have hi : degree μ W i ≤ maxDeg hK μ W := le_argMax hK (degree μ W) i
      rw [← heq] at hi; exact hi
    have hdiff_nn : ∀ i, 0 ≤ μ i * (1 / 2 - degree μ W i) := fun i =>
      OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (by have := hle i; grind only)
    have hdiff_pos : 0 < mean μ (fun i => 1 / 2 - degree μ W i) := by
      unfold mean
      refine (fsum_pos_iff hdiff_nn).mpr ⟨botAnchor hK μ W, ?_⟩
      exact OrderedRing.mul_pos (hp (botAnchor hK μ W)) (by change 0 < 1 / 2 - minDeg hK μ W; grind only)
    rw [mean_sub_r, mean_const_r μ one (1 / 2)] at hdiff_pos
    change 0 < 1 / 2 - density μ W at hdiff_pos
    grind only
  exact ⟨hm, hDgt⟩

/-- **Unconditional Neighborhood Disjointness at Any Max-Degree Vertex `h`**:
If `deg h = maxDeg`, `0 < W h i`, and `t < deg i`, then `maxDeg + deg i ≤ 1`. -/
theorem neighbor_deg_le_one_sub_maxDeg (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {h : Fin K} (hh : degree μ W h = maxDeg hK μ W) {i : Fin K} (hhi : 0 < W h i)
    (hhigh : β - minDeg hK μ W - maxDeg hK μ W < degree μ W i) :
    maxDeg hK μ W + degree μ W i ≤ 1 := by
  have hdisj : ∀ k, W h k + W i k ≤ 1 := fun k => by
    by_cases hhk : 0 < W h k
    · by_cases hik : 0 < W i k
      · have hocc : Occupied W (h, i, k) := ⟨hhi, hik, by rw [feas.1 k h]; exact hhk⟩
        have hcap := feas.2.2 (h, i, k) hocc
        unfold slots at hcap
        have hmk : minDeg hK μ W ≤ degree μ W k := argMin_le hK (degree μ W) k
        rw [hh] at hcap; grind only
      · have hz : W i k = 0 := Std.le_antisymm (Std.not_lt.mp hik) (feas.2.1 i k).1
        have hb := (feas.2.1 h k).2; rw [hz]; grind only
    · have hz : W h k = 0 := Std.le_antisymm (Std.not_lt.mp hhk) (feas.2.1 h k).1
      have hb := (feas.2.1 i k).2; rw [hz]; grind only
  have hsum := mean_mono_r hp hdisj
  rw [mean_add_r, mean_const_r μ one 1] at hsum
  change degree μ W h + degree μ W i ≤ 1 at hsum
  rw [hh] at hsum; exact hsum

/-- **Unconditional `Selected.opposite` (`0 < D + t - 1`)** from `FeasibleStep` + `1/2 ≤ ρ` + `1/2 < D`. -/
theorem opposite_of_D_gt_half (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    (hdens : 1 / 2 ≤ density μ W) (hDgt : 1 / 2 < maxDeg hK μ W) :
    0 < maxDeg hK μ W + (β - minDeg hK μ W - maxDeg hK μ W) - 1 := by
  let h := topAnchor hK μ W
  let D := maxDeg hK μ W
  let t := β - minDeg hK μ W - D
  apply Classical.byContradiction; intro hle
  have hDt : D + t ≤ 1 := by grind only
  have hpt : ∀ i, degree μ W i ≤ D - (2 * D - 1) * W h i := fun i => by
    by_cases hedge : 0 < W h i
    · have hdi : degree μ W i ≤ 1 - D := by
        by_cases hhigh : t < degree μ W i
        · have := neighbor_deg_le_one_sub_maxDeg hK hp one feas rfl hedge hhigh; grind only
        · have := Std.not_lt.mp hhigh; grind only
      have hscale := OrderedRing.mul_le_mul_of_nonneg_left (feas.2.1 h i).2
        (show 0 ≤ 2 * D - 1 by grind only)
      grind only
    · have hz : W h i = 0 := Std.le_antisymm (Std.not_lt.mp hedge) (feas.2.1 h i).1
      have hd : degree μ W i ≤ D := le_argMax hK (degree μ W) i
      rw [hz]; grind only
  have havg := mean_mono_r hp hpt
  rw [mean_sub_r, mean_const_r μ one D, mean_scale_r] at havg
  change density μ W ≤ D - (2 * D - 1) * D at havg
  have hsq : 0 < (2 * D - 1) * (2 * D - 1) :=
    OrderedRing.mul_pos (by grind only) (by grind only)
  grind only

/-- **Unconditional `Selected.opposite` (`0 < D + t - 1`)** directly from `FaceKKT`. -/
theorem faceKKT_opposite_unconditional (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2) :
    0 < maxDeg hK μ W + (β - minDeg hK μ W - maxDeg hK μ W) - 1 :=
  opposite_of_D_gt_half hK hp one feas hdens
    (faceKKT_minDeg_lt_half_lt_maxDeg hK hp one feas.2.1 face hs hdens hβ).2

/-- **Unconditional `highMiss` at ANY Maximum-Degree Vertex `h`**:
If `deg h = maxDeg`, `1 ≤ D + t`, and `t < deg i`, then `W h i = 0`. -/
theorem highMiss_at_any_maxDeg (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {h : Fin K} (hh : degree μ W h = maxDeg hK μ W)
    (hopp : 1 ≤ maxDeg hK μ W + (β - minDeg hK μ W - maxDeg hK μ W))
    (i : Fin K) (hhigh : β - minDeg hK μ W - maxDeg hK μ W < degree μ W i) :
    W h i = 0 := by
  apply Std.le_antisymm _ (feas.2.1 h i).1
  apply Std.not_lt.mp; intro hpos
  have hle := neighbor_deg_le_one_sub_maxDeg hK hp one feas hh hpos hhigh
  grind only

/-- Unconditional `PairCap` at any max-degree vertex `h`. -/
theorem pairCap_at_any_maxDeg (hK : 0 < K) {μ : Fin K → R} {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {h : Fin K} (hh : degree μ W h = maxDeg hK μ W)
    (i j : Fin K) (hij : 0 < W i j)
    (hsum : β < maxDeg hK μ W + degree μ W i + degree μ W j) :
    W h i * W h j = 0 := by
  by_cases hi : 0 < W h i
  · by_cases hj : 0 < W h j
    · have hcap := feas.2.2 (h, i, j) ⟨hi, hij, by rw [feas.1]; exact hj⟩
      unfold slots at hcap; rw [hh] at hcap; grind only
    · have hz : W h j = 0 := Std.le_antisymm (Std.not_lt.mp hj) (feas.2.1 h j).1
      rw [hz]; grind only
  · have hz : W h i = 0 := Std.le_antisymm (Std.not_lt.mp hi) (feas.2.1 h i).1
    rw [hz]; grind only

/-- Top-neighborhood coverage bound: when `1 ≤ D + t` and `t ≤ D`,
`density μ W ≤ D * (1 - D + t)`. -/
theorem density_le_topCoverage (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    (hopp : 1 ≤ maxDeg hK μ W + (β - minDeg hK μ W - maxDeg hK μ W))
    (htD : β - minDeg hK μ W - maxDeg hK μ W ≤ maxDeg hK μ W) :
    density μ W ≤ maxDeg hK μ W * (1 - maxDeg hK μ W + (β - minDeg hK μ W - maxDeg hK μ W)) := by
  let h := topAnchor hK μ W
  let D := maxDeg hK μ W
  let t := β - minDeg hK μ W - D
  have hpt : ∀ i, degree μ W i ≤ D - (D - t) * W h i := fun i => by
    by_cases hedge : 0 < W h i
    · have hle_t : degree μ W i ≤ t := by
        apply Std.not_lt.mp; intro hgt
        have hz := highMiss_at_any_maxDeg hK hp one feas rfl hopp i hgt
        grind only
      have hscale := OrderedRing.mul_le_mul_of_nonneg_left (feas.2.1 h i).2
        (show 0 ≤ D - t by grind only)
      grind only
    · have hz : W h i = 0 := Std.le_antisymm (Std.not_lt.mp hedge) (feas.2.1 h i).1
      have hd : degree μ W i ≤ D := le_argMax hK (degree μ W) i
      rw [hz]; grind only
  have havg := mean_mono_r hp hpt
  rw [mean_sub_r, mean_const_r μ one D, mean_scale_r] at havg
  change density μ W ≤ D - (D - t) * D at havg
  grind only

/-- **Unconditional `Selected.twoBottom` (`2 * m + D < β`, hence `m < t`)**
directly from `FaceKKT` + `0 < totalMarkedMass w` + `1/2 ≤ density` + `β ≤ 183/125`. -/
theorem faceKKT_twoBottom_unconditional (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β ≤ 183 / 125) :
    2 * minDeg hK μ W + maxDeg hK μ W < β := by
  have hsep := faceKKT_minDeg_lt_half_lt_maxDeg hK hp one feas.2.1 face hs hdens (by grind only)
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  let t := β - m - D
  by_cases htD : t ≤ D
  · have hopp := faceKKT_opposite_unconditional hK hp one feas face hs hdens (by grind only)
    have hcov := density_le_topCoverage hK hp one feas (by grind only) htD
    have hDpos : 0 < D := by grind only
    have hsq : 0 ≤ (750 * D - 433) * (750 * D - 433) := sq_nonneg_r (750 * D - 433)
    apply Classical.byContradiction; intro hge
    have h1 : 1 / 2 ≤ D * (1 - D + t) := Std.le_trans hdens hcov
    have h2 : 2 * t + D ≤ β := by grind only
    have h3 : 2 * D * (1 - D + t) = D * (2 - 3 * D + (2 * t + D)) := by grind only
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left h2 (Std.le_of_lt hDpos)
    have h5 := OrderedRing.mul_le_mul_of_nonneg_left hβ (Std.le_of_lt hDpos)
    grind only
  · have hDlt : D < t := Std.not_le.mp htD
    grind only

/-- **Unconditional Top-Row Payment Bound from `FaceKKT`**:
`D - rowCost topAnchor ≤ s + u + q_m ≤ 2 * s` whenever `t < D`. -/
theorem faceKKT_topCount_bound (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2)
    (htD : β - minDeg hK μ W - maxDeg hK μ W < maxDeg hK μ W) :
    maxDeg hK μ W - rowCost μ W (price μ w) (topAnchor hK μ W) ≤
      totalMarkedMass w + massU hK μ W w + massQ hK μ W w ∧
    maxDeg hK μ W - rowCost μ W (price μ w) (topAnchor hK μ W) ≤ 2 * totalMarkedMass w := by
  let h := topAnchor hK μ W
  let D := maxDeg hK μ W
  have hopp := faceKKT_opposite_unconditional hK hp one feas face hs hdens hβ
  have htop_zero : ∀ v, degree μ W v = D → W h v = 0 := fun v hv =>
    highMiss_at_any_maxDeg hK hp one feas rfl (by grind only) v (by rw [hv]; exact htD)
  have hdiff : D - rowCost μ W (price μ w) h =
      tripleIntegral (weightAt w) (fun τ => slots τ (W h)) := by
    have heq : D - rowCost μ W (price μ w) h = mean μ (fun j => price μ w j * W h j) := by
      rw [KKTToSection.paidRow_eq_deg_sub_rowCost μ W (price μ w) h]; rfl
    rw [heq, marginal_test μ hp w (W h), ← table_test w (fun τ => slots τ (W h))]
  have hslot_le : ∀ τ : Triple K, 0 < weightAt w τ →
      slots τ (W h) ≤ 1 + (if hasTop hK μ W τ then (1 : R) else 0) := fun τ hτ => by
    have htight := tight_of_face_weight_pos face hτ
    have hocc := htight.1
    have hsum_eq := htight.2
    have hb1 := feas.2.1 h τ.1; have hb2 := feas.2.1 h τ.2.1; have hb3 := feas.2.1 h τ.2.2
    by_cases hT : hasTop hK μ W τ
    · simp only [hT, ite_true]; unfold slots
      rcases hT with h1 | h2 | h3
      · rw [htop_zero τ.1 h1]; grind only
      · rw [htop_zero τ.2.1 h2]; grind only
      · rw [htop_zero τ.2.2 h3]; grind only
    · simp only [hT, ite_false]
      have hpair_zero : ∀ (u v z : Fin K),
          0 < W u v → degree μ W u + degree μ W v + degree μ W z = β →
          degree μ W z ≠ D → W h u = 0 ∨ W h v = 0 := fun u v z huv hdeg hne => by
        by_cases hu : 0 < W h u
        · by_cases hv : 0 < W h v
          · have hcap := feas.2.2 (h, u, v) ⟨hu, huv, by rw [feas.1]; exact hv⟩
            unfold slots at hcap
            change D + degree μ W u + degree μ W v ≤ β at hcap
            have hzD : degree μ W z ≤ D := le_argMax hK (degree μ W) z
            exfalso; exact hne (Std.le_antisymm hzD (by grind only))
          · exact Or.inr (Std.le_antisymm (Std.not_lt.mp hv) (feas.2.1 h v).1)
        · exact Or.inl (Std.le_antisymm (Std.not_lt.mp hu) (feas.2.1 h u).1)
      have hne1 : degree μ W τ.1 ≠ D := fun e => hT (Or.inl e)
      have hne2 : degree μ W τ.2.1 ≠ D := fun e => hT (Or.inr (Or.inl e))
      have hne3 : degree μ W τ.2.2 ≠ D := fun e => hT (Or.inr (Or.inr e))
      unfold slots at hsum_eq ⊢
      have h12 := hpair_zero τ.1 τ.2.1 τ.2.2 hocc.1 hsum_eq hne3
      have h23 := hpair_zero τ.2.1 τ.2.2 τ.1 hocc.2.1 (by grind only) hne1
      have h31 := hpair_zero τ.2.2 τ.1 τ.2.1 hocc.2.2 (by grind only) hne2
      rcases h12 with h1 | h2 <;> rcases h31 with h3 | h1' <;> rcases h23 with h2' | h3'
      all_goals try rw [h1]
      all_goals try rw [h2]
      all_goals try rw [h3]
      all_goals try rw [h1']
      all_goals try rw [h2']
      all_goals try rw [h3']
      all_goals grind only
  have hbound := tripleIntegral_mono_on_supp_r (fun t => (face.table t).1) hslot_le
  rw [← hdiff] at hbound
  have hrhs : tripleIntegral (weightAt w) (fun τ => 1 + (if hasTop hK μ W τ then (1 : R) else 0)) =
      totalMarkedMass w + massU hK μ W w + massQ hK μ W w := by
    rw [tripleIntegral_add_r, ← face.total]
    unfold massU massQ
    have hsplit : tripleIntegral (weightAt w) (fun τ => if hasTop hK μ W τ then (1 : R) else 0) =
        tripleIntegral (weightAt w) (fun τ => if hasTop hK μ W τ ∧ hasBot hK μ W τ then 1 else 0) +
        tripleIntegral (weightAt w) (fun τ => if hasTop hK μ W τ ∧ ¬ hasBot hK μ W τ then 1 else 0) := by
      rw [← tripleIntegral_add_r]
      refine tripleIntegral_congr_r (weightAt w) fun τ => ?_
      by_cases h1 : hasTop hK μ W τ <;> by_cases h2 : hasBot hK μ W τ <;>
        simp only [h1, h2, and_true, and_false, not_true_eq_false, not_false_eq_true,
          ite_true, ite_false] <;> grind only
    rw [hsplit]; grind only
  rw [hrhs] at hbound
  have hpart := faceKKT_mass_partition hK face
  exact ⟨hbound, by grind only⟩

/-- Exact bottom-degree paid-mass identity `mean (deg = m ? p : 0) = u + r`
directly from `FaceKKT` whenever `2 * m + D < β`. -/
theorem faceKKT_bottomPaid_eq_massU_add_massR (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (h2m : 2 * minDeg hK μ W + maxDeg hK μ W < β) :
    mean μ (fun i => if degree μ W i = minDeg hK μ W then price μ w i else 0) =
      massU hK μ W w + massR hK μ W w := by
  let m := minDeg hK μ W
  let D := maxDeg hK μ W
  have heq : mean μ (fun i => if degree μ W i = m then price μ w i else 0) =
      tripleIntegral (weightAt w) (fun τ => slots τ (fun i => if degree μ W i = m then 1 else 0)) := by
    have hfn : (fun i => if degree μ W i = m then price μ w i else 0) =
        (fun i => price μ w i * (if degree μ W i = m then 1 else 0)) := by
      funext i; split <;> grind only
    rw [hfn, marginal_test μ hp w _, ← table_test]
  rw [heq]
  have hpt : ∀ τ : Triple K, 0 < weightAt w τ →
      slots τ (fun i => if degree μ W i = m then (1 : R) else 0) =
        if hasBot hK μ W τ then 1 else 0 := fun τ hτ => by
    have htight := (tight_of_face_weight_pos face hτ).2
    have h1 : degree μ W τ.1 ≤ D := le_argMax hK (degree μ W) τ.1
    have h2 : degree μ W τ.2.1 ≤ D := le_argMax hK (degree μ W) τ.2.1
    have h3 : degree μ W τ.2.2 ≤ D := le_argMax hK (degree μ W) τ.2.2
    unfold slots at htight ⊢; unfold hasBot
    by_cases e1 : degree μ W τ.1 = m <;>
    by_cases e2 : degree μ W τ.2.1 = m <;>
    by_cases e3 : degree μ W τ.2.2 = m
    all_goals simp only [e1, e2, e3, ite_true, ite_false]
    all_goals first | rfl | grind only
  rw [tripleIntegral_congr_on_supp_r (fun t => (face.table t).1) hpt]
  unfold massU massR
  rw [← tripleIntegral_add_r]
  refine tripleIntegral_congr_r (weightAt w) fun τ => ?_
  by_cases h1 : hasTop hK μ W τ <;> by_cases h2 : hasBot hK μ W τ <;>
    simp only [h1, h2, and_true, and_false, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false] <;> grind only

/-- When `2 * m + D < β`, `r = 0`, and `0 < p (botAnchor)`, `0 < massU` holds directly from `FaceKKT`. -/
theorem faceKKT_massU_pos_of_noBotOnly (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (h2m : 2 * minDeg hK μ W + maxDeg hK μ W < β)
    (hr : massR hK μ W w = 0) (hqpos : 0 < price μ w (botAnchor hK μ W)) :
    0 < massU hK μ W w := by
  have heq := faceKKT_bottomPaid_eq_massU_add_massR hK hp face h2m
  rw [hr] at heq
  have hnn : ∀ i, 0 ≤ μ i * (if degree μ W i = minDeg hK μ W then price μ w i else 0) := fun i => by
    apply OrderedRing.mul_nonneg (Std.le_of_lt (hp i))
    split
    · exact (face.prices i).1
    · grind only
  have hpos : 0 < mean μ (fun i => if degree μ W i = minDeg hK μ W then price μ w i else 0) := by
    unfold mean
    refine (fsum_pos_iff hnn).mpr ⟨botAnchor hK μ W, ?_⟩
    simp only [minDeg, ite_true]
    exact OrderedRing.mul_pos (hp (botAnchor hK μ W)) hqpos
  grind only

/-- **Unconditional `bottomRoot` (`β ≤ m + 2 * D`, i.e., `t ≤ D`)** from ANY strictly
positive bottom price `0 < price μ w (botAnchor)`. -/
theorem faceKKT_bottomRoot_of_q_pos (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hqpos : 0 < price μ w (botAnchor hK μ W)) :
    β ≤ minDeg hK μ W + 2 * maxDeg hK μ W := by
  let a := botAnchor hK μ W
  have hinv : 0 < (μ a)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr (hp a)
  have hpt := price_as_table μ w a
  have hint : 0 < tripleIntegral (weightAt w) (multiplicity a) := by
    apply Std.not_le.mp; intro hle
    have := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hinv)
    rw [Semiring.mul_zero, ← hpt] at this
    exact Std.not_lt_of_ge this hqpos
  obtain ⟨t, ht_pos, hmult_pos⟩ :=
    exists_of_tripleIntegral_pos_r (fun u => (face.table u).1) (multiplicity_nonneg_r a) hint
  have htight := (tight_of_face_weight_pos face ht_pos).2
  have h1 : degree μ W t.1 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) t.1
  have h2 : degree μ W t.2.1 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) t.2.1
  have h3 : degree μ W t.2.2 ≤ maxDeg hK μ W := le_argMax hK (degree μ W) t.2.2
  unfold slots at htight
  rcases (multiplicity_pos_iff_r a t).mp hmult_pos with heq | heq | heq
  · rw [heq] at htight
    change minDeg hK μ W + degree μ W t.2.1 + degree μ W t.2.2 = β at htight; grind only
  · rw [heq] at htight
    change degree μ W t.1 + minDeg hK μ W + degree μ W t.2.2 = β at htight; grind only
  · rw [heq] at htight
    change degree μ W t.1 + degree μ W t.2.1 + minDeg hK μ W = β at htight; grind only

/-- **`1/2 ≤ q < 1` AND `t ≤ D`** from `FaceKKT` + `botBlockedCheap` + `priceCeiling`. -/
theorem faceKKT_q_ge_half_of_botBlockedCheap (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R}
    (box : Box W) {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w)
    (hdens : 1 / 2 ≤ density μ W) (hβ : β < 3 / 2)
    (hblk : ∀ i, ¬ Allowed W A (botAnchor hK μ W) i →
      1 ≤ price μ w (botAnchor hK μ W) + price μ w i)
    (pceil : ∀ i, price μ w i ≤ price μ w (botAnchor hK μ W)) :
    1 / 2 ≤ price μ w (botAnchor hK μ W) ∧
    price μ w (botAnchor hK μ W) < 1 ∧
    β ≤ minDeg hK μ W + 2 * maxDeg hK μ W := by
  let a := botAnchor hK μ W
  have hm_lt : degree μ W a < 1 / 2 :=
    (faceKKT_minDeg_lt_half_lt_maxDeg hK hp one box face hs hdens hβ).1
  obtain ⟨j, hj⟩ := exists_of_mean_lt_r hp one (W a) 1 (by change degree μ W a < 1; grind only)
  have hcomp : 1 ≤ price μ w a + price μ w j := by
    by_cases hall : Allowed W A a j
    · exact face.signs.nonfull a j hall hj
    · exact hblk j hall
  have hjle : price μ w j ≤ price μ w a := pceil j
  have hq_half : 1 / 2 ≤ price μ w a := by grind only
  have hq_lt1 : price μ w a < 1 := faceKKT_price_lt_one hp face a
  exact ⟨hq_half, hq_lt1, faceKKT_bottomRoot_of_q_pos hK hp face (by grind only)⟩

/-- **Unconditional `1/2 ≤ q < 1` AND `t ≤ D` on `botStrictMask` Whenever `W l l < 1`**:
Requires NEITHER `botBlockedCheap`, NOR `priceCeiling`, NOR all-pair `Complementary`! -/
theorem faceKKT_q_ge_half_of_botStrictMask_nonfull_loop (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {w : List (R × Triple K)}
    (face : FaceKKT μ one W β (botStrictMask hK μ W β) w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β ≤ 183 / 125)
    (hloop : W (botAnchor hK μ W) (botAnchor hK μ W) < 1) :
    1 / 2 ≤ price μ w (botAnchor hK μ W) ∧
    price μ w (botAnchor hK μ W) < 1 ∧
    β ≤ minDeg hK μ W + 2 * maxDeg hK μ W := by
  let a := botAnchor hK μ W
  have h2m := faceKKT_twoBottom_unconditional hK hp one feas face hs hdens hβ
  have hmt : degree μ W a < β - minDeg hK μ W - maxDeg hK μ W := by
    change minDeg hK μ W < β - minDeg hK μ W - maxDeg hK μ W; grind only
  have hall : Allowed W (botStrictMask hK μ W β) a a := by
    by_cases hpos : 0 < W a a
    · exact Or.inl hpos
    · have hz : W a a = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (feas.2.1 a a).1
      exact Or.inr ⟨hz, Or.inl ⟨rfl, hmt⟩⟩
  have hge := face.signs.nonfull a a hall hloop
  have hq_half : 1 / 2 ≤ price μ w a := by grind only
  have hq_lt1 : price μ w a < 1 := faceKKT_price_lt_one hp face a
  exact ⟨hq_half, hq_lt1, faceKKT_bottomRoot_of_q_pos hK hp face (by grind only)⟩

end StructuralEngine

/-!
================================================================================
SECTION 3: DIRECT ADAPTER `UnconditionalAdmissibleKKT` →
`KKTMarkedGraphonToSectionData` (`KKTToSection` & `Leaf4MarkedStep`)
================================================================================
-/

section ToSectionData

variable {K : Nat}

/-- **Unconditional Occupied Tight Anchor Extraction from `FaceKKT`**:
Directly invokes `KKTToSection.exists_occupied_tight_triple`, returning `(h, j, l)`
with positive raw & normalized weights on all 3 rotations, `Tight`, `Occupied`,
and all 3 raw (`≤ 1`) and normalized (`≤ s⁻¹`) pair-price bounds. -/
theorem faceKKT_occupied_tight_anchor {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w) :
    ∃ h j l : Fin K,
      0 < weightAt w (h, j, l) ∧
      0 < weightAt w (j, l, h) ∧
      0 < weightAt w (l, h, j) ∧
      0 < weightAt (normMarks w) (h, j, l) ∧
      Tight μ W β (h, j, l) ∧
      Occupied W (h, j, l) ∧
      price μ w h + price μ w j ≤ 1 ∧
      price μ w j + price μ w l ≤ 1 ∧
      price μ w l + price μ w h ≤ 1 ∧
      normPrice μ w h + normPrice μ w j ≤ (totalMarkedMass w)⁻¹ ∧
      normPrice μ w j + normPrice μ w l ≤ (totalMarkedMass w)⁻¹ ∧
      normPrice μ w l + normPrice μ w h ≤ (totalMarkedMass w)⁻¹ := by
  obtain ⟨⟨h, j, l⟩, hwt, htight, hocc⟩ :=
    KKTToSection.exists_occupied_tight_triple μ W β w face.table hs
  have hinv_pos : 0 < (totalMarkedMass w)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hs
  have hinv_nn : 0 ≤ (totalMarkedMass w)⁻¹ := Std.le_of_lt hinv_pos
  have hrot1 : weightAt w (j, l, h) = weightAt w (h, j, l) := face.rotation (h, j, l)
  have hrot2 : weightAt w (l, h, j) = weightAt w (h, j, l) :=
    (face.rotation (j, l, h)).trans hrot1
  have hp1 := face.signs.occupied h j hocc.1
  have hp2 := face.signs.occupied j l hocc.2.1
  have hp3 := face.signs.occupied l h hocc.2.2
  have hn1 : normPrice μ w h + normPrice μ w j ≤ (totalMarkedMass w)⁻¹ := by
    unfold normPrice normMarks; rw [price_scaleMarks, price_scaleMarks]
    have := OrderedRing.mul_le_mul_of_nonneg_left hp1 hinv_nn; grind only
  have hn2 : normPrice μ w j + normPrice μ w l ≤ (totalMarkedMass w)⁻¹ := by
    unfold normPrice normMarks; rw [price_scaleMarks, price_scaleMarks]
    have := OrderedRing.mul_le_mul_of_nonneg_left hp2 hinv_nn; grind only
  have hn3 : normPrice μ w l + normPrice μ w h ≤ (totalMarkedMass w)⁻¹ := by
    unfold normPrice normMarks; rw [price_scaleMarks, price_scaleMarks]
    have := OrderedRing.mul_le_mul_of_nonneg_left hp3 hinv_nn; grind only
  refine ⟨h, j, l, hwt, hrot1.symm ▸ hwt, hrot2.symm ▸ hwt, ?_, htight, hocc,
    hp1, hp2, hp3, hn1, hn2, hn3⟩
  unfold normMarks; rw [weightAt_scaleMarks]
  exact OrderedRing.mul_pos hinv_pos hwt

/-- **Unconditional Inclusion `Allowed W A ⊆ Unblocked`**:
For every compatible mask `A` on a symmetric capped kernel, every `Allowed W A`
pair is `KKTToSection.Unblocked μ W β`. -/
theorem allowed_implies_unblocked {μ : Fin K → R} {W : Kernel K R} {β : R}
    (sym : Symmetric W) (cap : Capped μ W β) {A : Mask K}
    (compA : Compatible μ W β A) {i j : Fin K} (hall : Allowed W A i j) :
    KKTToSection.Unblocked μ W β i j := by
  rcases hall with hpos | hA
  · exact KKTToSection.positive_edge_unblocked μ W β sym cap hpos
  · rintro ⟨k, hik, hjk, hover⟩
    have htri : TriangleOn (Allowed W A) (i, j, k) :=
      ⟨Or.inr hA, Or.inl hjk, Or.inl (by rw [sym k i]; exact hik)⟩
    rcases compA.slack (i, j, k) htri with hocc | hlt
    · have hz := compA.zeros i j hA
      have hpos : 0 < W i j := hocc.1
      rw [hz] at hpos; exact Std.lt_irrefl hpos
    · unfold slots at hlt; grind only

/-- **Exact implication direction**:
On a symmetric capped kernel, `KKTToSection.AdmissibleComplementary` implies
`UnconditionalAdmissibleKKT.PairSigns W A p` on EVERY compatible mask `A`. -/
theorem admissibleComplementary_implies_pairSigns {μ : Fin K → R} {W : Kernel K R}
    {β : R} (sym : Symmetric W) (cap : Capped μ W β) {A : Mask K}
    (compA : Compatible μ W β A) {p : Fin K → R}
    (hadm : KKTToSection.AdmissibleComplementary μ W β p) :
    PairSigns W A p where
  occupied i j hpos := (hadm i j).2 hpos
  nonfull i j hall hnf := (hadm i j).1 hnf (allowed_implies_unblocked sym cap compA hall)

/-- **Exact Converse Characterization (`FaceKKT` → `KKTToSection.AdmissibleComplementary`)**:
`AdmissibleComplementary` holds IF AND ONLY IF every `Unblocked` zero edge excluded
from `A` satisfies `1 ≤ p i + p j`. -/
theorem faceKKT_admissibleComplementary_iff {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} (box : Box W) {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w) :
    KKTToSection.AdmissibleComplementary μ W β (price μ w) ↔
      ∀ i j, W i j = 0 → KKTToSection.Unblocked μ W β i j → ¬ A i j →
        1 ≤ price μ w i + price μ w j := by
  constructor
  · intro hadm i j hz hunb _
    exact (hadm i j).1 (by rw [hz]; exact OrderedRing.zero_lt_one) hunb
  · intro hextra i j
    refine ⟨fun hlt hunb => ?_, face.signs.occupied i j⟩
    by_cases hpos : 0 < W i j
    · exact face.signs.nonfull i j (Or.inl hpos) hlt
    · have hz : W i j = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (box i j).1
      by_cases hA : A i j
      · exact face.signs.nonfull i j (Or.inr hA) hlt
      · exact hextra i j hz hunb hA

/-- Direct transfer from `FaceKKT` to `KKTToSection.AdmissibleComplementary` and
`KKTToSection.NoCappedImprovingVariation` whenever unblocked zeros off `A` satisfy
`1 ≤ p i + p j`. -/
theorem faceKKT_to_admissibleComplementary {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ = 1} {W : Kernel K R} (sym : Symmetric W) (box : Box W)
    {β : R} (cap : Capped μ W β) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w)
    (hrem : ∀ i j, W i j = 0 → KKTToSection.Unblocked μ W β i j → ¬ A i j →
      1 ≤ price μ w i + price μ w j) :
    KKTToSection.AdmissibleComplementary μ W β (price μ w) ∧
    KKTToSection.NoCappedImprovingVariation μ W β := by
  have hadm := (faceKKT_admissibleComplementary_iff box face).mpr hrem
  exact ⟨hadm, KKTToSection.admissible_stationary_capped μ hp W sym box β cap w face.support hadm⟩

/-- **Unconditional Bottom-Star Filling Below `t` on `botStrictMask`**:
Cheap spokes with `deg i < t` are unconditionally full (`W l i = 1`), and ALL
expensive spokes (`1 - q < p i`) are unconditionally zero (`W l i = 0`). -/
theorem faceKKT_botStrict_filling (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} (box : Box W) {β : R} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β (botStrictMask hK μ W β) w) :
    let l := botAnchor hK μ W
    let q := price μ w l
    (∀ i, degree μ W i < β - minDeg hK μ W - maxDeg hK μ W →
      price μ w i < 1 - q → W l i = 1) ∧
    (∀ i, 1 - q < price μ w i → W l i = 0) := by
  let l := botAnchor hK μ W
  have hstar := (face.anchors l).2.filling
  refine ⟨fun i hlt hcheap => ?_, fun i hexp => (hstar i).2 hexp⟩
  have hall : Allowed W (botStrictMask hK μ W β) l i := by
    by_cases hpos : 0 < W l i
    · exact Or.inl hpos
    · have hz : W l i = 0 := Std.le_antisymm (Std.not_lt.mp hpos) (box l i).1
      exact Or.inr ⟨hz, Or.inl ⟨rfl, hlt⟩⟩
  exact (hstar i).1 hall hcheap

/-- **Unconditional `FaceKKT` → `KKTToSection` Bundle**:
Assembles EVERY `KKTToSection` identity that holds unconditionally from `FaceKKT`,
`FeasibleStep`, and `0 < totalMarkedMass w`. -/
theorem faceKKT_section_unconditional_bundle {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) :
    (∃ h j l : Fin K, 0 < weightAt w (h, j, l) ∧ Tight μ W β (h, j, l) ∧ Occupied W (h, j, l) ∧
      price μ w h + price μ w j ≤ 1 ∧ price μ w j + price μ w l ≤ 1 ∧
      price μ w l + price μ w h ≤ 1 ∧
      ∀ i, β < degree μ W h + degree μ W j + degree μ W i →
        W h i * W j i = 0 ∧ W h i + W j i ≤ 1) ∧
    (∀ a, mean μ (fun i => price μ w i * W a i) = degree μ W a - rowCost μ W (price μ w) a) ∧
    (KKTToSection.vertexMoment μ hp).val (fun _ => 1) = 1 ∧
    (KKTToSection.rawMarkMoment w (fun z hz => (face.support z hz).1)).val (fun _ => 1) =
      totalMarkedMass w ∧
    (∀ a b, 0 < W a b → ∀ u v, 0 < W u v →
      β < degree μ W a + degree μ W b + degree μ W u →
      β < degree μ W a + degree μ W b + degree μ W v →
      W a u * W b u = 0 ∧ W a v * W b v = 0) ∧
    mean μ (rowCost μ W (price μ w)) = density μ W - β * totalMarkedMass w ∧
    mean μ (fun i => mean μ (fun j => (1 - W i j) * price μ w i)) =
      3 * totalMarkedMass w - β * totalMarkedMass w ∧
    (∀ i j, 0 < W i j → W i j < 1 → price μ w i + price μ w j = 1) := by
  obtain ⟨h, j, l, hwt, _, _, _, htight, hocc, hp1, hp2, hp3, _, _, _⟩ :=
    faceKKT_occupied_tight_anchor face hs
  refine ⟨⟨h, j, l, hwt, htight, hocc, hp1, hp2, hp3, fun i hover =>
      KKTToSection.unconditional_exterior_disjoint μ W β feas.1 feas.2.1 feas.2.2 hocc.1 hover⟩,
    fun a => KKTToSection.paidRow_eq_deg_sub_rowCost μ W (price μ w) a,
    KKTToSection.vertexMoment_mass μ hp one,
    KKTToSection.rawMarkMoment_mass w (fun z hz => (face.support z hz).1),
    fun a b hab u v _ hu hv =>
      ⟨(KKTToSection.unconditional_exterior_disjoint μ W β feas.1 feas.2.1 feas.2.2 hab hu).1,
       (KKTToSection.unconditional_exterior_disjoint μ W β feas.1 feas.2.1 feas.2.2 hab hv).1⟩,
    faceKKT_average_row_cost hp feas.1 face,
    faceKKT_complement_paid hp face,
    fun i j hlo hhi => face.signs.fractional hlo hhi⟩

/-- Minimal residual strip-structure fields required beyond `FaceKKT` + `FeasibleStep`
+ `0 < totalMarkedMass w` + `density = 1/2` + `β ≤ 183/125` to construct a full
`KKTToSection.Leaf4MarkedStep K k R`.

Already discharged unconditionally by `FaceKKT` (and therefore omitted here):
`w_supp`, `edge_price_le`, `q_lt_one`, `price_l`, `deg_range`, `deg l < deg j`,
`highMiss`, and the expensive half `1 - q < p i → W l i = 0` (plus the cheap half
on every `Allowed W A l i`, including all `deg i < t` when `A = botStrictMask`). -/
structure FaceKKTToLeaf4StepExtra (hK : 0 < K) (k : Nat) (μ : Fin K → R)
    (W : Kernel K R) (β : R) (A : Mask K) (w : List (R × Triple K)) where
  h : Fin K
  j : Fin K
  l : Fin K
  anchor_tight : Tight μ W β (h, j, l)
  h_is_max : degree μ W h = maxDeg hK μ W
  l_is_min : degree μ W l = minDeg hK μ W
  j_lt_h : degree μ W j < degree μ W h
  q_half : 1 / 2 ≤ price μ w l
  price_le_q : ∀ i, price μ w i ≤ price μ w l
  anchor_cost :
    rowCost μ W (price μ w) h = 1 / 2 - β * totalMarkedMass w ∧
    rowCost μ W (price μ w) j = 1 / 2 - β * totalMarkedMass w ∧
    rowCost μ W (price μ w) l = 1 / 2 - β * totalMarkedMass w
  bridge : Fin K → Prop
  tieBridge : ∀ i, degree μ W i = degree μ W j → 0 < W h i → bridge i
  bottom_blocked_cheap : ∀ i, ¬ Allowed W A l i → price μ w i < 1 - price μ w l → W l i = 1
  marks : Fin k → Leaf4RawBills.Mark (Fin K)
  mw : Fin k → R
  mw_nonneg : ∀ r, 0 ≤ mw r
  marks_occ : ∀ r, Occupied W ((marks r).i, (marks r).j, (marks r).l)
  marks_tight : ∀ r, (marks r).total (degree μ W) = β
  marks_marginal : ∀ f : Fin K → R,
    atoms w (fun t => slots t f) = mean mw (fun r => (marks r).total f)
  marks_mass : fsum mw = totalMarkedMass w
  marks_support : ∀ r, match (marks r).kind with
    | .mixed => degree μ W (marks r).i = degree μ W h ∧
        bridge (marks r).j ∧ price μ w (marks r).l = price μ w l
    | .wing => degree μ W (marks r).j + degree μ W (marks r).l =
        degree μ W l + degree μ W j ∧
        degree μ W (marks r).l ≤ degree μ W (marks r).j ∧
        degree μ W (marks r).j ≤ degree μ W j
    | .center => degree μ W (marks r).i = degree μ W j ∧
        degree μ W (marks r).j + degree μ W (marks r).l =
        degree μ W l + degree μ W h ∧
        degree μ W (marks r).l ≤ degree μ W (marks r).j ∧
        degree μ W (marks r).j < degree μ W h
    | .ordinary => degree μ W (marks r).i < degree μ W h ∧
        degree μ W (marks r).j < degree μ W h ∧
        degree μ W (marks r).l < degree μ W h
    | .flat => (degree μ W j ≤ degree μ W (marks r).i ∧
        degree μ W j ≤ degree μ W (marks r).j ∧
        degree μ W j ≤ degree μ W (marks r).l) ∧
        ¬ bridge (marks r).i ∧ ¬ bridge (marks r).j ∧ ¬ bridge (marks r).l

/-- **Direct Constructor of `KKTToSection.Leaf4MarkedStep K k R` from `FaceKKT`**. -/
def faceKKT_to_leaf4MarkedStep (hK : 0 < K) {k : Nat} {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w)
    (hdens : density μ W = 1 / 2) (hβ : β ≤ 183 / 125)
    (E : FaceKKTToLeaf4StepExtra hK k μ W β A w) :
    KKTToSection.Leaf4MarkedStep K k R where
  μ := μ
  μ_pos := hp
  μ_one := one
  W := W
  W_sym := feas.1
  W_box := feas.2.1
  β := β
  W_cap := feas.2.2
  w := w
  w_supp := face.support
  edge_price_le := face.signs.occupied
  h := E.h
  j := E.j
  l := E.l
  anchor_tight := E.anchor_tight
  density_half := hdens
  q := price μ w E.l
  q_half := E.q_half
  q_lt_one := faceKKT_price_lt_one hp face E.l
  price_le_q := E.price_le_q
  price_l := rfl
  deg_range := fun i =>
    ⟨E.l_is_min.symm ▸ argMin_le hK (degree μ W) i,
     E.h_is_max.symm ▸ le_argMax hK (degree μ W) i⟩
  deg_order := by
    have h2m := faceKKT_twoBottom_unconditional hK hp one feas face hs
      (Std.le_of_eq hdens.symm) hβ
    have ht := E.anchor_tight.2
    unfold slots at ht
    rw [E.h_is_max, E.l_is_min] at ht
    exact ⟨by rw [E.l_is_min]; grind only, E.j_lt_h⟩
  anchor_cost := E.anchor_cost
  bridge := E.bridge
  highMiss := fun i hgt => by
    have hopp := faceKKT_opposite_unconditional hK hp one feas face hs
      (Std.le_of_eq hdens.symm) (by grind only)
    have ht := E.anchor_tight.2
    unfold slots at ht
    rw [E.h_is_max, E.l_is_min] at ht
    have hgt' : β - minDeg hK μ W - maxDeg hK μ W < degree μ W i := by grind only
    exact highMiss_at_any_maxDeg hK hp one feas E.h_is_max (by grind only) i hgt'
  tieBridge := E.tieBridge
  bottom_filling := fun i => by
    have hstar := (face.anchors E.l).2.filling i
    refine ⟨fun hcheap => ?_, hstar.2⟩
    by_cases hall : Allowed W A E.l i
    · exact hstar.1 hall hcheap
    · exact E.bottom_blocked_cheap i hall hcheap
  marks := E.marks
  mw := E.mw
  mw_nonneg := E.mw_nonneg
  marks_occ := E.marks_occ
  marks_tight := E.marks_tight
  marks_marginal := E.marks_marginal
  marks_mass := E.marks_mass
  marks_support := E.marks_support

end ToSectionData

/-!
================================================================================
SECTION 4: DIRECT ADAPTER TO `MasterGlue.Profile`, `MasterGlue.Selected`,
SUPPORT-INDEXED `PaidMarginal`, `Leaf4RawBills.VertexLaws`, & ALL-`n` HANDOFF
================================================================================
-/

section ToMasterSelected

variable {K : Nat}

/-- Canonical `MasterGlue.Profile R` built directly from `(μ, W, β, w)` anchored at
`botAnchor`, with zero dependence on `ExtremalKKT.Calibrated`. -/
def faceBotProfile (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K)) : MasterGlue.Profile R where
  β := β
  m := minDeg hK μ W
  D := maxDeg hK μ W
  s := totalMarkedMass w
  u := massU hK μ W w
  q_m := massQ hK μ W w
  r := massR hK μ W w
  w := massW hK μ W w
  star := anchorStar μ one W w (botAnchor hK μ W)
  degree := degree μ W
  entry := W
  aePair P := ∀ i j, P i j
  measurableCut _ := True
  capacity₀ k := mean μ fun i => if minDeg hK μ W < degree μ W i ∧ k.val i = true then 0 else 1
  capacity₁ k := mean μ fun i => if minDeg hK μ W < degree μ W i ∧ k.val i = false then 0 else 1

/-- Canonical `Leaf4RawBills.State R` and `Observables` directly on `faceBotProfile`. -/
def faceState (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K)) : Leaf4RawBills.State R :=
  MarkedToLP.state (faceBotProfile hK μ one W β w)

def faceObserved (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K)) :
    Leaf4RawBills.Observables (MarkedToLP.Typical (faceBotProfile hK μ one W β w)) R :=
  MarkedToLP.observed (faceBotProfile hK μ one W β w)
    ⟨topAnchor hK μ W, trivial⟩
    (fun i => degree μ W i.val = β - minDeg hK μ W - maxDeg hK μ W ∧
      0 < W (topAnchor hK μ W) i.val)

theorem faceState_coords (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K)) :
    let st := faceState hK μ one W β w
    st.β = β ∧
    st.D = maxDeg hK μ W ∧
    st.t = β - minDeg hK μ W - maxDeg hK μ W ∧
    st.m = minDeg hK μ W ∧
    st.s = totalMarkedMass w ∧
    st.c = 1 / 2 - β * totalMarkedMass w ∧
    st.q = price μ w (botAnchor hK μ W) ∧
    st.b = massU hK μ W w ∧
    st.w = massW hK μ W w := by
  dsimp only [faceState, MarkedToLP.state, Leaf4RawBills.State.β, Leaf4RawBills.State.D,
    Leaf4RawBills.State.t, Leaf4RawBills.State.m, Leaf4RawBills.State.c,
    faceBotProfile, MasterGlue.Profile.t, MasterGlue.Profile.c, anchorStar]
  refine ⟨by grind only, by grind only, by grind only, by grind only, rfl, by grind only,
    rfl, rfl, rfl⟩

/-- The finite weighted mean on `faceBotProfile` automatically satisfies `MarkedToLP.PositiveMean`. -/
theorem face_positiveMean (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) (W : Kernel K R) (β : R) (w : List (R × Triple K)) :
    MarkedToLP.PositiveMean (faceBotProfile hK μ one W β w) :=
  fun _ _ _ _ hle => mean_mono_r hp fun i => hle i trivial

/-- **Positive-weight support subtype `PosTriple w`**:
Indexes only triples with `0 < weightAt w t`, so zero-weight non-tight triples
(such as `(bot, bot, bot)`) are excluded from every universal quantifier over the index. -/
abbrev PosTriple {n : Nat} (w : List (R × Triple n)) : Type :=
  { t : Triple n // 0 < weightAt w t }

/-- Every triple in `PosTriple w` is unconditionally `Tight` and `Occupied`! -/
theorem posTriple_tight_and_occupied {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (t : PosTriple w) :
    Tight μ W β t.val ∧ Occupied W t.val :=
  let ht := tight_of_face_weight_pos face t.property
  ⟨ht, ht.1⟩

/-- Exact finite triple integral restricted to positive-weight support `PosTriple w`. -/
def supportIntegral {n : Nat} (w : List (R × Triple n)) (f : PosTriple w → R) : R :=
  tripleIntegral (weightAt w) (fun t => if h : 0 < weightAt w t then f ⟨t, h⟩ else 0)

/-- `supportIntegral` as a genuine `Leaf4RawBills.TestIntegral (PosTriple w) R`. -/
def supportTestIntegral (w : List (R × Triple K)) (hw : ∀ t, 0 ≤ weightAt w t) :
    Leaf4RawBills.TestIntegral (PosTriple w) R where
  has f v := supportIntegral w f = v
  plus := by
    intro f g a b ha hb
    unfold supportIntegral at ha hb ⊢
    rw [← ha, ← hb, ← tripleIntegral_add_r]
    refine tripleIntegral_congr_r (weightAt w) fun t => ?_
    by_cases h : 0 < weightAt w t <;> simp only [h, dite_true, dite_false] <;> grind only
  minus := by
    intro f g a b ha hb
    unfold supportIntegral at ha hb ⊢
    rw [← ha, ← hb, ← tripleIntegral_sub_r]
    refine tripleIntegral_congr_r (weightAt w) fun t => ?_
    by_cases h : 0 < weightAt w t <;> simp only [h, dite_true, dite_false] <;> grind only
  times := by
    intro c f a ha
    unfold supportIntegral at ha ⊢
    rw [← ha, ← tripleIntegral_scale_r]
    refine tripleIntegral_congr_r (weightAt w) fun t => ?_
    by_cases h : 0 < weightAt w t <;> simp only [h, dite_true, dite_false] <;> grind only
  mono := by
    intro f g a b ha hb hle
    unfold supportIntegral at ha hb
    rw [← ha, ← hb]
    refine tripleIntegral_mono_on_supp_r hw fun t ht => ?_
    simp only [ht, dite_true]
    exact hle ⟨t, ht⟩

/-- Raw positive-support mark map into `Leaf4RawBills.Mark` (with explicit role tag
`.mixed / .wing / .ordinary` matching the three top/bottom classes; note full role
ordering for `Leaf4RawBills.MarkLaws` uses the explicit `Leaf4MarkedStep` interface). -/
def supportMark (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K)) (t : PosTriple w) :
    Leaf4RawBills.Mark (MarkedToLP.Typical (faceBotProfile hK μ one W β w)) :=
  { kind := if hasTop hK μ W t.val then
              (if hasBot hK μ W t.val then .mixed else .wing)
            else .ordinary
    i := ⟨t.val.1, trivial⟩
    j := ⟨t.val.2.1, trivial⟩
    l := ⟨t.val.2.2, trivial⟩ }

/-- Every `supportMark` on `PosTriple w` has exact degree sum `β`. -/
theorem supportMark_all_tight (hK : 0 < K) {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (t : PosTriple w) :
    (supportMark hK μ one W β w t).total (faceObserved hK μ one W β w).deg = β :=
  (posTriple_tight_and_occupied face t).1.2

/-- Total mass of `supportTestIntegral` equals `totalMarkedMass w`. -/
theorem supportTestIntegral_mass {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) :
    (supportTestIntegral w fun t => (face.table t).1).has (fun _ => 1) (totalMarkedMass w) := by
  change supportIntegral w (fun _ => 1) = totalMarkedMass w
  unfold supportIntegral
  rw [face.total]
  refine tripleIntegral_congr_on_supp_r (fun t => (face.table t).1) fun t ht => ?_
  simp only [ht, dite_true]

/-- **Unconditional Support-Indexed `MarkedToLP.PaidMarginal`**:
Holds for EVERY `FaceKKT` witness with ZERO non-tight triples in the index! -/
theorem faceKKT_support_paidMarginal (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} {A : Mask K}
    {w : List (R × Triple K)} (face : FaceKKT μ one W β A w) :
    MarkedToLP.PaidMarginal (faceObserved hK μ one W β w)
      (supportMark hK μ one W β w)
      (MarkedToLP.starTests (faceBotProfile hK μ one W β w)
        (face_positiveMean hK hp one W β w))
      (supportTestIntegral w fun t => (face.table t).1) := by
  intro f v ⟨g, _, hval, hagree⟩
  change supportIntegral w (fun t => (supportMark hK μ one W β w t).total f) = v
  unfold supportIntegral
  have hcongr : tripleIntegral (weightAt w)
      (fun t => if h : 0 < weightAt w t then (supportMark hK μ one W β w ⟨t, h⟩).total f else 0) =
      tripleIntegral (weightAt w) (fun t => slots t (fun i => f ⟨i, trivial⟩)) := by
    refine tripleIntegral_congr_on_supp_r (fun t => (face.table t).1) fun t ht => ?_
    simp only [ht, dite_true]; rfl
  rw [hcongr, table_test, ← marginal_test μ hp w (fun i => f ⟨i, trivial⟩), ← hval]
  refine fsum_congr fun i => ?_
  have hi := hagree ⟨i, trivial⟩
  change μ i * (price μ w i * f ⟨i, trivial⟩) = μ i * g i
  rw [hi]; rfl

/-- Direct recovery of `MasterGlue.StarInputs` and `MasterGlue.StarLaws` at anchor `a`
from `FaceKKT` plus the exact `UnconditionalAdmissibleKKT.imported_star_iff` condition
`∀ i, ¬ Allowed W A a i → 1 ≤ p a + p i`. -/
theorem faceKKT_starInputs_of_blockedCheap {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (a : Fin K)
    (hblk : ∀ i, ¬ Allowed W A a i → 1 ≤ price μ w a + price μ w i) :
    MasterGlue.StarInputs (anchorStar μ one W w a) (degree μ W a)
      (rowCost μ W (price μ w) a) (totalMarkedMass w) ∧
    MasterGlue.StarLaws (anchorStar μ one W w a) (degree μ W a)
      (rowCost μ W (price μ w) a) (totalMarkedMass w) := by
  have h := (face.anchors a).1
  have hinp : MasterGlue.StarInputs (anchorStar μ one W w a) (degree μ W a)
      (rowCost μ W (price μ w) a) (totalMarkedMass w) :=
    ⟨h.windows, fun i _ => ⟨h.box i, h.occupied i, fun nf =>
      (Classical.em (Allowed W A a i)).elim (fun yes => h.nonfull i yes nf) (hblk i)⟩,
      trivial, trivial, trivial, rfl, rfl, h.total⟩
  exact ⟨hinp, MasterGlue.s2_star_filling hinp⟩

/-- Minimal, transparent residual hypotheses beyond `FaceKKT` + `FeasibleStep` +
`0 < totalMarkedMass w` + `density = 1/2` + `β ≤ 183/125` required to construct
`MasterGlue.Selected (faceBotProfile hK μ one W β w)`.

Unlike the stronger `Calibrated` route, this structure requires neither
all-pair `Complementary` nor a separate `secondMoment` hypothesis; the latter
is discharged by `faceKKT_secondMoment_unconditional` and
`faceKKT_priceMass_unconditional`. The remaining six fields are explicit. -/
structure FaceKKTSelectedExtra (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (A : Mask K) (w : List (R × Triple K)) : Prop where
  botBlockedCheap : ∀ i, ¬ Allowed W A (botAnchor hK μ W) i →
    1 ≤ price μ w (botAnchor hK μ W) + price μ w i
  botRowCost : rowCost μ W (price μ w) (botAnchor hK μ W) = 1 / 2 - β * totalMarkedMass w
  priceCeiling : ∀ i, price μ w i ≤ price μ w (botAnchor hK μ W)
  saturation : (faceBotProfile hK μ one W β w).t = (faceBotProfile hK μ one W β w).D →
    ∀ k, (faceBotProfile hK μ one W β w).globalCut k →
      MasterGlue.Saturated (faceBotProfile hK μ one W β w) k
  noBottomOnly : MasterGlue.Interior (faceBotProfile hK μ one W β w) →
    0 < massQ hK μ W w → 0 < massR hK μ W w → False
  mixedPos : MasterGlue.Interior (faceBotProfile hK μ one W β w) → 0 < massU hK μ W w

/-- Helper constructor in the `massR = 0` regime: automatically discharges both
`noBottomOnly` and `mixedPos` from `FaceKKT` (leaving only 4 residual obligations). -/
theorem faceKKTSelectedExtra_of_noBotOnly (hK : 0 < K) {μ : Fin K → R}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) (hs : 0 < totalMarkedMass w)
    (hdens : 1 / 2 ≤ density μ W) (hβ : β ≤ 183 / 125)
    (hblk : ∀ i, ¬ Allowed W A (botAnchor hK μ W) i →
      1 ≤ price μ w (botAnchor hK μ W) + price μ w i)
    (botRow : rowCost μ W (price μ w) (botAnchor hK μ W) = 1 / 2 - β * totalMarkedMass w)
    (pceil : ∀ i, price μ w i ≤ price μ w (botAnchor hK μ W))
    (sat : (faceBotProfile hK μ one W β w).t = (faceBotProfile hK μ one W β w).D →
      ∀ k, (faceBotProfile hK μ one W β w).globalCut k →
        MasterGlue.Saturated (faceBotProfile hK μ one W β w) k)
    (hr0 : massR hK μ W w = 0) :
    FaceKKTSelectedExtra hK μ one W β A w where
  botBlockedCheap := hblk
  botRowCost := botRow
  priceCeiling := pceil
  saturation := sat
  noBottomOnly := fun _ _ hr => by rw [hr0] at hr; grind only
  mixedPos := fun _ =>
    faceKKT_massU_pos_of_noBotOnly hK hp face
      (faceKKT_twoBottom_unconditional hK hp one feas face hs hdens hβ) hr0
      (by
        have hq := (faceKKT_q_ge_half_of_botBlockedCheap hK hp one feas.2.1 face hs
          hdens (by grind only) hblk pceil).1
        grind only)

/-- **Direct Construction of `MasterGlue.Selected` from `FaceKKT`** (ZERO all-pair
`Complementary`, ZERO `secondMoment` parameter!). -/
theorem faceKKT_to_selected (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : density μ W = 1 / 2) (hβ : β ≤ 183 / 125)
    (extra : FaceKKTSelectedExtra hK μ one W β A w) :
    MasterGlue.Selected (faceBotProfile hK μ one W β w) where
  starInputs := by
    have hst := (faceKKT_starInputs_of_blockedCheap face (botAnchor hK μ W) extra.botBlockedCheap).1
    rw [extra.botRowCost] at hst
    exact hst
  twoBottom :=
    faceKKT_twoBottom_unconditional hK hp one feas face hs (Std.le_of_eq hdens.symm) hβ
  bottomRoot :=
    (faceKKT_q_ge_half_of_botBlockedCheap hK hp one feas.2.1 face hs
      (Std.le_of_eq hdens.symm) (by grind only) extra.botBlockedCheap extra.priceCeiling).2.2
  priceMass :=
    faceKKT_priceMass_unconditional hp one face hs (Std.le_of_eq hdens.symm) (by grind only)
  minRow := by
    change 1 / 2 - β * totalMarkedMass w ≤ minDeg hK μ W
    rw [← extra.botRowCost]
    exact (faceKKT_rowCost_bounds hp feas.2.1 face (botAnchor hK μ W)).2
  saturation := extra.saturation
  masses := fun hint => by
    have hp4 := faceKKT_mass_partition hK face
    exact ⟨extra.mixedPos hint, hp4.2.1, hp4.2.2.1, hp4.2.2.2.1, hp4.2.2.2.2⟩
  noBottomOnly := extra.noBottomOnly
  opposite := fun _ _ _ =>
    faceKKT_opposite_unconditional hK hp one feas face hs
      (Std.le_of_eq hdens.symm) (show β < 3 / 2 by have := hβ; grind only)

/-- **Direct Construction of `Leaf4RawBills.VertexLaws` from `FaceKKT`**
(works for ANY `1/2 ≤ density μ W`, ZERO all-pair `Complementary`). -/
theorem faceKKT_to_vertexLaws (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : 1 / 2 ≤ density μ W) (hβ : β ≤ 183 / 125)
    (hq_half : 1 / 2 ≤ price μ w (botAnchor hK μ W))
    (pceil : ∀ i, price μ w i ≤ price μ w (botAnchor hK μ W))
    (htD : β - minDeg hK μ W - maxDeg hK μ W < maxDeg hK μ W) :
    Leaf4RawBills.VertexLaws (faceState hK μ one W β w) (faceObserved hK μ one W β w) := by
  have h2m := faceKKT_twoBottom_unconditional hK hp one feas face hs hdens hβ
  have hq_lt1 := faceKKT_price_lt_one hp face (botAnchor hK μ W)
  have hopp := faceKKT_opposite_unconditional hK hp one feas face hs hdens (by grind only)
  have hcoord := faceState_coords hK μ one W β w
  have hint : (faceState hK μ one W β w).Interior := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcoord.2.2.2.2.2.2.1]; exact hq_half
    · rw [hcoord.2.2.2.2.2.2.1]; exact hq_lt1
    · rw [hcoord.2.2.2.1, hcoord.2.2.1]
      change minDeg hK μ W < β - minDeg hK μ W - maxDeg hK μ W; grind only
    · rw [hcoord.2.2.1, hcoord.2.1]; exact htD
  refine ⟨hint, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i hhi => ?_,
    fun i htie hpos => ?_⟩
  · have hdb := faceKKT_degree_bounds hK hp one feas.2.1 i.val
    rw [hcoord.2.2.2.1, hcoord.2.1]
    exact ⟨hdb.2.1, hdb.2.2.1⟩
  · rw [hcoord.2.2.2.2.2.2.1]
    exact ⟨(face.prices i.val).1, pceil i.val⟩
  · exact feas.2.1 (topAnchor hK μ W) i.val
  · exact feas.2.1 (botAnchor hK μ W) i.val
  · rw [hcoord.2.2.1] at hhi
    exact highMiss_at_any_maxDeg hK hp one feas rfl (by grind only) i.val hhi
  · rw [hcoord.2.2.1] at htie
    exact ⟨htie, hpos⟩

/-- Direct bridge into `MarkedToLP.selectedStarTests` from `FaceKKT`. -/
theorem faceKKT_to_selectedStarTests (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : density μ W = 1 / 2) (hβ : β ≤ 183 / 125)
    (extra : FaceKKTSelectedExtra hK μ one W β A w) :
    let x := faceBotProfile hK μ one W β w
    let μT := MarkedToLP.starTests x (face_positiveMean hK hp one W β w)
    let o := faceObserved hK μ one W β w
    μT.has (fun _ => 1) 1 ∧
    μT.has o.price (3 * x.s) ∧
    μT.has o.bottom x.m ∧
    μT.has (fun i => o.price i * o.bottom i) (x.m - x.c) ∧
    μT.has (fun i => Leaf4RawBills.pos ((1 - x.star.q) - o.price i)) (x.c - x.star.q * x.m) :=
  MarkedToLP.selectedStarTests
    (faceKKT_to_selected hK hp one feas face hs hdens hβ extra)
    (face_positiveMean hK hp one W β w)
    ⟨topAnchor hK μ W, trivial⟩
    (fun i => degree μ W i.val = β - minDeg hK μ W - maxDeg hK μ W ∧
      0 < W (topAnchor hK μ W) i.val)

/-- **Honest `MasterGlue.pathA_exhaustion` Dichotomy Directly from `FaceKKT` at `realY0`**
(ZERO `Calibrated`, ZERO `secondMoment` parameter!). -/
theorem faceKKT_honest_dichotomy_realY0 (hK : 0 < K) {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} {β : R} (feas : FeasibleStep K μ β W)
    {A : Mask K} {w : List (R × Triple K)} (face : FaceKKT μ one W β A w)
    (hs : 0 < totalMarkedMass w) (hdens : density μ W = 1 / 2)
    (hhi : β < realY0)
    (extra : FaceKKTSelectedExtra hK μ one W β A w) :
    let x := faceBotProfile hK μ one W β w
    let st := faceState hK μ one W β w
    (x.m < 1 / 2 ∧ 1 / 2 < x.D ∧ x.m < x.t ∧ x.t ≤ x.D ∧
      1 / 2 ≤ x.star.q ∧ x.star.q < 1 ∧ 0 < x.D + x.t - 1 ∧
      0 < 3 * x.s ∧ 3 * x.s < 1 / 2) ∧
    (x.β ≤ 263 / 182 ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf1 x) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf2 x) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf3 x) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf4 x ∧ x.star.q = 1 / 2) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf4 x ∧ x.w = 0) ∨
     (MasterGlue.MasterContext x realY0 ∧ MasterGlue.Leaf4 x ∧ st.Interior ∧
      1 / 2 < x.star.q ∧ x.star.q < 1 ∧ 0 < x.w ∧ 0 < x.u ∧ 0 < x.q_m ∧
      x.r = 0 ∧ 0 < x.D + x.t - 1 ∧
      Leaf4RawBills.VertexLaws st (faceObserved hK μ one W β w))) := by
  have henc := realY0_lt_1463878
  have hβ183 : β ≤ 183 / 125 := Std.le_trans (Std.le_of_lt hhi) realY0_le_183_div_125
  have hβ32 : β < 3 / 2 := Std.lt_trans hhi realY0_lt_three_halves
  have hdens_ge : 1 / 2 ≤ density μ W := Std.le_of_eq hdens.symm
  have hsep := faceKKT_minDeg_lt_half_lt_maxDeg hK hp one feas.2.1 face hs hdens_ge hβ32
  have h2m := faceKKT_twoBottom_unconditional hK hp one feas face hs hdens_ge hβ183
  have hq := faceKKT_q_ge_half_of_botBlockedCheap hK hp one feas.2.1 face hs
    hdens_ge hβ32 extra.botBlockedCheap extra.priceCeiling
  have hopp := faceKKT_opposite_unconditional hK hp one feas face hs hdens_ge hβ32
  have hpm := faceKKT_priceMass_unconditional hp one face hs hdens_ge hβ32
  have hbase : (faceBotProfile hK μ one W β w).m < 1 / 2 ∧
      1 / 2 < (faceBotProfile hK μ one W β w).D ∧
      (faceBotProfile hK μ one W β w).m < (faceBotProfile hK μ one W β w).t ∧
      (faceBotProfile hK μ one W β w).t ≤ (faceBotProfile hK μ one W β w).D ∧
      1 / 2 ≤ (faceBotProfile hK μ one W β w).star.q ∧
      (faceBotProfile hK μ one W β w).star.q < 1 ∧
      0 < (faceBotProfile hK μ one W β w).D + (faceBotProfile hK μ one W β w).t - 1 ∧
      0 < 3 * (faceBotProfile hK μ one W β w).s ∧
      3 * (faceBotProfile hK μ one W β w).s < 1 / 2 := by
    refine ⟨hsep.1, hsep.2, ?_, ?_, hq.1, hq.2.1, hopp, hpm.1, hpm.2⟩
    · change minDeg hK μ W < β - minDeg hK μ W - maxDeg hK μ W; grind only
    · change β - minDeg hK μ W - maxDeg hK μ W ≤ maxDeg hK μ W; grind only
  refine ⟨hbase, ?_⟩
  have hexh := MasterGlue.pathA_exhaustion (x := faceBotProfile hK μ one W β w)
    hhi henc (fun _ => faceKKT_to_selected hK hp one feas face hs hdens hβ183 extra)
  rcases hexh with hlow | ⟨ctx, hleaf⟩
  · exact Or.inl hlow
  · rcases hleaf with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl ⟨ctx, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ctx, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ctx, h3⟩)))
    · by_cases hqhalf : price μ w (botAnchor hK μ W) = 1 / 2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ctx, h4, hqhalf⟩))))
      · by_cases hw0 : massW hK μ W w = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ctx, h4, hw0⟩)))))
        · have hvlaw := faceKKT_to_vertexLaws hK hp one feas face hs hdens_ge hβ183
            hq.1 extra.priceCeiling h4.interior.2
          have hqgt : 1 / 2 < price μ w (botAnchor hK μ W) :=
            Std.lt_of_le_of_ne hq.1 (Ne.symm hqhalf)
          have hwgt : 0 < massW hK μ W w :=
            Std.lt_of_le_of_ne h4.neither.1 (Ne.symm hw0)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨ctx, h4, hvlaw.interior, hqgt, hq.2.1, hwgt,
              extra.mixedPos h4.interior, h4.topOnly, h4.bottomOnly, hopp, hvlaw⟩)))))

/-- Scaling any dense capped kernel (`1/2 < density μ W`) uniformly by
`α := (1/2) / density μ W ∈ (0, 1)` yields a strictly fractional (`< 1`) feasible
kernel on the exact `density = 1/2` slice with strictly tightened cap `α * β < β`.
(Note: preserves feasibility and strict cap improvement; preserving *global maximality*
on the `density = 1/2` slice is a separate critical-cap reduction.) -/
theorem scaleToHalfDensity {μ : Fin K → R} {W : Kernel K R} {β : R}
    (feas : FeasibleStep K μ β W) (high : 1 / 2 < density μ W) (hβpos : 0 < β) :
    let α := (1 / 2 : R) / density μ W
    let W_half : Kernel K R := fun i j => α * W i j
    0 < α ∧ α < 1 ∧
    α * β < β ∧
    FeasibleStep K μ (α * β) W_half ∧
    density μ W_half = 1 / 2 ∧
    (∀ i j, W_half i j < 1) ∧
    (∀ t, Occupied W_half t ↔ Occupied W t) := by
  let ρ := density μ W
  have hρ_pos : 0 < ρ := by grind only
  have hρ_ne : ρ ≠ 0 := by grind only
  let α := (1 / 2 : R) / ρ
  have hα_pos : 0 < α := by
    change 0 < (1 / 2 : R) / ρ
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr hρ_pos)
  have hα_mul : α * ρ = 1 / 2 := Field.div_mul_cancel hρ_ne
  have hα_lt1 : α < 1 := by
    apply Std.not_le.mp; intro hge
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right hge (Std.le_of_lt hρ_pos)
    rw [hα_mul] at hmul; grind only
  have hαβ_lt : α * β < β := by
    have := OrderedRing.mul_lt_mul_of_pos_right hα_lt1 hβpos; grind only
  let W_half : Kernel K R := fun i j => α * W i j
  have hdeg : ∀ i, degree μ W_half i = α * degree μ W i := fun i =>
    mean_scale_r μ α (W i)
  have hdens : density μ W_half = 1 / 2 := by
    unfold density; rw [funext hdeg, mean_scale_r]; exact hα_mul
  have hlt1 : ∀ i j, W_half i j < 1 := fun i j => by
    have hle := OrderedRing.mul_le_mul_of_nonneg_left (feas.2.1 i j).2 (Std.le_of_lt hα_pos)
    change W_half i j ≤ α * 1 at hle; grind only
  have hocc_iff : ∀ t, Occupied W_half t ↔ Occupied W t := fun t => by
    have hedge : ∀ a b, 0 < W_half a b ↔ 0 < W a b := fun a b => by
      constructor
      · intro hpos
        apply Std.not_le.mp; intro hle
        have := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hα_pos)
        rw [Semiring.mul_zero] at this; exact Std.not_lt_of_ge this hpos
      · intro hpos
        exact OrderedRing.mul_pos hα_pos hpos
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(hedge _ _).mp h1, (hedge _ _).mp h2, (hedge _ _).mp h3⟩,
           fun ⟨h1, h2, h3⟩ => ⟨(hedge _ _).mpr h1, (hedge _ _).mpr h2, (hedge _ _).mpr h3⟩⟩
  refine ⟨hα_pos, hα_lt1, hαβ_lt, ⟨fun i j => by dsimp [W_half]; rw [feas.1 i j],
    fun i j => ⟨OrderedRing.mul_nonneg (Std.le_of_lt hα_pos) (feas.2.1 i j).1,
      Std.le_of_lt (hlt1 i j)⟩,
    fun t ht => ?_⟩, hdens, hlt1, hocc_iff⟩
  have hcap := feas.2.2 t ((hocc_iff t).mp ht)
  unfold slots at hcap ⊢
  rw [hdeg t.1, hdeg t.2.1, hdeg t.2.2]
  have := OrderedRing.mul_le_mul_of_nonneg_left hcap (Std.le_of_lt hα_pos)
  grind only

/-- **Unconditional all-`n` front-to-middle adapter**:
Directly connects `FiniteGraphToPositiveMassKKT.finite_graph_to_positive_mass_kkt_below_realY0`
to every unconditional normalization, anchor, `KKTToSection`, `MasterGlue.Profile`,
support-indexed `PaidMarginal`, and `botStrictMask` bottom-star law, starting
from any finite simple graph `G` (`n ≥ 1`) with `4 * e(G) > n^2` and triangle degree-sum
cap `β * n` (`β < realY0`), with no extra hypotheses. -/
theorem finite_graph_to_middle_unconditional_adapter {n : Nat} (hn : 0 < n) {β : R}
    (hβ : β < realY0)
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    (he : 4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2)
    (cap : ∀ u v w, FiniteGraphToStepGraphon.Triangle G u v w →
      (FiniteGraphToStepGraphon.deg G u : R) +
        (FiniteGraphToStepGraphon.deg G v : R) +
        (FiniteGraphToStepGraphon.deg G w : R) ≤ β * (n : R)) :
    let μ := FiniteGraphToStepGraphon.uniform n
    let one := (FiniteGraphToStepGraphon.uniform_probability hn).2
    ∃ (β' : R) (W : Kernel n R) (w w_bot : List (R × Triple n)) (h j l : Fin n),
      β' = tightenedCap μ W ∧
      0 < β' ∧ β' ≤ β ∧ β' < realY0 ∧ β' ≤ 183 / 125 ∧ β' < 3 / 2 ∧
      FiniteStepExactAllNBridge.GlobalMaximizer n β' W ∧
      1 / 2 < density μ W ∧
      FaceKKT μ one W β' (AdmissibleZero μ W β') w ∧
      0 < totalMarkedMass w ∧
      totalMarkedMass (normMarks w) = 1 ∧
      mean μ (normPrice μ w) = 3 ∧
      mean μ (fun i => normPrice μ w i * degree μ W i) = β' ∧
      0 < weightAt w (h, j, l) ∧ Tight μ W β' (h, j, l) ∧ Occupied W (h, j, l) ∧
      price μ w h + price μ w j ≤ 1 ∧ price μ w j + price μ w l ≤ 1 ∧
      price μ w l + price μ w h ≤ 1 ∧
      (∀ i, β' < degree μ W h + degree μ W j + degree μ W i →
        W h i * W j i = 0 ∧ W h i + W j i ≤ 1) ∧
      let x := faceBotProfile hn μ one W β' w
      x.m < 1 / 2 ∧ 1 / 2 < x.D ∧ x.m ≠ x.D ∧
      2 * x.m + x.D < β' ∧ x.m < x.t ∧
      0 < x.D + x.t - 1 ∧
      (∀ i, x.t < degree μ W i → W (topAnchor hn μ W) i = 0) ∧
      (∀ i, price μ w i < 1) ∧
      mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2) * x.s ∧
      0 < 3 * x.s ∧ 3 * x.s < 1 / 2 ∧
      2 * β' * x.s ≤ density μ W ∧
      (0 ≤ x.u ∧ 0 ≤ x.q_m ∧ 0 ≤ x.r ∧ 0 ≤ x.w ∧ x.u + x.q_m + x.r + x.w = x.s) ∧
      (∀ t : PosTriple w, Tight μ W β' t.val ∧ Occupied W t.val) ∧
      (∀ (hw : ∀ t, 0 ≤ weightAt w t),
        MarkedToLP.PaidMarginal (faceObserved hn μ one W β' w)
          (supportMark hn μ one W β' w)
          (MarkedToLP.starTests x (face_positiveMean hn (FiniteStepExactAllNBridge.uniform_pos hn) one W β' w))
          (supportTestIntegral w hw)) ∧
      FaceKKT μ one W β' (botStrictMask hn μ W β') w_bot ∧
      0 < totalMarkedMass w_bot ∧
      (∀ i, degree μ W i < x.t →
        price μ w_bot i < 1 - price μ w_bot (botAnchor hn μ W) →
        W (botAnchor hn μ W) i = 1) ∧
      (W (botAnchor hn μ W) (botAnchor hn μ W) < 1 →
        1 / 2 ≤ price μ w_bot (botAnchor hn μ W) ∧
        price μ w_bot (botAnchor hn μ W) < 1 ∧
        β' ≤ x.m + 2 * x.D) := by
  let μ := FiniteGraphToStepGraphon.uniform n
  let hp := FiniteStepExactAllNBridge.uniform_pos hn
  let one := (FiniteGraphToStepGraphon.uniform_probability hn).2
  obtain ⟨β', W, hdef, hpos, hleβ, hltY0, _, hlt32, hmax, _, _, hWhalf, _, hall⟩ :=
    finite_graph_to_positive_mass_kkt_below_realY0 hn hβ G he cap
  have hβ183 : β' ≤ 183 / 125 := Std.le_trans (Std.le_of_lt hltY0) realY0_le_183_div_125
  have hdens_ge : 1 / 2 ≤ density μ W := Std.le_of_lt hWhalf
  obtain ⟨w, face, hs, _, _⟩ := hall (AdmissibleZero μ W β') (admissible_compatible μ W β')
  obtain ⟨w_bot, face_bot, hs_bot, _, _⟩ :=
    hall (botStrictMask hn μ W β') (botStrictMask_compatible hn μ W hmax.1.1 β')
  have hnorm := faceKKT_normalized_measure_and_prices face hs
  obtain ⟨h, j, l, hwt, _, _, _, htight, hocc, hp1, hp2, hp3, _, _, _⟩ :=
    faceKKT_occupied_tight_anchor face hs
  have hsep := faceKKT_minDeg_lt_half_lt_maxDeg hn hp one hmax.1.2.1 face hs hdens_ge hlt32
  have h2m := faceKKT_twoBottom_unconditional hn hp one hmax.1 face hs hdens_ge hβ183
  have hopp := faceKKT_opposite_unconditional hn hp one hmax.1 face hs hdens_ge hlt32
  have hsm := faceKKT_secondMoment_unconditional hp face
  have hpm := faceKKT_priceMass_unconditional hp one face hs hdens_ge hlt32
  have h2bs := (faceKKT_two_beta_s_le_density hp hmax.1.1 hmax.1.2.1 face).2
  have hpart := faceKKT_mass_partition hn face
  have hfill := (faceKKT_botStrict_filling hn hmax.1.2.1 face_bot).1
  refine ⟨β', W, w, w_bot, h, j, l, hdef, hpos, hleβ, hltY0, hβ183, hlt32, hmax, hWhalf,
    face, hs, hnorm.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.2.1,
    hwt, htight, hocc, hp1, hp2, hp3,
    fun i hover =>
      KKTToSection.unconditional_exterior_disjoint μ W β' hmax.1.1 hmax.1.2.1 hmax.1.2.2 hocc.1 hover,
    hsep.1, hsep.2, by dsimp only [faceBotProfile]; grind only, h2m,
    by change minDeg hn μ W < β' - minDeg hn μ W - maxDeg hn μ W; grind only,
    hopp,
    fun i hgt => highMiss_at_any_maxDeg hn hp one hmax.1 rfl (by grind only) i hgt,
    fun i => faceKKT_price_lt_one hp face i,
    hsm, hpm.1, hpm.2, h2bs, hpart,
    fun t => posTriple_tight_and_occupied face t,
    fun hw => by
      have := faceKKT_support_paidMarginal hn hp one face
      exact this,
    face_bot, hs_bot, hfill,
    fun hloop => faceKKT_q_ge_half_of_botStrictMask_nonfull_loop hn hp one hmax.1 face_bot
      hs_bot hdens_ge hβ183 hloop⟩

end ToMasterSelected

/-!
================================================================================
SECTION 5: FIVE CONCRETE `Real1033` NON-VACUITY & BOUNDARY WITNESSES
================================================================================
-/

section ConcreteWitnesses

/-! ### 5.1 Four-Cell Global Maximizer Control (`UnconditionalAdmissibleKKT.FourControl`) -/

namespace FourCellBridge

open StepGraphonMaximizationToKKT.FourCell

/-- Fires the full adapter end-to-end on `UnconditionalAdmissibleKKT.FourControl`:
normalized probability measure (`total = 1`), `normPrice = 3`, `mean (p_norm * d) = 3/2`,
occupied tight anchor `(h, j, l)`, `AdmissibleComplementary`, `NoCappedImprovingVariation`,
`MasterGlue.StarLaws` at every anchor, `E[p²] ≤ (3/2) * s`, and support-indexed `PaidMarginal`. -/
theorem fourCell_full_adapter_nonvacuous :
    ∃ w : List (R × Triple 4),
      FaceKKT mass probability.2 kernel (3 / 2) (AdmissibleZero mass kernel (3 / 2)) w ∧
      totalMarkedMass w = 1 / 6 ∧
      totalMarkedMass (normMarks w) = 1 ∧
      (∀ i : Fin 4, normPrice mass w i = 3) ∧
      mean mass (normPrice mass w) = 3 ∧
      mean mass (fun i => normPrice mass w i * degree mass kernel i) = 3 / 2 ∧
      (∃ h j l : Fin 4, 0 < weightAt w (h, j, l) ∧ Tight mass kernel (3 / 2) (h, j, l) ∧
        Occupied kernel (h, j, l) ∧
        normPrice mass w h + normPrice mass w j ≤ 6) ∧
      KKTToSection.AdmissibleComplementary mass kernel (3 / 2) (price mass w) ∧
      KKTToSection.NoCappedImprovingVariation mass kernel (3 / 2) ∧
      mean mass (fun i => price mass w i * price mass w i) ≤ (3 / 2) * totalMarkedMass w ∧
      (∀ a : Fin 4, MasterGlue.StarLaws (anchorStar mass probability.2 kernel w a)
        (degree mass kernel a) (rowCost mass kernel (price mass w) a) (totalMarkedMass w)) ∧
      (∀ t : PosTriple w, Tight mass kernel (3 / 2) t.val ∧ Occupied kernel t.val) ∧
      (∀ (hw : ∀ t, 0 ≤ weightAt w t),
        MarkedToLP.PaidMarginal
          (faceObserved (by omega : 0 < 4) mass probability.2 kernel (3 / 2) w)
          (supportMark (by omega : 0 < 4) mass probability.2 kernel (3 / 2) w)
          (MarkedToLP.starTests (faceBotProfile (by omega : 0 < 4) mass probability.2 kernel (3 / 2) w)
            (face_positiveMean (by omega : 0 < 4) probability.1 probability.2 kernel (3 / 2) w))
          (supportTestIntegral w hw)) := by
  obtain ⟨hmax, _, w, face, hpHalf, hsEq, hstars⟩ := UnconditionalAdmissibleKKT.FourControl.control
  have hsPos : 0 < totalMarkedMass w := by rw [hsEq]; grind only
  have hnorm := faceKKT_normalized_measure_and_prices face hsPos
  obtain ⟨h, j, l, hwt, _, _, _, htight, hocc, _, _, _, hn1, _, _⟩ :=
    faceKKT_occupied_tight_anchor face hsPos
  have hinv6 : (totalMarkedMass w)⁻¹ = (6 : R) := by
    rw [hsEq]
    have hne : (1 / 6 : R) ≠ 0 := by grind only
    have hmul : (1 / 6 : R) * (1 / 6 : R)⁻¹ = 1 := Field.mul_inv_cancel hne
    grind only
  have hp3 : ∀ i : Fin 4, normPrice mass w i = 3 := fun i => by
    rw [(hnorm.2.2.2.2.2.1 i).2, hpHalf i, hinv6]; grind only
  have hadm := faceKKT_to_admissibleComplementary probability.1 hmax.1.1 hmax.1.2.1 hmax.1.2.2 face
    (fun i j _ _ _ => by rw [hpHalf i, hpHalf j]; grind only)
  have hsm := faceKKT_secondMoment_unconditional probability.1 face
  exact ⟨w, face, hsEq, hnorm.2.2.2.1, hp3, hnorm.2.2.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.2.1,
    ⟨h, j, l, hwt, htight, hocc, hinv6 ▸ hn1⟩,
    hadm.1, hadm.2, hsm, hstars,
    fun t => posTriple_tight_and_occupied face t,
    fun _ => faceKKT_support_paidMarginal (by omega : 0 < 4) probability.1 probability.2 face⟩

end FourCellBridge

/-! ### 5.2 Complete Graph `K_3` End-to-End Witness (`FiniteGraphToPositiveMassKKT` + `scaleToHalfDensity`) -/

namespace K3Bridge

open FiniteGraphToStepGraphon

/-- Fires the adapter end-to-end on `FiniteGraphToPositiveMassKKT.K3_master_theorem_nonvacuity`
(`K_3`, `β = 2`, `ρ = 2/3 > 1/2`), producing normalized probability marks, `mean p_norm = 3`,
`mean (p_norm * d) = 2`, occupied tight anchor, `E[p²] ≤ (3/2) * s`, support-indexed
`PaidMarginal`, AND the half-density scaling `W_half = (3/4) * W(K_3)` at `ρ = 1/2, β = 3/2`. -/
theorem K3_full_adapter_nonvacuous :
    let μ := uniform 3
    let one := (uniform_probability (by omega : 0 < 3)).2
    ∃ (W : Kernel 3 R) (w : List (R × Triple 3)) (h j l : Fin 3),
      FiniteStepExactAllNBridge.GlobalMaximizer 3 2 W ∧
      density μ W = 2 / 3 ∧
      FaceKKT μ one W 2 (AdmissibleZero μ W 2) w ∧
      0 < totalMarkedMass w ∧
      totalMarkedMass (normMarks w) = 1 ∧
      mean μ (normPrice μ w) = 3 ∧
      mean μ (fun i => normPrice μ w i * degree μ W i) = 2 ∧
      0 < weightAt w (h, j, l) ∧ Tight μ W 2 (h, j, l) ∧ Occupied W (h, j, l) ∧
      mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2) * totalMarkedMass w ∧
      (∀ t : PosTriple w, Tight μ W 2 t.val ∧ Occupied W t.val) ∧
      (∃ W_half : Kernel 3 R,
        FeasibleStep 3 μ (3 / 2) W_half ∧
        density μ W_half = 1 / 2 ∧
        (∀ i j, W_half i j < 1)) := by
  let hn : 0 < 3 := by omega
  let μ := uniform 3
  let hp := FiniteStepExactAllNBridge.uniform_pos hn
  obtain ⟨β', W, w, _, hβ2, hdens, hmax, face, hs, _, _, _, _⟩ :=
    FiniteGraphToPositiveMassKKT.K3_master_theorem_nonvacuity
  subst hβ2
  have hnorm := faceKKT_normalized_measure_and_prices face hs
  obtain ⟨h, j, l, hwt, _, _, _, htight, hocc, _, _, _, _, _, _⟩ :=
    faceKKT_occupied_tight_anchor face hs
  have hsm := faceKKT_secondMoment_unconditional hp face
  have hhigh : 1 / 2 < density μ W := by rw [hdens]; grind only
  have hsc := scaleToHalfDensity hmax.1 hhigh (by grind only : (0 : R) < 2)
  have hα : ((1 / 2 : R) / density μ W) * 2 = 3 / 2 := by
    rw [hdens, Field.div_eq_mul_inv]
    have hne : (2 / 3 : R) ≠ 0 := by grind only
    have hmul : (2 / 3 : R) * (2 / 3 : R)⁻¹ = 1 := Field.mul_inv_cancel hne
    grind only
  refine ⟨W, w, h, j, l, hmax, hdens, face, hs, hnorm.2.2.2.1,
    hnorm.2.2.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.2.1, hwt, htight, hocc, hsm,
    fun t => posTriple_tight_and_occupied face t,
    ⟨fun i j => ((1 / 2 : R) / density μ W) * W i j, hα ▸ hsc.2.2.2.1, hsc.2.2.2.2.1,
      hsc.2.2.2.2.2.1⟩⟩

end K3Bridge

/-! ### 5.3 Strict Cap-Tightening Witness (`n = 1, β = 4 → β' = 3 < 4`) -/

namespace StrictCapTightenBridge

open FiniteGraphToStepGraphon

/-- Fires `FiniteGraphToPositiveMassKKT.slack_full_cap_tightening` into normalization
and anchor extraction: `β = 4` forces zero marked mass, while tightened `β' = 3 < 4`
yields positive-mass `FaceKKT`, `totalMarkedMass (normMarks w) = 1`, `normPrice 0 = 3`,
and occupied tight anchor `(0, 0, 0)`. -/
theorem slack_full_normalized_adapter :
    let μ := uniform 1
    let one := (uniform_probability (n := 1) (by decide)).2
    let W1 : Kernel 1 R := fun _ _ => 1
    (∀ w : List (R × Triple 1), (∀ z ∈ w, Tight μ W1 4 z.2) →
      totalMarkedMass w = 0) ∧
    tightenedCap μ W1 = 3 ∧
    ∃ w : List (R × Triple 1),
      FaceKKT μ one W1 3 (AdmissibleZero μ W1 3) w ∧
      0 < totalMarkedMass w ∧
      totalMarkedMass (normMarks w) = 1 ∧
      normPrice μ w 0 = 3 ∧
      mean μ (normPrice μ w) = 3 ∧
      mean μ (fun i => normPrice μ w i * degree μ W1 i) = 3 ∧
      0 < weightAt w (0, 0, 0) ∧ Tight μ W1 3 (0, 0, 0) := by
  let μ := uniform 1
  let one := (uniform_probability (n := 1) (by decide)).2
  let W1 : Kernel 1 R := fun _ _ => 1
  obtain ⟨_, _, hzero, htight3, _, _, _, ⟨w, face, hs⟩⟩ :=
    FiniteGraphToPositiveMassKKT.slack_full_cap_tightening
  have hnorm := faceKKT_normalized_measure_and_prices face hs
  obtain ⟨h, j, l, hwt, _, _, _, htight, _, _, _, _, _, _, _⟩ :=
    faceKKT_occupied_tight_anchor face hs
  have hh0 : h = 0 := Fin.ext (by omega)
  have hj0 : j = 0 := Fin.ext (by omega)
  have hl0 : l = 0 := Fin.ext (by omega)
  rw [hh0, hj0, hl0] at hwt htight
  have hμ0 : μ 0 = 1 := by
    change ((1 : Nat) : R)⁻¹ = 1
    simp only [Semiring.natCast_succ, Semiring.natCast_zero]; grind only
  have hp0 : normPrice μ w 0 = 3 := by
    have hm3 := hnorm.2.2.2.2.2.2.2.2.1
    change μ 0 * normPrice μ w 0 + 0 = 3 at hm3
    rw [hμ0] at hm3; grind only
  exact ⟨hzero, htight3, w, face, hs, hnorm.2.2.2.1, hp0, hnorm.2.2.2.2.2.2.2.2.1,
    hnorm.2.2.2.2.2.2.2.2.2.1, hwt, htight⟩

end StrictCapTightenBridge

/-! ### 5.4 Two-cell separation at `β = 3/2` -/

namespace TwoCellAtThreeHalvesGap

open StepGraphonMaximizationToKKT.TwoCell

private theorem cross_deg_half (i : Fin 2) : degree mass cross i = 1 / 2 := by
  have c : i = 0 ∨ i = 1 := by omega
  rcases c with rfl | rfl
  · change (1 / 2 : R) * 0 + ((1 / 2) * 1 + 0) = 1 / 2; grind only
  · change (1 / 2 : R) * 1 + ((1 / 2) * 0 + 0) = 1 / 2; grind only

private theorem cross_max_at_three_halves :
    IsMaximizer mass (FeasibleStep 2 mass (3 / 2)) cross := by
  have hfeas : FeasibleStep 2 mass (3 / 2) cross :=
    ⟨unique_maximum.1.1.1, unique_maximum.1.1.2.1,
      fun t ht => Std.le_trans (unique_maximum.1.1.2.2 t ht) (by grind only)⟩
  refine ⟨hfeas, fun U hU => ?_⟩
  have hdeg_le : ∀ i : Fin 2, degree mass U i ≤ 1 / 2 := fun i => by
    by_cases hloop : 0 < U i i
    · have hc := hU.2.2 (i, i, i) ⟨hloop, hloop, hloop⟩
      unfold slots at hc; grind only
    · have hz : U i i = 0 := Std.le_antisymm (Std.not_lt.mp hloop) (hU.2.1 i i).1
      have c : i = 0 ∨ i = 1 := by omega
      rcases c with rfl | rfl
      · change (1 / 2 : R) * U 0 0 + ((1 / 2) * U 0 1 + 0) ≤ 1 / 2
        have hb := (hU.2.1 0 1).2; rw [hz]; grind only
      · change (1 / 2 : R) * U 1 0 + ((1 / 2) * U 1 1 + 0) ≤ 1 / 2
        have hb := (hU.2.1 1 0).2; rw [hz]; grind only
  have hdensU : density mass U ≤ 1 / 2 := by
    have h := mean_mono_r probability.1 hdeg_le
    rw [mean_const_r mass probability.2 (1 / 2)] at h; exact h
  have hdensC : density mass cross = 1 / 2 := by
    unfold density; rw [funext cross_deg_half, mean_const_r mass probability.2]
  rw [hdensC]; exact hdensU

/-- **Formal counterexample to deriving `AdmissibleComplementary`
unconditionally from `FaceKKT`**:
On 2 equal-mass cells at `β = 3/2`, `cross` is a genuine global maximizer with
`density = 1/2`, empty `AdmissibleZero`, and `FaceKKT` witness `w = []` (`price = 0`).
Yet `(0, 0)` is `KKTToSection.Unblocked` (every triple sum equals `3/2`, never `> 3/2`),
so `AdmissibleComplementary` fails (`1 ≤ 0 + 0` is false)! -/
theorem twoCell_faceKKT_not_admissibleComplementary :
    IsMaximizer mass (FeasibleStep 2 mass (3 / 2)) cross ∧
    density mass cross = 1 / 2 ∧
    FaceKKT mass probability.2 cross (3 / 2) (AdmissibleZero mass cross (3 / 2)) [] ∧
    KKTToSection.Unblocked mass cross (3 / 2) 0 0 ∧
    ¬ KKTToSection.AdmissibleComplementary mass cross (3 / 2) (price mass []) := by
  have hzero : ∀ i : Fin 2, price mass ([] : List (R × Triple 2)) i = 0 := fun i => by
    change (0 : R) / mass i = 0; rw [Field.div_eq_mul_inv, Semiring.zero_mul]
  have hnone : ∀ i j : Fin 2, ¬ AdmissibleZero mass cross (3 / 2) i j := fun i j ha => by
    have h := single_iff.mp (admissible_single cross_max_at_three_halves.1.1 ha)
    by_cases e : i = j
    · have lt := h.2.2.1 e; rw [cross_deg_half] at lt; grind only
    · have z := h.1; simp only [cross, e, ite_false] at z; grind only
  have hsigns : PairSigns cross (AdmissibleZero mass cross (3 / 2)) (price mass []) := by
    refine ⟨fun i j _ => by rw [hzero i, hzero j]; grind only, fun i j e nf => ?_⟩
    rcases e with pos | ha
    · unfold cross at pos nf; split at pos <;> grind only
    · exact (hnone i j ha).elim
  have hface : FaceKKT mass probability.2 cross (3 / 2) (AdmissibleZero mass cross (3 / 2)) [] := by
    have hsupp : ∀ z ∈ ([] : List (R × Triple 2)), 0 ≤ z.1 ∧ Tight mass cross (3 / 2) z.2 := by simp
    refine ⟨hsupp, table_support mass cross (3 / 2) [] hsupp, fun _ => rfl,
      fun i => ⟨price_nonnegative mass probability.1 [] (fun z hz => (hsupp z hz).1) i,
        cyclic_first_price mass [] i⟩,
      hsigns, (table_test ([] : List (R × Triple 2)) (fun _ => 1)).symm,
      mean_price mass probability.1 [],
      paid_degree mass probability.1 cross (3 / 2) [] (fun z hz => (hsupp z hz).2), fun a => ?_⟩
    have inp : FaceStarInputs mass probability.2 cross (AdmissibleZero mass cross (3 / 2)) [] a :=
      ⟨marginal_test mass probability.1 [], cross_max_at_three_halves.1.2.1 a, hsigns.occupied a,
        hsigns.nonfull a, mean_price mass probability.1 []⟩
    exact ⟨inp, face_star_filling inp⟩
  have hunb : KKTToSection.Unblocked mass cross (3 / 2) 0 0 := by
    rintro ⟨k, _, _, hover⟩
    rw [cross_deg_half 0, cross_deg_half k] at hover; grind only
  have hnot : ¬ KKTToSection.AdmissibleComplementary mass cross (3 / 2) (price mass []) := by
    intro hadm
    have h1 := (hadm 0 0).1 (by simp [cross]; exact OrderedRing.zero_lt_one) hunb
    rw [hzero 0] at h1; grind only
  have hdensC : density mass cross = 1 / 2 := by
    unfold density; rw [funext cross_deg_half, mean_const_r mass probability.2]
  exact ⟨cross_max_at_three_halves, hdensC, hface, hunb, hnot⟩

end TwoCellAtThreeHalvesGap

/-! ### 5.5 Non-Complementary Strict-`q > 1/2` `FaceKKT` Witness over `Real1033`

Proves in Lean that our `FaceKKT` adapter is genuinely non-vacuous even when
all-pair `Complementary` fails, with strict `1/2 < q = 5/9 < 1` and strict degree
separation `m = 11/23 < 1/2 < 13/23 = D`. This 5-cell kernel is capped and
first-order stationary on `AdmissibleComplementary`, but is not a global
maximizer. -/

namespace NonComplementaryFiveCellBridge

private def μ5 (i : Fin 5) : R :=
  match i.val with
  | 0 => 8 / 23
  | 1 => 3 / 23
  | 2 => 2 / 23
  | 3 => 8 / 23
  | _ => 2 / 23

private def W5 (i j : Fin 5) : R :=
  match i.val with
  | 0 => match j.val with | 1 => 1 | 2 => 1 | 3 => 1 | _ => 0
  | 1 => match j.val with | 0 => 1 | 2 => 1 | 4 => 1 | _ => 0
  | 2 => match j.val with | 0 => 1 | 1 => 1 | _ => 0
  | 3 => match j.val with | 0 => 1 | 3 => 3 / 16 | 4 => 1 | _ => 0
  | _ => match j.val with | 1 => 1 | 3 => 1 | 4 => 1 / 2 | _ => 0

private def β5 : R := 36 / 23

private def w5Raw : List (R × Triple 5) :=
  [(10 / 207, (0, 1, 2)), (2 / 23, (0, 3, 3)), (1 / 69, (4, 4, 4))]

private def w5 : List (R × Triple 5) := cyclic w5Raw

private theorem fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  rcases i with ⟨_ | _ | _ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · omega

private theorem μ5_pos (i : Fin 5) : 0 < μ5 i := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> (dsimp [μ5]; grind only)

private theorem μ5_one : fsum μ5 = 1 := by
  change (8 / 23 : R) + ((3 / 23) + ((2 / 23) + ((8 / 23) + ((2 / 23) + 0)))) = 1
  grind only

private theorem W5_sym : Symmetric W5 := by
  intro i j
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem W5_box : Box W5 := by
  have h0 : (0 : R) ≤ 0 ∧ (0 : R) ≤ 1 := ⟨Std.le_refl _, by grind only⟩
  have h1 : (0 : R) ≤ 1 ∧ (1 : R) ≤ 1 := ⟨by grind only, Std.le_refl _⟩
  have h3 : (0 : R) ≤ 3 / 16 ∧ (3 / 16 : R) ≤ 1 := ⟨by grind only, by grind only⟩
  have h4 : (0 : R) ≤ 1 / 2 ∧ (1 / 2 : R) ≤ 1 := ⟨by grind only, by grind only⟩
  intro i j
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
  first | exact h0 | exact h1 | exact h3 | exact h4

private theorem deg5_vals :
    degree μ5 W5 0 = 13 / 23 ∧
    degree μ5 W5 1 = 12 / 23 ∧
    degree μ5 W5 2 = 11 / 23 ∧
    degree μ5 W5 3 = 1 / 2 ∧
    degree μ5 W5 4 = 12 / 23 := by
  have expand : ∀ i : Fin 5, degree μ5 W5 i =
      (8 / 23) * W5 i 0 + ((3 / 23) * W5 i 1 + ((2 / 23) * W5 i 2 +
        ((8 / 23) * W5 i 3 + ((2 / 23) * W5 i 4 + 0)))) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [expand] <;> dsimp [W5] <;> grind only

private theorem W5_cap : Capped μ5 W5 β5 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := deg5_vals
  rintro ⟨a, b, c⟩ ⟨hab, hbc, hca⟩
  unfold slots β5
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (change 0 < (0 : R) at hab; exact (Std.lt_irrefl hab).elim)
    | (change 0 < (0 : R) at hbc; exact (Std.lt_irrefl hbc).elim)
    | (change 0 < (0 : R) at hca; exact (Std.lt_irrefl hca).elim)
    | (simp only [d0, d1, d2, d3, d4]; grind only)

private theorem w5_total : totalMarkedMass w5 = 31 / 207 := by
  change (10 / 207 : R) / 3 * 1 + ((10 / 207 : R) / 3 * 1 + ((10 / 207 : R) / 3 * 1 +
    ((2 / 23 : R) / 3 * 1 + ((2 / 23 : R) / 3 * 1 + ((2 / 23 : R) / 3 * 1 +
      ((1 / 69 : R) / 3 * 1 + ((1 / 69 : R) / 3 * 1 + ((1 / 69 : R) / 3 * 1 + 0)))))))) = 31 / 207
  grind only

private theorem price5_vals :
    price μ5 w5 0 = 7 / 18 ∧
    price μ5 w5 1 = 10 / 27 ∧
    price μ5 w5 2 = 5 / 9 ∧
    price μ5 w5 3 = 1 / 2 ∧
    price μ5 w5 4 = 1 / 2 := by
  have p_eq : ∀ i : Fin 5, price μ5 w5 i =
      ((10 / 207 : R) * multiplicity i (0, 1, 2) +
       ((2 / 23 : R) * multiplicity i (0, 3, 3) +
        ((1 / 69 : R) * multiplicity i (4, 4, 4) + 0))) / μ5 i := fun i => by
    unfold w5
    rw [cyclic_price]
    rfl
  have hdiv8 : ∀ x : R, x / (8 / 23) = x * (23 / 8) := fun x => by
    have hne : (8 / 23 : R) ≠ 0 := by grind only
    have hm := Field.mul_inv_cancel hne
    rw [Field.div_eq_mul_inv]; grind only
  have hdiv3 : ∀ x : R, x / (3 / 23) = x * (23 / 3) := fun x => by
    have hne : (3 / 23 : R) ≠ 0 := by grind only
    have hm := Field.mul_inv_cancel hne
    rw [Field.div_eq_mul_inv]; grind only
  have hdiv2 : ∀ x : R, x / (2 / 23) = x * (23 / 2) := fun x => by
    have hne : (2 / 23 : R) ≠ 0 := by grind only
    have hm := Field.mul_inv_cancel hne
    rw [Field.div_eq_mul_inv]; grind only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [p_eq]
    change ((10 / 207 : R) * (1 + 0 + 0) + ((2 / 23 : R) * (1 + 0 + 0) +
      ((1 / 69 : R) * (0 + 0 + 0) + 0))) / (8 / 23) = 7 / 18
    rw [hdiv8]; grind only
  · rw [p_eq]
    change ((10 / 207 : R) * (0 + 1 + 0) + ((2 / 23 : R) * (0 + 0 + 0) +
      ((1 / 69 : R) * (0 + 0 + 0) + 0))) / (3 / 23) = 10 / 27
    rw [hdiv3]; grind only
  · rw [p_eq]
    change ((10 / 207 : R) * (0 + 0 + 1) + ((2 / 23 : R) * (0 + 0 + 0) +
      ((1 / 69 : R) * (0 + 0 + 0) + 0))) / (2 / 23) = 5 / 9
    rw [hdiv2]; grind only
  · rw [p_eq]
    change ((10 / 207 : R) * (0 + 0 + 0) + ((2 / 23 : R) * (0 + 1 + 1) +
      ((1 / 69 : R) * (0 + 0 + 0) + 0))) / (8 / 23) = 1 / 2
    rw [hdiv8]; grind only
  · rw [p_eq]
    change ((10 / 207 : R) * (0 + 0 + 0) + ((2 / 23 : R) * (0 + 0 + 0) +
      ((1 / 69 : R) * (1 + 1 + 1) + 0))) / (2 / 23) = 1 / 2
    rw [hdiv2]; grind only

private theorem w5_support : ∀ z ∈ w5, 0 ≤ z.1 ∧ Tight μ5 W5 β5 z.2 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := deg5_vals
  have hraw : ∀ z ∈ w5Raw, 0 ≤ z.1 ∧ Tight μ5 W5 β5 z.2 := by
    intro z hz
    simp only [w5Raw, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨by grind only, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
      · change 0 < (1 : R); grind only
      · change 0 < (1 : R); grind only
      · change 0 < (1 : R); grind only
      · unfold slots β5; rw [d0, d1, d2]; grind only
    · refine ⟨by grind only, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
      · change 0 < (1 : R); grind only
      · change 0 < (3 / 16 : R); grind only
      · change 0 < (1 : R); grind only
      · unfold slots β5; rw [d0, d3]; grind only
    · refine ⟨by grind only, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
      · change 0 < (1 / 2 : R); grind only
      · change 0 < (1 / 2 : R); grind only
      · change 0 < (1 / 2 : R); grind only
      · unfold slots β5; rw [d4]; grind only
  have hrot : ∀ t, Tight μ5 W5 β5 t → Tight μ5 W5 β5 (rotate t) := fun t ⟨⟨h1, h2, h3⟩, hs⟩ =>
    ⟨⟨h2, h3, h1⟩, by unfold rotate slots; unfold slots at hs; grind only⟩
  have hdiv3 : ∀ b : R, 0 ≤ b → 0 ≤ b / 3 := fun b hb => by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg hb (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (by grind only)))
  have hcyc : ∀ (u : List (R × Triple 5)),
      (∀ z ∈ u, 0 ≤ z.1 ∧ Tight μ5 W5 β5 z.2) →
      ∀ z ∈ cyclic u, 0 ≤ z.1 ∧ Tight μ5 W5 β5 z.2 := by
    intro u hu
    induction u with
    | nil => intro z hz; cases hz
    | cons x xs ih =>
      obtain ⟨b, t⟩ := x
      have hx := hu (b, t) (List.mem_cons_self ..)
      have hxs := ih (fun z hz => hu z (List.mem_cons_of_mem _ hz))
      intro z hz
      simp only [cyclic, List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | hmem
      · exact ⟨hdiv3 b hx.1, hx.2⟩
      · exact ⟨hdiv3 b hx.1, hrot _ hx.2⟩
      · exact ⟨hdiv3 b hx.1, hrot _ (hrot _ hx.2)⟩
      · exact hxs z hmem
  exact hcyc w5Raw hraw

private theorem w5_admissible :
    KKTToSection.AdmissibleComplementary μ5 W5 β5 (price μ5 w5) := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := deg5_vals
  obtain ⟨p0, p1, p2, p3, p4⟩ := price5_vals
  have blk : ∀ a b k : Fin 5,
      0 < W5 a k → 0 < W5 b k → β5 < degree μ5 W5 a + degree μ5 W5 b + degree μ5 W5 k →
      ¬ KKTToSection.Unblocked μ5 W5 β5 a b :=
    fun _ _ k h1 h2 h3 hu => hu ⟨k, h1, h2, h3⟩
  intro i j
  constructor
  · intro hlt hunb
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (change (1 : R) < 1 at hlt; exact (Std.lt_irrefl hlt).elim)
      | (simp only [p0, p1, p2, p3, p4]; grind only)
      | (exfalso; exact blk _ _ 1 (by change 0 < (1 : R); grind only)
          (by change 0 < (1 : R); grind only)
          (by unfold β5; simp only [d0, d1, d4]; grind only) hunb)
      | (exfalso; exact blk _ _ 0 (by change 0 < (1 : R); grind only)
          (by change 0 < (1 : R); grind only)
          (by unfold β5; simp only [d0, d1, d3]; grind only) hunb)
  · intro hpos
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (change 0 < (0 : R) at hpos; exact (Std.lt_irrefl hpos).elim)
      | (simp only [p0, p1, p2, p3, p4]; grind only)

/-- **Non-Vacuity of `FaceKKT` With `¬ Complementary` and Strict `q = 5/9 > 1/2`**:
Proves on `Real1033` that `FaceKKT` + `AdmissibleComplementary` + `NoCappedImprovingVariation`
+ `MasterGlue.StarLaws` (at `L = botAnchor`) + `E[p²] ≤ (3/2) * s` + support-indexed
`PaidMarginal` + normalized probability measure (`total = 1`, `mean p_norm = 3`) are ALL
simultaneously satisfied WITH `¬ Complementary W5 (price μ5 w5)`, strict `1/2 < q = 5/9 < 1`,
and strict degree separation `m = 11/23 < 1/2 < 13/23 = D`! -/
theorem fiveCell_nonComplementary_faceKKT_nonvacuous :
    let h5 : 0 < 5 := by omega
    FeasibleStep 5 μ5 β5 W5 ∧
    density μ5 W5 = 278 / 529 ∧
    1 / 2 < density μ5 W5 ∧
    minDeg h5 μ5 W5 = 11 / 23 ∧
    maxDeg h5 μ5 W5 = 13 / 23 ∧
    FaceKKT μ5 μ5_one W5 β5 (AdmissibleZero μ5 W5 β5) w5 ∧
    0 < totalMarkedMass w5 ∧
    ¬ Complementary W5 (price μ5 w5) ∧
    price μ5 w5 (botAnchor h5 μ5 W5) = 5 / 9 ∧
    1 / 2 < price μ5 w5 (botAnchor h5 μ5 W5) ∧
    price μ5 w5 (botAnchor h5 μ5 W5) < 1 ∧
    totalMarkedMass (normMarks w5) = 1 ∧
    mean μ5 (normPrice μ5 w5) = 3 ∧
    mean μ5 (fun i => normPrice μ5 w5 i * degree μ5 W5 i) = β5 ∧
    mean μ5 (fun i => price μ5 w5 i * price μ5 w5 i) ≤ (3 / 2) * totalMarkedMass w5 ∧
    KKTToSection.AdmissibleComplementary μ5 W5 β5 (price μ5 w5) ∧
    KKTToSection.NoCappedImprovingVariation μ5 W5 β5 ∧
    MasterGlue.StarLaws (anchorStar μ5 μ5_one W5 w5 (botAnchor h5 μ5 W5))
      (degree μ5 W5 (botAnchor h5 μ5 W5))
      (rowCost μ5 W5 (price μ5 w5) (botAnchor h5 μ5 W5))
      (totalMarkedMass w5) ∧
    (∀ t : PosTriple w5, Tight μ5 W5 β5 t.val ∧ Occupied W5 t.val) := by
  let h5 : 0 < 5 := by omega
  obtain ⟨d0, d1, d2, d3, d4⟩ := deg5_vals
  obtain ⟨p0, p1, p2, p3, p4⟩ := price5_vals
  have hfeas : FeasibleStep 5 μ5 β5 W5 := ⟨W5_sym, W5_box, W5_cap⟩
  have hdens : density μ5 W5 = 278 / 529 := by
    change (8 / 23 : R) * degree μ5 W5 0 + ((3 / 23) * degree μ5 W5 1 +
      ((2 / 23) * degree μ5 W5 2 + ((8 / 23) * degree μ5 W5 3 +
        ((2 / 23) * degree μ5 W5 4 + 0)))) = 278 / 529
    rw [d0, d1, d2, d3, d4]; grind only
  have hmin : minDeg h5 μ5 W5 = 11 / 23 := by
    apply Std.le_antisymm
    · rw [← d2]; exact argMin_le h5 (degree μ5 W5) 2
    · rcases fin5_cases (botAnchor h5 μ5 W5) with h | h | h | h | h <;>
        (unfold minDeg; rw [h]; simp only [d0, d1, d2, d3, d4]; grind only)
  have hmax : maxDeg h5 μ5 W5 = 13 / 23 := by
    apply Std.le_antisymm
    · rcases fin5_cases (topAnchor h5 μ5 W5) with h | h | h | h | h <;>
        (unfold maxDeg; rw [h]; simp only [d0, d1, d2, d3, d4]; grind only)
    · rw [← d0]; exact le_argMax h5 (degree μ5 W5) 0
  have hbot2 : botAnchor h5 μ5 W5 = 2 := by
    have hdeg : degree μ5 W5 (botAnchor h5 μ5 W5) = 11 / 23 := hmin
    rcases fin5_cases (botAnchor h5 μ5 W5) with h | h | h | h | h
    · rw [h, d0] at hdeg; grind only
    · rw [h, d1] at hdeg; grind only
    · exact h
    · rw [h, d3] at hdeg; grind only
    · rw [h, d4] at hdeg; grind only
  have hsigns : PairSigns W5 (AdmissibleZero μ5 W5 β5) (price μ5 w5) :=
    admissibleComplementary_implies_pairSigns W5_sym W5_cap (admissible_compatible μ5 W5 β5) w5_admissible
  have hface : FaceKKT μ5 μ5_one W5 β5 (AdmissibleZero μ5 W5 β5) w5 := by
    refine ⟨w5_support, table_support μ5 W5 β5 w5 w5_support, cyclic_weight w5Raw,
      fun i => ⟨price_nonnegative μ5 μ5_pos w5 (fun z hz => (w5_support z hz).1) i,
        cyclic_first_price μ5 w5Raw i⟩,
      hsigns, (table_test w5 (fun _ => 1)).symm, mean_price μ5 μ5_pos w5,
      paid_degree μ5 μ5_pos W5 β5 w5 (fun z hz => (w5_support z hz).2), fun a => ?_⟩
    have inp : FaceStarInputs μ5 μ5_one W5 (AdmissibleZero μ5 W5 β5) w5 a :=
      ⟨marginal_test μ5 μ5_pos w5, W5_box a, hsigns.occupied a, hsigns.nonfull a,
        mean_price μ5 μ5_pos w5⟩
    exact ⟨inp, face_star_filling inp⟩
  have hsPos : 0 < totalMarkedMass w5 := by rw [w5_total]; grind only
  have hnotComp : ¬ Complementary W5 (price μ5 w5) := by
    intro hc
    have h00 := (hc 0 0).1 (by dsimp [W5]; exact OrderedRing.zero_lt_one)
    rw [p0] at h00; grind only
  have hq59 : price μ5 w5 (botAnchor h5 μ5 W5) = 5 / 9 := by rw [hbot2, p2]
  have hnorm := faceKKT_normalized_measure_and_prices hface hsPos
  have hsm := faceKKT_secondMoment_unconditional μ5_pos hface
  have hstat := KKTToSection.admissible_stationary_capped μ5 μ5_pos W5 W5_sym W5_box β5 W5_cap
    w5 w5_support w5_admissible
  have hbotStar : MasterGlue.StarLaws (anchorStar μ5 μ5_one W5 w5 (botAnchor h5 μ5 W5))
      (degree μ5 W5 (botAnchor h5 μ5 W5))
      (rowCost μ5 W5 (price μ5 w5) (botAnchor h5 μ5 W5))
      (totalMarkedMass w5) := by
    refine (faceKKT_starInputs_of_blockedCheap hface (botAnchor h5 μ5 W5) fun i hna => ?_).2
    rw [hbot2] at hna ⊢
    rw [p2]
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · exfalso; exact hna (Or.inl (show 0 < W5 2 0 by change (0 : R) < 1; grind only))
    · exfalso; exact hna (Or.inl (show 0 < W5 2 1 by change (0 : R) < 1; grind only))
    · rw [p2]; grind only
    · rw [p3]; grind only
    · rw [p4]; grind only
  exact ⟨hfeas, hdens, by rw [hdens]; grind only, hmin, hmax, hface, hsPos, hnotComp,
    hq59, by rw [hq59]; grind only, by rw [hq59]; grind only,
    hnorm.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.1, hnorm.2.2.2.2.2.2.2.2.2.1,
    hsm, w5_admissible, hstat, hbotStar, fun t => posTriple_tight_and_occupied hface t⟩

end NonComplementaryFiveCellBridge

end ConcreteWitnesses

end Erdos1033.StepKKTToMasterSelectedBridge

/-!
================================================================================
SECTION 6: AXIOM AUDIT ON EVERY PUBLIC THEOREM
================================================================================
-/
