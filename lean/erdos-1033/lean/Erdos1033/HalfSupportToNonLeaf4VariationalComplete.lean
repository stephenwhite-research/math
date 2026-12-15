import Erdos1033.HalfSupportToNonLeaf4VariationalBridge
import Erdos1033.HalfSupportToMasterProfileGlue

/-!
# Fresh endpoint contacts and ordered wings on the original half-support face

`fresh` gives the full endpoint field on each displayed face: one fresh price
pays the scalar cut bills and the two measured shore bounds. The kernel used
for repricing is averaged only along the bottom; the resulting field is on the
original profile.

`wingMarginals` gives explicit center, high-wing and low-wing densities on the
original marked table. Their mass and degree laws are unconditional on the
strict-interior branch with zero bottom-only mass. They do not establish the
two probe/row comparisons, the four purchases, or the three spread bills.
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace Erdos1033.HalfSupportToNonLeaf4VariationalComplete

open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT
open SimplexMassMaximizerRowCost HalfDensityMaximizerBridge
open StepKKTToMasterSelectedBridge
open HalfSupportToNonLeaf4VariationalBridge
open EndToEndBridgeV3 (realY0)
open MasterGlue NonStrip NonStripPart2 NonStripPart3
open MasterProfileToContradiction

local notation "R" => Real1033

/-!
================================================================================
SECTION 0: SMALL FINITE-SUM, MEAN, AND SCALAR ALGEBRA HELPERS
================================================================================
-/

section Helpers

variable {n : Nat}

private theorem sum_const_mean (μ : Mass n) (a : R) :
    mean μ (fun _ => a) = a * fsum μ := by
  unfold mean; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem sum_one_mean {μ : Mass n} (one : fsum μ = 1) (a : R) :
    mean μ (fun _ => a) = a := by
  rw [sum_const_mean, one, Semiring.mul_one]

private theorem lin_mean (μ : Mass n) (a b : R) (f g : Mass n) :
    mean μ (fun i => a * f i + b * g i) = a * mean μ f + b * mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => a * (μ i * f i) + b * (μ i * g i)) (fun _ => by grind only),
    fsum_add, fsum_scale, fsum_scale]

private theorem mean_plus (μ : Mass n) (f g : Mass n) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  simpa only [Semiring.one_mul] using lin_mean μ 1 1 f g

private theorem mean_sub (μ : Mass n) (f g : Mass n) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  have e : (fun i => f i - g i) = (fun i => 1 * f i + (-1) * g i) :=
    funext fun _ => by grind only
  rw [e, lin_mean]; grind only

private theorem mean_scale (μ : Mass n) (a : R) (f : Mass n) :
    mean μ (fun i => a * f i) = a * mean μ f := by
  simpa only [Semiring.zero_mul, AddCommMonoid.add_zero] using lin_mean μ a 0 f f

private theorem mean_zero (μ : Mass n) : mean μ (fun _ => (0 : R)) = 0 := by
  rw [sum_const_mean, Semiring.zero_mul]

private theorem weighted_le {μ f g : Mass n} (nn : ∀ i, 0 ≤ μ i)
    (le : ∀ i, f i ≤ g i) : mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (le i) (nn i)

private theorem mean_nonneg {μ f : Mass n} (nn : ∀ i, 0 ≤ μ i)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ mean μ f := by
  have h := weighted_le nn hf
  rwa [mean_zero] at h

private theorem swap_mean (μ : Mass n) (f : Fin n → Fin n → R) :
    mean μ (fun i => mean μ (f i)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (μ i) (fun j => μ j * f i j)).symm), fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem pointwise_eq {μ f g : Mass n} (hp : ∀ i, 0 < μ i) (le : ∀ i, f i ≤ g i)
    (eq : mean μ f = mean μ g) (i : Fin n) : f i = g i := by
  have nn j : 0 ≤ μ j * (g j - f j) :=
    OrderedRing.mul_nonneg (Std.le_of_lt (hp j)) (by have := le j; grind only)
  have zero : fsum (fun j => μ j * (g j - f j)) = 0 := by
    have e : fsum (fun j => μ j * (g j - f j)) = mean μ g - mean μ f := by
      unfold mean; rw [← fsum_sub]; exact fsum_congr fun _ => by grind only
    rw [e, eq]; grind only
  have z := (fsum_eq_zero_iff nn).mp zero i
  apply Std.le_antisymm (le i); apply Std.not_lt.mp; intro lt
  have p := OrderedRing.mul_pos (hp i) (by grind only : 0 < g i - f i); grind only

private theorem exists_pos_of_mean_pos {μ f : Mass n} (hp : ∀ i, 0 < μ i)
    (hf : ∀ i, 0 ≤ f i) (pos : 0 < mean μ f) : ∃ i, 0 < f i := by
  have nn i : 0 ≤ μ i * f i := OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (hf i)
  obtain ⟨i, hi⟩ := (fsum_pos_iff nn).mp pos
  refine ⟨i, Std.not_le.mp fun hle => ?_⟩
  have hz : f i = 0 := Std.le_antisymm hle (hf i)
  rw [hz, Semiring.mul_zero] at hi; exact Std.lt_irrefl hi

private theorem cancel_pos {a b c : R} (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c := by
  apply Std.not_lt.mp; intro lt
  have p := OrderedRing.mul_pos ha (by grind only : 0 < b - c); grind only

private theorem cancel_pos_eq {a b c : R} (ha : 0 < a) (h : a * b = a * c) : b = c :=
  Std.le_antisymm (cancel_pos ha (Std.le_of_eq h)) (cancel_pos ha (Std.le_of_eq h.symm))

private theorem exists_min_on {P : Fin n → Prop} (ne : ∃ i, P i) (f : Fin n → R) :
    ∃ a, P a ∧ ∀ i, P i → f a ≤ f i := by
  let rec go (l : List (Fin n)) (a : Fin n) (pa : P a) :
      ∃ b, P b ∧ f b ≤ f a ∧ ∀ i ∈ l, P i → f b ≤ f i := by
    cases l with
    | nil => exact ⟨a, pa, Std.le_refl _, fun _ hi => by simp at hi⟩
    | cons x xs =>
      obtain ⟨b, pb, hba, hbs⟩ := go xs a pa
      by_cases px : P x
      · by_cases hlt : f x ≤ f b
        · refine ⟨x, px, Std.le_trans hlt hba, fun i hi pi => ?_⟩
          rcases List.mem_cons.mp hi with rfl | hmem
          · exact Std.le_refl _
          · exact Std.le_trans hlt (hbs i hmem pi)
        · refine ⟨b, pb, hba, fun i hi pi => ?_⟩
          rcases List.mem_cons.mp hi with rfl | hmem
          · exact Std.le_of_lt (Std.not_le.mp hlt)
          · exact hbs i hmem pi
      · refine ⟨b, pb, hba, fun i hi pi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact (px pi).elim
        · exact hbs i hmem pi
  obtain ⟨a, pa⟩ := ne
  obtain ⟨b, pb, _, hb⟩ := go (List.finRange n) a pa
  exact ⟨b, pb, fun i pi => hb i (List.mem_finRange i) pi⟩

private theorem exists_max_on {P : Fin n → Prop} (ne : ∃ i, P i) (f : Fin n → R) :
    ∃ a, P a ∧ ∀ i, P i → f i ≤ f a := by
  obtain ⟨a, pa, hmin⟩ := exists_min_on ne (fun i => -f i)
  exact ⟨a, pa, fun i pi => by have := hmin i pi; grind only⟩

private theorem ite_eq_left {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_eq_right {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem indic_pos {P : Fin n → Prop} {i : Fin n} (h : P i) : indic P i = 1 := by
  unfold indic; exact ite_eq_left h

private theorem indic_neg {P : Fin n → Prop} {i : Fin n} (h : ¬P i) : indic P i = 0 := by
  unfold indic; exact ite_eq_right h

private theorem all_cut_pairs_local {μ : Mass n} {W : Kernel n R} {m D : R} {k : Fin n → Bool}
    (hi : ∀ i, degree μ W i ≤ D)
    (cut : ∀ i j, 0 < W i j → m + D < degree μ W i + degree μ W j → k i ≠ k j)
    (i j : Fin n) (p : 0 < twinKernel μ (fun a => degree μ W a = m) W i j) :
    cutPairs (degree μ W) m D k i j := by
  by_cases li : degree μ W i = m
  · exact .inl (by have := hi j; grind only)
  by_cases lj : degree μ W j = m
  · exact .inl (by have := hi i; grind only)
  by_cases s : degree μ W i + degree μ W j ≤ m + D
  · exact .inl s
  · exact .inr (cut i j (by rwa [twinKernel_off li lj] at p) (Std.not_le.mp s))

private theorem allowed_cut_local {W : Kernel n R} {d : Mass n} {m D : R} {k : Fin n → Bool}
    (box : Box W) (h : ∀ i j, 0 < W i j → cutPairs d m D k i j) (i j : Fin n) :
    Allowed W (cutZeros W d m D k) i j ↔ cutPairs d m D k i j := by
  constructor
  · rintro (p | z); exact h i j p; exact z.2
  · intro a; by_cases p : 0 < W i j
    · exact .inl p
    · exact .inr ⟨Std.le_antisymm (Std.not_lt.mp p) (box i j).1, a⟩

private theorem offTopFloor_local {μ d v : Mass n} {W : Kernel n R} {m D q : R} {k : Fin n → Bool}
    (hp : ∀ i, 0 < μ i) (box : Box W) (deg : degree μ W = d) (hi : ∀ i, d i ≤ D)
    (cut : ∀ i j, 0 < W i j → cutPairs d m D k i j)
    (tops : ∃ a b, d a = D ∧ d b = D ∧ k a ≠ k b)
    (ub : ∀ i, v i ≤ q) (sg : PairSigns W (cutZeros W d m D k) v)
    (i : Fin n) (nontop : d i ≠ D) : 1 - q ≤ v i := by
  apply Std.not_lt.mp; intro cheap
  obtain ⟨a, b, da, db, op⟩ := tops
  obtain ⟨h, dh, side⟩ : ∃ h, d h = D ∧ k h = k i := by
    by_cases same : k a = k i
    · exact ⟨a, da, same⟩
    · refine ⟨b, db, ?_⟩
      cases hb : k b <;> cases ha : k a <;> cases h : k i
      all_goals first | rfl | exact (op (ha.trans hb.symm)).elim | exact (same (ha.trans h.symm)).elim
  have le j : W h j ≤ W i j := by
    by_cases e : 0 < W h j
    · have good : cutPairs d m D k i j := by
        rcases cut h j e with sum | dif
        · exact .inl (by have a := hi i; grind only)
        · exact .inr (fun eq => dif (side.trans eq))
      have full : W i j = 1 := by
        apply Std.le_antisymm (box i j).2; apply Std.not_lt.mp; intro nf
        have p := sg.nonfull i j ((allowed_cut_local box cut i j).2 good) nf
        have a := ub j; grind only
      rw [full]; exact (box h j).2
    · exact Std.le_trans (Std.not_lt.mp e) (box i j).1
  have e := weighted_le (fun j => Std.le_of_lt (hp j)) le
  change degree μ W h ≤ degree μ W i at e; rw [deg, dh] at e
  exact nontop (Std.le_antisymm (hi i) e)

private theorem eligible_local {m u : R} (le : m ≤ u) (k s : Bool) :
    (@ite R (u = m) (propDecidable _) 1 0) + (@ite R (m < u ∧ k = (!s)) (propDecidable _) 1 0) =
      (if m < u ∧ k = s then 0 else 1) := by
  split <;> split <;> split
  all_goals first
    | grind only
    | (cases k <;> cases s <;> simp_all <;> grind only)

private theorem alg_split_bound {bU f H L Z M C : R}
    (hs : H + L = Z) (hm : (f - bU) * H + bU * L ≤ C) (ha : M ≤ H * (f - 2 * bU)) :
    bU * Z + M ≤ C := by
  have eq : bU * Z + H * (f - 2 * bU) = (f - bU) * H + bU * L := by
    rw [← hs]; grind only
  grind only

private theorem bool_other {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private theorem add_nn {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind only

private theorem add_ps {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by grind only

private theorem sq_nn (a : R) : 0 ≤ a * a := by
  have := OrderedRing.sq_nonneg (a := a); grind only

end Helpers

/-!
================================================================================
SECTION 1: SMALL SCALAR ALGEBRA IDENTITIES FOR `ProfileBridges.fresh`
================================================================================
-/

section FreshAlgebra

private theorem alg_gam (q r δ : R) :
    2 * ((1 / 2 - (3 / 2 - δ) * ((1 - q) * r)) - q * (1 / 2 - δ - 2 * δ * r)) =
      2 * δ * (q + (1 + q) * r) - (1 - q) * (3 * r - 1) := by grind only

private theorem alg_half_c (q r δ : R) :
    (1 / 2 - (3 / 2 - δ) * ((1 - q) * r)) - (1 - q) * (1 / 2 + δ * r) =
      (q - 3 * ((1 - q) * r)) / 2 := by grind only

private theorem alg_totalZ (q r δ ℓ ZU ZV h : R)
    (h1 : ZU + ZV = (q - 3 * ((1 - q) * r)) + ((-q) * h + 1 * ((1 - q) * r + q * ℓ)))
    (h2 : (1 - q) * h = (1 - q) * r + q * ℓ +
      ((1 / 2 - (3 / 2 - δ) * ((1 - q) * r)) - q * (1 / 2 - δ - 2 * δ * r))) :
    2 * (1 - q) * (ZU + ZV) =
      (1 - q) * (q + (5 * q - 4) * r) - 2 * q * (δ * (q + (1 + q) * r) + (2 * q - 1) * ℓ) := by
  have e1 : 2 * (1 - q) * (ZU + ZV) =
      2 * (1 - q) * (q - 2 * ((1 - q) * r) + q * ℓ) - 2 * q * ((1 - q) * h) := by grind only
  rw [e1, h2]; grind only

private theorem alg_row2 (q r δ : R) :
    q * (δ * r) - (δ * (1 + 3 * r)) * ((1 - q) * r) =
      (δ * r) * (2 * q - 1 - 3 * ((1 - q) * r)) := by grind only

private theorem alg_row9 (q r δ ℓ h : R)
    (hh : (1 - q) * h = (1 - q) * r + q * ℓ +
      ((1 / 2 - (3 / 2 - δ) * ((1 - q) * r)) - q * (1 / 2 - δ - 2 * δ * r))) :
    (1 - q) * (1 + r) - 2 * (δ * (q + (1 + q) * r) + ℓ) -
        8 * (1 - q) * ((1 - q) * r - q * ℓ) =
      2 * (1 - q) * (1 - ℓ - h - 4 * ((1 - q) * r - q * ℓ)) := by
  have e : 2 * (1 - q) * (1 - ℓ - h - 4 * ((1 - q) * r - q * ℓ)) =
      2 * (1 - q) * (1 - ℓ - 4 * ((1 - q) * r - q * ℓ)) - 2 * ((1 - q) * h) := by grind only
  rw [e, hh]; grind only

private theorem alg_row7 (q r δ ℓ : R) :
    let s := (1 - q) * r
    let D := 1 / 2 + δ * r
    let m := 1 / 2 - δ - 2 * δ * r
    let c := 1 / 2 - (3 / 2 - δ) * s
    let f := D - m
    let x0 := D - 1 / 2
    let g := 2 * x0
    2 * ℓ * (s - f - q * g) - g * (s - 2 * q * x0) =
      2 * (ℓ * (m - c) - (ℓ * (D - c - s) + g * (s + q * ℓ - (D - c - s)))) := by
  grind only

private theorem alg_row5 (q s f g ℓ : R) :
    2 * ℓ * (s - f - q * g) - g * (s - q * g) = (2 * ℓ - g) * (s - f - q * g) - g * f := by
  grind only

private theorem alg_row8 (q r δ ℓ : R) :
    let s := (1 - q) * r
    let D := 1 / 2 + δ * r
    let c := 1 / 2 - (3 / 2 - δ) * s
    2 * (2 * q - 1) * (δ * r - ℓ) + (1 - q) * (3 * r - 1) =
      2 * (D - c - q * ℓ - (1 - q) * (D - ℓ)) := by
  grind only

private theorem alg_row6 (q r δ : R) :
    let s := (1 - q) * r
    let D := 1 / 2 + δ * r
    let m := 1 / 2 - δ - 2 * δ * r
    let c := 1 / 2 - (3 / 2 - δ) * s
    let Γ := c - q * m
    let T := 2 * q - 1
    let G := q + (1 + q) * r
    δ * ((1 - q) * (3 * r * r + T * r - q) + 2 * T * δ * r * G) =
      (q * (3 / 2 - δ) * s - c * (3 * s) - (1 - q) * (q / 2 - c)) + 2 * (q * D - c) * Γ := by
  grind only

private theorem alg_budget_B (q r δ ℓ ZU ZV hU hV : R)
    (e1 : (2 * q - 1) * hU +
      ((1 / 2 - (3 / 2 - δ) * ((1 - q) * r)) - q * (1 / 2 - δ - 2 * δ * r)) + ZU =
      (q - 3 * ((1 - q) * r)) / 2)
    (e2 : (2 * q - 1) * hV + ZV = (q - 3 * ((1 - q) * r)) / 2) :
    let s := (1 - q) * r
    let x0 := δ * r
    let f := δ * (1 + 3 * r)
    let g := 2 * x0
    let m := 1 / 2 - δ - 2 * δ * r
    x0 * (q - 3 * s) - (1 - q) * f * ℓ - g * (ZU + ZV) - (ℓ - g) * ZU =
      ℓ * ((2 * q - 1) * hU) + g * ((2 * q - 1) * hV) - (2 * q - 1) * (m * ℓ) := by
  have hu : (2 * q - 1) * hU = (q - 3 * ((1 - q) * r)) / 2 -
      ((1 / 2 - (3 / 2 - δ) * ((1 - q) * r)) - q * (1 / 2 - δ - 2 * δ * r)) - ZU := by grind only
  have hv : (2 * q - 1) * hV = (q - 3 * ((1 - q) * r)) / 2 - ZV := by grind only
  rw [hu, hv]; grind only

private theorem alg_IU_empty (q r δ : R) :
    let s := (1 - q) * r
    let D := 1 / 2 + δ * r
    let m := 1 / 2 - δ - 2 * δ * r
    let c := 1 / 2 - (3 / 2 - δ) * s
    (2 * q - 1) * (1 - D) + (c - q * m) - (q - 3 * s) / 2 = δ * (r * (2 - q) + q) := by
  grind only

private theorem alg_IV_eq1 (q r δ ℓ : R)
    (h : (1 - q) * (1 / 2 + δ * r - ℓ) =
      (1 - q) * r + q * ℓ - (1 / 2 + δ * r - (1 / 2 - (3 / 2 - δ) * ((1 - q) * r)) - (1 - q) * r)) :
    2 * ℓ = 2 * δ * r + (1 - q) * (1 - r) := by grind only

private theorem alg_IV_fac (q r δ ℓ : R)
    (e1 : 2 * ℓ = 2 * δ * r + (1 - q) * (1 - r))
    (e2 : (2 * q - 1) * (1 / 2 + δ * r - ℓ) = (q - 3 * ((1 - q) * r)) / 2) :
    (1 - q) * (r * (q + 1) - q) = 0 := by grind only

private theorem alg_IV_eqL (q r δ ℓ : R)
    (e1 : 2 * ℓ = 2 * δ * r + (1 - q) * (1 - r))
    (eR : r * (q + 1) = q) :
    2 * (q + 1) * ℓ = 2 * δ * q + 1 - q := by
  calc
    2 * (q + 1) * ℓ = (q + 1) * (2 * ℓ) := by grind only
    _ = (q + 1) * (2 * δ * r + (1 - q) * (1 - r)) := by rw [e1]
    _ = 2 * δ * (r * (q + 1)) + (1 - q) * ((q + 1) - r * (q + 1)) := by grind only
    _ = 2 * δ * q + 1 - q := by rw [eR]; grind only

private theorem alg_concavity (A f σ bU ZU : R)
    (ap : 0 < A) (h1 : σ ≤ bU) (h2 : 2 * bU ≤ f) :
    σ * (ZU + A * (f - 2 * σ)) ≤ bU * ZU + A * bU * (f - 2 * bU) ∨
      f * ZU / 2 ≤ bU * ZU + A * bU * (f - 2 * bU) := by
  by_cases eq_end : f = 2 * σ
  · left
    have hEq : bU = σ := by grind only
    rw [hEq]; grind only
  · have gap_pos : 0 < f / 2 - σ := by grind only
    let φσ := σ * (ZU + A * (f - 2 * σ))
    let φh := f * ZU / 2
    let φb := bU * ZU + A * bU * (f - 2 * bU)
    have conc : (f / 2 - σ) * φb - (f / 2 - bU) * φσ - (bU - σ) * φh =
        2 * A * (f / 2 - σ) * (bU - σ) * (f / 2 - bU) := by
      dsimp only [φσ, φh, φb]; grind only
    have conc_nn : 0 ≤ (f / 2 - σ) * φb - (f / 2 - bU) * φσ - (bU - σ) * φh := by
      rw [conc]
      exact OrderedRing.mul_nonneg
        (OrderedRing.mul_nonneg
          (OrderedRing.mul_nonneg (by grind only) (Std.le_of_lt gap_pos))
          (by grind only))
        (by grind only)
    by_cases hcmp : φσ ≤ φh
    · left
      have h := OrderedRing.mul_le_mul_of_nonneg_left hcmp (by grind only : 0 ≤ bU - σ)
      exact cancel_pos gap_pos (by grind only)
    · right
      have h := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt (Std.not_le.mp hcmp))
        (by grind only : 0 ≤ f / 2 - bU)
      exact cancel_pos gap_pos (by grind only)

private theorem alg_box_qlo_elim (q r d : R) :
    3 * (1 - q) * (q * (d * (1 + 3 * r)) -
      (2 * d * (q + (1 + q) * r) - (1 - q) * (3 * r - 1))) +
      (3 * (1 - q) - d * (2 - q)) * (2 * q - 1 - 3 * (1 - q) * r) =
      d * (5 * q * q - 8 * q + 2) - 9 * q * q + 15 * q - 6 := by grind only

private theorem alg_box_qlo_poly (q : R) :
    735 * q * q - 1226 * q + 494 =
      735 * ((1361 / 2000 - q) * (1361 / 2000 - q)) +
        (45133 / 200) * (1361 / 2000 - q) + 56787 / 800000 := by grind only

private theorem alg_box_qlo_at36 (q : R) :
    (36 / 1000) * (5 * q * q - 8 * q + 2) - 9 * q * q + 15 * q - 6 =
      -(3 / 250) * (735 * q * q - 1226 * q + 494) := by grind only

private theorem box_q_lo {q r d : R}
    (ql : 1 / 2 < q) (qh : q < 1)
    (dl : 36 / 1000 ≤ d) (dh : d ≤ 1 / 20)
    (r2 : 0 ≤ 2 * q - 1 - 3 * (1 - q) * r)
    (r4 : 0 ≤ q * (d * (1 + 3 * r)) - (2 * d * (q + (1 + q) * r) - (1 - q) * (3 * r - 1))) :
    6805 / 10000 ≤ q := by
  apply Std.not_lt.mp; intro bad
  have cR4_pos : 0 < 3 * (1 - q) - d * (2 - q) := by
    have a := OrderedRing.mul_le_mul_of_nonneg_right dh (by grind only : 0 ≤ 2 - q)
    have b := OrderedRing.mul_le_mul_of_nonneg_left (by grind only : 2 - q ≤ 3 / 2)
      (by grind only : 0 ≤ (1 : R) / 20)
    clear r2 r4 dl; grind only
  have elim_nn : 0 ≤ d * (5 * q * q - 8 * q + 2) - 9 * q * q + 15 * q - 6 := by
    rw [← alg_box_qlo_elim q r d]
    exact add_nn
      (OrderedRing.mul_nonneg (by clear r2 r4 cR4_pos dl dh; grind only) r4)
      (OrderedRing.mul_nonneg (Std.le_of_lt cR4_pos) r2)
  clear r2 r4 cR4_pos dh r
  have coeff_neg : 5 * q * q - 8 * q + 2 ≤ 0 := by
    have p1 := OrderedRing.mul_nonneg (by clear elim_nn dl; grind only : 0 ≤ (3 / 10) + (q - 4 / 5))
      (by clear elim_nn dl; grind only : 0 ≤ (3 / 10) - (q - 4 / 5))
    clear elim_nn dl ql qh bad; grind only
  have mono_d : d * (5 * q * q - 8 * q + 2) ≤ (36 / 1000) * (5 * q * q - 8 * q + 2) := by
    have h := OrderedRing.mul_nonneg (by clear elim_nn coeff_neg ql qh bad; grind only : 0 ≤ d - 36 / 1000)
      (by clear elim_nn dl ql qh bad; grind only : 0 ≤ -(5 * q * q - 8 * q + 2))
    clear elim_nn coeff_neg dl ql qh bad; grind only
  have tp : 0 < 1361 / 2000 - q := by clear elim_nn coeff_neg mono_d dl ql qh; grind only
  have tsq : 0 ≤ (1361 / 2000 - q) * (1361 / 2000 - q) := sq_nn (1361 / 2000 - q)
  have poly_pos : 0 < 735 * q * q - 1226 * q + 494 := by
    rw [alg_box_qlo_poly q]
    have h1 := OrderedRing.mul_nonneg (by clear elim_nn coeff_neg mono_d tp tsq dl ql qh bad; grind only : 0 ≤ (735 : R)) tsq
    have h2 := OrderedRing.mul_pos (by clear elim_nn coeff_neg mono_d tp tsq h1 dl ql qh bad; grind only : 0 < (45133 : R) / 200) tp
    clear elim_nn coeff_neg mono_d tp tsq dl ql qh bad; grind only
  have neg : (36 / 1000) * (5 * q * q - 8 * q + 2) - 9 * q * q + 15 * q - 6 < 0 := by
    rw [alg_box_qlo_at36 q]
    have h := OrderedRing.mul_pos (by clear elim_nn coeff_neg mono_d tp tsq poly_pos dl ql qh bad; grind only : 0 < (3 : R) / 250) poly_pos
    clear elim_nn coeff_neg mono_d tp tsq poly_pos dl ql qh bad; grind only
  clear coeff_neg tp tsq poly_pos dl ql qh bad; grind only

private theorem alg_box_qhi_elim (q r d : R) :
    (3 * (1 - q) - 2 * d * (1 + q)) * ((1 - q) * r - d * (1 + 3 * r) - q * (2 * d * r)) +
      (1 - q - d * (3 + 2 * q)) * (2 * d * (q + (1 + q) * r) - (1 - q) * (3 * r - 1)) =
      (1 - q) * (1 - q) - 6 * d * (1 - q) + d * d * (2 - 4 * q - 4 * q * q) := by grind only

private theorem alg_box_qhi_quad (q : R) :
    (1 - q) * (1 - q) - 6 * (36 / 1000) * (1 - q) +
      (36 / 1000) * (36 / 1000) * (2 - 4 * q - 4 * q * q) =
      (15544 / 15625) * ((q - 481 / 625) * (q - 1)) -
        (1560123 / 312500000) * (1 - q) - (27 / 800) * (q - 481 / 625) := by grind only

private theorem box_q_hi {q r d : R}
    (qh : q < 1) (rp : 0 < r)
    (dl : 36 / 1000 ≤ d) (dh : d ≤ 1 / 20)
    (r3 : 0 < 2 * d * (q + (1 + q) * r) - (1 - q) * (3 * r - 1))
    (r5 : 0 < (1 - q) * r - d * (1 + 3 * r) - q * (2 * d * r)) :
    q ≤ 7696 / 10000 := by
  apply Std.not_lt.mp; intro bad
  have cR5_pos : 0 < 1 - q - d * (3 + 2 * q) := by
    have eq : (1 - q) * r - d * (1 + 3 * r) - q * (2 * d * r) =
        (1 - q - d * (3 + 2 * q)) * r - d := by clear qh rp dl dh r3 r5 bad; grind only
    rw [eq] at r5
    apply Std.not_le.mp; intro le
    have h := OrderedRing.mul_nonneg (by clear r3 r5 qh dl dh bad; grind only : 0 ≤ -(1 - q - d * (3 + 2 * q))) (Std.le_of_lt rp)
    clear r3 qh dh bad eq le rp; grind only
  have q_cap : q < 84 / 100 := by
    have h := OrderedRing.mul_le_mul_of_nonneg_right dl (by clear r3 r5 cR5_pos rp dh; grind only : 0 ≤ 3 + 2 * q)
    clear r3 r5 rp dl dh; grind only
  have cR3_pos : 0 < 3 * (1 - q) - 2 * d * (1 + q) := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right dh (by clear r3 r5 cR5_pos rp dl; grind only : 0 ≤ 1 + q)
    clear r3 r5 cR5_pos rp dl dh; grind only
  have elim_pos : 0 < (1 - q) * (1 - q) - 6 * d * (1 - q) + d * d * (2 - 4 * q - 4 * q * q) := by
    rw [← alg_box_qhi_elim q r d]
    exact add_ps
      (OrderedRing.mul_pos cR3_pos r5)
      (OrderedRing.mul_pos cR5_pos r3)
  clear r3 r5 cR5_pos cR3_pos q_cap dh rp r
  have coeff2_neg : 2 - 4 * q - 4 * q * q < 0 := by
    have qq : 0 ≤ q * q := sq_nn (q)
    clear elim_pos dl qh; grind only
  have d_le1 : -6 * d * (1 - q) ≤ -6 * (36 / 1000) * (1 - q) := by
    have h := OrderedRing.mul_nonneg (by clear elim_pos coeff2_neg qh bad; grind only : 0 ≤ d - 36 / 1000)
      (by clear elim_pos coeff2_neg dl bad; grind only : 0 ≤ 1 - q)
    clear elim_pos coeff2_neg dl qh bad; grind only
  have d_le2 : d * d * (2 - 4 * q - 4 * q * q) ≤
      (36 / 1000) * (36 / 1000) * (2 - 4 * q - 4 * q * q) := by
    have dsq : (36 / 1000) * (36 / 1000) ≤ d * d := by
      have h := OrderedRing.mul_nonneg (by clear elim_pos coeff2_neg qh bad d_le1; grind only : 0 ≤ d - 36 / 1000)
        (by clear elim_pos coeff2_neg qh bad d_le1; grind only : 0 ≤ d + 36 / 1000)
      clear elim_pos coeff2_neg dl qh bad d_le1; grind only
    have h := OrderedRing.mul_nonneg (by clear elim_pos coeff2_neg dl qh bad d_le1; grind only : 0 ≤ d * d - (36 / 1000) * (36 / 1000))
      (by clear elim_pos dsq dl qh bad d_le1; grind only : 0 ≤ -(2 - 4 * q - 4 * q * q))
    clear elim_pos coeff2_neg dsq dl qh bad d_le1; grind only
  have q_prod_neg : (q - 481 / 625) * (q - 1) ≤ 0 := by
    have h := OrderedRing.mul_nonneg (by clear elim_pos coeff2_neg dl d_le1 d_le2 qh; grind only : 0 ≤ q - 481 / 625)
      (by clear elim_pos coeff2_neg dl d_le1 d_le2 bad; grind only : 0 ≤ 1 - q)
    clear elim_pos coeff2_neg dl d_le1 d_le2 qh bad; grind only
  have quad_neg : (1 - q) * (1 - q) - 6 * (36 / 1000) * (1 - q) +
      (36 / 1000) * (36 / 1000) * (2 - 4 * q - 4 * q * q) < 0 := by
    rw [alg_box_qhi_quad q]
    have h1 := OrderedRing.mul_nonneg (by clear elim_pos coeff2_neg dl d_le1 d_le2 q_prod_neg qh bad; grind only : 0 ≤ (15544 : R) / 15625)
      (by clear elim_pos coeff2_neg dl d_le1 d_le2 qh bad; grind only : 0 ≤ -((q - 481 / 625) * (q - 1)))
    have h2 := OrderedRing.mul_pos (by clear elim_pos coeff2_neg dl d_le1 d_le2 q_prod_neg h1 qh bad; grind only : 0 < (1560123 : R) / 312500000)
      (by clear elim_pos coeff2_neg dl d_le1 d_le2 q_prod_neg h1 bad; grind only : 0 < 1 - q)
    have h3 := OrderedRing.mul_pos (by clear elim_pos coeff2_neg dl d_le1 d_le2 q_prod_neg h1 h2 qh bad; grind only : 0 < (27 : R) / 800)
      (by clear elim_pos coeff2_neg dl d_le1 d_le2 q_prod_neg h1 h2 qh; grind only : 0 < q - 481 / 625)
    clear elim_pos coeff2_neg dl d_le1 d_le2 q_prod_neg qh bad; grind only
  clear coeff2_neg dl q_prod_neg qh bad; grind only

private theorem box_r_bounds {q r d : R}
    (ql : 6805 / 10000 ≤ q) (qh : q ≤ 7696 / 10000)
    (dl : 36 / 1000 ≤ d) (dh : d ≤ 1 / 20)
    (r1 : 0 ≤ 1 - 6 * (1 - q) * r)
    (r4 : 0 ≤ q * (d * (1 + 3 * r)) - (2 * d * (q + (1 + q) * r) - (1 - q) * (3 * r - 1))) :
    Closed (1 / 3) r (3 / 4) := by
  constructor
  · have cR4_pos : 0 < 3 * (1 - q) - d * (2 - q) := by
      have h1 := OrderedRing.mul_le_mul_of_nonneg_right dh (by clear r1 r4 dl; grind only : 0 ≤ 2 - q)
      clear r1 r4 dl dh; grind only
    have r4_id : q * (d * (1 + 3 * r)) - (2 * d * (q + (1 + q) * r) - (1 - q) * (3 * r - 1)) =
        (3 * (1 - q) - d * (2 - q)) * (r - 1 / 3) - 2 * d * (q + 1) / 3 := by
      clear ql qh dl dh r1 r4 cR4_pos; grind only
    rw [r4_id] at r4
    have tail_pos : 0 < 2 * d * (q + 1) / 3 := by
      have h := OrderedRing.mul_pos (by clear r1 r4 cR4_pos r4_id qh dh; grind only : 0 < 2 * d)
        (by clear r1 r4 cR4_pos r4_id qh dl dh; grind only : 0 < q + 1)
      clear r1 r4 cR4_pos r4_id ql qh dl dh; grind only
    apply Std.not_lt.mp; intro lt
    have h := OrderedRing.mul_nonneg (Std.le_of_lt cR4_pos) (by clear r1 r4 cR4_pos r4_id tail_pos ql qh dl dh; grind only : 0 ≤ 1 / 3 - r)
    clear r1 cR4_pos r4_id ql qh dl dh lt; grind only
  · apply Std.not_lt.mp; intro gt
    have h1 : 6 * (2304 / 10000) ≤ 6 * (1 - q) := by clear r1 r4 ql dl dh gt; grind only
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (by clear r1 r4 ql qh dl dh h1; grind only : 0 ≤ r)
    have h3 := OrderedRing.mul_lt_mul_of_pos_left gt (by clear r1 r4 ql qh dl dh h1 h2; grind only : 0 < (6 : R) * (2304 / 10000))
    clear r4 ql qh dl dh h1 gt; grind only

private theorem empty_IV_contradiction {q r d l : R}
    (qp : 0 < q) (dl : 36 / 1000 ≤ d)
    (eqR : r * (q + 1) = q)
    (eqL : 2 * (q + 1) * l = 2 * d * q + 1 - q)
    (r9 : 0 ≤ (1 - q) * (1 + r) - 2 * (d * (q + (1 + q) * r) + l) -
        8 * (1 - q) * ((1 - q) * r - q * l)) : False := by
  have q1p : 0 < q + 1 := by clear dl eqR eqL r9; grind only
  have scaled : 0 ≤ (q + 1) * ((1 - q) * (1 + r) - 2 * (d * (q + (1 + q) * r) + l) -
      8 * (1 - q) * ((1 - q) * r - q * l)) :=
    OrderedRing.mul_nonneg (Std.le_of_lt q1p) r9
  have id : (q + 1) * ((1 - q) * (1 + r) - 2 * (d * (q + (1 + q) * r) + l) -
      8 * (1 - q) * ((1 - q) * r - q * l)) =
      -2 * q * (4 * d * q * q - 2 * d * q + 3 * d + 2 * q * q - 3 * q + 1) := by
    have e1 : (q + 1) * r = q := by clear qp dl eqL r9 q1p scaled; grind only
    have e2 : (q + 1) * l = (2 * d * q + 1 - q) / 2 := by clear qp dl eqR r9 q1p scaled e1; grind only
    clear qp dl eqR eqL r9 q1p scaled
    calc
      (q + 1) * ((1 - q) * (1 + r) - 2 * (d * (q + (1 + q) * r) + l) -
          8 * (1 - q) * ((1 - q) * r - q * l))
        = (1 - q) * ((q + 1) + (q + 1) * r) -
          2 * (d * (q * (q + 1) + (q + 1) * ((q + 1) * r)) + (q + 1) * l) -
          8 * (1 - q) * ((1 - q) * ((q + 1) * r) - q * ((q + 1) * l)) := by clear e1 e2; grind only
      _ = (1 - q) * ((q + 1) + q) -
          2 * (d * (q * (q + 1) + (q + 1) * q) + (2 * d * q + 1 - q) / 2) -
          8 * (1 - q) * ((1 - q) * q - q * ((2 * d * q + 1 - q) / 2)) := by rw [e1, e2]
      _ = -2 * q * (4 * d * q * q - 2 * d * q + 3 * d + 2 * q * q - 3 * q + 1) := by clear e1 e2; grind only
  rw [id] at scaled
  clear eqR eqL r9 q1p id
  have dcoeff_pos : 0 < 4 * q * q - 2 * q + 3 := by
    have sq := sq_nn (2 * q - 1 / 2)
    clear qp dl scaled; grind only
  have mono : 4 * (36 / 1000) * q * q - 2 * (36 / 1000) * q + 3 * (36 / 1000) +
      2 * q * q - 3 * q + 1 ≤ 4 * d * q * q - 2 * d * q + 3 * d + 2 * q * q - 3 * q + 1 := by
    have h := OrderedRing.mul_nonneg (by clear qp scaled dcoeff_pos; grind only : 0 ≤ d - 36 / 1000) (Std.le_of_lt dcoeff_pos)
    clear qp dl scaled dcoeff_pos; grind only
  have quad_pos : 0 < 4 * (36 / 1000) * q * q - 2 * (36 / 1000) * q + 3 * (36 / 1000) +
      2 * q * q - 3 * q + 1 := by
    have sq := sq_nn (536 * q - 384)
    have eq : 536 * 250 * (4 * (36 / 1000) * q * q - 2 * (36 / 1000) * q + 3 * (36 / 1000) +
        2 * q * q - 3 * q + 1) = (536 * q - 384) * (536 * q - 384) + 1016 := by
      clear qp dl scaled dcoeff_pos mono sq; grind only
    clear qp dl scaled dcoeff_pos mono; grind only
  have neg := OrderedRing.mul_pos (by clear dl scaled dcoeff_pos mono quad_pos; grind only : 0 < 2 * q) (Std.lt_of_lt_of_le quad_pos mono)
  clear qp dl dcoeff_pos mono quad_pos; grind only

end FreshAlgebra

/-!
================================================================================
SECTION 2: MODULAR STRUCTURAL LEMMAS FOR `ProfileBridges.fresh`
================================================================================
-/

section FreshStructural

variable {n : Nat}

private theorem bilinear_row6 {μ d v : Mass n} {V : Kernel n R} {β s m D q ℓ h : R}
    {k : Fin n → Bool} {side : Bool}
    (hp : ∀ i, 0 < μ i) (one : fsum μ = 1) (half : mean μ d = 1 / 2)
    (boxV : Box V) (symV : Symmetric V) (deg : degree μ V = d) (md : m < D)
    (lo : ∀ i, m ≤ d i) (hi : ∀ i, d i ≤ D)
    (qc : ∀ i, d i = m → v i = q)
    (floor : ∀ i, d i ≠ D → 1 - q ≤ v i)
    (price_HV : ∀ i, d i = D → k i = !side → v i = 1 - q)
    (forbidden : ∀ i j, d i = D → m < d j → k i = k j → V i j = 0)
    (occ : ∀ i j, 0 < V i j → v i + v j ≤ 1)
    (rows : ∀ i, rowCost μ V v i = 1 / 2 - β * s)
    (totv : mean μ v = 3 * s) (paidv : mean μ (fun i => v i * d i) = β * s)
    (payH : mean μ (fun i => v i * indic (fun j => d j = D) i) = s + q * ℓ)
    (massH : (1 - q) * h = s + q * ℓ + (1 / 2 - β * s - q * m))
    (hdef : h = mean μ (indic (fun j => d j = D))) :
    let c := 1 / 2 - β * s
    let Γ := c - q * m
    0 ≤ (q * β * s - c * (3 * s) - (1 - q) * (q / 2 - c)) + 2 * (q * D - c) * Γ := by
  let A := 1 - q
  let c := 1 / 2 - β * s
  let Γ := c - q * m
  let L := indic (fun j => d j = m)
  let H := indic (fun j => d j = D)
  let I := indic (fun j => m < d j ∧ d j < D)
  let φ := fun i => v i - A
  let φL := fun i => L i * φ i
  let φI := fun i => I i * φ i
  let φH := fun i => H i * φ i
  have part_pt i : I i + L i + H i = 1 := by
    have lo_i := lo i; have hi_i := hi i
    dsimp only [I, L, H, indic]
    split <;> split <;> split <;> grind only
  have φ_split i : φ i = φL i + φI i + φH i := by
    have p := part_pt i; dsimp only [φL, φI, φH]; grind only
  have Vφ i : mean μ (fun j => V i j * φ j) = q * d i - c := by
    have pt j : V i j * φ j = q * V i j - V i j * (1 - v j) := by dsimp only [φ, A]; grind only
    rw [funext pt, mean_sub, mean_scale]
    change q * degree μ V i - rowCost μ V v i = _
    rw [deg, rows i]
  have zero_L i j (li : d i = m) (nt : d j ≠ D) : V i j * φ j = 0 := by
    by_cases e : 0 < V i j
    · have le := occ i j e; rw [qc i li] at le
      have ge := floor j nt
      have eq : v j = A := Std.le_antisymm (by dsimp only [A]; grind only) ge
      dsimp only [φ]; rw [eq]; grind only
    · have z : V i j = 0 := Std.le_antisymm (Std.not_lt.mp e) (boxV i j).1
      rw [z]; grind only
  have bil_LL : mean μ (fun i => φL i * mean μ (fun j => V i j * φL j)) = 0 := by
    have z i : φL i * mean μ (fun j => V i j * φL j) = 0 := by
      by_cases li : d i = m
      · have zj j : V i j * φL j = 0 := by
          by_cases lj : d j = m
          · have nt : d j ≠ D := fun z => (Std.ne_of_lt md) (lj.symm.trans z)
            have e := zero_L i j li nt; dsimp only [φL]; grind only
          · have e0 : L j = 0 := indic_neg lj; dsimp only [φL]; rw [e0]; grind only
        rw [funext zj, mean_zero]; grind only
      · have e0 : L i = 0 := indic_neg li; dsimp only [φL]; rw [e0]; grind only
    rw [funext z, mean_zero]
  have bil_LI : mean μ (fun i => φL i * mean μ (fun j => V i j * φI j)) = 0 := by
    have z i : φL i * mean μ (fun j => V i j * φI j) = 0 := by
      by_cases li : d i = m
      · have zj j : V i j * φI j = 0 := by
          by_cases mj : m < d j ∧ d j < D
          · have e := zero_L i j li (Std.ne_of_lt mj.2); dsimp only [φI]; grind only
          · have e0 : I j = 0 := indic_neg mj; dsimp only [φI]; rw [e0]; grind only
        rw [funext zj, mean_zero]; grind only
      · have e0 : L i = 0 := indic_neg li; dsimp only [φL]; rw [e0]; grind only
    rw [funext z, mean_zero]
  have bil_HH : mean μ (fun i => φH i * mean μ (fun j => V i j * φH j)) = 0 := by
    have z i : φH i * mean μ (fun j => V i j * φH j) = 0 := by
      by_cases top : d i = D
      · by_cases ks : k i = side
        · have zj j : V i j * φH j = 0 := by
            by_cases tj : d j = D
            · by_cases kj : k j = side
              · have e := forbidden i j top (by rw [tj]; exact md) (ks.trans kj.symm)
                rw [e]; grind only
              · dsimp only [φH, φ]; rw [price_HV j tj (bool_other kj)]; grind only
            · have e0 : H j = 0 := indic_neg tj; dsimp only [φH]; rw [e0]; grind only
          rw [funext zj, mean_zero]; grind only
        · dsimp only [φH, φ]; rw [price_HV i top (bool_other ks)]; grind only
      · have e0 : H i = 0 := indic_neg top; dsimp only [φH]; rw [e0]; grind only
    rw [funext z, mean_zero]
  have bil_sym (f1 f2 : Mass n) :
      mean μ (fun i => f1 i * mean μ (fun j => V i j * f2 j)) =
      mean μ (fun i => f2 i * mean μ (fun j => V i j * f1 j)) := by
    have e1 : mean μ (fun i => f1 i * mean μ (fun j => V i j * f2 j)) =
        mean μ (fun i => mean μ (fun j => f1 i * (V i j * f2 j))) :=
      congrArg (mean μ) (funext fun i => (mean_scale μ (f1 i) _).symm)
    have e2 : mean μ (fun i => f2 i * mean μ (fun j => V i j * f1 j)) =
        mean μ (fun i => mean μ (fun j => f2 i * (V i j * f1 j))) :=
      congrArg (mean μ) (funext fun i => (mean_scale μ (f2 i) _).symm)
    rw [e1, e2, swap_mean]
    refine congrArg (mean μ) (funext fun j => congrArg (mean μ) (funext fun i => ?_))
    rw [symV i j]; grind only
  have bil_H_all : mean μ (fun i => φH i * mean μ (fun j => V i j * φ j)) = -(q * D - c) * Γ := by
    have pt i : φH i * mean μ (fun j => V i j * φ j) = (q * D - c) * (v i * H i - A * H i) := by
      rw [Vφ i]
      by_cases top : d i = D
      · dsimp only [φH, φ]; rw [top]; grind only
      · have e0 : H i = 0 := ite_eq_right top; dsimp only [φH]; rw [e0]; grind only
    rw [funext pt, mean_scale, mean_sub, mean_scale, payH, ← hdef, massH]; grind only
  have bil_all : mean μ (fun i => φ i * mean μ (fun j => V i j * φ j)) =
      q * β * s - c * (3 * s) - A * (q / 2 - c) := by
    have pt i : φ i * mean μ (fun j => V i j * φ j) =
        q * (v i * d i) + (-c) * v i + (-A * q) * d i + A * c := by
      rw [Vφ i]; dsimp only [φ]; grind only
    rw [funext pt, mean_plus, mean_plus, mean_plus, mean_scale, mean_scale, mean_scale,
      sum_one_mean one, paidv, totv, half]; grind only
  have Q_nn : 0 ≤ mean μ (fun i => φI i * mean μ (fun j => V i j * φI j)) := by
    apply mean_nonneg (fun i => Std.le_of_lt (hp i)); intro i
    have nn_I a : 0 ≤ φI a := by
      dsimp only [φI, φ, I, indic]; split
      · rename_i h1; have fl := floor a (Std.ne_of_lt h1.2); grind only
      · grind only
    exact OrderedRing.mul_nonneg (nn_I i)
      (mean_nonneg (fun j => Std.le_of_lt (hp j))
        (fun j => OrderedRing.mul_nonneg (boxV i j).1 (nn_I j)))
  have expand (f1 : Mass n) :
      mean μ (fun i => f1 i * mean μ (fun j => V i j * φ j)) =
      mean μ (fun i => f1 i * mean μ (fun j => V i j * φL j)) +
      mean μ (fun i => f1 i * mean μ (fun j => V i j * φI j)) +
      mean μ (fun i => f1 i * mean μ (fun j => V i j * φH j)) := by
    have pt i : f1 i * mean μ (fun j => V i j * φ j) =
        f1 i * mean μ (fun j => V i j * φL j) +
        f1 i * mean μ (fun j => V i j * φI j) +
        f1 i * mean μ (fun j => V i j * φH j) := by
      have p j : V i j * φ j = V i j * φL j + V i j * φI j + V i j * φH j := by
        rw [φ_split j]; grind only
      rw [funext p, mean_plus, mean_plus]; grind only
    rw [funext pt, mean_plus, mean_plus]
  have tot : mean μ (fun i => φ i * mean μ (fun j => V i j * φ j)) =
      mean μ (fun i => φL i * mean μ (fun j => V i j * φ j)) +
      mean μ (fun i => φI i * mean μ (fun j => V i j * φ j)) +
      mean μ (fun i => φH i * mean μ (fun j => V i j * φ j)) := by
    have pt i : φ i * mean μ (fun j => V i j * φ j) =
        φL i * mean μ (fun j => V i j * φ j) +
        φI i * mean μ (fun j => V i j * φ j) +
        φH i * mean μ (fun j => V i j * φ j) := by rw [φ_split i]; grind only
    rw [funext pt, mean_plus, mean_plus]
  have hH := expand φH
  rw [bil_HH, bil_sym φH φL, bil_sym φH φI] at hH
  rw [expand φL, expand φI, bil_LL, bil_LI, bil_sym φI φL, bil_LI] at tot
  rw [bil_all, bil_H_all] at tot
  rw [bil_H_all] at hH
  grind only

private theorem cU_reflected_bound {μ d zU : Mass n} {V : Kernel n R} {m D A σ : R}
    {k : Fin n → Bool} {side : Bool}
    (hp : ∀ i, 0 < μ i) (boxV : Box V) (ap : 0 < A)
    (cutV : ∀ i j, 0 < V i j → cutPairs d m D k i j)
    (zU_nn : ∀ j, 0 ≤ zU j)
    (zU_zero : ∀ j, ¬(k j = side ∧ m < d j ∧ d j < D) → zU j = 0)
    (IU_ne : ∃ z, m < d z ∧ d z < D ∧ k z = side)
    (IU_lo : ∀ z, m < d z → d z < D → k z = side → σ ≤ D - d z)
    (row_sub : ∀ z, m < d z → d z < D → k z = side →
      A * (D - d z) ≤ mean μ (fun j => V z j * zU j)) :
    let f := D - m
    let ZU := mean μ zU
    let cU := fun i => (D - d i) * zU i
    σ * (ZU + A * (f - 2 * σ)) ≤ mean μ cU ∨ f * ZU / 2 ≤ mean μ cU := by
  let f := D - m
  let ZU := mean μ zU
  let cU := fun i => (D - d i) * zU i
  obtain ⟨z0, ⟨hz01, hz02, kz0⟩, hmin⟩ := exists_min_on IU_ne (fun i => D - d i)
  let bU := D - d z0
  have σ_le_b : σ ≤ bU := IU_lo z0 hz01 hz02 kz0
  by_cases half_case : f < 2 * bU
  · right
    have le j : (f / 2) * zU j ≤ cU j := by
      by_cases m1 : k j = side ∧ m < d j ∧ d j < D
      · have hb : bU ≤ D - d j := hmin j ⟨m1.2.1, m1.2.2, m1.1⟩
        exact OrderedRing.mul_le_mul_of_nonneg_right (by grind only : f / 2 ≤ D - d j) (zU_nn j)
      · dsimp only [cU]; rw [zU_zero j m1]; grind only
    have mle := weighted_le (fun j => Std.le_of_lt (hp j)) le
    rw [mean_scale] at mle; grind only
  · have b_le_half : 2 * bU ≤ f := Std.not_lt.mp half_case
    let zHi := fun j => if f - bU ≤ D - d j then zU j else 0
    let zLo := fun j => if f - bU ≤ D - d j then 0 else zU j
    have z_split j : zHi j + zLo j = zU j := by dsimp only [zHi, zLo]; split <;> grind only
    have Z_split : mean μ zHi + mean μ zLo = ZU := by
      rw [← mean_plus]; exact congrArg (mean μ) (funext z_split)
    have zHi_ge : A * bU ≤ mean μ zHi := by
      have le j : V z0 j * zU j ≤ zHi j := by
        by_cases e : 0 < V z0 j
        · by_cases m1 : k j = side ∧ m < d j ∧ d j < D
          · have sum_le : d z0 + d j ≤ m + D := by
              rcases cutV z0 j e with h | diff
              · exact h
              · exact (diff (kz0.trans m1.1.symm)).elim
            have hi_j : f - bU ≤ D - d j := by dsimp only [f, bU]; grind only
            dsimp only [zHi]; rw [ite_eq_left hi_j]
            have := OrderedRing.mul_le_mul_of_nonneg_right (boxV z0 j).2 (zU_nn j); grind only
          · dsimp only [zHi]; rw [zU_zero j m1]; split <;> grind only
        · have z0' : V z0 j = 0 := Std.le_antisymm (Std.not_lt.mp e) (boxV z0 j).1
          rw [z0', Semiring.zero_mul]; dsimp only [zHi]; split; exact zU_nn j; exact Std.le_refl _
      exact Std.le_trans (row_sub z0 hz01 hz02 kz0) (weighted_le (fun j => Std.le_of_lt (hp j)) le)
    have cU_quad : bU * ZU + A * bU * (f - 2 * bU) ≤ mean μ cU := by
      have le j : (f - bU) * zHi j + bU * zLo j ≤ cU j := by
        by_cases m1 : k j = side ∧ m < d j ∧ d j < D
        · have hb : bU ≤ D - d j := hmin j ⟨m1.2.1, m1.2.2, m1.1⟩
          dsimp only [zHi, zLo, cU]; split
          · rename_i hhi
            have := OrderedRing.mul_le_mul_of_nonneg_right hhi (zU_nn j); grind only
          · have := OrderedRing.mul_le_mul_of_nonneg_right hb (zU_nn j); grind only
        · dsimp only [zHi, zLo, cU]; rw [zU_zero j m1]; split <;> grind only
      have mle := weighted_le (fun j => Std.le_of_lt (hp j)) le
      rw [mean_plus, mean_scale, mean_scale] at mle
      have sub_mul := OrderedRing.mul_le_mul_of_nonneg_right zHi_ge (by grind only : 0 ≤ f - 2 * bU)
      exact alg_split_bound Z_split mle sub_mul
    rcases alg_concavity A f σ bU ZU ap σ_le_b b_le_half with h | h
    · exact Or.inl (Std.le_trans h cU_quad)
    · exact Or.inr (Std.le_trans h cU_quad)

private theorem cV_reflected_bound {μ d zV : Mass n} {V : Kernel n R} {m D A : R}
    {k : Fin n → Bool} {side : Bool}
    (hp : ∀ i, 0 < μ i) (boxV : Box V) (ap : 0 < A) (hi : ∀ i, d i ≤ D)
    (cutV : ∀ i j, 0 < V i j → cutPairs d m D k i j)
    (zV_nn : ∀ j, 0 ≤ zV j)
    (zV_zero : ∀ j, ¬(k j = !side ∧ m < d j ∧ d j < D) → zV j = 0)
    (IV_ne : ∃ z, m < d z ∧ d z < D ∧ k z = !side)
    (row_sub : ∀ z, m < d z → d z < D → k z = !side →
      A * (D - d z) ≤ mean μ (fun j => V z j * zV j)) :
    let f := D - m
    let ZV := mean μ zV
    let cV := fun i => (D - d i) * zV i
    f * (A * f - ZV) / 2 ≤ mean μ cV := by
  let f := D - m
  let ZV := mean μ zV
  let cV := fun i => (D - d i) * zV i
  obtain ⟨z1, ⟨hz11, hz12, kz1⟩, hmax⟩ := exists_max_on IV_ne (fun i => D - d i)
  let uB := D - d z1
  have uB_pos : 0 < uB := by dsimp only [uB]; grind only
  have uB_lt_f : uB < f := by dsimp only [uB, f]; grind only
  have AuB_le_ZV : A * uB ≤ ZV := by
    have le j : V z1 j * zV j ≤ zV j := by
      have := OrderedRing.mul_le_mul_of_nonneg_right (boxV z1 j).2 (zV_nn j); grind only
    exact Std.le_trans (row_sub z1 hz11 hz12 kz1) (weighted_le (fun j => Std.le_of_lt (hp j)) le)
  have half_le_uB : f / 2 ≤ uB := by
    have pos_rhs : 0 < mean μ (fun j => V z1 j * zV j) :=
      Std.lt_of_lt_of_le (OrderedRing.mul_pos ap uB_pos) (row_sub z1 hz11 hz12 kz1)
    obtain ⟨w', hw'⟩ := exists_pos_of_mean_pos hp
      (fun j => OrderedRing.mul_nonneg (boxV z1 j).1 (zV_nn j)) pos_rhs
    have eV : 0 < V z1 w' := by
      apply Std.not_le.mp; intro le
      have z0 : V z1 w' = 0 := Std.le_antisymm le (boxV z1 w').1
      rw [z0, Semiring.zero_mul] at hw'; exact Std.lt_irrefl hw'
    have memW : k w' = !side ∧ m < d w' ∧ d w' < D := by
      apply byContradiction; intro no
      rw [zV_zero w' no, Semiring.mul_zero] at hw'; exact Std.lt_irrefl hw'
    have sum_le : d z1 + d w' ≤ m + D := by
      rcases cutV z1 w' eV with h | diff
      · exact h
      · exact (diff (kz1.trans memW.1.symm)).elim
    have le_uB : D - d w' ≤ uB := hmax w' ⟨memW.2.1, memW.2.2, memW.1⟩
    dsimp only [f, uB] at le_uB ⊢; grind only
  have cV_ge_quad : (f - uB) * (A * uB) ≤ mean μ cV := by
    have le j : (f - uB) * (V z1 j * zV j) ≤ cV j := by
      by_cases e : 0 < V z1 j
      · by_cases m1 : k j = !side ∧ m < d j ∧ d j < D
        · have sum_le : d z1 + d j ≤ m + D := by
            rcases cutV z1 j e with h | diff
            · exact h
            · exact (diff (kz1.trans m1.1.symm)).elim
          have dy : f - uB ≤ D - d j := by dsimp only [f, uB]; grind only
          have h1 := OrderedRing.mul_le_mul_of_nonneg_right dy (zV_nn j)
          have h2 := OrderedRing.mul_le_mul_of_nonneg_left (boxV z1 j).2 (by grind only : 0 ≤ f - uB)
          have h3 := OrderedRing.mul_le_mul_of_nonneg_right h2 (zV_nn j)
          dsimp only [cV]; grind only
        · dsimp only [cV]; rw [zV_zero j m1]; grind only
      · have z0 : V z1 j = 0 := Std.le_antisymm (Std.not_lt.mp e) (boxV z1 j).1
        rw [z0, Semiring.zero_mul, Semiring.mul_zero]
        exact OrderedRing.mul_nonneg (by have := hi j; grind only) (zV_nn j)
    have mle := weighted_le (fun j => Std.le_of_lt (hp j)) le
    rw [mean_scale] at mle
    exact Std.le_trans
      (OrderedRing.mul_le_mul_of_nonneg_left (row_sub z1 hz11 hz12 kz1) (by grind only : 0 ≤ f - uB))
      mle
  have step1 : (f / 2) * (A * f - A * uB) ≤ (f - uB) * (A * uB) := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left half_le_uB (Std.le_of_lt ap)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h (by grind only : 0 ≤ f - uB)
    grind only
  have step2 : f * (A * f - ZV) / 2 ≤ (f / 2) * (A * f - A * uB) := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left (by grind only : A * f - ZV ≤ A * f - A * uB)
      (by grind only : 0 ≤ f / 2)
    grind only
  exact Std.le_trans step2 (Std.le_trans step1 cV_ge_quad)

end FreshStructural

private theorem pick_on {α : Type} {p : Prop} {d : Decidable p} {a b : α} (h : p) :
    @ite α p d a b = a := by cases d <;> first | rfl | contradiction
private theorem pick_off {α : Type} {p : Prop} {d : Decidable p} {a b : α} (h : ¬p) :
    @ite α p d a b = b := by cases d <;> first | rfl | contradiction

private theorem bool_flag_split {n : Nat} (P : Fin n → Prop) (k : Fin n → Bool)
    (s : Bool) (i : Fin n) :
    indic (fun j => P j ∧ k j = s) i + indic (fun j => P j ∧ k j = !s) i = indic P i := by
  by_cases h : P i
  · have hh := indic_pos (P := P) h
    by_cases eq : k i = s
    · have ne : k i ≠ !s := by rw [eq]; cases s <;> decide
      have a := indic_pos (P := fun j => P j ∧ k j = s) (i := i) ⟨h,eq⟩
      have b := indic_neg (P := fun j => P j ∧ k j = !s) (i := i) (fun u => ne u.2)
      rw [a,b,hh]; grind only
    · have a := indic_neg (P := fun j => P j ∧ k j = s) (i := i) (fun u => eq u.2)
      have b := indic_pos (P := fun j => P j ∧ k j = !s) (i := i) ⟨h,bool_other eq⟩
      rw [a,b,hh]; grind only
  · have a := indic_neg (P := fun j => P j ∧ k j = s) (i := i) (fun u => h u.1)
    have b := indic_neg (P := fun j => P j ∧ k j = !s) (i := i) (fun u => h u.1)
    rw [a,b,indic_neg h]; grind only
private theorem split_half {a b : R} (e : a + b/2 = b) : a = b/2 := by grind only
private theorem leftover {a b c : R} (e : a+b=c) : b=c-a := by grind only
private theorem single_gap {a u v h x y z g : R} (h₁ : u+v=h) (h₂ : y=a*v)
    (h₃ : x+y=z) (h₄ : a*h=z+g) : a*u-x=g := by
  rw [←h₁,←h₃,h₂] at h₄; grind only
section FreshBridge

set_option maxHeartbeats 12000000 in
/-- Complete unconditional Bridge 1 (`ProfileBridges.fresh`) on any fixed
`SupportData` without `BottomTwins`, `BandAgreement`, or `OneShoreExit`. -/
theorem fresh_from_supportData {N : Nat} {β B : R} {Y : Step N} (s : SupportData β B Y)
    (ctx : MasterContext s.profile realY0) (endp : Endpoint s.profile)
    (hiβ : 145269 / 100000 < s.profile.β)
    (k : s.profile.Cut) (cut : s.profile.globalCut k) (sat : Saturated s.profile k) :
    let x := s.profile
    ∃ A ℓ h, FreshCutBills x A ℓ h ∧
      (0 < x.c - (1 - A) * x.m → MeasuredContacts x k A ℓ) := by
  let x := s.profile
  let μ := s.mass
  let d := degree μ s.kernel
  let Lset := fun i => d i = x.m
  let Hset := fun i => d i = x.D
  let Iset := fun i => x.m < d i ∧ d i < x.D
  let L := indic Lset
  let H := indic Hset
  let I := indic Iset
  let V := twinKernel μ Lset s.kernel
  let ℓ := mean μ L
  let h := mean μ H
  let b := botAnchor s.hn μ s.kernel
  have lb : d b = x.m := rfl
  have lo i : x.m ≤ d i := argMin_le s.hn d i
  have hi i : d i ≤ x.D := le_argMax s.hn d i
  have ep : x.m + 2 * x.D = β := by have e := endp.2; change β - x.m - x.D = x.D at e; grind only
  have md : x.m < x.D := endp.2 ▸ endp.1
  have cut' (i j) (pos : 0 < s.kernel i j) (high : x.m + x.D < d i + d j) : k.val i ≠ k.val j :=
    cut i j ⟨pos, high⟩
  obtain ⟨room, two, sep⟩ := s.averagingRoom ctx.masterHi
  obtain ⟨bestV, deg, rho⟩ := twinKernel_jointMax s.pos s.best lo hi ⟨b, lb⟩ room two
  change JointMax β (μ, V) at bestV
  change degree μ V = d at deg
  change density μ V = density μ s.kernel at rho
  have boxV : Box V := bestV.1.2.2.1
  have symV : Symmetric V := bestV.1.2.1
  have halfV : density μ V = 1 / 2 := rho.trans s.half
  have cutV (i j) (p : 0 < V i j) : cutPairs d x.m x.D k.val i j := all_cut_pairs_local hi cut' i j p
  obtain ⟨v, q, w, qp, q1, qc, vb, sg, mv, old, sz, hs, tests, tops, touch, cheap, bal, cod, gam⟩ :=
    s.freshEndpoint ctx endp k cut
  change MomentRows μ V β x.s v at mv
  let A := 1 - q
  have ap : 0 < A := by dsimp only [A]; grind only
  -- Choose the saturated shore `satSide` (`L + E_{satSide} = D < L + E_{!satSide}`),
  -- and set `side := !satSide` for `MeasuredContacts` (`U = side`, `V_shore = !side = satSide`).
  have sizes (t : Bool) : mean μ (fun i => L i + shoreExterior d x.m k.val (!t) i) =
      mean μ (fun i => if x.m < d i ∧ k.val i = t then 0 else 1) :=
    congrArg (mean μ) (funext fun i => by
      dsimp only [L, Lset, shoreExterior, indic]
      simpa only using eligible_local (lo i) (k.val i) t)
  have se : ∃ t : Bool, mean μ (fun i => L i + shoreExterior d x.m k.val t i) = x.D ∧
      x.D < mean μ (fun i => L i + shoreExterior d x.m k.val (!t) i) := by
    have a : mean μ (fun i => L i + shoreExterior d x.m k.val false i) = x.capacity₀ k := sizes true
    have c : mean μ (fun i => L i + shoreExterior d x.m k.val true i) = x.capacity₁ k := sizes false
    rcases sat with ⟨eq, lt⟩ | ⟨eq, lt⟩
    · exact ⟨false, a.trans eq, Std.lt_of_lt_of_le lt (Std.le_of_eq c.symm)⟩
    · exact ⟨true, c.trans eq, Std.lt_of_lt_of_le lt (Std.le_of_eq a.symm)⟩
  obtain ⟨satSide, satEq, satGt⟩ := se
  let side : Bool := !satSide
  have notSide : (!side) = satSide := Bool.not_not satSide
  -- Part 1: `FreshCutBills x A ℓ h` for this exact `A = 1 - q`
  have wv (z) (hz : z ∈ w) : TriangleOn (cutPairs d x.m x.D k.val) z.2 ∧ slots z.2 d = x.m + 2 * x.D := by
    obtain ⟨_, ⟨a, c, e⟩, ti⟩ := hs z hz
    have cv := allowed_cut_local boxV cutV
    exact ⟨⟨(cv _ _).1 a, (cv _ _).1 c, (cv _ _).1 e⟩, (congrArg (slots z.2) deg).symm.trans (ti.trans ep.symm)⟩
  have sv := endpointShorePayment satSide md lo hi wv tests
  rw [sz] at sv
  have lD : 1/2 < x.D :=
    (faceKKT_minDeg_lt_half_lt_maxDeg s.hn s.pos s.best.1.1.2 s.best.1.2.2.1 s.face
      (Std.lt_of_lt_of_le s.charge.1 s.charge.2.1) (Std.le_of_eq s.half.symm)
      (by have hb : β ≤ 183/125 := ctx.masterHi; grind only)).2
  obtain ⟨A₀,bills₀⟩ := s.freshCutBills_from_halfSupport ctx endp k cut sat
  have b₀ : A₀*(x.D-1/2)=(3/2-β)*x.s := bills₀.2.2.1
  have bA : A*(x.D-1/2)=(3/2-β)*x.s := bal
  have sameA : A₀=A := by
    apply cancel_pos_eq (a := x.D-1/2) (by grind only)
    rw [CommSemiring.mul_comm _ A₀,CommSemiring.mul_comm _ A,b₀,bA]
  have freshBills : FreshCutBills x A ℓ h := sameA ▸ bills₀
  have midBill : 4*(x.s-q*ℓ) ≤ 1-ℓ-h := by
    have a : 4*(x.s-(1-A)*ℓ) ≤ 1-ℓ-h := freshBills.2.2.2.2.1
    dsimp only [A] at a; grind only
  have payH := endpointTopPayment md ep hi boxV deg cutV qc (fun z hz => (hs z hz).2) tests
  rw [sz] at payH
  change mean μ (fun i => v i * H i) = x.s + q * ℓ at payH
  have floor := offTopFloor_local s.pos boxV deg hi cutV tops (fun i => (vb i).2) sg
  -- Part 2: `0 < Γ → MeasuredContacts x k A ℓ`
  refine ⟨A, ℓ, h, freshBills, ?_⟩
  intro gamPos
  have aq : 1 - A = q := by dsimp only [A]; grind only
  rw [aq] at gamPos
  apply Or.inr
  let δ := 3 / 2 - β
  let r := x.s / A
  let x0 := x.D - 1 / 2
  let f := x.D - x.m
  let g := 2 * x0
  let u := ℓ - g
  let Γ := x.c - q * x.m
  let σ := Γ / q
  let T := 2 * q - 1
  let G := q + (1 + q) * r
  let Cval := 2 * δ * G - A * (3 * r - 1)
  let zU : Mass s.size := shoreWeight x k side q v
  let zV : Mass s.size := shoreWeight x k (!side) q v
  let cU : Mass s.size := fun i => (x.D - d i) * zU i
  let cV : Mass s.size := fun i => (x.D - d i) * zV i
  let ZU := mean μ zU
  let ZV := mean μ zV
  have sp : 0 < x.s := Std.lt_of_lt_of_le s.charge.1 s.charge.2.1
  have sr : A * r = x.s :=
    (CommSemiring.mul_comm A r).trans (Field.div_mul_cancel (Ne.symm (Std.ne_of_lt ap)))
  have rp : 0 < r := by
    apply Std.not_le.mp; intro le
    have h := OrderedRing.mul_nonneg (Std.le_of_lt ap) (by grind only : 0 ≤ -r); grind only
  have d_box : Closed (36 / 1000) δ (1 / 20) := by
    have ylt := Real1033.decimal_enclosure.2
    have blt : β < Real1033.rootWitness.y₀ := ctx.below
    change 145269 / 100000 < β at hiβ
    constructor <;> (dsimp only [δ]; grind only)
  have dp : 0 < δ := by have := d_box.1; grind only
  have scale : x0 = δ * r := by
    apply cancel_pos_eq ap
    change A * (x.D - 1 / 2) = A * (δ * r)
    rw [bal, ← sr]; grind only
  have x0p : 0 < x0 := by rw [scale]; exact OrderedRing.mul_pos dp rp
  have gp : 0 < g := by dsimp only [g]; grind only
  have Dform : x.D = 1 / 2 + δ * r := by dsimp only [x0] at scale; grind only
  have mform : x.m = 1 / 2 - δ - 2 * δ * r := by dsimp only [δ] at *; grind only
  have fform : f = δ * (1 + 3 * r) := by dsimp only [f]; rw [Dform, mform]; grind only
  have fp : 0 < f := by dsimp only [f]; grind only
  have σp : 0 < σ := by
    dsimp only [σ]; rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos gamPos (Field.IsOrdered.inv_pos_iff.mpr qp)
  have cv : x.c = 1 / 2 - (3 / 2 - δ) * ((1 - q) * r) := by
    change 1 / 2 - β * x.s = _; rw [← sr]; dsimp only [A, δ]; grind only
  have gamEq : 2 * Γ = Cval := by
    dsimp only [Γ, Cval, G, A]; rw [cv, mform]; exact alg_gam q r δ
  have c3_pos : 0 < Cval := by rw [← gamEq]; grind only
  -- Top mass and `ZU + ZV`
  have geq i : posPart (A - v i) = A * H i + (-1) * (v i * H i) := by
    by_cases t : d i = x.D
    · have pos : 0 ≤ A - v i := by have h := cheap i t; grind only
      have ht : H i = 1 := indic_pos t
      rw [posPart, ite_eq_left pos, ht]; grind only
    · have fl : A ≤ v i := floor i t
      have e : H i = 0 := indic_neg t
      rw [e]; unfold posPart; split <;> grind only
  have massH : A * h = x.s + q * ℓ + Γ := by
    have e := gam.trans (congrArg (mean μ) (funext geq)); rw [lin_mean, payH] at e
    change Γ = A * h + (-1) * (x.s + q * ℓ) at e; grind only
  have cZ (t : Bool) (i : Fin s.size) : shoreWeight x k t q v i =
      (if k.val i = t ∧ x.m < d i ∧ d i < x.D then q - v i else 0) := rfl
  have zeq (i : Fin s.size) : zU i + zV i = (q - v i) + ((-q) * H i + 1 * (v i * H i)) := by
    change shoreWeight x k side q v i + shoreWeight x k (!side) q v i = _
    rw [cZ, cZ]
    by_cases bot : d i = x.m
    · have nt : d i ≠ x.D := fun z => (Std.ne_of_lt md) (bot.symm.trans z)
      have neg : ¬x.m < d i := by grind only
      have h0 : H i = 0 := indic_neg nt
      rw [ite_eq_right (fun z => neg z.2.1), ite_eq_right (fun z => neg z.2.1), qc i bot, h0]
      grind only
    by_cases top : d i = x.D
    · have neg : ¬d i < x.D := by grind only
      have h1 : H i = 1 := indic_pos top
      rw [ite_eq_right (fun z => neg z.2.2), ite_eq_right (fun z => neg z.2.2), h1]; grind only
    have e : H i = 0 := indic_neg top
    have mid : x.m < d i ∧ d i < x.D :=
      ⟨Std.lt_of_le_of_ne (lo i) (Ne.symm bot), Std.lt_of_le_of_ne (hi i) top⟩
    rw [e]; split <;> split
    · rename_i h1 h2; cases k.val i <;> cases side <;> simp_all
    · grind only
    · grind only
    · rename_i h1 h2; cases k.val i <;> cases side <;> simp_all
  have qmin : mean μ (fun i => q - v i) = q - 3 * x.s := by
    have e i : q - v i = q * (1 : R) + (-1) * v i := by grind only
    rw [funext e, lin_mean, sum_one_mean s.best.1.1.2, old.total]; grind only
  have ztot : ZU + ZV = (q - 3 * x.s) + ((-q) * h + 1 * (x.s + q * ℓ)) := by
    have e := congrArg (mean μ) (funext zeq)
    change mean μ (fun i => zU i + zV i) = mean μ (fun i => (q - v i) + ((-q) * H i + 1 * (v i * H i))) at e
    rw [mean_plus, mean_plus, mean_plus, mean_scale, mean_scale, qmin, payH] at e
    exact e
  have totalZ : 2 * A * (ZU + ZV) = A * (q + (5 * q - 4) * r) - 2 * q * (δ * G + T * ℓ) := by
    apply alg_totalZ q r δ ℓ ZU ZV h
    · change ZU + ZV = _; rw [ztot, ← sr]
    · have mh := massH; dsimp only [Γ, A] at mh; rw [← sr, cv, mform] at mh; exact mh
  have zU_nn j : 0 ≤ zU j := by
    change 0 ≤ shoreWeight x k side q v j; rw [cZ]; split
    · have := (vb j).2; grind only
    · exact Std.le_refl _
  have zV_nn j : 0 ≤ zV j := by
    change 0 ≤ shoreWeight x k (!side) q v j; rw [cZ]; split
    · have := (vb j).2; grind only
    · exact Std.le_refl _
  have ZU_nn : 0 ≤ ZU := mean_nonneg (fun i => Std.le_of_lt (s.pos i)) zU_nn
  have ZV_nn : 0 ≤ ZV := mean_nonneg (fun i => Std.le_of_lt (s.pos i)) zV_nn
  have row11 : 0 ≤ A * (q + (5 * q - 4) * r) - 2 * q * (δ * G + T * ℓ) := by
    rw [← totalZ]; exact OrderedRing.mul_nonneg (by grind only) (add_nn ZU_nn ZV_nn)
  -- Measured shore moment & Row 2 (`T - 3*s ≥ 0`)
  obtain ⟨moment, cU_nn, cV_nn⟩ := s.measuredShoreMoment k side v q qc (fun i => (vb i).2) old ep
  change mean μ (fun i => cU i + cV i) = q * x0 - f * x.s at moment
  change 0 ≤ mean μ cU at cU_nn
  change 0 ≤ mean μ cV at cV_nn
  have moment_nn : 0 ≤ q * x0 - f * x.s := by
    erw [← moment, mean_plus]; exact add_nn cU_nn cV_nn
  have row2 : 0 ≤ T - 3 * x.s := by
    have eq : q * x0 - f * x.s = x0 * (T - 3 * x.s) := by
      erw [scale, fform, ← sr]; exact alg_row2 q r δ
    erw [eq] at moment_nn
    exact cancel_pos x0p (by erw [Semiring.mul_zero]; exact moment_nn)
  have Tp : 0 < T := by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have q_gt_half : 1 / 2 < q := by dsimp only [T] at Tp; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have row1 : 0 ≤ 1 - 6 * x.s := by have cap : x.s ≤ 1/6 := s.charge.2.2; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- Strict `u = ℓ - g > 0`
  let EU := shoreExterior d x.m k.val side
  let EV := shoreExterior d x.m k.val (!side)
  let HU := shoreTop d x.D k.val side
  let HV := shoreTop d x.D k.val (!side)
  let IU := indic (fun i => x.m < d i ∧ d i < x.D ∧ k.val i = side)
  let IV := indic (fun i => x.m < d i ∧ d i < x.D ∧ k.val i = !side)
  have Lon (i : Fin s.size) (h : d i = x.m) : L i = 1 :=
    indic_pos (P := fun i => d i = x.m) (i := i) h
  have Loff (i : Fin s.size) (h : ¬(d i = x.m)) : L i = 0 :=
    indic_neg (P := fun i => d i = x.m) (i := i) h
  have EUon (i : Fin s.size) (h : x.m < d i ∧ k.val i = side) : EU i = 1 :=
    indic_pos (P := fun i => x.m < d i ∧ k.val i = side) (i := i) h
  have EUoff (i : Fin s.size) (h : ¬(x.m < d i ∧ k.val i = side)) : EU i = 0 :=
    indic_neg (P := fun i => x.m < d i ∧ k.val i = side) (i := i) h
  have EVon (i : Fin s.size) (h : x.m < d i ∧ k.val i = !side) : EV i = 1 :=
    indic_pos (P := fun i => x.m < d i ∧ k.val i = !side) (i := i) h
  have EVoff (i : Fin s.size) (h : ¬(x.m < d i ∧ k.val i = !side)) : EV i = 0 :=
    indic_neg (P := fun i => x.m < d i ∧ k.val i = !side) (i := i) h
  have HUon (i : Fin s.size) (h : d i = x.D ∧ k.val i = side) : HU i = 1 :=
    indic_pos (P := fun i => d i = x.D ∧ k.val i = side) (i := i) h
  have HUoff (i : Fin s.size) (h : ¬(d i = x.D ∧ k.val i = side)) : HU i = 0 :=
    indic_neg (P := fun i => d i = x.D ∧ k.val i = side) (i := i) h
  have HVon (i : Fin s.size) (h : d i = x.D ∧ k.val i = !side) : HV i = 1 :=
    indic_pos (P := fun i => d i = x.D ∧ k.val i = !side) (i := i) h
  have HVoff (i : Fin s.size) (h : ¬(d i = x.D ∧ k.val i = !side)) : HV i = 0 :=
    indic_neg (P := fun i => d i = x.D ∧ k.val i = !side) (i := i) h
  have IUon (i : Fin s.size) (h : x.m < d i ∧ d i < x.D ∧ k.val i = side) : IU i = 1 :=
    indic_pos (P := fun i => x.m < d i ∧ d i < x.D ∧ k.val i = side) (i := i) h
  have IUoff (i : Fin s.size) (h : ¬(x.m < d i ∧ d i < x.D ∧ k.val i = side)) : IU i = 0 :=
    indic_neg (P := fun i => x.m < d i ∧ d i < x.D ∧ k.val i = side) (i := i) h
  have IVon (i : Fin s.size) (h : x.m < d i ∧ d i < x.D ∧ k.val i = !side) : IV i = 1 :=
    indic_pos (P := fun i => x.m < d i ∧ d i < x.D ∧ k.val i = !side) (i := i) h
  have IVoff (i : Fin s.size) (h : ¬(x.m < d i ∧ d i < x.D ∧ k.val i = !side)) : IV i = 0 :=
    indic_neg (P := fun i => x.m < d i ∧ d i < x.D ∧ k.val i = !side) (i := i) h
  have topPart (j : Fin s.size) : HU j + HV j = H j := bool_flag_split Hset k.val side j
  have extPart (i : Fin s.size) : L i + EU i + EV i = 1 := by
    have e : EU i + EV i = indic (fun j => x.m < d j) i := bool_flag_split _ k.val side i
    erw [Semiring.add_assoc,e]
    by_cases bot : d i = x.m
    · have n : ¬ x.m < d i := by erw [bot]; exact Std.lt_irrefl
      simp [L,Lset,indic,bot] <;> grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    · have lt := Std.lt_of_le_of_ne (lo i) (Ne.symm bot)
      simp [L,Lset,indic,bot,lt] <;> grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have extSum : ℓ + mean μ EU + mean μ EV = 1 := by
    have e := congrArg (mean μ) (funext extPart)
    erw [mean_plus, mean_plus, sum_one_mean s.best.1.1.2] at e; exact e
  have satV : ℓ + mean μ EV = x.D := by
    have e := satEq
    erw [mean_plus] at e
    change ℓ + mean μ (shoreExterior d x.m k.val (!side)) = _
    erw [notSide]; exact e
  have unsatU : x.D < ℓ + mean μ EU := by
    have e := satGt; erw [mean_plus] at e; simpa only [Bool.not_not] using e
  have u_pos : 0 < u := by dsimp only [u, g, x0]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have ℓ_box : Closed 0 ℓ 1 := by
    constructor
    · exact mean_nonneg (fun i => Std.le_of_lt (s.pos i)) (fun i => by unfold L indic; split <;> grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)
    · have le := weighted_le (fun i => Std.le_of_lt (s.pos i)) (f := L) (g := fun _ => (1 : R))
        (fun i => by unfold L indic; split <;> grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)
      rwa [sum_one_mean s.best.1.1.2] at le
  have ℓ_pos : 0 < ℓ := by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- Row 9
  have row9 : 0 ≤ A * (1 + r) - 2 * (δ * G + ℓ) - 8 * A * (x.s - q * ℓ) := by
    have mh := massH; dsimp only [Γ, A] at mh; erw [← sr, cv, mform] at mh
    erw [← sr]
    have id := alg_row9 q r δ ℓ h mh
    dsimp only [A, G]; erw [id]
    have mb := midBill; erw [← sr] at mb
    exact OrderedRing.mul_nonneg (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only) (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)
  -- Shore-level structure on `V`
  have forbidden {i j} (di : d i = x.D) (high : x.m < d j) (same : k.val i = k.val j) : V i j = 0 := by
    apply Std.le_antisymm _ (boxV i j).1; apply Std.not_lt.mp; intro pos
    rcases cutV i j pos with small | diff
    · grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    · exact diff same
  have hasTop (t : Bool) : ∃ a, d a = x.D ∧ k.val a = t := by
    obtain ⟨a, c, da, dc, opp⟩ := tops
    by_cases ha : k.val a = t
    · exact ⟨a, da, ha⟩
    · refine ⟨c, dc, ?_⟩
      have h1 : k.val c = !k.val a := bool_other (Ne.symm opp)
      have h2 : k.val a = !t := bool_other ha
      erw [h1, h2, Bool.not_not]
  have full_HU {a} (da : d a = x.D) (ka : k.val a = side) : ∀ j, V a j = L j + EV j := by
    have dom j : V a j ≤ L j + EV j := by
      by_cases bot : d j = x.m
      · erw [Lon j bot, EVoff j (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(x.m < d j ∧ k.val j = !side))]
        have := (boxV a j).2; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · have lt := Std.lt_of_le_of_ne (lo j) (Ne.symm bot)
        by_cases ks : k.val j = !side
        · erw [Loff j bot, EVon j ⟨lt, ks⟩]; have := (boxV a j).2; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        · have same : k.val a = k.val j := by erw [ka, bool_other ks, Bool.not_not]
          erw [forbidden da lt same, Loff j bot, EVoff j (fun z => ks z.2)]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have eqm : mean μ (V a) = mean μ (fun j => L j + EV j) := by
      change degree μ V a = _; erw [deg, da, mean_plus, satV]
    exact pointwise_eq s.pos dom eqm
  have price_HV {a} (da : d a = x.D) (ka : k.val a = !side) : v a = A := by
    apply Std.le_antisymm (cheap a da)
    apply Std.not_lt.mp; intro lt
    have ge j : L j + EU j ≤ V a j := by
      by_cases bot : d j = x.m
      · have full : V a j = 1 := by
          apply Std.le_antisymm (boxV a j).2; apply Std.not_lt.mp; intro nf
          have p := sg.nonfull a j ((allowed_cut_local boxV cutV a j).2 (.inl (by erw [da, bot]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only))) nf
          erw [qc j bot] at p; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        erw [Lon j bot, EUoff j (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(x.m < d j ∧ k.val j = side)), full]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · have gt := Std.lt_of_le_of_ne (lo j) (Ne.symm bot)
        by_cases ks : k.val j = side
        · have diff : k.val a ≠ k.val j := by erw [ka, ks]; cases side <;> decide
          have full : V a j = 1 := by
            apply Std.le_antisymm (boxV a j).2; apply Std.not_lt.mp; intro nf
            have p := sg.nonfull a j ((allowed_cut_local boxV cutV a j).2 (.inr diff)) nf
            have ub := (vb j).2; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
          erw [Loff j bot, EUon j ⟨gt, ks⟩, full]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        · erw [Loff j bot, EUoff j (fun z => ks z.2)]; have := (boxV a j).1; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have mge := weighted_le (fun j => Std.le_of_lt (s.pos j)) ge
    change mean μ (fun j => L j + EU j) ≤ degree μ V a at mge
    erw [mean_plus, deg, da] at mge; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have bot_HV_edge {a} (da : d a = x.D) (ka : k.val a = !side) : g ≤ ℓ * V b a := by
    have le j : V a j ≤ V b a * L j + EU j := by
      by_cases bot : d j = x.m
      · have row := congrFun (twinKernel_row (L := Lset) (μ := μ) (W := s.kernel) lb bot) a
        have eqV : V a j = V b a := (symV a j).trans row.symm
        erw [Lon j bot, EUoff j (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(x.m < d j ∧ k.val j = side)), eqV]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · have gt := Std.lt_of_le_of_ne (lo j) (Ne.symm bot)
        by_cases ks : k.val j = side
        · erw [Loff j bot, EUon j ⟨gt, ks⟩]; have := (boxV a j).2; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        · have same : k.val a = k.val j := by erw [ka, bool_other ks]
          erw [forbidden da gt same, Loff j bot, EUoff j (fun z => ks z.2)]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have mle := weighted_le (fun j => Std.le_of_lt (s.pos j)) le
    change degree μ V a ≤ _ at mle
    erw [deg, da, mean_plus, mean_scale] at mle
    have eU : mean μ EU = 1 - x.D := by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    erw [eU] at mle; dsimp only [g, x0, ℓ]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- Row deficit `Cdef = q - v`
  let Cdef := fun i => q - v i
  have Cdef_nn i : 0 ≤ Cdef i := by have := (vb i).2; dsimp only [Cdef]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have rowC i : mean μ (fun j => V i j * Cdef j) = x.c - A * d i := by
    have e j : V i j * Cdef j = (-A) * V i j + 1 * (V i j * (1 - v j)) := by dsimp only [Cdef, A]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    erw [funext e, lin_mean]
    have rr := mv.rows i; erw [halfV] at rr
    change (-A) * degree μ V i + 1 * rowCost μ V v i = _
    erw [deg, rr]; change (-A) * d i + 1 * x.c = _; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have extSplit (t : Bool) i :
      shoreExterior d x.m k.val t i =
        shoreTop d x.D k.val t i + indic (fun j => x.m < d j ∧ d j < x.D ∧ k.val j = t) i := by
    unfold shoreExterior shoreTop indic
    by_cases h1 : x.m < d i ∧ k.val i = t
    · by_cases top : d i = x.D
      · erw [pick_on h1, pick_on ⟨top, h1.2⟩,
          pick_off (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(x.m < d i ∧ d i < x.D ∧ k.val i = t))]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · have lt : d i < x.D := Std.lt_of_le_of_ne (hi i) top
        erw [pick_on h1, pick_off (fun z => top z.1), pick_on ⟨h1.1, lt, h1.2⟩]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    · erw [pick_off h1, pick_off (fun z => h1 ⟨by erw [z.1]; exact md, z.2⟩),
        pick_off (fun z => h1 ⟨z.1, z.2.2⟩)]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have half_c_eq : x.c - A * x.D = (q - 3 * x.s) / 2 := by
    erw [cv, Dform, ← sr]; exact alg_half_c q r δ
  have mean_EV_C : mean μ (fun j => EV j * Cdef j) = (q - 3 * x.s) / 2 := by
    obtain ⟨hU, dhU, khU⟩ := hasTop side
    have e j : V hU j * Cdef j = EV j * Cdef j := by
      erw [full_HU dhU khU j]
      by_cases bot : d j = x.m
      · simp only [Cdef, qc j bot]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · erw [Loff j bot]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have rc := rowC hU; erw [funext e, dhU, half_c_eq] at rc; exact rc
  have mean_EU_C : mean μ (fun j => EU j * Cdef j) = (q - 3 * x.s) / 2 := by
    have pt j : EU j * Cdef j + EV j * Cdef j = Cdef j := by
      have p := extPart j
      by_cases bot : d j = x.m
      · simp only [Cdef, qc j bot]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · rw [Loff j bot,AddCommMonoid.zero_add] at p
        rw [←Semiring.right_distrib,p,Semiring.one_mul]
    have s1 := congrArg (mean μ) (funext pt)
    erw [mean_plus, mean_EV_C] at s1
    change mean μ (fun j => EU j * Cdef j) + (q - 3 * x.s) / 2 = mean μ (fun j => q - v j) at s1
    rw [qmin] at s1; exact split_half s1
  have mean_EV_v : mean μ (fun j => EV j * v j) = x.D - x.c - q * ℓ := by
    obtain ⟨hU, dhU, khU⟩ := hasTop side
    have rc := mv.rows hU; erw [halfV] at rc
    have e j : V hU j * (1 - v j) = (L j + EV j) - (q * L j + EV j * v j) := by
      erw [full_HU dhU khU j]
      by_cases bot : d j = x.m
      · erw [qc j bot]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · erw [Loff j bot]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    change mean μ (fun j => V hU j * (1 - v j)) = x.c at rc
    erw [funext e, mean_sub, mean_plus, mean_plus, mean_scale, satV] at rc; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have paid_HV_v : mean μ (fun j => v j * HV j) = x.s + q * ℓ - (x.D - x.c - x.s) := by
    have e := sv
    change mean μ (fun i => v i * shoreTop d x.D k.val satSide i) +
      mean μ (fun i => v i * shoreExterior d x.m k.val satSide i) = 2 * x.s at e
    erw [← notSide] at e
    have comm : mean μ (fun i => v i * EV i) = mean μ (fun j => EV j * v j) :=
      congrArg (mean μ) (funext fun _ => by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)
    change mean μ (fun i => v i * HV i) + mean μ (fun i => v i * EV i) = 2 * x.s at e
    erw [comm, mean_EV_v] at e; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have paid_HU_v : mean μ (fun j => v j * HU j) = x.D - x.c - x.s := by
    have pt j : v j * HU j + v j * HV j = v j * H j := by
      have pp := topPart j
      erw [← Semiring.left_distrib, pp]
    have e := congrArg (mean μ) (funext pt)
    erw [mean_plus, paid_HV_v, payH] at e; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- Row 7 and Row 5
  have row7 : 0 ≤ 2 * ℓ * (x.s - f - q * g) - g * (x.s - 2 * q * x0) := by
    have le j : ℓ * (v j * HU j) + g * (v j * HV j) ≤ ℓ * (V b j * v j) := by
      by_cases top : d j = x.D
      · by_cases ks : k.val j = side
        · have e1 : HU j = 1 := pick_on ⟨top, ks⟩
          have e2 : HV j = 0 := HVoff j (fun z => by erw [ks] at z; cases side <;> simp at z)
          have edge : V b j = 1 := by
            have := (symV b j).trans (full_HU top ks b)
            erw [Lon b lb, EVoff b (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(x.m < d b ∧ k.val b = !side))] at this
            grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
          erw [e1, e2, edge]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        · have kns : k.val j = !side := bool_other ks
          have e1 : HU j = 0 := pick_off (fun z => ks z.2)
          have e2 : HV j = 1 := pick_on ⟨top, kns⟩
          have hmul := OrderedRing.mul_le_mul_of_nonneg_right (bot_HV_edge top kns) (vb j).1
          erw [e1, e2]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · erw [HUoff j (fun z => top z.1), HVoff j (fun z => top z.1)]
        have := OrderedRing.mul_nonneg (Std.le_of_lt ℓ_pos)
          (OrderedRing.mul_nonneg (boxV b j).1 (vb j).1)
        grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have mle := weighted_le (fun j => Std.le_of_lt (s.pos j)) le
    erw [mean_plus, mean_scale, mean_scale, mean_scale, paid_HU_v, paid_HV_v] at mle
    have rowb : mean μ (fun j => V b j * v j) = x.m - x.c := by
      have rc := mv.rows b; erw [halfV] at rc
      have e j : V b j * (1 - v j) = V b j - V b j * v j := by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      change mean μ (fun j => V b j * (1 - v j)) = x.c at rc
      erw [funext e, mean_sub] at rc
      change degree μ V b - mean μ (fun j => V b j * v j) = _ at rc
      erw [deg, lb] at rc; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    erw [rowb] at mle
    have id := alg_row7 q r δ ℓ
    have eq7 : 2 * ℓ * (x.s - f - q * g) - g * (x.s - 2 * q * x0) =
        2 * (ℓ * (x.m - x.c) - (ℓ * (x.D - x.c - x.s) + g * (x.s + q * ℓ - (x.D - x.c - x.s)))) := by
      dsimp only [f, g, x0]; erw [← sr, Dform, mform, cv]; exact id
    erw [eq7]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have row5_pos : 0 < x.s - f - q * g := by
    have id : 2 * ℓ * (x.s - f - q * g) - g * (x.s - 2 * q * x0) =
        (2 * ℓ - g) * (x.s - f - q * g) - g * f := by
      have : 2 * q * x0 = q * g := by dsimp only [g]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      erw [this]; exact alg_row5 q x.s f g ℓ
    erw [id] at row7
    have fg_pos : 0 < g * f := OrderedRing.mul_pos gp fp
    have c_pos : 0 < 2 * ℓ - g := by dsimp only [u] at u_pos; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    apply Std.not_le.mp; intro le
    have := OrderedRing.mul_nonneg (Std.le_of_lt c_pos) (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : 0 ≤ -(x.s - f - q * g))
    grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- Row 8
  have row8 : 0 ≤ 2 * T * (x0 - ℓ) + A * (3 * r - 1) := by
    have eV_id i : IV i * (v i - A) = EV i * (v i - A) := by
      have sp' := extSplit (!side) i
      change EV i = HV i + IV i at sp'; erw [sp']
      by_cases h1 : d i = x.D ∧ k.val i = !side
      · erw [price_HV h1.1 h1.2]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · erw [HVoff i h1]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have eV_nn : 0 ≤ mean μ (fun i => IV i * (v i - A)) :=
      mean_nonneg (fun i => Std.le_of_lt (s.pos i)) (fun i => by
        unfold IV indic; split
        · rename_i h1; have fl := floor i (Std.ne_of_lt h1.2.1); grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        · grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)
    have eV_val : mean μ (fun i => EV i * (v i - A)) = x.D - x.c - q * ℓ - A * (x.D - ℓ) := by
      have pt i : EV i * (v i - A) = EV i * v i - A * EV i := by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      rw [funext pt,mean_sub,mean_scale,mean_EV_v,leftover satV]
    erw [funext eV_id, eV_val] at eV_nn
    have eq8 : 2 * T * (x0 - ℓ) + A * (3 * r - 1) = 2 * (x.D - x.c - q * ℓ - A * (x.D - ℓ)) := by
      erw [scale, Dform, cv]; exact alg_row8 q r δ ℓ
    erw [eq8]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- Row 6 (delegated to clean helper `bilinear_row6`)
  have row6 : 0 ≤ A * (3 * r * r + T * r - q) + 2 * T * δ * r * G := by
    have bil := bilinear_row6 (μ := μ) (d := d) (v := v) (V := V) (k := k.val) (side := side) (β := β) (s := x.s) (m := x.m)
      (D := x.D) (q := q) (ℓ := ℓ) (h := h)
      s.pos s.best.1.1.2 s.half boxV symV deg md lo hi qc floor
      (fun i di ki => price_HV di ki) (fun i j di hj same => forbidden di hj same)
      sg.occupied (fun i => by have := mv.rows i; rwa [halfV] at this)
      old.total old.paid payH massH rfl
    have id := alg_row6 q r δ
    have eq6 : δ * (A * (3 * r * r + T * r - q) + 2 * T * δ * r * G) =
        (q * β * x.s - (1 / 2 - β * x.s) * (3 * x.s) - (1 - q) * (q / 2 - (1 / 2 - β * x.s))) +
          2 * (q * x.D - (1 / 2 - β * x.s)) * ((1 / 2 - β * x.s) - q * x.m) := by
      have bh : β = 3 / 2 - δ := by dsimp only [δ]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      erw [← sr, Dform, mform, bh]; exact id
    exact cancel_pos dp (by erw [Semiring.mul_zero, eq6]; exact bil)
  -- Ordinary bottom entry budget
  have hU_id : T * mean μ HU + Γ + ZU = (q - 3 * x.s) / 2 := by
    have pt j : EU j * Cdef j = T * HU j + (A * HU j - v j * HU j) + zU j := by
      have sp' := extSplit side j; change EU j = HU j + IU j at sp'; erw [sp']
      by_cases h1 : d j = x.D ∧ k.val j = side
      · have eZ : zU j = 0 := by
          change shoreWeight x k side q v j = 0; erw [cZ]
          exact pick_off (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(k.val j = side ∧ x.m < d j ∧ d j < x.D))
        erw [HUon j h1, IUoff j (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(x.m < d j ∧ d j < x.D ∧ k.val j = side)), eZ]
        dsimp only [Cdef, T, A]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · have eIZ : IU j * Cdef j = zU j := by
          change IU j * (q - v j) = shoreWeight x k side q v j; erw [cZ]; unfold IU indic
          by_cases m1 : x.m < d j ∧ d j < x.D ∧ k.val j = side
          · erw [pick_on m1, pick_on ⟨m1.2.2, m1.1, m1.2.1⟩]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
          · erw [pick_off m1, pick_off (fun z => m1 ⟨z.2.1, z.2.2, z.1⟩)]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        erw [HUoff j h1]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have e := congrArg (mean μ) (funext pt)
    erw [mean_EU_C, mean_plus, mean_plus, mean_scale, mean_sub, mean_scale] at e
    have gam_HU : A * mean μ HU - mean μ (fun j => v j * HU j) = Γ := by
      have hh : mean μ HU + mean μ HV = h := by
        have p := topPart
        erw [← mean_plus, funext p]
      have vHV : mean μ (fun j => v j * HV j) = A * mean μ HV := by
        have p j : v j * HV j = A * HV j := by
          unfold HV shoreTop indic
          by_cases h1 : d j = x.D ∧ k.val j = !side
          · erw [pick_on h1, price_HV h1.1 h1.2]
          · erw [pick_off h1]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        erw [funext p, mean_scale]
      have v_tot : mean μ (fun j => v j * HU j) + mean μ (fun j => v j * HV j) = x.s + q * ℓ := by
        erw [paid_HU_v, paid_HV_v]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      exact single_gap hh vHV v_tot massH
    grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have hV_id : T * mean μ HV + ZV = (q - 3 * x.s) / 2 := by
    have pt j : EV j * Cdef j = T * HV j + zV j := by
      have sp' := extSplit (!side) j; change EV j = HV j + IV j at sp'; erw [sp']
      by_cases h1 : d j = x.D ∧ k.val j = !side
      · have eZ : zV j = 0 := by
          change shoreWeight x k (!side) q v j = 0; erw [cZ]
          exact pick_off (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(k.val j = !side ∧ x.m < d j ∧ d j < x.D))
        erw [HVon j h1, IVoff j (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(x.m < d j ∧ d j < x.D ∧ k.val j = !side)), eZ]
        dsimp only [Cdef, T, A]; erw [price_HV h1.1 h1.2]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · have eIZ : IV j * Cdef j = zV j := by
          change IV j * (q - v j) = shoreWeight x k (!side) q v j; erw [cZ]; unfold IV indic
          by_cases m1 : x.m < d j ∧ d j < x.D ∧ k.val j = !side
          · erw [pick_on m1, pick_on ⟨m1.2.2, m1.1, m1.2.1⟩]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
          · erw [pick_off m1, pick_off (fun z => m1 ⟨z.2.1, z.2.2, z.1⟩)]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        erw [HVoff j h1]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have e := congrArg (mean μ) (funext pt)
    erw [mean_EV_C, mean_plus, mean_scale] at e; exact e.symm
  have botBudget : ℓ * mean μ HU + g * mean μ HV ≤ x.m * ℓ := by
    have le j : ℓ * HU j + g * HV j ≤ ℓ * V b j := by
      by_cases top : d j = x.D
      · by_cases ks : k.val j = side
        · have edge : V b j = 1 := by
            have := (symV b j).trans (full_HU top ks b)
            erw [Lon b lb, EVoff b (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : ¬(x.m < d b ∧ k.val b = !side))] at this
            grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
          erw [HUon j ⟨top, ks⟩, HVoff j (fun z => by erw [ks] at z; cases side <;> simp at z), edge]
          grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        · have kns : k.val j = !side := bool_other ks
          have edge := bot_HV_edge top kns
          erw [HUoff j (fun z => ks z.2), HVon j ⟨top, kns⟩]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · erw [HUoff j (fun z => top z.1), HVoff j (fun z => top z.1)]
        have := OrderedRing.mul_nonneg (Std.le_of_lt ℓ_pos) (boxV b j).1; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have mle := weighted_le (fun j => Std.le_of_lt (s.pos j)) le
    erw [mean_plus, mean_scale, mean_scale, mean_scale] at mle
    change ℓ * mean μ HU + g * mean μ HV ≤ ℓ * degree μ V b at mle
    erw [deg, lb] at mle; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have budget_B : x0 * (q - 3 * x.s) - A * f * ℓ - g * (ZU + ZV) ≤ u * ZU := by
    have sc := OrderedRing.mul_le_mul_of_nonneg_left botBudget (Std.le_of_lt Tp)
    have hU' := hU_id; dsimp only [T, Γ] at hU'; erw [← sr, cv, mform] at hU'
    have hV' := hV_id; dsimp only [T] at hV'; erw [← sr] at hV'
    have id := alg_budget_B q r δ ℓ ZU ZV (mean μ HU) (mean μ HV) hU' hV'
    have eqB : x0 * (q - 3 * x.s) - A * f * ℓ - g * (ZU + ZV) - u * ZU =
        ℓ * (T * mean μ HU) + g * (T * mean μ HV) - T * (x.m * ℓ) := by
      dsimp only [u, g, T, A]; erw [scale, fform, ← sr, mform]; exact id
    grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have budget_J : x0 * (q - 3 * x.s) - A * f * g - ℓ * (ZU + ZV) ≤ u * (A * f - ZV) := by
    dsimp only [u] at budget_B ⊢; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- 2951 §1 row subtraction for ANY `z ∈ I_t`
  have row_sub_I (t : Bool) {z} (hz1 : x.m < d z) (hz2 : d z < x.D) (kzt : k.val z = t) :
      A * (x.D - d z) ≤ mean μ (fun j => V z j * (shoreWeight x k t q v j)) := by
    have eC : mean μ (fun j => shoreExterior d x.m k.val (!t) j * Cdef j) = x.c - A * x.D := by
      erw [half_c_eq]
      by_cases hs : (!t) = side
      · erw [hs]; exact mean_EU_C
      · erw [bool_other hs]; exact mean_EV_C
    have split j : V z j * Cdef j ≤
        shoreExterior d x.m k.val (!t) j * Cdef j + V z j * shoreWeight x k t q v j := by
      by_cases bot : d j = x.m
      · have z0 : shoreWeight x k t q v j = 0 := by
          rw [cZ]; exact pick_off (fun h => (Std.ne_of_lt h.2.1) bot.symm)
        rw [z0]; simp only [Cdef, qc j bot]; grind only
      · have gt := Std.lt_of_le_of_ne (lo j) (Ne.symm bot)
        by_cases kj : k.val j = t
        · by_cases top : d j = x.D
          · have vz : V z j = 0 := (symV z j).trans (forbidden top hz1 (kj.trans kzt.symm))
            erw [vz, Semiring.zero_mul, Semiring.zero_mul, AddCommMonoid.add_zero]
            exact OrderedRing.mul_nonneg (by unfold shoreExterior indic; split <;> grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only) (Cdef_nn j)
          · have lt : d j < x.D := Std.lt_of_le_of_ne (hi j) top
            have ew : shoreWeight x k t q v j = Cdef j := by erw [cZ]; exact pick_on ⟨kj, gt, lt⟩
            erw [ew]
            have nn : 0 ≤ shoreExterior d x.m k.val (!t) j * Cdef j := OrderedRing.mul_nonneg (by unfold shoreExterior indic; split <;> grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only) (Cdef_nn j)
            grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
        · have knt : k.val j = !t := bool_other kj
          have eE : shoreExterior d x.m k.val (!t) j = 1 := pick_on ⟨gt, knt⟩
          have eW : shoreWeight x k t q v j = 0 := by erw [cZ]; exact pick_off (fun z => kj z.1)
          erw [eE, eW, Semiring.one_mul, Semiring.mul_zero, AddCommMonoid.add_zero]
          have := OrderedRing.mul_le_mul_of_nonneg_right (boxV z j).2 (Cdef_nn j); grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have mle := weighted_le (fun j => Std.le_of_lt (s.pos j)) split
    erw [rowC z, mean_plus, eC] at mle; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- `I_U ≠ ∅`
  have IU_nonempty : ∃ z, x.m < d z ∧ d z < x.D ∧ k.val z = side := by
    apply byContradiction; intro empty
    have zero_ZU : ZU = 0 := by
      have pt j : zU j = 0 := by
        change shoreWeight x k side q v j = 0; erw [cZ]
        exact pick_off (fun z => empty ⟨j, z.2.1, z.2.2, z.1⟩)
      erw [show ZU = mean μ zU from rfl, funext pt, mean_zero]
    have hU_eq : mean μ HU = 1 - x.D := by
      have pt j : HU j = EU j := by
        have sp' := extSplit side j; change EU j = HU j + IU j at sp'; erw [sp']
        erw [IUoff j (fun z => empty ⟨j, z⟩)]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      erw [funext pt]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    erw [hU_eq, zero_ZU] at hU_id
    have id := alg_IU_empty q r δ
    have eq0 : T * (1 - x.D) + Γ - (q - 3 * x.s) / 2 = δ * (r * (2 - q) + q) := by
      dsimp only [T, Γ]; erw [← sr, Dform, mform, cv]; exact id
    have pos_lhs : 0 < δ * (r * (2 - q) + q) :=
      OrderedRing.mul_pos dp (add_ps (OrderedRing.mul_pos rp (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)) qp)
    grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- `σ ≤ D - d z ≤ f - σ` on `I_U`
  have IU_upper {z} (hz1 : x.m < d z) (hz2 : d z < x.D) (kzs : k.val z = side) :
      x.D - d z ≤ f - σ := by
    have le j : V z j * (1 - v j) ≤ q * V z j := by
      by_cases e : 0 < V z j
      · have ge : A ≤ v j := by
          by_cases top : d j = x.D
          · by_cases kj : k.val j = side
            · have zero := (symV z j).trans (forbidden top hz1 (kj.trans kzs.symm)); grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
            · erw [price_HV top (bool_other kj)]; exact Std.le_refl _
          · exact floor j top
        have h := OrderedRing.mul_le_mul_of_nonneg_left (show 1 - v j ≤ q by dsimp only [A] at ge; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)
          (Std.le_of_lt e)
        grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · have zero : V z j = 0 := Std.le_antisymm (Std.not_lt.mp e) (boxV z j).1
        erw [zero]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have mle := weighted_le (fun j => Std.le_of_lt (s.pos j)) le
    erw [mean_scale] at mle
    have rr := mv.rows z; erw [halfV] at rr
    change rowCost μ V v z ≤ q * degree μ V z at mle
    erw [rr, deg] at mle
    change x.c ≤ q * d z at mle
    have qσ : q * σ = Γ := (CommSemiring.mul_comm q σ).trans (Field.div_mul_cancel (Ne.symm (Std.ne_of_lt qp)))
    apply cancel_pos qp
    dsimp only [f, Γ] at qσ ⊢; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  have IU_lower {z} (hz1 : x.m < d z) (hz2 : d z < x.D) (kzs : k.val z = side) :
      σ ≤ x.D - d z := by
    have pos_rhs : 0 < mean μ (fun j => V z j * zU j) :=
      Std.lt_of_lt_of_le (OrderedRing.mul_pos ap (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)) (row_sub_I side hz1 hz2 kzs)
    obtain ⟨w', hw'⟩ := exists_pos_of_mean_pos s.pos
      (fun j => OrderedRing.mul_nonneg (boxV z j).1 (zU_nn j)) pos_rhs
    have eV : 0 < V z w' := by
      apply Std.not_le.mp; intro le
      have z0 : V z w' = 0 := Std.le_antisymm le (boxV z w').1
      erw [z0, Semiring.zero_mul] at hw'; exact Std.lt_irrefl hw'
    have memW : k.val w' = side ∧ x.m < d w' ∧ d w' < x.D := by
      apply byContradiction; intro no
      have z0 : zU w' = 0 := by change shoreWeight x k side q v w' = 0; erw [cZ]; exact pick_off no
      erw [z0, Semiring.mul_zero] at hw'; exact Std.lt_irrefl hw'
    have sum_le : d z + d w' ≤ x.m + x.D := by
      rcases cutV z w' eV with h | diff
      · exact h
      · exact (diff (kzs.trans memW.1.symm)).elim
    have upW := IU_upper memW.2.1 memW.2.2 memW.1
    dsimp only [f] at upW; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- Row 4 (`q*f - 2*Γ ≥ 0`)
  have row4 : 0 ≤ q * f - Cval := by
    obtain ⟨z, hz1, hz2, kzs⟩ := IU_nonempty
    have hlo := IU_lower hz1 hz2 kzs
    have hhi := IU_upper hz1 hz2 kzs
    have qσ : q * σ = Γ := (CommSemiring.mul_comm q σ).trans (Field.div_mul_cancel (Ne.symm (Std.ne_of_lt qp)))
    have h2 : 0 ≤ q * (f - 2 * σ) := OrderedRing.mul_nonneg (Std.le_of_lt qp) (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only)
    erw [← gamEq]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
  -- Reflected `cU` bound
  have cU_bound : σ * (ZU + A * (f - 2 * σ)) ≤ mean μ cU ∨ f * ZU / 2 ≤ mean μ cU :=
    cU_reflected_bound (V := V) (k := k.val) (side := side) s.pos boxV ap cutV zU_nn
      (fun j no => by change shoreWeight x k side q v j = 0; erw [cZ]; exact pick_off no)
      IU_nonempty (fun _ h1 h2 h3 => IU_lower h1 h2 h3) (fun _ h1 h2 h3 => row_sub_I side h1 h2 h3)
  -- `I_V ≠ ∅`
  have IV_nonempty : ∃ z, x.m < d z ∧ d z < x.D ∧ k.val z = !side := by
    apply byContradiction; intro empty
    have zero_ZV : ZV = 0 := by
      have pt j : zV j = 0 := by
        change shoreWeight x k (!side) q v j = 0; erw [cZ]
        exact pick_off (fun z => empty ⟨j, z.2.1, z.2.2, z.1⟩)
      erw [show ZV = mean μ zV from rfl, funext pt, mean_zero]
    have hV_eq : mean μ HV = x.D - ℓ := by
      have pt j : HV j = EV j := by
        have sp' := extSplit (!side) j; change EV j = HV j + IV j at sp'; erw [sp']
        erw [IVoff j (fun z => empty ⟨j, z⟩)]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      erw [funext pt]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have vHV : A * mean μ HV = x.s + q * ℓ - (x.D - x.c - x.s) := by
      have pt j : v j * HV j = A * HV j := by
        unfold HV shoreTop indic
        by_cases h1 : d j = x.D ∧ k.val j = !side
        · erw [pick_on h1, price_HV h1.1 h1.2]
        · erw [pick_off h1]; grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      erw [← mean_scale, ← funext pt]; exact paid_HV_v
    erw [hV_eq, zero_ZV] at hV_id
    erw [hV_eq] at vHV
    have eq1 : 2 * ℓ = 2 * δ * r + (1 - q) * (1 - r) := by
      dsimp only [A] at vHV; erw [Dform, ← sr, cv] at vHV; exact alg_IV_eq1 q r δ ℓ vHV
    have eq2 : (2 * q - 1) * (1 / 2 + δ * r - ℓ) = (q - 3 * ((1 - q) * r)) / 2 := by
      dsimp only [T] at hV_id; rw [Dform,←sr,AddCommMonoid.add_zero] at hV_id; exact hV_id
    have eqR : r * (q + 1) = q := by
      have fac := alg_IV_fac q r δ ℓ eq1 eq2
      apply Std.le_antisymm
      · apply Std.not_lt.mp; intro gt
        have := OrderedRing.mul_pos ap (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : 0 < r * (q + 1) - q); grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
      · apply Std.not_lt.mp; intro lt
        have := OrderedRing.mul_pos ap (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only : 0 < q - r * (q + 1)); grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only
    have eqL := alg_IV_eqL q r δ ℓ eq1 eqR
    exact empty_IV_contradiction qp d_box.1 eqR eqL (by have r9' := row9; erw [← sr] at r9'; exact r9')
  -- Reflected `cV` bound
  have cV_bound : f * (A * f - ZV) / 2 ≤ mean μ cV :=
    cV_reflected_bound (V := V) (k := k.val) (side := side) s.pos boxV ap hi cutV zV_nn
      (fun j no => by change shoreWeight x k (!side) q v j = 0; erw [cZ]; exact pick_off no)
      IV_nonempty (fun _ h1 h2 h3 => row_sub_I (!side) h1 h2 h3)
  -- Box bounds for `Shore.Necessary q r δ ℓ`
  have q_lo : 6805 / 10000 ≤ q := by
    apply box_q_lo (r := r) q_gt_half q1 d_box.1 d_box.2
    · have h := row2; rw [←sr] at h; simpa only [T,A,Semiring.mul_assoc] using h
    · erw [← fform]; exact row4
  have q_hi : q ≤ 7696 / 10000 := by
    apply box_q_hi (r := r) q1 rp d_box.1 d_box.2 c3_pos
    · have h := row5_pos; dsimp only [g] at h; erw [← sr, fform, scale] at h; simpa only [A,Semiring.mul_assoc] using h
  have r_box : Closed (1 / 3) r (3 / 4) := by
    apply box_r_bounds (r := r) q_lo q_hi d_box.1 d_box.2
    · have h := row1; rw [←sr] at h; simpa only [A,Semiring.mul_assoc] using h
    · erw [← fform]; exact row4
  have nec : Shore.Necessary q r δ ℓ := by
    refine ⟨⟨q_lo, q_hi⟩, r_box, d_box, ℓ_box, ?_⟩
    intro z hz
    simp only [Shore.commonRows, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · erw [sr]; exact row1
    · erw [sr]; exact row2
    · exact Std.le_of_lt c3_pos
    · erw [← fform]; exact row4
    · erw [sr, ← fform, ← scale]; exact Std.le_of_lt row5_pos
    · exact row6
    · erw [sr, ← fform, ← scale]; exact row7
    · erw [← scale]; exact row8
    · erw [sr]; exact row9
    · erw [← scale]; exact Std.le_of_lt u_pos
    · exact row11
  refine ⟨r,v,side,?_⟩
  dsimp only
  change (∀ i, _ → 0 ≤ v i ∧ v i ≤ 1-A) ∧ _
  erw [aq]
  exact ⟨fun i _ => vb i,trivial,trivial,trivial,trivial,sr.symm,scale,nec,totalZ,
    u_pos,Std.le_of_lt fp,Std.le_of_lt σp,budget_B,budget_J,Std.le_of_eq moment,
    cU_bound,cV_nn,cV_bound⟩

/-- Exact signature match against `MasterProfileToContradiction.ProfileBridges.fresh`
on the canonical `SupportData` of any `HalfSupport` witness. -/
theorem fresh_on_halfSupport {n : Nat} {β B : R} {Y : Step n} (half : HalfSupport β B Y) :
    ∃ s : SupportData β B Y,
      MasterContext s.profile realY0 → Endpoint s.profile → 145269 / 100000 < s.profile.β →
      ∀ k : s.profile.Cut, s.profile.globalCut k → Saturated s.profile k →
        ∃ A ℓ h, FreshCutBills s.profile A ℓ h ∧
          (0 < s.profile.c - (1 - A) * s.profile.m → MeasuredContacts s.profile k A ℓ) := by
  obtain ⟨s⟩ := SupportData.equivalence.mp half
  exact ⟨s, fun ctx endp hiβ k cut sat => fresh_from_supportData s ctx endp hiβ k cut sat⟩

open HalfSupportToMasterProfileGlue

/-- Restore the forgotten ambient step using the identity embedding; the
displayed kernel, mass function, and original multiplier all stay fixed. -/
def supportOfFace (F : HalfSupportFace) : SupportData F.β F.β (F.μ, F.W) where
  size := F.m
  e := id
  inj := fun _ _ h => h
  onto := fun i => ⟨fun _ => ⟨i, rfl⟩, fun _ => F.hp i⟩
  best := F.best
  w := F.w
  pos := F.hp
  half := F.hdens
  low := F.hlow
  face := F.face
  rows := F.hrows
  charge := by
    have bp : 0 < F.β := Std.lt_of_lt_of_le OrderedRing.zero_lt_one F.hβ_ge
    have small := F.beta_le_masterHi
    have cm : F.profile.c ≤ F.profile.m :=
      (halfSupportFace_unconditional_laws F).2.2.2.2.2.1.2
    obtain ⟨i, low⟩ := F.hlow
    have mlow : F.profile.m ≤ F.β / 3 :=
      Std.le_trans (argMin_le F.hm (degree F.μ F.W) i) low
    change 1 / 2 - F.β * totalMarkedMass F.w ≤ F.profile.m at cm
    refine ⟨?_, ?_, F.hs_le⟩
    · erw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_pos (by grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only) (Field.IsOrdered.inv_pos_iff.mpr bp)
    · apply Std.not_lt.mp; intro bad
      have h := OrderedRing.mul_lt_mul_of_pos_right bad bp
      erw [Field.div_mul_cancel (Ne.symm (Std.ne_of_lt bp))] at h
      grind -verbose (splits := 0) (ematch := 0) (ringSteps := 60) only

theorem supportOfFace_profile (F : HalfSupportFace) :
    (supportOfFace F).profile = F.profile := rfl

theorem fresh (F : HalfSupportFace) :
    MasterContext F.profile realY0 → Endpoint F.profile → 145269 / 100000 < F.profile.β →
    ∀ k : F.profile.Cut, F.profile.globalCut k → Saturated F.profile k →
      ∃ A ℓ h, FreshCutBills F.profile A ℓ h ∧
        (0 < F.profile.c - (1 - A) * F.profile.m → MeasuredContacts F.profile k A ℓ) :=
  fresh_from_supportData (supportOfFace F)

end FreshBridge


open HalfSupportToMasterProfileGlue

section WingGeometry
variable {n : Nat}

private def wingAtom (μ : Mass n) (i : Fin n) : Mass n := fun j =>
  if i = j then (μ j)⁻¹ else 0

private theorem wingAtom_test (μ : Mass n) (hp : ∀ i, 0 < μ i) (a : Fin n) (f : Mass n) :
    mean μ (fun i => wingAtom μ a i * f i) = f a := by
  unfold mean
  rw [← fsum_indicator a (f a)]
  apply fsum_congr; intro j
  by_cases e : a = j
  · subst j
    simp only [wingAtom, ite_true, ← Semiring.mul_assoc,
      Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt (hp a))), Semiring.one_mul]
  · simp only [wingAtom, e, ite_false, Semiring.zero_mul, Semiring.mul_zero]

private def wingDensity (μ : Mass n) (P : Triple n → Prop) (pick : Triple n → Fin n)
    (w : List (R × Triple n)) : Mass n := fun j =>
  atoms w fun t => if P t then wingAtom μ (pick t) j else 0

private theorem wingDensity_test (μ : Mass n) (hp : ∀ i, 0 < μ i) (P : Triple n → Prop)
    (pick : Triple n → Fin n) (w : List (R × Triple n)) (f : Mass n) :
    mean μ (fun i => wingDensity μ P pick w i * f i) =
      atoms w (fun t => if P t then f (pick t) else 0) := by
  induction w with
  | nil =>
    change mean μ (fun i => 0 * f i) = 0
    simp only [Semiring.zero_mul, mean_zero]
  | cons z zs ih =>
    by_cases hz : P z.2
    · have eq (j) : wingDensity μ P pick (z::zs) j * f j =
          z.1 * (wingAtom μ (pick z.2) j * f j) + 1 * (wingDensity μ P pick zs j * f j) := by
        change (z.1 * (if P z.2 then _ else 0) + wingDensity μ P pick zs j) * f j = _
        rw [ite_eq_left hz]; grind only
      rw [funext eq, lin_mean, wingAtom_test μ hp, ih]
      change _ = z.1 * (if P z.2 then f (pick z.2) else 0) + _
      rw [ite_eq_left hz, Semiring.one_mul]; rfl
    · have eq (j) : wingDensity μ P pick (z::zs) j = wingDensity μ P pick zs j := by
        change z.1 * (if P z.2 then _ else 0) + _ = _
        rw [ite_eq_right hz, Semiring.mul_zero, AddCommMonoid.zero_add]; rfl
      rw [funext eq, ih]
      change _ = z.1 * (if P z.2 then f (pick z.2) else 0) + _
      rw [ite_eq_right hz, Semiring.mul_zero, AddCommMonoid.zero_add]; rfl

private theorem atom_nonneg {ι : Type} {w : List (R × ι)}
    (hn : ∀ z ∈ w, 0 ≤ z.1) {f : ι → R} (hf : ∀ z ∈ w, 0 ≤ f z.2) : 0 ≤ atoms w f := by
  induction w with
  | nil => exact Std.le_refl _
  | cons z zs ih =>
    exact add_nn (OrderedRing.mul_nonneg (hn z (by simp)) (hf z (by simp)))
      (ih (fun u hu => hn u (by simp [hu])) (fun u hu => hf u (by simp [hu])))

private theorem wingDensity_sign {μ : Mass n} (hp : ∀ i, 0 < μ i) {w : List (R × Triple n)}
    (hn : ∀ z ∈ w, 0 ≤ z.1) (P : Triple n → Prop) (pick : Triple n → Fin n) (j : Fin n) :
    0 ≤ wingDensity μ P pick w j := by
  apply atom_nonneg hn; intro z _
  unfold wingAtom; split
  · split
    · exact Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (hp j))
    · exact Std.le_refl _
  · exact Std.le_refl _

private theorem atom_congr_on {ι : Type} (w : List (R × ι)) (f g : ι → R)
    (pt : ∀ z ∈ w, f z.2 = g z.2) : atoms w f = atoms w g := by
  induction w with
  | nil => rfl
  | cons z zs ih =>
    change z.1 * f z.2 + atoms zs f = z.1 * g z.2 + atoms zs g
    rw [pt z (by simp), ih (fun u hu => pt u (by simp [hu]))]

private theorem atom_sub {ι : Type} (w : List (R × ι)) (f g : ι → R) :
    atoms w (fun t => f t - g t) = atoms w f - atoms w g := by
  induction w with
  | nil => change (0 : R) = 0 - 0; grind only
  | cons z zs ih =>
    change z.1 * (f z.2 - g z.2) + atoms zs (fun t => f t - g t) =
      (z.1 * f z.2 + atoms zs f) - (z.1 * g z.2 + atoms zs g)
    rw [ih]; grind only

private theorem atom_add {ι : Type} (w : List (R × ι)) (f g : ι → R) :
    atoms w (fun t => f t + g t) = atoms w f + atoms w g := by
  induction w with
  | nil => change (0 : R) = 0 + 0; grind only
  | cons z zs ih =>
    change z.1 * (f z.2 + g z.2) + atoms zs (fun t => f t + g t) =
      (z.1 * f z.2 + atoms zs f) + (z.1 * g z.2 + atoms zs g)
    rw [ih]; grind only

private theorem atom_scale {ι : Type} (w : List (R × ι)) (b : R) (f : ι → R) :
    atoms w (fun t => b * f t) = b * atoms w f := by
  induction w with
  | nil => change (0 : R) = b * 0; grind only
  | cons z zs ih =>
    change z.1 * (b * f z.2) + atoms zs (fun t => b * f t) =
      b * (z.1 * f z.2 + atoms zs f)
    rw [ih]; grind only

private theorem bridge_of_top_edge (F : HalfSupportFace) {j h : Fin F.m}
    (dj : F.profile.degree j = F.profile.t) (dh : F.profile.degree h = F.profile.D)
    (edge : 0 < F.W j h) : IsBridge F.profile j := by
  refine ⟨dj, ?_⟩
  change 0 < fsum (fun i => F.μ i * (if F.profile.degree i = F.profile.D then F.W j i else 0))
  apply (fsum_pos_iff (fun i => OrderedRing.mul_nonneg (Std.le_of_lt (F.hp i)) (by
    split
    · exact (F.feas.2.1 j i).1
    · exact Std.le_refl _))).mpr
  exact ⟨h, by rw [ite_eq_left dh]; exact OrderedRing.mul_pos (F.hp h) edge⟩

private def hasCenter (F : HalfSupportFace) (t : Triple F.m) : Prop :=
  IsBridge F.profile t.1 ∨ IsBridge F.profile t.2.1 ∨ IsBridge F.profile t.2.2

private theorem mixed_has_center (F : HalfSupportFace) (leaf : Leaf3 F.profile)
    {z : R × Triple F.m} (hz : z ∈ F.w)
    (mixed : hasTop F.hm F.μ F.W z.2 ∧ hasBot F.hm F.μ F.W z.2) : hasCenter F z.2 := by
  obtain ⟨weight,a,b,c⟩ := z
  obtain ⟨_, occ, tight⟩ := F.face.support (weight,a,b,c) hz
  let d := F.profile.degree
  have ds : d a + d b + d c = F.β := tight
  have sep : F.profile.m < F.profile.D := Std.lt_trans leaf.1.1 leaf.1.2
  have t : F.profile.t = F.β - F.profile.m - F.profile.D := rfl
  obtain ⟨ab, bc, ca⟩ := occ
  have ba : 0 < F.W b a := F.feas.1 a b ▸ ab
  have cb : 0 < F.W c b := F.feas.1 b c ▸ bc
  have ac : 0 < F.W a c := F.feas.1 c a ▸ ca
  change (d a = F.profile.D ∨ d b = F.profile.D ∨ d c = F.profile.D) ∧
    (d a = F.profile.m ∨ d b = F.profile.m ∨ d c = F.profile.m) at mixed
  change IsBridge F.profile a ∨ IsBridge F.profile b ∨ IsBridge F.profile c
  rcases mixed with ⟨ha | hb | hc, la | lb | lc⟩
  · exact (Std.ne_of_lt sep (la.symm.trans ha)).elim
  · exact .inr (.inr (bridge_of_top_edge F (show d c = _ by grind only) ha ca))
  · exact .inr (.inl (bridge_of_top_edge F (show d b = _ by grind only) ha ba))
  · exact .inr (.inr (bridge_of_top_edge F (show d c = _ by grind only) hb cb))
  · exact (Std.ne_of_lt sep (lb.symm.trans hb)).elim
  · exact .inl (bridge_of_top_edge F (show d a = _ by grind only) hb ab)
  · exact .inr (.inl (bridge_of_top_edge F (show d b = _ by grind only) hc bc))
  · exact .inl (bridge_of_top_edge F (show d a = _ by grind only) hc ac)
  · exact (Std.ne_of_lt sep (lc.symm.trans hc)).elim

private def rotateToCenter (F : HalfSupportFace) (t : Triple F.m) : Triple F.m :=
  if IsBridge F.profile t.1 then t else
  if IsBridge F.profile t.2.1 then (t.2.1, t.2.2, t.1) else (t.2.2, t.1, t.2.1)

private theorem rotate_center (F : HalfSupportFace) (t : Triple F.m) (yes : hasCenter F t) :
    IsBridge F.profile (rotateToCenter F t).1 := by
  unfold rotateToCenter; split
  · assumption
  · split
    · assumption
    · rcases yes with h | h | h <;> first | assumption | contradiction

private def wingFlag (p : Prop) : R := if p then 1 else 0

private theorem wingDensity_mass (μ : Mass n) (hp : ∀ i, 0 < μ i) (P : Triple n → Prop)
    (pick : Triple n → Fin n) (w : List (R × Triple n)) :
    mean μ (wingDensity μ P pick w) = atoms w (fun t => wingFlag (P t)) := by
  simpa only [wingFlag, Semiring.mul_one] using wingDensity_test μ hp P pick w (fun _ => 1)

private theorem atom_zero (w : List (R × Triple n)) : atoms w (fun _ => (0:R)) = 0 := by
  induction w with
  | nil => rfl
  | cons z zs ih =>
    change z.1 * 0 + atoms zs (fun _ => 0) = 0
    rw [ih, Semiring.mul_zero, AddCommMonoid.zero_add]

private def wingPick (F : HalfSupportFace) (upper reverse : Bool) (t : Triple F.m) : Fin F.m :=
  let r := rotateToCenter F t
  let a := if reverse then r.2.2 else r.2.1
  let b := if reverse then r.2.1 else r.2.2
  if F.profile.degree b ≤ F.profile.degree a then (if upper then a else b)
  else (if upper then b else a)

private theorem wingPick_le (F : HalfSupportFace) (rev : Bool) (t : Triple F.m) :
    F.profile.degree (wingPick F false rev t) ≤ F.profile.degree (wingPick F true rev t) := by
  unfold wingPick
  split <;> dsimp only <;> grind only

private theorem wingPick_sum (F : HalfSupportFace) (rev : Bool) (t : Triple F.m)
    (f : Fin F.m → R) :
    f ((rotateToCenter F t).1) + f (wingPick F true rev t) + f (wingPick F false rev t) =
      slots t f := by
  have pair : f (wingPick F true rev t) + f (wingPick F false rev t) =
      f (rotateToCenter F t).2.1 + f (rotateToCenter F t).2.2 := by
    cases rev <;> unfold wingPick <;> (try dsimp only) <;> split <;> (try dsimp only) <;> grind only
  rw [Semiring.add_assoc, pair]
  unfold rotateToCenter; split
  · change f t.1 + (f t.2.1 + f t.2.2) = f t.1 + f t.2.1 + f t.2.2
    grind only
  · split <;> dsimp only [slots] <;> grind only

structure WingMarginals (F : HalfSupportFace) where
  δ : R
  hi : Fin F.m → R
  lo : Fin F.m → R
  center : Fin F.m → R

/-- Use the same marked triangles for the center and both degree-ordered wings. -/
def wingMarginals (F : HalfSupportFace) : WingMarginals F :=
  let neither := fun t => ¬hasTop F.hm F.μ F.W t ∧ ¬hasBot F.hm F.μ F.W t
  let mix := fun t => hasTop F.hm F.μ F.W t ∧ hasBot F.hm F.μ F.W t
  let cen := fun t => neither t ∧ hasCenter F t
  let unc := fun t => neither t ∧ ¬hasCenter F t
  let wings := fun upper rev => wingDensity F.μ cen (wingPick F upper rev) F.w
  let avg := fun (upper : Bool) (j : Fin F.m) =>
    (1/2:R)*wings upper true j+(1/2:R)*wings upper false j
  ⟨atoms F.w (fun t => wingFlag (unc t)), avg true, avg false,
    wingDensity F.μ (fun t => mix t ∨ cen t) (fun t => (rotateToCenter F t).1) F.w⟩

/-- Physical wing and center densities on the original finite vertex measure.
Equal-degree partners are averaged in both orders, not sent to fixed slots. -/
theorem wing_marginal_laws (F : HalfSupportFace) (leaf : Leaf3 F.profile)
    (zero : F.profile.r = 0) :
    let x := F.profile
    let m := wingMarginals F
    0 ≤ m.δ ∧ m.δ ≤ x.w ∧
      (∀ j, 0 ≤ m.hi j ∧ 0 ≤ m.lo j ∧ 0 ≤ m.center j ∧ (0 < m.center j → IsBridge x j)) ∧
      mean F.μ m.hi = x.w-m.δ ∧ mean F.μ m.lo = x.w-m.δ ∧ mean F.μ m.center = x.s-m.δ ∧
      0 ≤ mean F.μ (fun j => x.degree j * (m.hi j-m.lo j)) ∧
      mean F.μ (fun j => x.degree j * (m.hi j+m.lo j)) = (x.m+x.D)*(x.w-m.δ) := by
  let x := F.profile
  let neither := fun t => ¬hasTop F.hm F.μ F.W t ∧ ¬hasBot F.hm F.μ F.W t
  let mix := fun t => hasTop F.hm F.μ F.W t ∧ hasBot F.hm F.μ F.W t
  let cen := fun t => neither t ∧ hasCenter F t
  let unc := fun t => neither t ∧ ¬hasCenter F t
  let anchors := fun t => mix t ∨ cen t
  let δ := atoms F.w (fun t => wingFlag (unc t))
  let C := atoms F.w (fun t => wingFlag (cen t))
  let wings := fun upper rev => wingDensity F.μ cen (wingPick F upper rev) F.w
  let avg := fun (upper : Bool) (j : Fin F.m) =>
    (1/2:R)*wings upper true j+(1/2:R)*wings upper false j
  let center := wingDensity F.μ anchors (fun t => (rotateToCenter F t).1) F.w
  have hn z (hz : z ∈ F.w) := (F.face.support z hz).1
  have sign (P : Triple F.m → Prop) : 0 ≤ atoms F.w (fun t => wingFlag (P t)) := by
    apply atom_nonneg hn; intro z _; unfold wingFlag; split <;> grind only
  have dnn : 0 ≤ δ := sign unc
  have cnn : 0 ≤ C := sign cen
  have Wm : x.w = atoms F.w (fun t => wingFlag (neither t)) := by
    change massW F.hm F.μ F.W F.w = _
    unfold massW; rw [table_test]; apply atom_congr_on; intro z _
    by_cases h : ¬hasTop F.hm F.μ F.W z.2 ∧ ¬hasBot F.hm F.μ F.W z.2 <;>
      simp [wingFlag, neither, h]
  have Um : x.u = atoms F.w (fun t => wingFlag (mix t)) := by
    change massU F.hm F.μ F.W F.w = _
    unfold massU; rw [table_test]; apply atom_congr_on; intro z _
    by_cases h : hasTop F.hm F.μ F.W z.2 ∧ hasBot F.hm F.μ F.W z.2 <;>
      simp [wingFlag, mix, h]
  have Cmass : C = x.w - δ := by
    rw [Wm]; change _ = _ - atoms F.w (fun t => wingFlag (unc t))
    rw [← atom_sub]; apply atom_congr_on; intro z _
    dsimp only [wingFlag,cen,unc]; by_cases n₁ : neither z.2 <;> by_cases b : hasCenter F z.2 <;>
      simp [n₁,b] <;> grind only
  have xsum : x.u+x.w=x.s := by
    have a := (faceKKT_mass_partition F.hm F.face).2.2.2.2
    change x.u+x.q_m+x.r+x.w=x.s at a
    have b : x.q_m=0 := leaf.2
    rw [b,zero] at a; grind only
  have anchorMass : mean F.μ center = x.s - δ := by
    rw [show center = wingDensity F.μ anchors (fun t => (rotateToCenter F t).1) F.w from rfl,
      wingDensity_mass F.μ F.hp]
    have relation : atoms F.w (fun t => wingFlag (anchors t)) -
        atoms F.w (fun t => wingFlag (mix t)) = C := by
      rw [← atom_sub]; apply atom_congr_on; intro z _
      by_cases a : mix z.2
      · have notc : ¬cen z.2 := fun c => c.1.1 a.1
        simp [anchors,wingFlag,a,notc] <;> grind only
      · simp [anchors,wingFlag,a] <;> grind only
    rw [←Um,Cmass] at relation; grind only
  have mass (up rev) : mean F.μ (wings up rev) = C := wingDensity_mass F.μ F.hp _ _ _
  have avmass up : mean F.μ (avg up) = x.w-δ := by
    change mean F.μ (fun j => (1/2:R)*wings up true j+(1/2:R)*wings up false j)=_
    rw [lin_mean,mass,mass]; grind only
  have avsign up j : 0 ≤ avg up j := by
    have nn rev : 0 ≤ wings up rev j := wingDensity_sign F.hp hn _ _ j
    exact add_nn (OrderedRing.mul_nonneg (by grind only) (nn true))
      (OrderedRing.mul_nonneg (by grind only) (nn false))
  have marked j (h : 0 < center j) : IsBridge x j := by
    apply byContradiction; intro no
    have ez : center j = atoms F.w (fun _ => 0) := by
      apply atom_congr_on; intro z hz
      by_cases flag : anchors z.2
      · have br : hasCenter F z.2 := flag.elim (mixed_has_center F leaf hz) And.right
        have dif : (rotateToCenter F z.2).1 ≠ j := fun e => no (e ▸ rotate_center F z.2 br)
        simp only [wingAtom, flag, ite_true, dif, ite_false]
      · simp only [flag, ite_false]
    rw [ez,atom_zero] at h; exact Std.lt_irrefl h
  have degreeDiff rev : 0 ≤ mean F.μ (fun j => wings true rev j*x.degree j) -
        mean F.μ (fun j => wings false rev j*x.degree j) := by
    have a := wingDensity_test F.μ F.hp cen (wingPick F true rev) F.w (fun j => x.degree j)
    have b := wingDensity_test F.μ F.hp cen (wingPick F false rev) F.w (fun j => x.degree j)
    unfold wings; rw [a,b,←atom_sub]
    apply atom_nonneg hn; intro z _
    by_cases c : cen z.2
    · simp only [c, ite_true]
      have h : x.degree (wingPick F false rev z.2) ≤ x.degree (wingPick F true rev z.2) :=
        wingPick_le F rev z.2
      grind only
    · simp only [c, ite_false]; grind only
  have spread : 0 ≤ mean F.μ (fun j => x.degree j*(avg true j-avg false j)) := by
    let term := fun (rev : Bool) (j : Fin F.m) => wings true rev j*x.degree j-wings false rev j*x.degree j
    have pt (j : Fin F.m) : x.degree j*(avg true j-avg false j) =
        (1/2:R)*term true j+(1/2:R)*term false j := by dsimp only [avg,term]; grind only
    rw [funext pt,lin_mean]
    have nn rev : 0 ≤ mean F.μ (term rev) := by
      dsimp only [term]; rw [mean_sub]; exact degreeDiff rev
    exact add_nn (OrderedRing.mul_nonneg (by grind only) (nn true))
      (OrderedRing.mul_nonneg (by grind only) (nn false))
  have total rev : mean F.μ (fun j => wings true rev j*x.degree j) +
        mean F.μ (fun j => wings false rev j*x.degree j) = (x.m+x.D)*C := by
    have a := wingDensity_test F.μ F.hp cen (wingPick F true rev) F.w (fun j => x.degree j)
    have b := wingDensity_test F.μ F.hp cen (wingPick F false rev) F.w (fun j => x.degree j)
    unfold wings; rw [a,b,←atom_add]
    change _ = (x.m+x.D)*atoms F.w (fun t => wingFlag (cen t))
    rw [←atom_scale]; apply atom_congr_on; intro z hz
    by_cases c : cen z.2
    · have h := wingPick_sum F rev z.2 (fun j => x.degree j)
      have cent := (rotate_center F z.2 c.2).1
      have tight : slots z.2 (fun j => x.degree j) = F.β := (F.face.support z hz).2.2
      have tdef : x.t = F.β-x.m-x.D := rfl
      change x.degree (rotateToCenter F z.2).1 = x.t at cent
      simp only [wingFlag,c,ite_true,Semiring.mul_one]; grind only
    · simp [wingFlag,c] <;> grind only
  have degreeSum : mean F.μ (fun j => x.degree j*(avg true j+avg false j))=(x.m+x.D)*(x.w-δ) := by
    let term := fun (rev : Bool) (j : Fin F.m) => wings true rev j*x.degree j+wings false rev j*x.degree j
    have pt (j : Fin F.m) : x.degree j*(avg true j+avg false j) =
        (1/2:R)*term true j+(1/2:R)*term false j := by dsimp only [avg,term]; grind only
    rw [funext pt,lin_mean]
    have tt rev : mean F.μ (term rev) = (x.m+x.D)*C := by
      dsimp only [term]; rw [mean_plus]; exact total rev
    rw [tt,tt,Cmass]; grind only
  have upper : δ ≤ x.w := by grind only
  have cs (j : Fin F.m) : 0 ≤ center j :=
    wingDensity_sign F.hp hn anchors (fun t => (rotateToCenter F t).1) j
  exact ⟨dnn,upper,
    fun j => ⟨avsign true j,avsign false j,cs j,marked j⟩,
    avmass true,avmass false,anchorMass,spread,degreeSum⟩

/-- The two wings and center spend at most the original paid price at each vertex.
This statement does not require the strict-interior case. -/
theorem wing_marginal_payment (F : HalfSupportFace) (j : Fin F.m) :
    let m := wingMarginals F
    m.hi j + m.lo j + m.center j ≤ F.profile.star.p j := by
  let neither := fun t => ¬hasTop F.hm F.μ F.W t ∧ ¬hasBot F.hm F.μ F.W t
  let mix := fun t => hasTop F.hm F.μ F.W t ∧ hasBot F.hm F.μ F.W t
  let cen := fun t => neither t ∧ hasCenter F t
  let anchors := fun t => mix t ∨ cen t
  let a := fun i => wingAtom F.μ i j
  let wings := fun upper rev => wingDensity F.μ cen (wingPick F upper rev) F.w j
  let center := wingDensity F.μ anchors (fun t => (rotateToCenter F t).1) F.w j
  have an (i : Fin F.m) : 0 ≤ a i := by
    dsimp only [a, wingAtom]; split
    · exact Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (F.hp j))
    · exact Std.le_refl _
  have price_at : atoms F.w (fun t => slots t a) = F.profile.star.p j := by
    rw [←marginal_test F.μ F.hp F.w a]
    have eq (i : Fin F.m) : price F.μ F.w i * a i = wingAtom F.μ j i * price F.μ F.w i := by
      by_cases e : i = j
      · subst i; exact CommSemiring.mul_comm _ _
      · have rev := Ne.symm e
        simp only [a,wingAtom,e,rev,ite_false,Semiring.zero_mul,Semiring.mul_zero]
    rw [funext eq,wingAtom_test F.μ F.hp]; rfl
  have raw (rev : Bool) : wings true rev + wings false rev + center ≤ F.profile.star.p j := by
    change (atoms F.w (fun t => @ite R (cen t) (propDecidable _) (a (wingPick F true rev t)) 0)) +
      (atoms F.w (fun t => @ite R (cen t) (propDecidable _) (a (wingPick F false rev t)) 0)) +
      (atoms F.w (fun t => @ite R (anchors t) (propDecidable _) (a (rotateToCenter F t).1) 0)) ≤ _
    rw [←atom_add,←atom_add,←price_at]
    apply (show ∀ {f g : Triple F.m → R}, (∀ z ∈ F.w, f z.2 ≤ g z.2) →
        atoms F.w f ≤ atoms F.w g from fun {f g} le => by
      have h := atom_nonneg (w := F.w) (fun z hz => (F.face.support z hz).1)
        (f := fun t => g t - f t) (fun z hz => by have := le z hz; grind only)
      rw [atom_sub] at h; grind only)
    intro z _
    have sum := wingPick_sum F rev z.2 a
    have h := an (wingPick F true rev z.2)
    have l := an (wingPick F false rev z.2)
    have c := an (rotateToCenter F z.2).1
    by_cases w : cen z.2
    · have b : anchors z.2 := .inr w
      simp only [w,b,ite_true]; grind only
    · by_cases b : anchors z.2
      · simp only [w,b,ite_false,ite_true]; grind only
      · simp only [w,b,ite_false]; grind only
  change ((1/2:R)*wings true true+(1/2:R)*wings true false) +
    ((1/2:R)*wings false true+(1/2:R)*wings false false) + center ≤ _
  have u := raw true
  have v := raw false
  grind only

def wingSpread (F : HalfSupportFace) : R :=
  let m := wingMarginals F
  mean F.μ (fun i => F.profile.degree i*(m.hi i-m.lo i))

def wingProbeCost (F : HalfSupportFace) : R :=
  let m := wingMarginals F
  let x := F.profile
  let p := MarkedToLP.state x
  let miss := fun (i : Fin F.m) => p.s-m.δ-mean F.μ (fun j => F.W i j*m.center j)
  mean F.μ (fun i => m.hi i*miss i) + mean F.μ (fun i => m.lo i*miss i) +
    p.b*mean F.μ (fun i => x.star.f i*(m.hi i+m.lo i))

/-- Only the probe and row estimates are needed to turn these specific measured
densities into `WingMeasures`; neither estimate is assumed by the marginal laws. -/
theorem wing_measures_of_bounds (F : HalfSupportFace) (leaf : Leaf3 F.profile)
    (zero : F.profile.r = 0) :
    let m := wingMarginals F
    let p := MarkedToLP.state F.profile
    wingProbeCost F ≤ jWing p+gWing p*m.δ →
    wingSpread F ≤ wingProbeCost F+(p.w-m.δ)*(p.A*unseen p/p.T)+3*(p.w-m.δ)*m.δ →
    WingMeasures F.profile m.δ (wingSpread F) := by
  dsimp only
  intro probe row
  obtain ⟨_,_,sign,hi,lo,center,spread,_⟩ := wing_marginal_laws F leaf zero
  let m := wingMarginals F
  exact ⟨m.hi,m.lo,m.center,fun i _ => sign i,trivial,trivial,trivial,fun _ _ => trivial,
    trivial,trivial,trivial,trivial,hi,lo,center,rfl,spread,probe,row⟩

end WingGeometry

/-- A vertex pricier than the chosen minimum has exactly its row and degree.
In that event the minimum row is binary and the two price thresholds are separate. -/
theorem dearer_than_bottom (F : HalfSupportFace) (ctx : MasterContext F.profile realY0)
    {i : Fin F.m} (dear : F.profile.star.q < F.profile.star.p i) :
    F.profile.degree i = F.profile.m ∧ F.W i = F.W F.bot ∧
      ∀ j, (F.W F.bot j = 1 ∧ F.profile.star.p j ≤ 1 - F.profile.star.p i) ∨
        (F.W F.bot j = 0 ∧ 1 - F.profile.star.q ≤ F.profile.star.p j) := by
  let x := F.profile
  change x.star.q < x.star.p i at dear
  have limit (j : Fin F.m) (edge : 0 < F.W i j) : x.star.p j ≤ 1-x.star.p i := by
    have h : x.star.p i + x.star.p j ≤ 1 := F.face.signs.occupied i j edge
    grind only
  have full (j : Fin F.m) (edge : 0 < F.W i j) : F.W F.bot j = 1 := by
    apply (ctx.star.filling j trivial).1
    have h := limit j edge
    change x.star.p j < 1-x.star.q
    grind only
  have dom (j : Fin F.m) : F.W i j ≤ F.W F.bot j := by
    by_cases edge : 0 < F.W i j
    · rw [full j edge]; exact (F.feas.2.1 i j).2
    · exact Std.le_trans (Std.not_lt.mp edge) (F.feas.2.1 F.bot j).1
  have eq : mean F.μ (F.W i) = mean F.μ (F.W F.bot) :=
    Std.le_antisymm (weighted_le (fun j => Std.le_of_lt (F.hp j)) dom)
      (argMin_le F.hm (degree F.μ F.W) i)
  have rows := funext (pointwise_eq F.hp dom eq)
  refine ⟨eq,rows,?_⟩
  intro j
  by_cases e : 0 < F.W i j
  · exact .inl ⟨full j e,limit j e⟩
  · have z := Std.le_antisymm (Std.not_lt.mp e) (F.feas.2.1 i j).1
    have zb : F.W F.bot j = 0 := (congrFun rows j).symm.trans z
    refine .inr ⟨zb,Std.not_lt.mp ?_⟩
    intro low
    have paid : F.W F.bot j = 1 := (ctx.star.filling j trivial).1 low
    rw [zb] at paid; exact (Std.ne_of_lt OrderedRing.zero_lt_one) paid

theorem exterior_price_ceiling (F : HalfSupportFace) (ctx : MasterContext F.profile realY0)
    (i : Fin F.m) (ext : F.profile.m < F.profile.degree i) :
    F.profile.star.p i ≤ F.profile.star.q := by
  apply Std.not_lt.mp
  intro high
  exact (Std.ne_of_lt ext) (dearer_than_bottom F ctx high).1.symm

end Erdos1033.HalfSupportToNonLeaf4VariationalComplete
