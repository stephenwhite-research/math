import Erdos1033.StepKKTToMasterSelectedBridge
import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws
import Erdos1033.VariationalSelectorBridge
import NonStripLeafRefutationsPart3

/-! Finite-step payments on the canonical bottom-anchored profile.
The admissible-face signs apply to occupied entries and to *allowed nonfull*
entries. They do not assert equality of prices across full edges. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

noncomputable section
namespace Erdos1033.StepKKTToNonLeaf4Bills
open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT StepGraphonMaximizationToKKT
open UnconditionalAdmissibleKKT KKTToSection
open MasterGlue NonStrip NonStripPart2 NonStripPart3
open StepKKTToMasterSelectedBridge
  (argMin_le le_argMax minDeg maxDeg botAnchor topAnchor hasTop hasBot massU massQ massR massW)
local notation "R" => Real1033

/-! Finite sums, supported extrema, and the canonical profile. -/

section Helpers

variable {K : Nat}

private theorem mean_add (μ f g : Fin K → R) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  unfold mean
  rw [← fsum_add]
  exact fsum_congr fun _ => by grind only

private theorem mean_sub (μ f g : Fin K → R) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  unfold mean
  have h : (fsum fun i => μ i * (f i - g i)) =
      (fsum fun i => μ i * f i) + (-1 : R) * (fsum fun i => μ i * g i) := by
    rw [← fsum_scale, ← fsum_add]
    exact fsum_congr fun _ => by grind only
  rw [h]; grind only

private theorem mean_scale (μ : Fin K → R) (c : R) (f : Fin K → R) :
    mean μ (fun i => c * f i) = c * mean μ f := by
  unfold mean
  rw [← fsum_scale]
  exact fsum_congr fun _ => by grind only

private theorem mean_const (μ : Fin K → R) (one : fsum μ = 1) (c : R) :
    mean μ (fun _ => c) = c := by
  unfold mean
  have h : (fsum fun i => μ i * c) = c * fsum μ := by
    rw [← fsum_scale]
    exact fsum_congr fun _ => by grind only
  rw [h, one]; grind only

private theorem mean_nonneg {μ f : Fin K → R} (hμ : ∀ i, 0 ≤ μ i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ mean μ f :=
  fsum_nonneg fun i => OrderedRing.mul_nonneg (hμ i) (hf i)

private theorem mean_mono {μ f g : Fin K → R} (hμ : ∀ i, 0 ≤ μ i) (h : ∀ i, f i ≤ g i) :
    mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (hμ i)

private theorem mean_congr {μ f g : Fin K → R} (h : ∀ i, f i = g i) :
    mean μ f = mean μ g :=
  fsum_congr fun i => by rw [h i]

private theorem mean_swap (μ : Fin K → R) (F : Fin K → Fin K → R) :
    mean μ (fun i => mean μ (fun j => F i j)) =
      mean μ (fun j => mean μ (fun i => F i j)) := by
  unfold mean
  have hl : (fsum fun i => μ i * fsum fun j => μ j * F i j) =
      fsum fun i => fsum fun j => μ i * (μ j * F i j) :=
    fsum_congr fun i => (fsum_scale (μ i) _).symm
  have hr : (fsum fun j => μ j * fsum fun i => μ i * F i j) =
      fsum fun j => fsum fun i => μ i * (μ j * F i j) :=
    fsum_congr fun j => (fsum_scale (μ j) _).symm.trans (fsum_congr fun i => by grind only)
  rw [hl, hr, fsum_swap]

private theorem exists_of_mean_pos {μ f : Fin K → R} (hμ : ∀ i, 0 ≤ μ i)
    (hf : ∀ i, 0 ≤ f i) (hpos : 0 < mean μ f) : ∃ i, 0 < μ i ∧ 0 < f i := by
  have hnn : ∀ i, 0 ≤ μ i * f i := fun i => OrderedRing.mul_nonneg (hμ i) (hf i)
  obtain ⟨i, hi⟩ := (fsum_pos_iff hnn).mp hpos
  refine ⟨i, ?_, ?_⟩
  · apply Std.not_le.mp; intro hle
    have hz : μ i = 0 := Std.le_antisymm hle (hμ i)
    rw [hz, Semiring.zero_mul] at hi; exact Std.lt_irrefl hi
  · apply Std.not_le.mp; intro hle
    have hz : f i = 0 := Std.le_antisymm hle (hf i)
    rw [hz, Semiring.mul_zero] at hi; exact Std.lt_irrefl hi

private theorem exists_lt_of_mean_lt {μ f g : Fin K → R} (hμ : ∀ i, 0 ≤ μ i)
    (hlt : mean μ f < mean μ g) : ∃ i, 0 < μ i ∧ f i < g i := by
  apply Classical.byContradiction
  intro hall
  have hle : mean μ g ≤ mean μ f := by
    refine fsum_mono fun i => ?_
    by_cases hp : 0 < μ i
    · have hfg : g i ≤ f i := by
        apply Std.not_lt.mp; intro hlti
        exact hall ⟨i, hp, hlti⟩
      exact OrderedRing.mul_le_mul_of_nonneg_left hfg (Std.le_of_lt hp)
    · have hz : μ i = 0 := Std.le_antisymm (Std.not_lt.mp hp) (hμ i)
      rw [hz, Semiring.zero_mul, Semiring.zero_mul]
      exact Std.le_refl _
  exact (Std.not_lt_of_ge hle) hlt

private theorem tripleIntegral_congr {m f g : Triple K → R} (h : ∀ t, f t = g t) :
    tripleIntegral m f = tripleIntegral m g := by
  unfold tripleIntegral
  exact fsum_congr fun i => fsum_congr fun j => fsum_congr fun k => by rw [h (i, j, k)]

private theorem tripleIntegral_add (m f g : Triple K → R) :
    tripleIntegral m (fun t => f t + g t) = tripleIntegral m f + tripleIntegral m g := by
  unfold tripleIntegral
  have step (i j : Fin K) :
      (fsum fun k => m (i, j, k) * (f (i, j, k) + g (i, j, k))) =
        (fsum fun k => m (i, j, k) * f (i, j, k)) +
        (fsum fun k => m (i, j, k) * g (i, j, k)) := by
    rw [← fsum_add]
    exact fsum_congr fun _ => by grind only
  rw [fsum_congr fun i => fsum_congr fun j => step i j]
  rw [fsum_congr fun i => fsum_add _ _, fsum_add]

private theorem tripleIntegral_sub (m f g : Triple K → R) :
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

private theorem tripleIntegral_scale (m : Triple K → R) (c : R) (f : Triple K → R) :
    tripleIntegral m (fun t => c * f t) = c * tripleIntegral m f := by
  unfold tripleIntegral
  rw [fsum_congr fun i => fsum_congr fun j =>
    (fsum_congr (g := fun k => c * (m (i, j, k) * f (i, j, k))) fun _ => by grind only).trans
      (fsum_scale c _)]
  rw [fsum_congr fun i => fsum_scale c _, fsum_scale c _]

private theorem tripleIntegral_nonneg {m f : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (hf : ∀ t, 0 ≤ f t) : 0 ≤ tripleIntegral m f :=
  fsum_nonneg fun i => fsum_nonneg fun j => fsum_nonneg fun k =>
    OrderedRing.mul_nonneg (hm (i, j, k)) (hf (i, j, k))

private theorem tripleIntegral_mono_on_supp {m f g : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (h : ∀ t, 0 < m t → f t ≤ g t) :
    tripleIntegral m f ≤ tripleIntegral m g := by
  unfold tripleIntegral
  refine fsum_mono fun i => fsum_mono fun j => fsum_mono fun k => ?_
  by_cases hp : 0 < m (i, j, k)
  · exact OrderedRing.mul_le_mul_of_nonneg_left (h (i, j, k) hp) (Std.le_of_lt hp)
  · have hz : m (i, j, k) = 0 := Std.le_antisymm (Std.not_lt.mp hp) (hm (i, j, k))
    rw [hz, Semiring.zero_mul, Semiring.zero_mul]
    exact Std.le_refl _

private theorem tripleIntegral_congr_on_supp {m f g : Triple K → R}
    (hm : ∀ t, 0 ≤ m t) (h : ∀ t, 0 < m t → f t = g t) :
    tripleIntegral m f = tripleIntegral m g :=
  Std.le_antisymm
    (tripleIntegral_mono_on_supp hm fun t ht => Std.le_of_eq (h t ht))
    (tripleIntegral_mono_on_supp hm fun t ht => Std.le_of_eq (h t ht).symm)

private theorem exists_of_tripleIntegral_pos {m f : Triple K → R}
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

private theorem cancel_pos {k a b : R} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  apply Std.not_lt.mp; intro opp
  exact (Std.not_lt_of_ge h) (OrderedRing.mul_lt_mul_of_pos_left opp hk)

private theorem div_le_iff_pos {a b c : R} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc)
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc,
      Field.inv_mul_cancel ((Std.ne_of_lt hc).symm), Semiring.mul_one] at h1
    exact h1
  · intro h
    have hc' : 0 < c⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hc
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc')
    rw [Semiring.mul_assoc, Field.mul_inv_cancel ((Std.ne_of_lt hc).symm), Semiring.mul_one] at h1
    rw [Field.div_eq_mul_inv]; exact h1

private theorem le_div_iff_pos {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc)
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc,
      Field.inv_mul_cancel ((Std.ne_of_lt hc).symm), Semiring.mul_one] at h1
    exact h1
  · intro h
    have hc' : 0 < c⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hc
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc')
    rw [Semiring.mul_assoc, Field.mul_inv_cancel ((Std.ne_of_lt hc).symm), Semiring.mul_one] at h1
    rw [Field.div_eq_mul_inv]; exact h1

private theorem mul_div_cancel_left_pos {a b : R} (ha : a ≠ 0) : a * (b / a) = b := by
  have eq := Field.div_mul_cancel (x := b) ha
  grind only

private theorem div_mul_cancel_pos {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hb, Semiring.mul_one]

/-- Exact finite minimum over any nonempty subset `P` of `Fin n`. -/
private theorem exists_min_on_fin : ∀ {n : Nat} (P : Fin n → Prop) (f : Fin n → R),
    (∃ i, P i) → ∃ i₀, P i₀ ∧ ∀ i, P i → f i₀ ≤ f i
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | m + 1, P, f, hex => by
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      by_cases hprev : ∃ j : Fin m, P j.castSucc
      · obtain ⟨j₀, hj₀, hmin⟩ := exists_min_on_fin (fun j : Fin m => P j.castSucc)
          (fun j : Fin m => f j.castSucc) hprev
        by_cases hlast : P last
        · by_cases hlt : f last < f j₀.castSucc
          · refine ⟨last, hlast, fun i hi => ?_⟩
            by_cases hi' : i.val < m
            · exact Std.le_trans (Std.le_of_lt hlt) (hmin ⟨i.val, hi'⟩ hi)
            · have heq : i = last := Fin.ext (by change i.val = m; have := i.isLt; omega)
              rw [heq]; exact Std.le_refl _
          · refine ⟨j₀.castSucc, hj₀, fun i hi => ?_⟩
            by_cases hi' : i.val < m
            · exact hmin ⟨i.val, hi'⟩ hi
            · have heq : i = last := Fin.ext (by change i.val = m; have := i.isLt; omega)
              rw [heq]; exact Std.not_lt.mp hlt
        · refine ⟨j₀.castSucc, hj₀, fun i hi => ?_⟩
          by_cases hi' : i.val < m
          · exact hmin ⟨i.val, hi'⟩ hi
          · have heq : i = last := Fin.ext (by change i.val = m; have := i.isLt; omega)
            rw [heq] at hi; exact (hlast hi).elim
      · obtain ⟨i, hi⟩ := hex
        have hlast : P last := by
          by_cases hi' : i.val < m
          · exact (hprev ⟨⟨i.val, hi'⟩, hi⟩).elim
          · have heq : i = last := Fin.ext (by change i.val = m; have := i.isLt; omega)
            rw [← heq]; exact hi
        refine ⟨last, hlast, fun j hj => ?_⟩
        by_cases hj' : j.val < m
        · exact (hprev ⟨⟨j.val, hj'⟩, hj⟩).elim
        · have heq : j = last := Fin.ext (by change j.val = m; have := j.isLt; omega)
          rw [heq]; exact Std.le_refl _

/-- Exact finite maximum over any nonempty subset `P` of `Fin n`. -/
private theorem exists_max_on_fin {n : Nat} (P : Fin n → Prop) (f : Fin n → R)
    (hex : ∃ i, P i) : ∃ i₀, P i₀ ∧ ∀ i, P i → f i ≤ f i₀ := by
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_on_fin P (fun i => -f i) hex
  exact ⟨i₀, hi₀, fun i hi => by have := hmin i hi; grind only⟩

/-- Exact finite minimum over any nonempty relation `P` on `Fin n × Fin n`. -/
private theorem exists_min_on_fin_pair {n : Nat} (P : Fin n → Fin n → Prop) (f : Fin n → Fin n → R)
    (hex : ∃ i j, P i j) : ∃ i₀ j₀, P i₀ j₀ ∧ ∀ i j, P i j → f i₀ j₀ ≤ f i j := by
  let Q : Fin n → Prop := fun i => ∃ j, P i j
  have hQ : ∃ i, Q i := by obtain ⟨i, j, hij⟩ := hex; exact ⟨i, j, hij⟩
  let g : Fin n → R := fun i =>
    if h : Q i then f i (Classical.choose (exists_min_on_fin (P i) (f i) h)) else 0
  obtain ⟨i₀, hi₀, hmini⟩ := exists_min_on_fin Q g hQ
  let j₀ := Classical.choose (exists_min_on_fin (P i₀) (f i₀) hi₀)
  have hj₀ := Classical.choose_spec (exists_min_on_fin (P i₀) (f i₀) hi₀)
  refine ⟨i₀, j₀, hj₀.1, fun i j hij => ?_⟩
  have hqi : Q i := ⟨j, hij⟩
  have h1 : g i₀ ≤ g i := hmini i hqi
  have hg0 : g i₀ = f i₀ j₀ := by dsimp only [g]; rw [dite_eq_left hi₀]
  have hgi : g i = f i (Classical.choose (exists_min_on_fin (P i) (f i) hqi)) := by
    dsimp only [g]; rw [dite_eq_left hqi]
  have h2 := (Classical.choose_spec (exists_min_on_fin (P i) (f i) hqi)).2 j hij
  rw [hg0, hgi] at h1
  exact Std.le_trans h1 h2

/-- Exact finite minimum over any nonempty subset `P` of `Triple K`. -/
private theorem exists_min_on_triple {P : Triple K → Prop} (f : Triple K → R)
    (hex : ∃ t, P t) : ∃ t₀, P t₀ ∧ ∀ t, P t → f t₀ ≤ f t := by
  let Q : Fin K → Fin K → Prop := fun i j => ∃ k, P (i, j, k)
  have hQ : ∃ i j, Q i j := by obtain ⟨⟨i, j, k⟩, h⟩ := hex; exact ⟨i, j, k, h⟩
  let g : Fin K → Fin K → R := fun i j =>
    if h : Q i j then f (i, j, Classical.choose (exists_min_on_fin (fun k => P (i, j, k))
      (fun k => f (i, j, k)) h)) else 0
  obtain ⟨i₀, j₀, hij₀, hminij⟩ := exists_min_on_fin_pair Q g hQ
  let k₀ := Classical.choose (exists_min_on_fin (fun k => P (i₀, j₀, k))
    (fun k => f (i₀, j₀, k)) hij₀)
  have hk₀ := Classical.choose_spec (exists_min_on_fin (fun k => P (i₀, j₀, k))
    (fun k => f (i₀, j₀, k)) hij₀)
  refine ⟨(i₀, j₀, k₀), hk₀.1, fun t ht => ?_⟩
  obtain ⟨i, j, k⟩ := t
  have hq : Q i j := ⟨k, ht⟩
  have h1 : g i₀ j₀ ≤ g i j := hminij i j hq
  have hg0 : g i₀ j₀ = f (i₀, j₀, k₀) := by dsimp only [g]; rw [dite_eq_left hij₀]
  have hgi : g i j = f (i, j, Classical.choose (exists_min_on_fin (fun k' => P (i, j, k'))
      (fun k' => f (i, j, k')) hq)) := by dsimp only [g]; rw [dite_eq_left hq]
  have h2 := (Classical.choose_spec (exists_min_on_fin (fun k' => P (i, j, k'))
    (fun k' => f (i, j, k')) hq)).2 k ht
  rw [hg0, hgi] at h1
  exact Std.le_trans h1 h2

private theorem tight_of_weight_pos {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (face : FaceKKT μ one W β A w) {t : Triple K} (ht : 0 < weightAt w t) :
    Tight μ W β t := by
  apply Classical.byContradiction
  intro hnt
  have hz := (face.table t).2 hnt
  rw [hz] at ht
  exact Std.lt_irrefl ht

theorem minDeg_le (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (i : Fin K) :
    minDeg hK μ W ≤ degree μ W i :=
  argMin_le hK (degree μ W) i

theorem le_maxDeg (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R) (i : Fin K) :
    degree μ W i ≤ maxDeg hK μ W :=
  le_argMax hK (degree μ W) i

/-- Use the original cut capacities as well as the original degree/mark classes. -/
abbrev stepProfile (hK : 0 < K) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (w : List (R × Triple K)) :=
  StepKKTToMasterSelectedBridge.faceBotProfile hK μ one W β w
/-- Base unconditional finite-step KKT package, valid
for any `density μ W ≥ 1/2` and `β < 3/2`. The core uses only admissible-face signs. -/
structure StepKKTCore (K : Nat) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (A : Mask K) (w : List (R × Triple K)) : Prop where
  hK : 0 < K
  hμ : ∀ i, 0 < μ i
  feas : FeasibleStep K μ β W
  face : FaceKKT μ one W β A w
  hs : 0 < totalMarkedMass w
  hdens : 1 / 2 ≤ density μ W
  hβ : β < 3 / 2

/-- Additional facts about *this bottom row*, not furnished by price maximization
over all cells. An entry not allowed to open is necessarily zero by the box law. -/
structure StepExtremalCore (K : Nat) (μ : Fin K → R) (one : fsum μ = 1)
    (W : Kernel K R) (β : R) (A : Mask K) (w : List (R × Triple K)) : Prop
    extends StepKKTCore K μ one W β A w where
  equalRowCost : ∀ i, rowCost μ W (price μ w) i = density μ W - β * totalMarkedMass w
  priceCeiling : ∀ i, price μ w i ≤ price μ w (botAnchor hK μ W)
  botPriceEq : ∀ i, degree μ W i = minDeg hK μ W → price μ w i = price μ w (botAnchor hK μ W)
  botBlockedCheap : ∀ i, ¬ Allowed W A (botAnchor hK μ W) i →
    1 ≤ price μ w (botAnchor hK μ W) + price μ w i

end Helpers

/-! Equal-row, bottom-price, and opposite-pair moments. -/

section MomentCore

variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

private theorem weightAt_nonneg_of_core (h : StepKKTCore K μ one W β A w) (t : Triple K) :
    0 ≤ weightAt w t :=
  (h.face.table t).1

private theorem μ_nonneg_of_core (h : StepKKTCore K μ one W β A w) (i : Fin K) :
    0 ≤ μ i :=
  Std.le_of_lt (h.hμ i)

theorem price_nonneg_of_core (h : StepKKTCore K μ one W β A w) (i : Fin K) :
    0 ≤ price μ w i :=
  (h.face.prices i).1

theorem price_mean_eq_three_s (h : StepKKTCore K μ one W β A w) :
    mean μ (price μ w) = 3 * totalMarkedMass w :=
  h.face.balance

/-- Exact finite-step `PaidMarginal`: summing `slots t f` over the marked
triple weights equals the `price`-weighted vertex mean of `f`. -/
theorem paid_marginal_eq (h : StepKKTCore K μ one W β A w) (f : Fin K → R) :
    tripleIntegral (weightAt w) (fun t => slots t f) = mean μ (fun i => price μ w i * f i) := by
  rw [marginal_test μ h.hμ w f, table_test]

theorem mean_price_mul_deg (h : StepKKTCore K μ one W β A w) :
    mean μ (fun i => price μ w i * degree μ W i) = β * totalMarkedMass w := by
  exact h.face.paid

theorem mean_price_mul_W (_h : StepKKTCore K μ one W β A w) (i : Fin K) :
    mean μ (fun j => price μ w j * W i j) = degree μ W i - rowCost μ W (price μ w) i := by
  exact KKTToSection.paidRow_eq_deg_sub_rowCost μ W (price μ w) i

theorem mean_rowCost_eq (h : StepKKTCore K μ one W β A w) :
    mean μ (rowCost μ W (price μ w)) = density μ W - β * totalMarkedMass w := by
  exact average_row_cost μ h.hμ W h.feas.1 β w (fun z hz => (h.face.support z hz).2)

theorem price_lt_one_of_core (h : StepKKTCore K μ one W β A w) (i : Fin K) :
    price μ w i < 1 := by
  exact StepKKTToMasterSelectedBridge.faceKKT_price_lt_one h.hμ h.face i

theorem mean_price_sq_le (h : StepKKTCore K μ one W β A w) :
    mean μ (fun i => price μ w i * price μ w i) ≤ (3 / 2 : R) * totalMarkedMass w := by
  exact StepKKTToMasterSelectedBridge.faceKKT_secondMoment_unconditional h.hμ h.face

theorem three_mul_s_lt_half_of_core (h : StepKKTCore K μ one W β A w) :
    3 * totalMarkedMass w < 1 / 2 := by
  exact (StepKKTToMasterSelectedBridge.faceKKT_priceMass_unconditional h.hμ one h.face h.hs h.hdens h.hβ).2

theorem minDeg_lt_half_lt_maxDeg (h : StepKKTCore K μ one W β A w) :
    minDeg h.hK μ W < 1 / 2 ∧ 1 / 2 < maxDeg h.hK μ W := by
  exact StepKKTToMasterSelectedBridge.faceKKT_minDeg_lt_half_lt_maxDeg h.hK h.hμ one h.feas.2.1 h.face h.hs h.hdens h.hβ

/-- Any vertex `h'` with maximum degree `D` sees at most 2 vertices of any
positive-weight tight triple (since `3*D > 3/2 > β`). -/
theorem top_slots_le_two (h : StepKKTCore K μ one W β A w)
    {h' : Fin K} (hh' : degree μ W h' = maxDeg h.hK μ W)
    {t : Triple K} (ht : 0 < weightAt w t) :
    slots t (W h') ≤ 2 := by
  have htight := tight_of_weight_pos h.face ht
  have hocc := htight.1
  have hb1 := (h.feas.2.1 h' t.1).2
  have hb2 := (h.feas.2.1 h' t.2.1).2
  have hb3 := (h.feas.2.1 h' t.2.2).2
  by_cases h1 : 0 < W h' t.1
  · by_cases h2 : 0 < W h' t.2.1
    · by_cases h3 : 0 < W h' t.2.2
      · exfalso
        have c1 := h.feas.2.2 (h', t.1, t.2.1) ⟨h1, hocc.1, by rw [h.feas.1]; exact h2⟩
        have c2 := h.feas.2.2 (h', t.2.1, t.2.2) ⟨h2, hocc.2.1, by rw [h.feas.1]; exact h3⟩
        have c3 := h.feas.2.2 (h', t.2.2, t.1) ⟨h3, hocc.2.2, by rw [h.feas.1]; exact h1⟩
        have hD := (minDeg_lt_half_lt_maxDeg h).2
        have hβ := h.hβ
        have hsum := htight.2
        unfold slots at c1 c2 c3 hsum
        rw [hh'] at c1 c2 c3
        grind only
      · have hz : W h' t.2.2 = 0 := Std.le_antisymm (Std.not_lt.mp h3) (h.feas.2.1 h' t.2.2).1
        unfold slots; rw [hz]; grind only
    · have hz : W h' t.2.1 = 0 := Std.le_antisymm (Std.not_lt.mp h2) (h.feas.2.1 h' t.2.1).1
      unfold slots; rw [hz]; grind only
  · have hz : W h' t.1 = 0 := Std.le_antisymm (Std.not_lt.mp h1) (h.feas.2.1 h' t.1).1
    unfold slots; rw [hz]; grind only

/-- Any vertex `h'` of degree `D` sees at most 1 vertex of any positive-weight
triple with `¬ hasTop`. -/
theorem top_slots_le_one_of_not_hasTop (h : StepKKTCore K μ one W β A w)
    {h' : Fin K} (hh' : degree μ W h' = maxDeg h.hK μ W)
    {t : Triple K} (ht : 0 < weightAt w t) (hnt : ¬ hasTop h.hK μ W t) :
    slots t (W h') ≤ 1 := by
  have htight := tight_of_weight_pos h.face ht
  have hocc := htight.1
  have hsum := htight.2
  have hb1 := (h.feas.2.1 h' t.1).2
  have hb2 := (h.feas.2.1 h' t.2.1).2
  have hb3 := (h.feas.2.1 h' t.2.2).2
  have check_pair : ∀ a b c : Fin K, 0 < W a b →
      degree μ W a + degree μ W b + degree μ W c = β →
      degree μ W c < maxDeg h.hK μ W →
      0 < W h' a → 0 < W h' b → False := by
    intro a b c hab hdeg hlt ha hb
    have hcap := h.feas.2.2 (h', a, b) ⟨ha, hab, by rw [h.feas.1]; exact hb⟩
    unfold slots at hcap
    rw [hh'] at hcap
    grind only
  have d1 : degree μ W t.1 < maxDeg h.hK μ W := by
    have hle := le_maxDeg h.hK μ W t.1
    have hne : degree μ W t.1 ≠ maxDeg h.hK μ W := fun heq => hnt (Or.inl heq)
    grind only
  have d2 : degree μ W t.2.1 < maxDeg h.hK μ W := by
    have hle := le_maxDeg h.hK μ W t.2.1
    have hne : degree μ W t.2.1 ≠ maxDeg h.hK μ W := fun heq => hnt (Or.inr (Or.inl heq))
    grind only
  have d3 : degree μ W t.2.2 < maxDeg h.hK μ W := by
    have hle := le_maxDeg h.hK μ W t.2.2
    have hne : degree μ W t.2.2 ≠ maxDeg h.hK μ W := fun heq => hnt (Or.inr (Or.inr heq))
    grind only
  unfold slots at hsum ⊢
  by_cases h1 : 0 < W h' t.1
  · have h2 : ¬ 0 < W h' t.2.1 := fun p => check_pair t.1 t.2.1 t.2.2 hocc.1 hsum d3 h1 p
    have h3 : ¬ 0 < W h' t.2.2 := fun p =>
      check_pair t.2.2 t.1 t.2.1 hocc.2.2 (by grind only) d2 p h1
    have hz2 : W h' t.2.1 = 0 := Std.le_antisymm (Std.not_lt.mp h2) (h.feas.2.1 h' t.2.1).1
    have hz3 : W h' t.2.2 = 0 := Std.le_antisymm (Std.not_lt.mp h3) (h.feas.2.1 h' t.2.2).1
    rw [hz2, hz3]; grind only
  · have hz1 : W h' t.1 = 0 := Std.le_antisymm (Std.not_lt.mp h1) (h.feas.2.1 h' t.1).1
    by_cases h2 : 0 < W h' t.2.1
    · have h3 : ¬ 0 < W h' t.2.2 := fun p =>
        check_pair t.2.1 t.2.2 t.1 hocc.2.1 (by grind only) d1 h2 p
      have hz3 : W h' t.2.2 = 0 := Std.le_antisymm (Std.not_lt.mp h3) (h.feas.2.1 h' t.2.2).1
      rw [hz1, hz3]; grind only
    · have hz2 : W h' t.2.1 = 0 := Std.le_antisymm (Std.not_lt.mp h2) (h.feas.2.1 h' t.2.1).1
      rw [hz1, hz2]; grind only

/-- Unconditional exterior disjointness via ` KKTToSection.unconditional_exterior_disjoint`. -/
theorem exterior_disjoint_of_core (h : StepKKTCore K μ one W β A w)
    {a b c : Fin K} (hab : 0 < W a b)
    (hgt : β < degree μ W a + degree μ W b + degree μ W c) :
    W a c + W b c ≤ 1 :=
  (KKTToSection.unconditional_exterior_disjoint μ W β h.feas.1 h.feas.2.1 h.feas.2.2 hab hgt).2

/-- Under `StepExtremalCore`, `q := price μ w (botAnchor)` satisfies `1/2 ≤ q < 1`. -/
theorem q_ge_half_lt_one (h : StepExtremalCore K μ one W β A w) :
    1 / 2 ≤ price μ w (botAnchor h.hK μ W) ∧ price μ w (botAnchor h.hK μ W) < 1 := by
  have q := StepKKTToMasterSelectedBridge.faceKKT_q_ge_half_of_botBlockedCheap h.hK h.hμ one
    h.feas.2.1 h.face h.hs h.hdens h.hβ h.botBlockedCheap h.priceCeiling
  exact ⟨q.1,q.2.1⟩

/-- Under `StepExtremalCore`, `price μ w (botAnchor) > 0`, so there exists an
occupied tight triple containing `botAnchor` (and hence `β ≤ m + 2*D`, i.e. `t ≤ D`). -/
theorem exists_botAnchor_triple (h : StepExtremalCore K μ one W β A w) :
    ∃ y z : Fin K, 0 < weightAt w (botAnchor h.hK μ W, y, z) ∨
      0 < weightAt w (y, botAnchor h.hK μ W, z) ∨
      0 < weightAt w (y, z, botAnchor h.hK μ W) := by
  let l := botAnchor h.hK μ W
  have hp : 0 < price μ w l := by have := (q_ge_half_lt_one h).1; grind only
  have ex : ∃ y z, 0 < weightAt w (l,y,z) := by
    apply Classical.byContradiction
    intro none
    have zero (y z : Fin K) : weightAt w (l,y,z) = 0 :=
      Std.le_antisymm (Std.not_lt.mp (fun pos => none ⟨y,z,pos⟩)) (h.face.table _).1
    have eq := (h.face.prices l).2
    simp only [zero, fsum_const, Semiring.mul_zero] at eq
    grind only
  obtain ⟨y,z,pos⟩ := ex
  exact ⟨y,z,.inl pos⟩

/-- Extracts an occupied opposite pair `(y, z)` with `0 < W y z` and
`deg y + deg z = β - minDeg` from any positive-weight bottom triple. -/
theorem exists_bot_opposite_pair (h : StepExtremalCore K μ one W β A w) :
    ∃ y z : Fin K, 0 < W y z ∧ degree μ W y + degree μ W z = β - minDeg h.hK μ W := by
  obtain ⟨y, z, htri⟩ := exists_botAnchor_triple h
  rcases htri with ht | ht | ht
  · have ⟨occ,eq⟩ := tight_of_weight_pos h.face ht
    exact ⟨y,z,occ.2.1,by dsimp [slots] at eq; unfold minDeg; grind only⟩
  · have ⟨occ,eq⟩ := tight_of_weight_pos h.face ht
    exact ⟨z,y,occ.2.2,by dsimp [slots] at eq; unfold minDeg; grind only⟩
  · have ⟨occ,eq⟩ := tight_of_weight_pos h.face ht
    exact ⟨y,z,occ.1,by dsimp [slots] at eq; unfold minDeg; grind only⟩

theorem t_le_maxDeg (h : StepExtremalCore K μ one W β A w) :
    β - minDeg h.hK μ W - maxDeg h.hK μ W ≤ maxDeg h.hK μ W := by
  obtain ⟨y, z, _, hsum⟩ := exists_bot_opposite_pair h
  have hy := le_maxDeg h.hK μ W y
  have hz := le_maxDeg h.hK μ W z
  grind only

/-- Top-row degree bound: `maxDeg - c ≤ 2 * s`. -/
theorem maxDeg_sub_c_le_two_s (h : StepExtremalCore K μ one W β A w) :
    maxDeg h.hK μ W - (density μ W - β * totalMarkedMass w) ≤ 2 * totalMarkedMass w := by
  let h0 := topAnchor h.hK μ W
  have hrow := mean_price_mul_W h.toStepKKTCore h0
  rw [h.equalRowCost h0] at hrow
  have hmarg := paid_marginal_eq h.toStepKKTCore (W h0)
  have hle : tripleIntegral (weightAt w) (fun t => slots t (W h0)) ≤
      tripleIntegral (weightAt w) (fun _ => (2 : R)) :=
    tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) fun t ht =>
      top_slots_le_two h.toStepKKTCore rfl ht
  have hconst : tripleIntegral (weightAt w) (fun _ => (2 : R)) = 2 * totalMarkedMass w := by
    rw [h.face.total, ← tripleIntegral_scale]
    exact tripleIntegral_congr fun _ => by grind only
  rw [hconst, hmarg, hrow] at hle
  exact hle

/-- Exact identity for the deficit-degree moment `V₀`:
`mean μ ((q - p) * (D - deg)) = (q - 3*s)*(D - density) - (3*density - β)*s`.
At `density = 1/2`, this equals `(q - 3*s)*(D - 1/2) - (3/2 - β)*s ≥ 0`. -/
theorem V0_mean_eq (h : StepExtremalCore K μ one W β A w) :
    let q := price μ w (botAnchor h.hK μ W)
    let D := maxDeg h.hK μ W
    let s := totalMarkedMass w
    mean μ (fun i => (q - price μ w i) * (D - degree μ W i)) =
      (q - 3 * s) * (D - density μ W) - (3 * density μ W - β) * s := by
  dsimp only
  let q := price μ w (botAnchor h.hK μ W)
  let D := maxDeg h.hK μ W
  let s := totalMarkedMass w
  have hexp : mean μ (fun i => (q - price μ w i) * (D - degree μ W i)) =
      mean μ (fun i => q * D - q * degree μ W i) -
      mean μ (fun i => D * price μ w i - price μ w i * degree μ W i) := by
    rw [← mean_sub]
    exact mean_congr fun i => by grind only
  rw [hexp, mean_sub, mean_sub, mean_const μ one (q * D), mean_scale, mean_scale,
    price_mean_eq_three_s h.toStepKKTCore, mean_price_mul_deg h.toStepKKTCore]
  change q * D - q * density μ W - (D * (3 * s) - β * s) = _
  grind only

theorem V0_nonneg_of_core (h : StepExtremalCore K μ one W β A w) :
    let q := price μ w (botAnchor h.hK μ W)
    let D := maxDeg h.hK μ W
    let s := totalMarkedMass w
    0 ≤ (q - 3 * s) * (D - density μ W) - (3 * density μ W - β) * s := by
  dsimp only
  rw [← V0_mean_eq h]
  refine mean_nonneg (μ_nonneg_of_core h.toStepKKTCore) fun i => ?_
  have h1 := h.priceCeiling i
  have h2 := le_maxDeg h.hK μ W i
  exact OrderedRing.mul_nonneg (by grind only) (by grind only)

/-- Exact identity for the pair-uncovered deficit moment `K` on any opposite
bottom pair `(y, z)` with `0 < W y z` and `deg y + deg z = β - m = D + t`:
`mean μ ((q - p) * (1 - W y - W z)) = (1 - q)*(D + t - 1) - (3 - 2*β)*s - 2*(density - 1/2)`.
At `density = 1/2`, this equals `(1 - q)*(D + t - 1) - 2*(3/2 - β)*s ≥ 0`. -/
theorem K_pair_mean_eq (h : StepExtremalCore K μ one W β A w)
    {y z : Fin K} (hsum : degree μ W y + degree μ W z = β - minDeg h.hK μ W) :
    let q := price μ w (botAnchor h.hK μ W)
    let s := totalMarkedMass w
    let c := density μ W - β * s
    mean μ (fun i => (q - price μ w i) * (1 - W y i - W z i)) =
      (1 - q) * (β - minDeg h.hK μ W - 1) + 1 - 2 * c - 3 * s := by
  dsimp only
  let q := price μ w (botAnchor h.hK μ W)
  let s := totalMarkedMass w
  have hexp : mean μ (fun i => (q - price μ w i) * (1 - W y i - W z i)) =
      mean μ (fun i => q - q * W y i - q * W z i) -
      mean μ (fun i => price μ w i - price μ w i * W y i - price μ w i * W z i) := by
    rw [← mean_sub]
    exact mean_congr fun i => by grind only
  rw [hexp, mean_sub, mean_sub, mean_sub, mean_sub, mean_const μ one q,
    mean_scale, mean_scale, price_mean_eq_three_s h.toStepKKTCore,
    mean_price_mul_W h.toStepKKTCore y, mean_price_mul_W h.toStepKKTCore z,
    h.equalRowCost y, h.equalRowCost z]
  change q - q * degree μ W y - q * degree μ W z -
    (3 * s - (degree μ W y - (density μ W - β * s)) -
      (degree μ W z - (density μ W - β * s))) = _
  grind only

theorem K_pair_integrand_nonneg (h : StepExtremalCore K μ one W β A w)
    {y z : Fin K} (hyz : 0 < W y z)
    (hsum : degree μ W y + degree μ W z = β - minDeg h.hK μ W) (i : Fin K) :
    0 ≤ (price μ w (botAnchor h.hK μ W) - price μ w i) * (1 - W y i - W z i) := by
  by_cases hm : degree μ W i = minDeg h.hK μ W
  · rw [h.botPriceEq i hm]; grind only
  · have hgt : minDeg h.hK μ W < degree μ W i := by
      have := minDeg_le h.hK μ W i; grind only
    have hdisj : W y i + W z i ≤ 1 :=
      exterior_disjoint_of_core h.toStepKKTCore hyz (by grind only)
    have hp := h.priceCeiling i
    exact OrderedRing.mul_nonneg (by grind only) (by grind only)

theorem K_nonneg_of_half (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2) :
    let q := price μ w (botAnchor h.hK μ W)
    let g := β - minDeg h.hK μ W - 1
    let d := 3 / 2 - β
    let s := totalMarkedMass w
    2 * d * s ≤ (1 - q) * g := by
  dsimp only
  obtain ⟨y, z, hyz, hsum⟩ := exists_bot_opposite_pair h
  have hnn : 0 ≤ mean μ (fun i => (price μ w (botAnchor h.hK μ W) - price μ w i) *
      (1 - W y i - W z i)) :=
    mean_nonneg (μ_nonneg_of_core h.toStepKKTCore) (K_pair_integrand_nonneg h hyz hsum)
  rw [K_pair_mean_eq h hsum, hdensEq] at hnn
  grind only

theorem one_lt_D_add_t_of_half (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2) :
    1 < β - minDeg h.hK μ W := by
  have hK := K_nonneg_of_half h hdensEq
  have hq := (q_ge_half_lt_one h).2
  have hs := h.hs
  have hβ := h.hβ
  have hpos : 0 < 2 * (3 / 2 - β) * totalMarkedMass w :=
    OrderedRing.mul_pos (by grind only) hs
  have hApos : 0 < 1 - price μ w (botAnchor h.hK μ W) := by grind only
  apply Std.not_le.mp; intro hle
  have hmul : (1 - price μ w (botAnchor h.hK μ W)) * (β - minDeg h.hK μ W - 1) ≤ 0 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show β - minDeg h.hK μ W - 1 ≤ 0 by grind only)
      (Std.le_of_lt hApos)
    grind only
  grind only

/-- If `deg h' = D` and `deg i > t := β - m - D`, then `W h' i = 0`. -/
theorem highMiss_of_half (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2)
    {h' i : Fin K} (hh' : degree μ W h' = maxDeg h.hK μ W)
    (hi : β - minDeg h.hK μ W - maxDeg h.hK μ W < degree μ W i) :
    W h' i = 0 := by
  apply Std.le_antisymm _ (h.feas.2.1 h' i).1
  apply Std.not_lt.mp; intro hpos
  have hgt1 : 1 < degree μ W h' + degree μ W i := by
    have := one_lt_D_add_t_of_half h hdensEq
    rw [hh']; grind only
  have hmean : mean μ (fun _ => (1 : R)) < mean μ (fun j => W h' j + W i j) := by
    rw [mean_const μ one 1, mean_add]
    exact hgt1
  obtain ⟨j, _, hj⟩ := exists_lt_of_mean_lt (μ_nonneg_of_core h.toStepKKTCore) hmean
  have hhj : 0 < W h' j := by have := (h.feas.2.1 i j).2; grind only
  have hij : 0 < W i j := by have := (h.feas.2.1 h' j).2; grind only
  have hcap := h.feas.2.2 (h', i, j) ⟨hpos, hij, by rw [h.feas.1]; exact hhj⟩
  have hmj := minDeg_le h.hK μ W j
  unfold slots at hcap
  rw [hh'] at hcap
  grind only

/-- Exact unconditional proof of `minDeg < t := β - minDeg - maxDeg` for every
`β ≤ 14641 / 10000` (covering both `β ≤ 263/182` and `β ≤ 183/125`) via the
`2√3 - 2 > 14641/10000` quadratic discriminant bound. -/
theorem minDeg_lt_t_of_le_14641 (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2) (hβ : β ≤ 14641 / 10000) :
    minDeg h.hK μ W < β - minDeg h.hK μ W - maxDeg h.hK μ W := by
  have opp := StepKKTToMasterSelectedBridge.faceKKT_opposite_unconditional h.hK h.hμ one h.feas h.face h.hs h.hdens h.hβ
  have td := t_le_maxDeg h
  have cov := StepKKTToMasterSelectedBridge.density_le_topCoverage h.hK h.hμ one h.feas (by grind only) td
  have Dpos := (minDeg_lt_half_lt_maxDeg h.toStepKKTCore).2
  apply Std.not_le.mp
  intro tm
  let D := maxDeg h.hK μ W
  let t := β - minDeg h.hK μ W - D
  have mul := OrderedRing.mul_le_mul_of_nonneg_left (show 2*t+D ≤ β by grind only)
    (show 0 ≤ D by grind only)
  have bound : 1 ≤ D*(2+β-3*D) := by rw [hdensEq] at cov; grind only
  have zero : 0 ≤ minDeg h.hK μ W := mean_nonneg (μ_nonneg_of_core h.toStepKKTCore)
    (fun i => (h.feas.2.1 (botAnchor h.hK μ W) i).1)
  exact ExtremalPriceCeilingAndBottomLaws.quadratic_coverage_obstruction (by grind only) hβ bound
/-- Exact `V` moment identity at `density = 1/2`:
`mean μ ((q - p) * ((D - deg) - (D - t) * W h0)) = V ≥ 0`. -/
theorem V_nonneg_of_half (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2) :
    let q := price μ w (botAnchor h.hK μ W)
    let D := maxDeg h.hK μ W
    let m := minDeg h.hK μ W
    let t := β - m - D
    let d := 3 / 2 - β
    let s := totalMarkedMass w
    let c := 1 / 2 - β * s
    0 ≤ (D - 1 / 2) * (q - 3 * s) - d * s - (D - t) * (c - (1 - q) * D) := by
  dsimp only
  let q := price μ w (botAnchor h.hK μ W)
  let D := maxDeg h.hK μ W
  let m := minDeg h.hK μ W
  let t := β - m - D
  let h0 := topAnchor h.hK μ W
  have htD : t ≤ D := t_le_maxDeg h
  have hnn : 0 ≤ mean μ (fun i => (q - price μ w i) * ((D - degree μ W i) - (D - t) * W h0 i)) := by
    refine mean_nonneg (μ_nonneg_of_core h.toStepKKTCore) fun i => ?_
    have hp := h.priceCeiling i
    refine OrderedRing.mul_nonneg (by grind only) ?_
    by_cases hW : 0 < W h0 i
    · have hle_t : degree μ W i ≤ t := by
        apply Std.not_lt.mp; intro hgt
        have hz := highMiss_of_half h hdensEq rfl hgt
        rw [hz] at hW; exact Std.lt_irrefl hW
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left (h.feas.2.1 h0 i).2
        (show 0 ≤ D - t by grind only)
      grind only
    · have hz : W h0 i = 0 := Std.le_antisymm (Std.not_lt.mp hW) (h.feas.2.1 h0 i).1
      rw [hz]; have := le_maxDeg h.hK μ W i; grind only
  have heq : mean μ (fun i => (q - price μ w i) * ((D - degree μ W i) - (D - t) * W h0 i)) =
      mean μ (fun i => (q - price μ w i) * (D - degree μ W i)) -
      (D - t) * mean μ (fun i => (q - price μ w i) * W h0 i) := by
    rw [← mean_scale, ← mean_sub]
    exact mean_congr fun i => by grind only
  have hWh0 : mean μ (fun i => (q - price μ w i) * W h0 i) =
      (1 / 2 - β * totalMarkedMass w) - (1 - q) * D := by
    have h1 : mean μ (fun i => (q - price μ w i) * W h0 i) =
        mean μ (fun i => q * W h0 i) - mean μ (fun i => price μ w i * W h0 i) := by
      rw [← mean_sub]; exact mean_congr fun i => by grind only
    rw [h1, mean_scale, mean_price_mul_W h.toStepKKTCore h0, h.equalRowCost h0, hdensEq]
    change q * D - (D - (1 / 2 - β * totalMarkedMass w)) = _
    grind only
  rw [heq, V0_mean_eq h, hWh0, hdensEq] at hnn
  grind only

/-- Pointwise blocked-star positivity: `c - q * m = mean μ (max (1 - q - p) 0) ≥ 0`
and the excess moment bounds `E ≥ 0`, `(3*x + d)*s ≤ A*x + (D - m)*E`, and
`A*(1/2 - m) - (β - 3*m)*s ≤ (D - m)*(c - q*m)`. -/
theorem Gamma_and_excess_of_half (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2) :
    let q := price μ w (botAnchor h.hK μ W)
    let A0 := 1 - q
    let D := maxDeg h.hK μ W
    let m := minDeg h.hK μ W
    let d := 3 / 2 - β
    let s := totalMarkedMass w
    let c := 1 / 2 - β * s
    let Γ := c - q * m
    let E := 3 * s - A0 + Γ
    0 ≤ Γ ∧ 0 ≤ E ∧
      (3 * (D - 1 / 2) + d) * s ≤ A0 * (D - 1 / 2) + (D - m) * E ∧
      A0 * (1 / 2 - m) - (β - 3 * m) * s ≤ (D - m) * Γ := by
  dsimp only
  let l := botAnchor h.hK μ W
  let q := price μ w l
  let A0 := 1 - q
  let D := maxDeg h.hK μ W
  let m := minDeg h.hK μ W
  let d := 3 / 2 - β
  let s := totalMarkedMass w
  let c := 1 / 2 - β * s
  let posPart : R → R := fun r => if 0 ≤ r then r else 0
  have hstar_eq (i : Fin K) : W l i * (A0 - price μ w i) = posPart (A0 - price μ w i) := by
    by_cases cheap : price μ w l + price μ w i < 1
    · have yes : Allowed W A l i := Classical.byContradiction fun no =>
        Std.not_lt_of_ge (h.botBlockedCheap i no) cheap
      have full := ((h.face.anchors l).2.filling i).1 yes (by grind only)
      change W l i = 1 at full
      rw [full]; unfold posPart; rw [ite_eq_left (by dsimp [A0,q]; grind only)]; grind only
    · have ge := Std.not_lt.mp cheap
      by_cases pos : 0 < W l i
      · have le := h.face.signs.occupied l i pos
        have eq : A0-price μ w i = 0 := by dsimp [A0,q]; grind only
        rw [eq]; unfold posPart; rw [ite_eq_left (Std.le_refl _)]; grind only
      · have zero := Std.le_antisymm (Std.not_lt.mp pos) (h.feas.2.1 l i).1
        rw [zero]; unfold posPart; split <;> dsimp [A0,q] at * <;> grind only
  -- Now integrate `W l i * (A0 - p i) = posPart (A0 - p i)`:
  have hΓ_eq : mean μ (fun i => posPart (A0 - price μ w i)) = c - q * m := by
    have h1 : mean μ (fun i => posPart (A0 - price μ w i)) =
        mean μ (fun i => W l i * (A0 - price μ w i)) :=
      mean_congr fun i => (hstar_eq i).symm
    have h2 : mean μ (fun i => W l i * (A0 - price μ w i)) =
        mean μ (fun i => W l i * (1 - price μ w i)) - mean μ (fun i => q * W l i) := by
      rw [← mean_sub]; exact mean_congr fun i => by grind only
    rw [h1, h2, mean_scale]
    change rowCost μ W (price μ w) l - q * degree μ W l = c - q * m
    rw [h.equalRowCost l, hdensEq]; rfl
  have hpos_nn : ∀ r : R, 0 ≤ posPart r := fun r => by
    dsimp only [posPart]; split <;> grind only
  have hΓ_nn : 0 ≤ c - q * m := by
    rw [← hΓ_eq]
    exact mean_nonneg (μ_nonneg_of_core h.toStepKKTCore) fun i => hpos_nn _
  -- Similarly `posPart (p i - A0) - posPart (A0 - p i) = p i - A0`!
  have hE_eq : mean μ (fun i => posPart (price μ w i - A0)) = 3 * s - A0 + (c - q * m) := by
    have hdiff : mean μ (fun i => posPart (price μ w i - A0)) -
        mean μ (fun i => posPart (A0 - price μ w i)) =
        mean μ (fun i => price μ w i) - mean μ (fun _ => A0) := by
      rw [← mean_sub, ← mean_sub]
      refine mean_congr fun i => ?_
      dsimp only [posPart]
      by_cases hle : A0 ≤ price μ w i
      · rw [ite_eq_left (by grind only)]
        by_cases heq : price μ w i = A0
        · rw [heq, ite_eq_left (by grind only)]; grind only
        · rw [ite_eq_right (by grind only)]; grind only
      · rw [ite_eq_right (by grind only), ite_eq_left (by grind only)]; grind only
    rw [hΓ_eq, price_mean_eq_three_s h.toStepKKTCore, mean_const μ one A0] at hdiff
    grind only
  have hE_nn : 0 ≤ 3 * s - A0 + (c - q * m) := by
    rw [← hE_eq]
    exact mean_nonneg (μ_nonneg_of_core h.toStepKKTCore) fun i => hpos_nn _
  -- Excess moment bound: `(D - deg i) * p i ≤ (D - deg i) * A0 + (D - m) * posPart (p i - A0)`
  have hexcess : (3 * (D - 1 / 2) + d) * s ≤ A0 * (D - 1 / 2) + (D - m) * (3 * s - A0 + (c - q * m)) := by
    have hpt : ∀ i, (D - degree μ W i) * price μ w i ≤
        (D - degree μ W i) * A0 + (D - m) * posPart (price μ w i - A0) := fun i => by
      have hd1 : 0 ≤ D - degree μ W i := by have := le_maxDeg h.hK μ W i; grind only
      have hd2 : D - degree μ W i ≤ D - m := by have := minDeg_le h.hK μ W i; grind only
      dsimp only [posPart]
      by_cases hle : 0 ≤ price μ w i - A0
      · rw [ite_eq_left hle]
        have := OrderedRing.mul_le_mul_of_nonneg_right hd2 hle
        grind only
      · rw [ite_eq_right hle]
        have := OrderedRing.mul_le_mul_of_nonneg_left (show price μ w i ≤ A0 by grind only) hd1
        grind only
    have hm := mean_mono (μ_nonneg_of_core h.toStepKKTCore) hpt
    have hlhs : mean μ (fun i => (D - degree μ W i) * price μ w i) =
        D * (3 * s) - β * s := by
      have h1 : mean μ (fun i => (D - degree μ W i) * price μ w i) =
          mean μ (fun i => D * price μ w i) - mean μ (fun i => price μ w i * degree μ W i) := by
        rw [← mean_sub]; exact mean_congr fun i => by grind only
      rw [h1, mean_scale, price_mean_eq_three_s h.toStepKKTCore, mean_price_mul_deg h.toStepKKTCore]
    have hrhs : mean μ (fun i => (D - degree μ W i) * A0 + (D - m) * posPart (price μ w i - A0)) =
        A0 * (D - 1 / 2) + (D - m) * (3 * s - A0 + (c - q * m)) := by
      rw [mean_add, mean_scale, hE_eq]
      have h1 : mean μ (fun i => (D - degree μ W i) * A0) =
          mean μ (fun _ => D * A0) - mean μ (fun i => A0 * degree μ W i) := by
        rw [← mean_sub]; exact mean_congr fun i => by grind only
      rw [h1, mean_const μ one (D * A0), mean_scale]
      change D * A0 - A0 * density μ W + _ = _
      rw [hdensEq]; grind only
    rw [hlhs, hrhs] at hm
    grind only
  -- Affine Gamma bound: `(deg i - m) * (A0 - p i) ≤ (D - m) * posPart (A0 - p i)`
  have haff : A0 * (1 / 2 - m) - (β - 3 * m) * s ≤ (D - m) * (c - q * m) := by
    have hpt : ∀ i, (degree μ W i - m) * (A0 - price μ w i) ≤
        (D - m) * posPart (A0 - price μ w i) := fun i => by
      have hd1 : 0 ≤ degree μ W i - m := by have := minDeg_le h.hK μ W i; grind only
      have hd2 : degree μ W i - m ≤ D - m := by have := le_maxDeg h.hK μ W i; grind only
      dsimp only [posPart]
      by_cases hle : 0 ≤ A0 - price μ w i
      · rw [ite_eq_left hle]
        exact OrderedRing.mul_le_mul_of_nonneg_right hd2 hle
      · rw [ite_eq_right hle]
        have := OrderedRing.mul_le_mul_of_nonneg_left (show A0 - price μ w i ≤ 0 by grind only) hd1
        grind only
    have hm := mean_mono (μ_nonneg_of_core h.toStepKKTCore) hpt
    have hlhs : mean μ (fun i => (degree μ W i - m) * (A0 - price μ w i)) =
        A0 * (1 / 2 - m) - (β - 3 * m) * s := by
      have h1 : mean μ (fun i => (degree μ W i - m) * (A0 - price μ w i)) =
          mean μ (fun i => A0 * degree μ W i - m * A0) -
          mean μ (fun i => price μ w i * degree μ W i - m * price μ w i) := by
        rw [← mean_sub]; exact mean_congr fun i => by grind only
      rw [h1, mean_sub, mean_sub, mean_scale, mean_const μ one (m * A0),
        mean_price_mul_deg h.toStepKKTCore, mean_scale, price_mean_eq_three_s h.toStepKKTCore]
      change A0 * density μ W - m * A0 - (β * s - m * (3 * s)) = _
      rw [hdensEq]; grind only
    rw [hlhs, mean_scale, hΓ_eq] at hm
    exact hm
  exact ⟨hΓ_nn, hE_nn, hexcess, haff⟩

/-!
### Bottom-Paid Effective Overlap Engine (`botPaid`, `K_bot`, `R_bot`)
Works directly on finite steps WITHOUT requiring bottom twins.
-/

open Classical in
noncomputable def botPaid (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R)
    (w : List (R × Triple K)) : R :=
  mean μ (fun k => if degree μ W k = minDeg hK μ W then price μ w k else 0)

open Classical in
noncomputable def K_bot (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R)
    (w : List (R × Triple K)) (y : Fin K) : R :=
  mean μ (fun k => if degree μ W k = minDeg hK μ W then price μ w k * W y k else 0)

open Classical in
noncomputable def R_bot (hK : 0 < K) (μ : Fin K → R) (W : Kernel K R)
    (w : List (R × Triple K)) (y : Fin K) : R :=
  botPaid hK μ W w - K_bot hK μ W w y

theorem botPaid_pos (h : StepExtremalCore K μ one W β A w) :
    0 < botPaid h.hK μ W w := by
  let l := botAnchor h.hK μ W
  have hnn : ∀ k, 0 ≤ μ k * (if degree μ W k = minDeg h.hK μ W then price μ w k else 0) :=
    fun k => OrderedRing.mul_nonneg (μ_nonneg_of_core h.toStepKKTCore k) (by
      split
      · exact price_nonneg_of_core h.toStepKKTCore k
      · exact Std.le_refl 0)
  have hlpos : 0 < μ l * (if degree μ W l = minDeg h.hK μ W then price μ w l else 0) := by
    rw [ite_eq_left (show degree μ W l = minDeg h.hK μ W from rfl)]
    exact OrderedRing.mul_pos (h.hμ l) (by have := (q_ge_half_lt_one h).1; grind only)
  exact (fsum_pos_iff hnn).mpr ⟨l,hlpos⟩

theorem K_bot_bounds (h : StepKKTCore K μ one W β A w) (y : Fin K) :
    0 ≤ K_bot h.hK μ W w y ∧ K_bot h.hK μ W w y ≤ botPaid h.hK μ W w := by
  refine ⟨mean_nonneg (μ_nonneg_of_core h) fun k => ?_,
    mean_mono (μ_nonneg_of_core h) fun k => ?_⟩
  · split
    · exact OrderedRing.mul_nonneg (price_nonneg_of_core h k) (h.feas.2.1 y k).1
    · exact Std.le_refl 0
  · split
    · have := OrderedRing.mul_le_mul_of_nonneg_left (h.feas.2.1 y k).2 (price_nonneg_of_core h k)
      grind only
    · exact Std.le_refl 0

theorem R_bot_bounds (h : StepKKTCore K μ one W β A w) (y : Fin K) :
    0 ≤ R_bot h.hK μ W w y ∧ R_bot h.hK μ W w y ≤ botPaid h.hK μ W w := by
  obtain ⟨h0, h1⟩ := K_bot_bounds h y
  unfold R_bot; grind only

theorem mean_price_mul_K_bot (h : StepExtremalCore K μ one W β A w) :
    mean μ (fun y => price μ w y * K_bot h.hK μ W w y) =
      botPaid h.hK μ W w * (minDeg h.hK μ W - (density μ W - β * totalMarkedMass w)) := by
  have h1 : mean μ (fun y => price μ w y * K_bot h.hK μ W w y) =
      mean μ (fun y => mean μ (fun k =>
        if degree μ W k = minDeg h.hK μ W then price μ w k * (price μ w y * W k y) else 0)) := by
    refine mean_congr fun y => ?_
    unfold K_bot
    rw [← mean_scale]
    refine mean_congr fun k => ?_
    split
    · rw [h.feas.1 y k]; grind only
    · grind only
  rw [h1, mean_swap]
  have h2 : mean μ (fun k => mean μ (fun y =>
        if degree μ W k = minDeg h.hK μ W then price μ w k * (price μ w y * W k y) else 0)) =
      mean μ (fun k => (if degree μ W k = minDeg h.hK μ W then price μ w k else 0) *
        (minDeg h.hK μ W - (density μ W - β * totalMarkedMass w))) := by
    refine mean_congr fun k => ?_
    by_cases hm : degree μ W k = minDeg h.hK μ W
    · simp only [hm, ite_true]
      rw [mean_scale, mean_price_mul_W h.toStepKKTCore k, h.equalRowCost k, hm]
    · simp only [hm, ite_false]
      rw [mean_const μ one 0]; grind only
  rw [h2]
  have hsc := mean_scale μ (minDeg h.hK μ W - (density μ W - β * totalMarkedMass w))
    (fun k => if degree μ W k = minDeg h.hK μ W then price μ w k else 0)
  unfold botPaid
  rw [CommSemiring.mul_comm (mean μ _), ←hsc]
  exact mean_congr fun _ => CommSemiring.mul_comm _ _

/-- Exact pair-budget identity for ANY pair `(y, z)` with `deg y + deg z = β - m`
at `density = 1/2`:
`K_bot y + K_bot z - botPaid - e = mean μ (1_{deg > m} * p * (1 - W y - W z))`.
No bottom twins are required. -/
theorem pair_budget_exact (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2)
    {y z : Fin K} (hsum : degree μ W y + degree μ W z = β - minDeg h.hK μ W) :
    let e := (β - minDeg h.hK μ W - 1) - 2 * (3 / 2 - β) * totalMarkedMass w
    K_bot h.hK μ W w y + K_bot h.hK μ W w z - botPaid h.hK μ W w - e =
      mean μ (fun k => if degree μ W k = minDeg h.hK μ W then 0
        else price μ w k * (1 - W y k - W z k)) := by
  dsimp only
  have htot : mean μ (fun k => price μ w k * (1 - W y k - W z k)) =
      -((β - minDeg h.hK μ W - 1) - 2 * (3 / 2 - β) * totalMarkedMass w) := by
    have h1 : mean μ (fun k => price μ w k * (1 - W y k - W z k)) =
        mean μ (price μ w) - mean μ (fun k => price μ w k * W y k) -
        mean μ (fun k => price μ w k * W z k) := by
      rw [← mean_sub, ← mean_sub]
      exact mean_congr fun k => by grind only
    rw [h1, price_mean_eq_three_s h.toStepKKTCore,
      mean_price_mul_W h.toStepKKTCore y, mean_price_mul_W h.toStepKKTCore z,
      h.equalRowCost y, h.equalRowCost z, hdensEq]
    grind only
  have hsplit : mean μ (fun k => price μ w k * (1 - W y k - W z k)) =
      mean μ (fun k => if degree μ W k = minDeg h.hK μ W
        then price μ w k * (1 - W y k - W z k) else 0) +
      mean μ (fun k => if degree μ W k = minDeg h.hK μ W then 0
        else price μ w k * (1 - W y k - W z k)) := by
    rw [← mean_add]
    exact mean_congr fun k => by split <;> grind only
  have hbot : mean μ (fun k => if degree μ W k = minDeg h.hK μ W
        then price μ w k * (1 - W y k - W z k) else 0) =
      botPaid h.hK μ W w - K_bot h.hK μ W w y - K_bot h.hK μ W w z := by
    unfold botPaid K_bot
    rw [← mean_sub, ← mean_sub]
    exact mean_congr fun k => by split <;> grind only
  rw [hsplit, hbot] at htot
  grind only

theorem pair_K_bot_ge (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2)
    {y z : Fin K} (hyz : 0 < W y z)
    (hsum : degree μ W y + degree μ W z = β - minDeg h.hK μ W) :
    let e := (β - minDeg h.hK μ W - 1) - 2 * (3 / 2 - β) * totalMarkedMass w
    botPaid h.hK μ W w + e ≤ K_bot h.hK μ W w y + K_bot h.hK μ W w z := by
  dsimp only
  have heq := pair_budget_exact h hdensEq hsum
  have hnn : 0 ≤ mean μ (fun k => if degree μ W k = minDeg h.hK μ W then 0
      else price μ w k * (1 - W y k - W z k)) := by
    refine mean_nonneg (μ_nonneg_of_core h.toStepKKTCore) fun k => ?_
    by_cases hm : degree μ W k = minDeg h.hK μ W
    · rw [ite_eq_left hm]; exact Std.le_refl 0
    · rw [ite_eq_right hm]
      have hgt : minDeg h.hK μ W < degree μ W k := by have := minDeg_le h.hK μ W k; grind only
      have hdisj := exterior_disjoint_of_core h.toStepKKTCore (c := k) hyz (by grind only)
      exact OrderedRing.mul_nonneg (price_nonneg_of_core h.toStepKKTCore k) (by grind only)
  grind only

theorem e_le_botPaid (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2) :
    (β - minDeg h.hK μ W - 1) - 2 * (3 / 2 - β) * totalMarkedMass w ≤ botPaid h.hK μ W w := by
  obtain ⟨y, z, hyz, hsum⟩ := exists_bot_opposite_pair h
  have hge := pair_K_bot_ge h hdensEq hyz hsum
  have hy := (K_bot_bounds h.toStepKKTCore y).2
  have hz := (K_bot_bounds h.toStepKKTCore z).2
  grind only

/-- Whenever `minDeg < t := β - minDeg - maxDeg`, NO positive-weight tight triple
has two bottom vertices. -/
theorem no_two_bot_of_m_lt_t (h : StepKKTCore K μ one W β A w)
    (hmt : minDeg h.hK μ W < β - minDeg h.hK μ W - maxDeg h.hK μ W)
    {t : Triple K} (ht : 0 < weightAt w t) :
    ¬ (degree μ W t.1 = minDeg h.hK μ W ∧ degree μ W t.2.1 = minDeg h.hK μ W) ∧
    ¬ (degree μ W t.2.1 = minDeg h.hK μ W ∧ degree μ W t.2.2 = minDeg h.hK μ W) ∧
    ¬ (degree μ W t.2.2 = minDeg h.hK μ W ∧ degree μ W t.1 = minDeg h.hK μ W) := by
  have hsum := (tight_of_weight_pos h.face ht).2
  have h1 := le_maxDeg h.hK μ W t.1
  have h2 := le_maxDeg h.hK μ W t.2.1
  have h3 := le_maxDeg h.hK μ W t.2.2
  unfold slots at hsum
  refine ⟨fun ⟨a, b⟩ => by grind only, fun ⟨a, b⟩ => by grind only, fun ⟨a, b⟩ => by grind only⟩

/-- Under `m < t`, `botPaid = massU + massR` and every positive-weight bottom
triple contributes `1` bottom slot and has opposite pair sum `β - m`. -/
theorem botPaid_eq_u_add_r (h : StepKKTCore K μ one W β A w)
    (hmt : minDeg h.hK μ W < β - minDeg h.hK μ W - maxDeg h.hK μ W) :
    botPaid h.hK μ W w = massU h.hK μ W w + massR h.hK μ W w := by
  exact StepKKTToMasterSelectedBridge.faceKKT_bottomPaid_eq_massU_add_massR h.hK h.hμ h.face (by grind only)

theorem mass_nonneg_and_sum (h : StepKKTCore K μ one W β A w) :
    0 ≤ massU h.hK μ W w ∧ 0 ≤ massQ h.hK μ W w ∧ 0 ≤ massR h.hK μ W w ∧ 0 ≤ massW h.hK μ W w ∧
    massU h.hK μ W w + massQ h.hK μ W w + massR h.hK μ W w + massW h.hK μ W w =
      totalMarkedMass w := by
  exact StepKKTToMasterSelectedBridge.faceKKT_mass_partition h.hK h.face

/-- On every positive-weight bottom triple `t` (when `m < t`), `slots t K_bot ≥ botPaid + e`. -/
theorem slots_K_bot_ge_on_hasBot (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2)
    {t : Triple K} (ht : 0 < weightAt w t) (hb : hasBot h.hK μ W t) :
    let e := (β - minDeg h.hK μ W - 1) - 2 * (3 / 2 - β) * totalMarkedMass w
    botPaid h.hK μ W w + e ≤ slots t (K_bot h.hK μ W w) := by
  dsimp only
  have htg := tight_of_weight_pos h.face ht
  have hsum := htg.2
  have hocc := htg.1
  have k1 := (K_bot_bounds h.toStepKKTCore t.1).1
  have k2 := (K_bot_bounds h.toStepKKTCore t.2.1).1
  have k3 := (K_bot_bounds h.toStepKKTCore t.2.2).1
  unfold slots at hsum ⊢
  rcases hb with h1 | h2 | h3
  · have := pair_K_bot_ge h hdensEq hocc.2.1 (by grind only)
    grind only
  · have := pair_K_bot_ge h hdensEq hocc.2.2 (by grind only)
    grind only
  · have := pair_K_bot_ge h hdensEq hocc.1 (by grind only)
    grind only

theorem botPaid_add_e_le_m_sub_c (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2)
    (hmt : minDeg h.hK μ W < β - minDeg h.hK μ W - maxDeg h.hK μ W) :
    let b := botPaid h.hK μ W w
    let e := (β - minDeg h.hK μ W - 1) - 2 * (3 / 2 - β) * totalMarkedMass w
    let c := 1 / 2 - β * totalMarkedMass w
    b + e ≤ minDeg h.hK μ W - c := by
  dsimp only
  let b := botPaid h.hK μ W w
  let e := (β - minDeg h.hK μ W - 1) - 2 * (3 / 2 - β) * totalMarkedMass w
  let c := 1 / 2 - β * totalMarkedMass w
  have hbpos : 0 < b := botPaid_pos h
  have htot := mean_price_mul_K_bot h
  rw [hdensEq, ← paid_marginal_eq h.toStepKKTCore (K_bot h.hK μ W w)] at htot
  have hle : tripleIntegral (weightAt w) (fun t => if hasBot h.hK μ W t then b + e else 0) ≤
      tripleIntegral (weightAt w) (fun t => slots t (K_bot h.hK μ W w)) := by
    refine tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) fun t ht => ?_
    by_cases hb : hasBot h.hK μ W t
    · rw [ite_eq_left hb]
      exact slots_K_bot_ge_on_hasBot h hdensEq ht hb
    · rw [ite_eq_right hb]
      unfold slots
      have k1 := (K_bot_bounds h.toStepKKTCore t.1).1
      have k2 := (K_bot_bounds h.toStepKKTCore t.2.1).1
      have k3 := (K_bot_bounds h.toStepKKTCore t.2.2).1
      grind only
  have hbot_int : tripleIntegral (weightAt w) (fun t => if hasBot h.hK μ W t then b + e else 0) =
      (b + e) * b := by
    have h1 : tripleIntegral (weightAt w) (fun t => if hasBot h.hK μ W t then b + e else 0) =
        (b + e) * tripleIntegral (weightAt w) (fun t => if hasBot h.hK μ W t then (1 : R) else 0) := by
      rw [← tripleIntegral_scale]
      exact tripleIntegral_congr fun t => by split <;> grind only
    have h2 : tripleIntegral (weightAt w) (fun t => if hasBot h.hK μ W t then (1 : R) else 0) =
        massU h.hK μ W w + massR h.hK μ W w := by
      unfold massU massR
      rw [← tripleIntegral_add]
      refine tripleIntegral_congr fun t => ?_
      by_cases ht : hasTop h.hK μ W t <;> by_cases hb : hasBot h.hK μ W t <;>
        simp only [ht, hb, and_true, and_false, not_true_eq_false, not_false_eq_true,
          ite_true, ite_false] <;> grind only
    rw [h1, h2, ← botPaid_eq_u_add_r h.toStepKKTCore hmt]
  rw [hbot_int, htot] at hle
  exact cancel_pos hbpos (by grind only)

end MomentCore


section Field1Preselection

variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

/-- The two missed-corner payments on the same minimum-degree row. -/
theorem stepKKT_preselectionBills (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2) (hlow : β ≤ 263 / 182) :
    PreselectionBills (stepProfile h.hK μ one W β w) := by
  let x := stepProfile h.hK μ one W β w
  let d : R := 3 / 2 - β
  let m : R := minDeg h.hK μ W
  let D : R := maxDeg h.hK μ W
  let t : R := β - m - D
  let s : R := totalMarkedMass w
  let c : R := 1 / 2 - β * s
  let γ : R := D + t - 1
  let e : R := γ - 2 * d * s
  let q : R := price μ w (botAnchor h.hK μ W)
  let b : R := botPaid h.hK μ W w
  have memSlot (f : Fin K → R) (nn : ∀ i, 0 ≤ f i) (tr : Triple K) (u : Fin K)
      (mem : u=tr.1 ∨ u=tr.2.1 ∨ u=tr.2.2) : f u ≤ slots tr f := by
    have a := nn tr.1; have b' := nn tr.2.1; have c' := nn tr.2.2
    unfold slots; rcases mem with rfl|rfl|rfl <;> grind only
  have kposit (i) := (K_bot_bounds h.toStepKKTCore i).1
  have knn (tr : Triple K) : 0 ≤ slots tr (K_bot h.hK μ W w) :=
    Std.le_trans (kposit _) (memSlot _ kposit tr _ (.inl rfl))
  have hmt : m < t := minDeg_lt_t_of_le_14641 h hdensEq (by grind only)
  have hs0 : 0 < s := h.hs
  have h3s : 3 * s < 1 / 2 := three_mul_s_lt_half_of_core h.toStepKKTCore
  have hq : 1 / 2 ≤ q ∧ q < 1 := q_ge_half_lt_one h
  have hγ : 0 ≤ γ := by
    have h1 := one_lt_D_add_t_of_half h hdensEq
    dsimp only [γ, t]; grind only
  have hK : 2 * d * s ≤ (1 - q) * γ := by
    have hk := K_nonneg_of_half h hdensEq
    dsimp only [d, γ, t, q, s]; grind only
  have hD2s : D ≤ c + 2 * s := by
    have h1 := maxDeg_sub_c_le_two_s h
    rw [hdensEq] at h1; dsimp only [D, c, s]; grind only
  have htD : t ≤ D := t_le_maxDeg h
  have hV : 0 ≤ (D - 1 / 2) * (q - 3 * s) - d * s - (D - t) * (c - (1 - q) * D) :=
    V_nonneg_of_half h hdensEq
  have hcorner : ∃ b0 R0 : R, MissedCorner s e (m - c) (c + 2 * s - D) b0 R0 := by
    have heb : e ≤ b := by
      have h1 := e_le_botPaid h hdensEq
      dsimp only [e, γ, t, d, s, b]; grind only
    have hbeB : b + e ≤ m - c := by
      have h1 := botPaid_add_e_le_m_sub_c h hdensEq hmt
      dsimp only [b, e, γ, t, d, s, m, c]; grind only
    -- Choose `hmax` maximizing `R_bot` over `{u | deg u = D}`.
    have hexTop : ∃ u : Fin K, degree μ W u = D := ⟨topAnchor h.hK μ W, rfl⟩
    obtain ⟨hmax, hhmax, hmax_ge⟩ := exists_max_on_fin (fun u => degree μ W u = D)
      (R_bot h.hK μ W w) hexTop
    let R0 : R := R_bot h.hK μ W w hmax
    have hR0_bounds : 0 ≤ R0 ∧ R0 ≤ b := R_bot_bounds h.toStepKKTCore hmax
    -- Define the boosted probe `boost u := if deg u = m then 1 else W hmax u`.
    let boost : Fin K → R := fun u => if degree μ W u = m then 1 else W hmax u
    have hboost_mean : mean μ (fun u => price μ w u * boost u) =
        D - c + R0 := by
      have hdiff : mean μ (fun u => price μ w u * boost u) -
          mean μ (fun u => price μ w u * W hmax u) = R0 := by
        rw [← mean_sub]
        have hcg : mean μ (fun u => price μ w u * boost u - price μ w u * W hmax u) =
            botPaid h.hK μ W w - K_bot h.hK μ W w hmax := by
          unfold botPaid K_bot
          rw [← mean_sub]
          refine mean_congr fun u => ?_
          dsimp only [boost]
          split <;> grind only
        exact hcg
      rw [mean_price_mul_W h.toStepKKTCore hmax, h.equalRowCost hmax, hdensEq, hhmax] at hdiff
      grind only
    have hboost_le_two : ∀ tr : Triple K, 0 < weightAt w tr → slots tr boost ≤ 2 := by
      intro tr htr
      have htg := tight_of_weight_pos h.face htr
      have hocc := htg.1
      have hsum := htg.2
      by_cases hb : hasBot h.hK μ W tr
      · obtain ⟨n12, n23, n31⟩ := no_two_bot_of_m_lt_t h.toStepKKTCore hmt htr
        have pair_miss : ∀ a b : Fin K, 0 < W a b → degree μ W a + degree μ W b = β - m →
            W hmax a + W hmax b ≤ 1 := by
          intro a b hab hdeg
          by_cases ha : 0 < W hmax a
          · by_cases hb' : 0 < W hmax b
            · exfalso
              have hcap := h.feas.2.2 (hmax, a, b) ⟨ha, hab, by rw [h.feas.1]; exact hb'⟩
              have hDm := minDeg_lt_half_lt_maxDeg h.toStepKKTCore
              unfold slots at hcap; rw [hhmax] at hcap; grind only
            · have hz : W hmax b = 0 := Std.le_antisymm (Std.not_lt.mp hb') (h.feas.2.1 hmax b).1
              have := (h.feas.2.1 hmax a).2; rw [hz]; grind only
          · have hz : W hmax a = 0 := Std.le_antisymm (Std.not_lt.mp ha) (h.feas.2.1 hmax a).1
            have := (h.feas.2.1 hmax b).2; rw [hz]; grind only
        unfold slots at hsum ⊢
        rcases hb with h1 | h2 | h3
        · have h2' : degree μ W tr.2.1 ≠ m := fun p => n12 ⟨h1, p⟩
          have h3' : degree μ W tr.2.2 ≠ m := fun p => n31 ⟨p, h1⟩
          have pm := pair_miss tr.2.1 tr.2.2 hocc.2.1 (by grind only)
          dsimp only [boost]; simp [h1, h2', h3']; grind only
        · have h1' : degree μ W tr.1 ≠ m := fun p => n12 ⟨p, h2⟩
          have h3' : degree μ W tr.2.2 ≠ m := fun p => n23 ⟨h2, p⟩
          have pm := pair_miss tr.2.2 tr.1 hocc.2.2 (by grind only)
          dsimp only [boost]; simp [h1', h2, h3']; grind only
        · have h1' : degree μ W tr.1 ≠ m := fun p => n31 ⟨h3, p⟩
          have h2' : degree μ W tr.2.1 ≠ m := fun p => n23 ⟨p, h3⟩
          have pm := pair_miss tr.1 tr.2.1 hocc.1 (by grind only)
          dsimp only [boost]; simp [h1', h2', h3]; grind only
      · have h1' : degree μ W tr.1 ≠ m := fun p => hb (Or.inl p)
        have h2' : degree μ W tr.2.1 ≠ m := fun p => hb (Or.inr (Or.inl p))
        have h3' : degree μ W tr.2.2 ≠ m := fun p => hb (Or.inr (Or.inr p))
        have h2 := top_slots_le_two h.toStepKKTCore hhmax htr
        unfold slots at h2 ⊢
        dsimp only [boost]; simp only [h1', h2', h3', ite_false]; exact h2
    have hnonbot_excess : s - (c + 2 * s - D) + R0 - b ≤
        tripleIntegral (weightAt w) (fun tr =>
          if hasBot h.hK μ W tr then 0 else slots tr boost - 1) := by
      have htot_ex : tripleIntegral (weightAt w) (fun tr => slots tr boost - 1) =
          s - (c + 2 * s - D) + R0 := by
        rw [tripleIntegral_sub, paid_marginal_eq h.toStepKKTCore boost, hboost_mean]
        rw [←h.face.total]
        grind only
      have hsplit : tripleIntegral (weightAt w) (fun tr => slots tr boost - 1) =
          tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then slots tr boost - 1 else 0) +
          tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then 0 else slots tr boost - 1) := by
        rw [← tripleIntegral_add]
        exact tripleIntegral_congr fun tr => by split <;> grind only
      have hbot_le : tripleIntegral (weightAt w)
          (fun tr => if hasBot h.hK μ W tr then slots tr boost - 1 else 0) ≤ b := by
        have hle1 : tripleIntegral (weightAt w)
            (fun tr => if hasBot h.hK μ W tr then slots tr boost - 1 else 0) ≤
            tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then (1 : R) else 0) := by
          refine tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) fun tr htr => ?_
          split
          · have := hboost_le_two tr htr; grind only
          · exact Std.le_refl 0
        have heq_b : tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then (1 : R) else 0) = b := by
          have hb_ur := botPaid_eq_u_add_r h.toStepKKTCore hmt
          dsimp only [b]; rw [hb_ur]; unfold massU massR; rw [← tripleIntegral_add]
          refine tripleIntegral_congr fun tr => ?_
          by_cases h1 : hasTop h.hK μ W tr <;> by_cases h2 : hasBot h.hK μ W tr <;>
            simp [h1,h2] <;> grind only
        rw [heq_b] at hle1; exact hle1
      rw [hsplit] at htot_ex; grind only
    have hnonbot_K_le : tripleIntegral (weightAt w)
        (fun tr => if hasBot h.hK μ W tr then 0 else slots tr (K_bot h.hK μ W w)) ≤
        b * (m - c - e - b) := by
      have htot := mean_price_mul_K_bot h
      rw [hdensEq, ← paid_marginal_eq h.toStepKKTCore (K_bot h.hK μ W w)] at htot
      have hsplit : tripleIntegral (weightAt w) (fun tr => slots tr (K_bot h.hK μ W w)) =
          tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then slots tr (K_bot h.hK μ W w) else 0) +
          tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then 0 else slots tr (K_bot h.hK μ W w)) := by
        rw [← tripleIntegral_add]
        exact tripleIntegral_congr fun tr => by split <;> grind only
      have hbot_ge : (b + e) * b ≤ tripleIntegral (weightAt w)
          (fun tr => if hasBot h.hK μ W tr then slots tr (K_bot h.hK μ W w) else 0) := by
        have h1 : tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then b + e else 0) ≤
            tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then slots tr (K_bot h.hK μ W w) else 0) := by
          refine tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) fun tr htr => ?_
          by_cases hb : hasBot h.hK μ W tr
          · rw [ite_eq_left hb, ite_eq_left hb]; have z := slots_K_bot_ge_on_hasBot h hdensEq htr hb; dsimp only [b,e,γ,t,d,s]; grind only
          · rw [ite_eq_right hb, ite_eq_right hb]; exact Std.le_refl 0
        have h2 : tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then b + e else 0) =
            (b + e) * b := by
          have hsc : tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then b + e else 0) =
              (b + e) * tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then (1 : R) else 0) := by
            rw [← tripleIntegral_scale]; exact tripleIntegral_congr fun tr => by split <;> grind only
          have hb_ur := botPaid_eq_u_add_r h.toStepKKTCore hmt
          have heq_b : tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then (1 : R) else 0) = b := by
            dsimp only [b]; rw [hb_ur]; unfold massU massR; rw [← tripleIntegral_add]
            refine tripleIntegral_congr fun tr => ?_
            by_cases h1 : hasTop h.hK μ W tr <;> by_cases h2 : hasBot h.hK μ W tr <;>
              simp [h1,h2] <;> grind only
          rw [hsc, heq_b]
        rw [h2] at h1; exact h1
      rw [hsplit] at htot; grind only
    -- Helper: on any positive-weight non-bottom triple `tr` with `1 < slots tr boost`,
    -- one of the 3 corners `u ∈ {tr.1, tr.2.1, tr.2.2}` has `degree μ W u = D`!
    have hex_top_corner : ∀ tr : Triple K, 0 < weightAt w tr → ¬ hasBot h.hK μ W tr →
        1 < slots tr boost →
        ∃ u : Fin K, (u = tr.1 ∨ u = tr.2.1 ∨ u = tr.2.2) ∧ degree μ W u = D := by
      intro tr htr hnb hgt1
      have a : degree μ W tr.1 ≠ m := fun p => hnb (Or.inl p)
      have b' : degree μ W tr.2.1 ≠ m := fun p => hnb (Or.inr (Or.inl p))
      have c' : degree μ W tr.2.2 ≠ m := fun p => hnb (Or.inr (Or.inr p))
      have eq : slots tr boost = slots tr (W hmax) := by simp [slots,boost,a,b',c']
      have top : hasTop h.hK μ W tr := by
        apply Classical.byContradiction; intro no
        exact (Std.not_lt_of_ge (top_slots_le_one_of_not_hasTop h.toStepKKTCore hhmax htr no)) (eq ▸ hgt1)
      rcases top with v|v|v
      · exact ⟨_,Or.inl rfl,v⟩
      · exact ⟨_,Or.inr (Or.inl rfl),v⟩
      · exact ⟨_,Or.inr (Or.inr rfl),v⟩
    refine ⟨b, R0, heb, hbeB, hR0_bounds.1, hR0_bounds.2, ?_, ?_⟩
    · -- Branch 1: `R0 ≤ b - e`
      intro _
      have hpt : ∀ tr : Triple K, 0 < weightAt w tr →
          (if hasBot h.hK μ W tr then 0 else (b - R0) * (slots tr boost - 1)) ≤
          (if hasBot h.hK μ W tr then 0 else slots tr (K_bot h.hK μ W w)) := by
        intro tr htr
        by_cases hb : hasBot h.hK μ W tr
        · rw [ite_eq_left hb, ite_eq_left hb]; exact Std.le_refl 0
        · rw [ite_eq_right hb, ite_eq_right hb]
          by_cases hgt1 : 1 < slots tr boost
          · obtain ⟨u, humem, huD⟩ := hex_top_corner tr htr hb hgt1
            have huR : R_bot h.hK μ W w u ≤ R0 := hmax_ge u huD
            have huK : b - R0 ≤ K_bot h.hK μ W w u := by unfold R_bot at huR; grind only
            have hle2 : slots tr boost - 1 ≤ 1 := by have := hboost_le_two tr htr; grind only
            have hmul := OrderedRing.mul_le_mul_of_nonneg_left hle2 (show 0 ≤ b - R0 by grind only)
            have k1 := (K_bot_bounds h.toStepKKTCore tr.1).1
            have k2 := (K_bot_bounds h.toStepKKTCore tr.2.1).1
            have k3 := (K_bot_bounds h.toStepKKTCore tr.2.2).1
            have inc := memSlot _ kposit tr u humem; grind only
          · have hle0 : (b - R0) * (slots tr boost - 1) ≤ 0 := by
              have := OrderedRing.mul_le_mul_of_nonneg_left
                (show slots tr boost - 1 ≤ 0 by grind only) (show 0 ≤ b - R0 by grind only)
              grind only
            have k1 := (K_bot_bounds h.toStepKKTCore tr.1).1
            have k2 := (K_bot_bounds h.toStepKKTCore tr.2.1).1
            have k3 := (K_bot_bounds h.toStepKKTCore tr.2.2).1
            have inc := knn tr; grind only
      have hint := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) hpt
      have hlhs : tripleIntegral (weightAt w)
            (fun tr => if hasBot h.hK μ W tr then 0 else (b - R0) * (slots tr boost - 1)) =
          (b - R0) * tripleIntegral (weightAt w)
            (fun tr => if hasBot h.hK μ W tr then 0 else slots tr boost - 1) := by
        rw [← tripleIntegral_scale]
        exact tripleIntegral_congr fun tr => by split <;> grind only
      rw [hlhs] at hint
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left hnonbot_excess (show 0 ≤ b - R0 by grind only)
      exact Std.le_trans hmul (Std.le_trans hint hnonbot_K_le)
    · -- Branch 2: `b - e < R0`
      intro hgt
      let isExc : Fin K → R := fun u =>
        if degree μ W u = D ∧ b - e < R_bot h.hK μ W w u then 1 else 0
      have hexc_bound : mean μ (fun u => price μ w u * isExc u) ≤ b - e := by
        obtain ⟨y₀, z₀, hyz₀, hsum₀⟩ := exists_bot_opposite_pair h
        have hpb := pair_budget_exact h hdensEq hsum₀
        have hle_pb : mean μ (fun u => price μ w u * isExc u) ≤
            mean μ (fun u => if degree μ W u = m then 0
              else price μ w u * (1 - W y₀ u - W z₀ u)) := by
          refine mean_mono (μ_nonneg_of_core h.toStepKKTCore) fun u => ?_
          by_cases he : degree μ W u = D ∧ b - e < R_bot h.hK μ W w u
          · have hneqm : degree μ W u ≠ m := by
              have := minDeg_lt_half_lt_maxDeg h.toStepKKTCore; grind only
            dsimp only [isExc]; rw [ite_eq_left he, ite_eq_right hneqm]
            have hKlt : K_bot h.hK μ W w u < e := by unfold R_bot at he; grind only
            have hWy : W y₀ u = 0 := by
              apply Std.le_antisymm _ (h.feas.2.1 y₀ u).1
              apply Std.not_lt.mp; intro hpos
              have hle_t : degree μ W y₀ ≤ t := by
                apply Std.not_lt.mp; intro hgt_t
                have hz := highMiss_of_half h hdensEq he.1 hgt_t
                rw [h.feas.1] at hpos; rw [hz] at hpos; exact Std.lt_irrefl hpos
              have hzD : degree μ W z₀ ≤ D := le_maxDeg h.hK μ W z₀
              have hdy : degree μ W y₀ = t := by grind only
              have hpair := pair_K_bot_ge h hdensEq hpos (by grind only)
              have hKy := (K_bot_bounds h.toStepKKTCore y₀).2
              grind only
            have hWz : W z₀ u = 0 := by
              apply Std.le_antisymm _ (h.feas.2.1 z₀ u).1
              apply Std.not_lt.mp; intro hpos
              have hle_t : degree μ W z₀ ≤ t := by
                apply Std.not_lt.mp; intro hgt_t
                have hz := highMiss_of_half h hdensEq he.1 hgt_t
                rw [h.feas.1] at hpos; rw [hz] at hpos; exact Std.lt_irrefl hpos
              have hyD : degree μ W y₀ ≤ D := le_maxDeg h.hK μ W y₀
              have hdz : degree μ W z₀ = t := by grind only
              have hpair := pair_K_bot_ge h hdensEq hpos (by grind only)
              have hKz := (K_bot_bounds h.toStepKKTCore z₀).2
              grind only
            rw [hWy, hWz]; grind only
          · dsimp only [isExc]; rw [ite_eq_right he]
            by_cases hm : degree μ W u = m
            · rw [ite_eq_left hm]; grind only
            · rw [ite_eq_right hm]
              have hgt_m : m < degree μ W u := by have := minDeg_le h.hK μ W u; grind only
              have hdisj := exterior_disjoint_of_core h.toStepKKTCore (c := u) hyz₀ (by grind only)
              have := OrderedRing.mul_nonneg (price_nonneg_of_core h.toStepKKTCore u) (show 0 ≤ 1 - W y₀ u - W z₀ u by grind only)
              grind only
        have hKy := (K_bot_bounds h.toStepKKTCore y₀).2
        have hKz := (K_bot_bounds h.toStepKKTCore z₀).2
        grind only
      -- When the bottom deficit exceeds the threshold, the top row misses both opposite slots.
      have hW_bot_zero : ∀ tr : Triple K, 0 < weightAt w tr → hasBot h.hK μ W tr →
          slots tr (fun u => if degree μ W u = m then 0 else W hmax u) = 0 := by
        intro tr htr hb
        have htg := tight_of_weight_pos h.face htr
        have hsum := htg.2
        have zero_of_opp : ∀ y z : Fin K, degree μ W y + degree μ W z = β - m → W hmax y = 0 := by
          intro y z hdeg
          apply Std.le_antisymm _ (h.feas.2.1 hmax y).1
          apply Std.not_lt.mp; intro hpos
          have hle_t : degree μ W y ≤ t := by
            apply Std.not_lt.mp; intro hgt_t
            have hz := highMiss_of_half h hdensEq hhmax hgt_t
            rw [hz] at hpos; exact Std.lt_irrefl hpos
          have hzD : degree μ W z ≤ D := le_maxDeg h.hK μ W z
          have hdy : degree μ W y = t := by grind only
          have hpair := pair_K_bot_ge h hdensEq hpos (by grind only)
          have hKy := (K_bot_bounds h.toStepKKTCore y).2
          have hKh : K_bot h.hK μ W w hmax = b - R0 := by dsimp only [R0]; unfold R_bot; grind only
          grind only
        obtain ⟨n12, n23, n31⟩ := no_two_bot_of_m_lt_t h.toStepKKTCore hmt htr
        unfold slots at hsum ⊢
        rcases hb with h1 | h2 | h3
        · have h2' : degree μ W tr.2.1 ≠ m := fun p => n12 ⟨h1, p⟩
          have h3' : degree μ W tr.2.2 ≠ m := fun p => n31 ⟨p, h1⟩
          simp [h1, h2', h3']
          rw [zero_of_opp tr.2.1 tr.2.2 (by grind only), zero_of_opp tr.2.2 tr.2.1 (by grind only)]
          grind only
        · have h1' : degree μ W tr.1 ≠ m := fun p => n12 ⟨p, h2⟩
          have h3' : degree μ W tr.2.2 ≠ m := fun p => n23 ⟨h2, p⟩
          simp [h1', h2, h3']
          rw [zero_of_opp tr.1 tr.2.2 (by grind only), zero_of_opp tr.2.2 tr.1 (by grind only)]
          grind only
        · have h1' : degree μ W tr.1 ≠ m := fun p => n31 ⟨h3, p⟩
          have h2' : degree μ W tr.2.1 ≠ m := fun p => n23 ⟨p, h3⟩
          simp [h1', h2', h3]
          rw [zero_of_opp tr.1 tr.2.1 (by grind only), zero_of_opp tr.2.1 tr.1 (by grind only)]
          grind only
      have hnonbot_sum : tripleIntegral (weightAt w)
            (fun tr => if hasBot h.hK μ W tr then 0 else slots tr (W hmax) - 1) =
          s - (c + 2 * s - D) + R0 := by
        have htot_nonbot : tripleIntegral (weightAt w)
              (fun tr => slots tr (fun u => if degree μ W u = m then 0 else W hmax u)) =
            D - c - (b - R0) := by
          rw [paid_marginal_eq h.toStepKKTCore]
          have h1 : mean μ (fun u => price μ w u * (if degree μ W u = m then 0 else W hmax u)) =
              mean μ (fun u => price μ w u * W hmax u) - K_bot h.hK μ W w hmax := by
            unfold K_bot; rw [← mean_sub]
            exact mean_congr fun u => by split <;> grind only
          rw [h1, mean_price_mul_W h.toStepKKTCore hmax, h.equalRowCost hmax, hdensEq, hhmax]
          have hKh : K_bot h.hK μ W w hmax = b - R0 := by dsimp only [R0]; unfold R_bot; grind only
          rw [hKh] <;> grind only
        have heq_nb : tripleIntegral (weightAt w)
              (fun tr => if hasBot h.hK μ W tr then 0 else slots tr (W hmax)) =
            tripleIntegral (weightAt w)
              (fun tr => slots tr (fun u => if degree μ W u = m then 0 else W hmax u)) := by
          refine tripleIntegral_congr_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) fun tr htr => ?_
          by_cases hb : hasBot h.hK μ W tr
          · rw [ite_eq_left hb, hW_bot_zero tr htr hb]
          · rw [ite_eq_right hb]
            have h1' : degree μ W tr.1 ≠ m := fun p => hb (Or.inl p)
            have h2' : degree μ W tr.2.1 ≠ m := fun p => hb (Or.inr (Or.inl p))
            have h3' : degree μ W tr.2.2 ≠ m := fun p => hb (Or.inr (Or.inr p))
            unfold slots; simp only [h1', h2', h3', ite_false]
        have hnb_mass : tripleIntegral (weightAt w)
            (fun tr => if hasBot h.hK μ W tr then 0 else (1 : R)) = s - b := by
          have hb_ur := botPaid_eq_u_add_r h.toStepKKTCore hmt
          have htot_s : tripleIntegral (weightAt w)
                (fun tr => if hasBot h.hK μ W tr then (1 : R) else 0) +
              tripleIntegral (weightAt w)
                (fun tr => if hasBot h.hK μ W tr then 0 else (1 : R)) = s := by
            rw [← tripleIntegral_add]; change _ = totalMarkedMass w; rw [h.face.total]
            exact tripleIntegral_congr fun tr => by split <;> grind only
          have hbot_eq_b : tripleIntegral (weightAt w)
              (fun tr => if hasBot h.hK μ W tr then (1 : R) else 0) = b := by
            dsimp only [b]; rw [hb_ur]; unfold massU massR; rw [← tripleIntegral_add]
            refine tripleIntegral_congr fun tr => ?_
            by_cases h1 : hasTop h.hK μ W tr <;> by_cases h2 : hasBot h.hK μ W tr <;>
              simp [h1,h2] <;> grind only
          rw [hbot_eq_b] at htot_s; grind only
        have hsub : tripleIntegral (weightAt w)
              (fun tr => if hasBot h.hK μ W tr then 0 else slots tr (W hmax) - 1) =
            tripleIntegral (weightAt w)
              (fun tr => if hasBot h.hK μ W tr then 0 else slots tr (W hmax)) -
            tripleIntegral (weightAt w)
              (fun tr => if hasBot h.hK μ W tr then 0 else (1 : R)) := by
          rw [← tripleIntegral_sub]
          exact tripleIntegral_congr fun tr => by split <;> grind only
        rw [hsub, heq_nb, htot_nonbot, hnb_mass]
        grind only
      have he_nn : 0 ≤ e := by
        have := OrderedRing.mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by grind only) hγ
        grind only
      have hpt2 : ∀ tr : Triple K, 0 < weightAt w tr →
          (if hasBot h.hK μ W tr then 0 else e * (slots tr (W hmax) - 1)) ≤
          (if hasBot h.hK μ W tr then 0 else slots tr (K_bot h.hK μ W w)) +
            (R0 - b + e) * slots tr isExc := by
        intro tr htr
        have hexc_nn : 0 ≤ slots tr isExc := by
          unfold slots; dsimp only [isExc]
          have a : 0 ≤ (if degree μ W tr.1 = D ∧ b - e < R_bot h.hK μ W w tr.1 then (1 : R) else 0) := by split <;> grind only
          have b' : 0 ≤ (if degree μ W tr.2.1 = D ∧ b - e < R_bot h.hK μ W w tr.2.1 then (1 : R) else 0) := by split <;> grind only
          have c' : 0 ≤ (if degree μ W tr.2.2 = D ∧ b - e < R_bot h.hK μ W w tr.2.2 then (1 : R) else 0) := by split <;> grind only
          grind only
        by_cases hb : hasBot h.hK μ W tr
        · rw [ite_eq_left hb, ite_eq_left hb]
          have := OrderedRing.mul_nonneg (show 0 ≤ R0 - b + e by grind only) hexc_nn
          grind only
        · rw [ite_eq_right hb, ite_eq_right hb]
          by_cases hgt1 : 1 < slots tr (W hmax)
          · have hgt1_b : 1 < slots tr boost := by
              have h1' : degree μ W tr.1 ≠ m := fun p => hb (Or.inl p)
              have h2' : degree μ W tr.2.1 ≠ m := fun p => hb (Or.inr (Or.inl p))
              have h3' : degree μ W tr.2.2 ≠ m := fun p => hb (Or.inr (Or.inr p))
              unfold slots at hgt1 ⊢; dsimp only [boost]; simp only [h1', h2', h3', ite_false]; exact hgt1
            obtain ⟨u, humem, huD⟩ := hex_top_corner tr htr hb hgt1_b
            have hle2 : slots tr (W hmax) - 1 ≤ 1 := by
              have := top_slots_le_two h.toStepKKTCore hhmax htr; grind only
            have hmul_e : e * (slots tr (W hmax) - 1) ≤ e := by
              have := OrderedRing.mul_le_mul_of_nonneg_left hle2 he_nn; grind only
            have k1 := (K_bot_bounds h.toStepKKTCore tr.1).1
            have k2 := (K_bot_bounds h.toStepKKTCore tr.2.1).1
            have k3 := (K_bot_bounds h.toStepKKTCore tr.2.2).1
            by_cases hexu : b - e < R_bot h.hK μ W w u
            · have huR : R_bot h.hK μ W w u ≤ R0 := hmax_ge u huD
              have huK : b - R0 ≤ K_bot h.hK μ W w u := by unfold R_bot at huR; grind only
              have h1exc : 1 ≤ slots tr isExc := by
                have val : isExc u=1 := ite_eq_left ⟨huD,hexu⟩
                rw [←val]; exact memSlot isExc (fun i => by dsimp only [isExc]; split <;> grind only) tr u humem
              have hmul_r := OrderedRing.mul_le_mul_of_nonneg_left h1exc (show 0 ≤ R0 - b + e by grind only)
              have inc := memSlot _ kposit tr u humem; grind only
            · have huK : e ≤ K_bot h.hK μ W w u := by unfold R_bot at hexu; grind only
              have hmul_r := OrderedRing.mul_nonneg (show 0 ≤ R0 - b + e by grind only) hexc_nn
              have inc := memSlot _ kposit tr u humem; grind only
          · have hle0 : e * (slots tr (W hmax) - 1) ≤ 0 := by
              have := OrderedRing.mul_le_mul_of_nonneg_left
                (show slots tr (W hmax) - 1 ≤ 0 by grind only) he_nn
              grind only
            have k1 := (K_bot_bounds h.toStepKKTCore tr.1).1
            have k2 := (K_bot_bounds h.toStepKKTCore tr.2.1).1
            have k3 := (K_bot_bounds h.toStepKKTCore tr.2.2).1
            have hmul_r := OrderedRing.mul_nonneg (show 0 ≤ R0 - b + e by grind only) hexc_nn
            have inc := knn tr; grind only
      have hint := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) hpt2
      have hlhs : tripleIntegral (weightAt w)
            (fun tr => if hasBot h.hK μ W tr then 0 else e * (slots tr (W hmax) - 1)) =
          e * (s - (c + 2 * s - D) + R0) := by
        rw [← hnonbot_sum, ← tripleIntegral_scale]
        exact tripleIntegral_congr fun tr => by split <;> grind only
      rw [hlhs, tripleIntegral_add, tripleIntegral_scale, paid_marginal_eq h.toStepKKTCore isExc] at hint
      have hmul_exc := OrderedRing.mul_le_mul_of_nonneg_left hexc_bound (show 0 ≤ R0 - b + e by grind only)
      exact Std.le_trans hint (by grind only)
  exact ⟨hs0, h3s, hq.1, hγ, hK, hcorner, hD2s, htD, hV⟩

end Field1Preselection

section Field2Spokes

variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

/-- Helper: at an endpoint (`t = D`, so `β = m + 2*D`), every positive-weight
bottom triple has both opposite vertices of degree `D` (hence `massR = 0` and
`botPaid = massU`), and every positive-weight non-bottom triple has at most one
vertex of degree `D`. -/
private theorem endpoint_triple_classes (h : StepKKTCore K μ one W β A w)
    (heq : β - minDeg h.hK μ W - maxDeg h.hK μ W = maxDeg h.hK μ W)
    {tr : Triple K} (htr : 0 < weightAt w tr) :
    (hasBot h.hK μ W tr →
      (degree μ W tr.1 = minDeg h.hK μ W ∧ degree μ W tr.2.1 = maxDeg h.hK μ W ∧ degree μ W tr.2.2 = maxDeg h.hK μ W) ∨
      (degree μ W tr.2.1 = minDeg h.hK μ W ∧ degree μ W tr.2.2 = maxDeg h.hK μ W ∧ degree μ W tr.1 = maxDeg h.hK μ W) ∨
      (degree μ W tr.2.2 = minDeg h.hK μ W ∧ degree μ W tr.1 = maxDeg h.hK μ W ∧ degree μ W tr.2.1 = maxDeg h.hK μ W)) ∧
    (¬ hasBot h.hK μ W tr →
      ¬ (degree μ W tr.1 = maxDeg h.hK μ W ∧ degree μ W tr.2.1 = maxDeg h.hK μ W) ∧
      ¬ (degree μ W tr.2.1 = maxDeg h.hK μ W ∧ degree μ W tr.2.2 = maxDeg h.hK μ W) ∧
      ¬ (degree μ W tr.2.2 = maxDeg h.hK μ W ∧ degree μ W tr.1 = maxDeg h.hK μ W)) := by
  have hsum := (tight_of_weight_pos h.face htr).2
  have l1 := le_maxDeg h.hK μ W tr.1
  have l2 := le_maxDeg h.hK μ W tr.2.1
  have l3 := le_maxDeg h.hK μ W tr.2.2
  have g1 := minDeg_le h.hK μ W tr.1
  have g2 := minDeg_le h.hK μ W tr.2.1
  have g3 := minDeg_le h.hK μ W tr.2.2
  unfold slots at hsum
  constructor
  · intro hb
    rcases hb with h1 | h2 | h3
    · exact Or.inl ⟨h1, by grind only, by grind only⟩
    · exact Or.inr (Or.inl ⟨h2, by grind only, by grind only⟩)
    · exact Or.inr (Or.inr ⟨h3, by grind only, by grind only⟩)
  · intro hnb
    have m1 : minDeg h.hK μ W < degree μ W tr.1 := by
      have : degree μ W tr.1 ≠ minDeg h.hK μ W := fun p => hnb (Or.inl p); grind only
    have m2 : minDeg h.hK μ W < degree μ W tr.2.1 := by
      have : degree μ W tr.2.1 ≠ minDeg h.hK μ W := fun p => hnb (Or.inr (Or.inl p)); grind only
    have m3 : minDeg h.hK μ W < degree μ W tr.2.2 := by
      have : degree μ W tr.2.2 ≠ minDeg h.hK μ W := fun p => hnb (Or.inr (Or.inr p)); grind only
    exact ⟨fun ⟨a, b⟩ => by grind only, fun ⟨a, b⟩ => by grind only, fun ⟨a, b⟩ => by grind only⟩

/-- Both endpoint reserves are purchased from the original marked marginal. -/
theorem stepKKT_spokePayments (h : StepExtremalCore K μ one W β A w)
    (hdensEq : density μ W = 1 / 2)
    (ep : Endpoint (stepProfile h.hK μ one W β w)) :
    SpokePayments (stepProfile h.hK μ one W β w) := by
  let m : R := minDeg h.hK μ W
  let D : R := maxDeg h.hK μ W
  let d : R := 3 / 2 - β
  let s : R := totalMarkedMass w
  let v : R := D - 1 / 2
  let c : R := 1 / 2 - β * s
  let A_ep : R := 2 * v - 2 * d * s
  let α : R := D - c - s
  let M : R := m - c
  let q : R := price μ w (botAnchor h.hK μ W)
  have hmt : m < β - m - D := ep.1
  have htD : β - m - D = D := ep.2
  -- 1. `d * s ≤ (1 - q) * v` from `K_nonneg_of_half`
  have hk_ep : d * s ≤ (1 - q) * v := by
    have hk := K_nonneg_of_half h hdensEq
    have hD2 : β - m - 1 = 2 * v := by dsimp only [v]; grind only
    rw [hD2] at hk; grind only
  -- 2. `(d + 3 * v) * s ≤ q * v` from `V0_nonneg_of_core`
  have hv_ep : (d + 3 * v) * s ≤ q * v := by
    have hv := V0_nonneg_of_core h
    rw [hdensEq] at hv; dsimp only [d, v, s, q]; grind only
  -- 3. Construct `(b, ψ, e, z)` via `f_eff y := K_bot y / b`.
  let b : R := botPaid h.hK μ W w
  have hbpos : 0 < b := botPaid_pos h
  have hbne : b ≠ 0 := (Std.ne_of_lt hbpos).symm
  let f_eff : Fin K → R := fun y => K_bot h.hK μ W w y / b
  have hf_bounds : ∀ y, 0 ≤ f_eff y ∧ f_eff y ≤ 1 := fun y => by
    obtain ⟨h0, h1⟩ := K_bot_bounds h.toStepKKTCore y
    dsimp only [f_eff]
    refine ⟨(le_div_iff_pos hbpos).mpr (by grind only), (div_le_iff_pos hbpos).mpr (by grind only)⟩
  have hf_mean : mean μ (fun y => price μ w y * f_eff y) = M := by
    have h1 : mean μ (fun y => price μ w y * f_eff y) =
        b⁻¹ * mean μ (fun y => price μ w y * K_bot h.hK μ W w y) := by
      rw [← mean_scale]
      refine mean_congr fun y => ?_
      dsimp only [f_eff]; rw [Field.div_eq_mul_inv]; grind only
    rw [h1, mean_price_mul_K_bot h, hdensEq, ← Semiring.mul_assoc,
      Field.inv_mul_cancel hbne, Semiring.one_mul]
  -- Nonempty set of occupied top-top edges `S_top2 y z := deg y = D ∧ deg z = D ∧ 0 < W y z`
  let S_top2 : Fin K → Fin K → Prop := fun y z =>
    degree μ W y = D ∧ degree μ W z = D ∧ 0 < W y z
  have hexS : ∃ y z, S_top2 y z := by
    obtain ⟨y, z, hyz, hsum⟩ := exists_bot_opposite_pair h
    have ly := le_maxDeg h.hK μ W y
    have lz := le_maxDeg h.hK μ W z
    exact ⟨y, z, by grind only, by grind only, hyz⟩
  obtain ⟨X, Y, hSXY, hmin_ψ⟩ := exists_min_on_fin_pair S_top2
    (fun y z => f_eff y + f_eff z - 1) hexS
  let ψ : R := f_eff X + f_eff Y - 1
  -- `A_ep ≤ b * ψ` and `0 ≤ ψ ≤ 1`
  have hA_le_bψ : A_ep ≤ b * ψ := by
    have hpair := pair_K_bot_ge h hdensEq hSXY.2.2 (by rw [hSXY.1, hSXY.2.1]; grind only)
    have hmul : b * ψ = K_bot h.hK μ W w X + K_bot h.hK μ W w Y - b := by
      dsimp only [ψ, f_eff]
      have a := mul_div_cancel_left_pos (b := K_bot h.hK μ W w X) hbne
      have b' := mul_div_cancel_left_pos (b := K_bot h.hK μ W w Y) hbne
      grind only
    have hD2 : β - m - 1 = 2 * v := by dsimp only [v]; grind only
    rw [hmul]; dsimp only [A_ep]; grind only
  have hψ_bounds : 0 ≤ ψ ∧ ψ ≤ 1 := by
    have hA_nn : 0 ≤ A_ep := by
      have hvpos : 0 < v := by have := (minDeg_lt_half_lt_maxDeg h.toStepKKTCore).2; dsimp only [v]; grind only
      have hqge := (q_ge_half_lt_one h).1
      have hmul := OrderedRing.mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 / 2 by grind only) (Std.le_of_lt hvpos)
      dsimp only [A_ep]; grind only
    have hψ0 : 0 ≤ ψ := cancel_pos hbpos (by grind only)
    have hψ1 : ψ ≤ 1 := by
      have := (hf_bounds X).2; have := (hf_bounds Y).2; dsimp only [ψ]; grind only
    exact ⟨hψ0, hψ1⟩
  -- Define `z := min_{deg u = D} f_eff u`
  obtain ⟨hz0, hhz0, hmin_z⟩ := exists_min_on_fin (fun u => degree μ W u = D) f_eff
    ⟨topAnchor h.hK μ W, rfl⟩
  let z : R := f_eff hz0
  have hz_nn : 0 ≤ z := (hf_bounds hz0).1
  -- At endpoint, `massR = 0`, `b = massU`, and `e := massQ`
  let e : R := massQ h.hK μ W w
  have he_nn : 0 ≤ e := (mass_nonneg_and_sum h.toStepKKTCore).2.1
  have hr_zero : massR h.hK μ W w = 0 := by
    unfold massR
    have h0 : tripleIntegral (weightAt w) (fun _ => (0 : R)) = 0 := by
      simp only [tripleIntegral,Semiring.mul_zero,fsum_const]
    refine Eq.trans ?_ h0
    refine tripleIntegral_congr_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) fun tr htr => ?_
    by_cases hcond : ¬ hasTop h.hK μ W tr ∧ hasBot h.hK μ W tr
    · exfalso
      rcases (endpoint_triple_classes h.toStepKKTCore htD htr).1 hcond.2 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
      · exact hcond.1 (Or.inr (Or.inl h2))
      · exact hcond.1 (Or.inr (Or.inr h2))
      · exact hcond.1 (Or.inl h2)
    · rw [ite_eq_right hcond]
  have hb_eq_u : b = massU h.hK μ W w := by
    have := botPaid_eq_u_add_r h.toStepKKTCore hmt
    rw [hr_zero] at this; grind only
  -- Bound `α - e ≤ b * z` via the top-row count at `hz0`:
  have hα_e_le_bz : α - e ≤ b * z := by
    have hrow : D - c = mean μ (fun k => price μ w k * W hz0 k) := by
      rw [mean_price_mul_W h.toStepKKTCore hz0, h.equalRowCost hz0, hdensEq, hhz0]
    have hsplit_W : mean μ (fun k => price μ w k * W hz0 k) =
        K_bot h.hK μ W w hz0 +
        mean μ (fun k => price μ w k * (if degree μ W k = m then 0 else W hz0 k)) := by
      unfold K_bot; rw [← mean_add]
      exact mean_congr fun k => by split <;> grind only
    rw [← paid_marginal_eq h.toStepKKTCore (fun k => if degree μ W k = m then 0 else W hz0 k)] at hsplit_W
    have hle_nb : tripleIntegral (weightAt w)
          (fun tr => slots tr (fun k => if degree μ W k = m then 0 else W hz0 k)) ≤ s + e := by
      have hpt : ∀ tr : Triple K, 0 < weightAt w tr →
          slots tr (fun k => if degree μ W k = m then 0 else W hz0 k) ≤
            1 + (if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then (1 : R) else 0) := by
        intro tr htr
        have htg := tight_of_weight_pos h.face htr
        have hocc := htg.1
        by_cases hb : hasBot h.hK μ W tr
        · rw [ite_eq_right (fun ⟨_, hnb⟩ => hnb hb)]
          have pair_top : ∀ a b' : Fin K, 0 < W a b' → degree μ W a = D → degree μ W b' = D →
              W hz0 a + W hz0 b' ≤ 1 := by
            intro a b' hab da db
            by_cases ha : 0 < W hz0 a
            · by_cases hb' : 0 < W hz0 b'
              · exfalso
                have hcap := h.feas.2.2 (hz0, a, b') ⟨ha, hab, by rw [h.feas.1]; exact hb'⟩
                have hD := (minDeg_lt_half_lt_maxDeg h.toStepKKTCore).2
                have hβ := h.hβ
                unfold slots at hcap; rw [hhz0, da, db] at hcap; grind only
              · have hz : W hz0 b' = 0 := Std.le_antisymm (Std.not_lt.mp hb') (h.feas.2.1 hz0 b').1
                have := (h.feas.2.1 hz0 a).2; rw [hz]; grind only
            · have hz : W hz0 a = 0 := Std.le_antisymm (Std.not_lt.mp ha) (h.feas.2.1 hz0 a).1
              have := (h.feas.2.1 hz0 b').2; rw [hz]; grind only
          have hDm : D ≠ m := by have := minDeg_lt_half_lt_maxDeg h.toStepKKTCore; grind only
          unfold slots
          rcases (endpoint_triple_classes h.toStepKKTCore htD htr).1 hb with ⟨h1, h2, h3⟩ | ⟨h2, h3, h1⟩ | ⟨h3, h1, h2⟩
          · simp [h1,h2,h3]
            have := pair_top tr.2.1 tr.2.2 hocc.2.1 h2 h3; grind only
          · simp [h1,h2,h3]
            have := pair_top tr.2.2 tr.1 hocc.2.2 h3 h1; grind only
          · simp [h1,h2,h3]
            have := pair_top tr.1 tr.2.1 hocc.1 h1 h2; grind only
        · have h1' : degree μ W tr.1 ≠ m := fun p => hb (Or.inl p)
          have h2' : degree μ W tr.2.1 ≠ m := fun p => hb (Or.inr (Or.inl p))
          have h3' : degree μ W tr.2.2 ≠ m := fun p => hb (Or.inr (Or.inr p))
          have hslots_eq : slots tr (fun k => if degree μ W k = m then 0 else W hz0 k) =
              slots tr (W hz0) := by
            unfold slots; simp only [h1', h2', h3', ite_false]
          rw [hslots_eq]
          by_cases ht : hasTop h.hK μ W tr
          · rw [ite_eq_left ⟨ht, hb⟩]
            have := top_slots_le_two h.toStepKKTCore hhz0 htr; grind only
          · rw [ite_eq_right (fun ⟨p, _⟩ => ht p)]
            have := top_slots_le_one_of_not_hasTop h.toStepKKTCore hhz0 htr ht; grind only
      have hint := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) hpt
      rw [tripleIntegral_add] at hint
      rw [←h.face.total] at hint; exact hint
    have hKz : K_bot h.hK μ W w hz0 = b * z := by
      dsimp only [z, f_eff]; rw [mul_div_cancel_left_pos hbne]
    rw [hsplit_W, hKz] at hrow
    dsimp only [α]; grind only
  -- Now prove the 4 bottom-moment inequalities from `∑_tr w_tr * slots tr f_eff = M`!
  have htot_f : tripleIntegral (weightAt w) (fun tr => slots tr f_eff) = M := by
    rw [paid_marginal_eq h.toStepKKTCore f_eff, hf_mean]
  have hu_ge_1_add_ψ : ∀ tr : Triple K, 0 < weightAt w tr → hasBot h.hK μ W tr →
      1 + ψ ≤ slots tr f_eff := by
    intro tr htr hb
    have hocc := (tight_of_weight_pos h.face htr).1
    have f1 := (hf_bounds tr.1).1
    have f2 := (hf_bounds tr.2.1).1
    have f3 := (hf_bounds tr.2.2).1
    unfold slots
    rcases (endpoint_triple_classes h.toStepKKTCore htD htr).1 hb with ⟨_, h2, h3⟩ | ⟨_, h3, h1⟩ | ⟨_, h1, h2⟩
    · have := hmin_ψ tr.2.1 tr.2.2 ⟨h2, h3, hocc.2.1⟩; grind only
    · have := hmin_ψ tr.2.2 tr.1 ⟨h3, h1, hocc.2.2⟩; grind only
    · have := hmin_ψ tr.1 tr.2.1 ⟨h1, h2, hocc.1⟩; grind only
  have hu_ge_2z : ∀ tr : Triple K, 0 < weightAt w tr → hasBot h.hK μ W tr →
      2 * z ≤ slots tr f_eff := by
    intro tr htr hb
    have f1 := (hf_bounds tr.1).1
    have f2 := (hf_bounds tr.2.1).1
    have f3 := (hf_bounds tr.2.2).1
    unfold slots
    rcases (endpoint_triple_classes h.toStepKKTCore htD htr).1 hb with ⟨_, h2, h3⟩ | ⟨_, h3, h1⟩ | ⟨_, h1, h2⟩
    · have := hmin_z tr.2.1 h2; have := hmin_z tr.2.2 h3; grind only
    · have := hmin_z tr.2.2 h3; have := hmin_z tr.1 h1; grind only
    · have := hmin_z tr.1 h1; have := hmin_z tr.2.1 h2; grind only
  have hq_ge_z : ∀ tr : Triple K, 0 < weightAt w tr → hasTop h.hK μ W tr →
      z ≤ slots tr f_eff := by
    intro tr _ ht
    have f1 := (hf_bounds tr.1).1
    have f2 := (hf_bounds tr.2.1).1
    have f3 := (hf_bounds tr.2.2).1
    unfold slots
    rcases ht with h1 | h2 | h3
    · have := hmin_z tr.1 h1; grind only
    · have := hmin_z tr.2.1 h2; grind only
    · have := hmin_z tr.2.2 h3; grind only
  -- (a) `b + b*ψ + z*e ≤ M` (which immediately implies `b + b*ψ ≤ M` since `0 ≤ z*e`!)
  have h_one : b + b * ψ + z * e ≤ M := by
    have hpt : ∀ tr : Triple K, 0 < weightAt w tr →
        (if hasTop h.hK μ W tr ∧ hasBot h.hK μ W tr then 1 + ψ else 0) +
        (if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then z else 0) ≤
        slots tr f_eff := by
      intro tr htr
      have f1 := (hf_bounds tr.1).1; have f2 := (hf_bounds tr.2.1).1; have f3 := (hf_bounds tr.2.2).1
      by_cases h1 : hasTop h.hK μ W tr
      · by_cases h2 : hasBot h.hK μ W tr
        · simp [h1,h2]
          have := hu_ge_1_add_ψ tr htr h2; grind only
        · simp [h1,h2]
          have := hq_ge_z tr htr h1; grind only
      · simp only [h1, false_and, ite_false]; unfold slots; grind only
    have hint := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) hpt
    rw [tripleIntegral_add, htot_f] at hint
    have hu_eq : tripleIntegral (weightAt w)
          (fun tr => if hasTop h.hK μ W tr ∧ hasBot h.hK μ W tr then 1 + ψ else 0) =
        (1 + ψ) * b := by
      rw [hb_eq_u]; unfold massU; rw [← tripleIntegral_scale]
      exact tripleIntegral_congr fun tr => by split <;> grind only
    have hq_eq : tripleIntegral (weightAt w)
          (fun tr => if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then z else 0) =
        z * e := by
      dsimp only [e]; unfold massQ; rw [← tripleIntegral_scale]
      exact tripleIntegral_congr fun tr => by split <;> grind only
    rw [hu_eq, hq_eq] at hint; grind only
  have h_base : b + b * ψ ≤ M := by
    have := OrderedRing.mul_nonneg hz_nn he_nn; grind only
  -- (b) `(2*b + e) * z ≤ M`
  have h_two : (2 * b + e) * z ≤ M := by
    have hpt : ∀ tr : Triple K, 0 < weightAt w tr →
        (if hasTop h.hK μ W tr ∧ hasBot h.hK μ W tr then 2 * z else 0) +
        (if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then z else 0) ≤
        slots tr f_eff := by
      intro tr htr
      have f1 := (hf_bounds tr.1).1; have f2 := (hf_bounds tr.2.1).1; have f3 := (hf_bounds tr.2.2).1
      by_cases h1 : hasTop h.hK μ W tr
      · by_cases h2 : hasBot h.hK μ W tr
        · simp [h1,h2]
          have := hu_ge_2z tr htr h2; grind only
        · simp [h1,h2]
          have := hq_ge_z tr htr h1; grind only
      · simp only [h1, false_and, ite_false]; unfold slots; grind only
    have hint := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) hpt
    rw [tripleIntegral_add, htot_f] at hint
    have hu_eq : tripleIntegral (weightAt w)
          (fun tr => if hasTop h.hK μ W tr ∧ hasBot h.hK μ W tr then 2 * z else 0) =
        (2 * z) * b := by
      rw [hb_eq_u]; unfold massU; rw [← tripleIntegral_scale]
      exact tripleIntegral_congr fun tr => by split <;> grind only
    have hq_eq : tripleIntegral (weightAt w)
          (fun tr => if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then z else 0) =
        z * e := by
      dsimp only [e]; unfold massQ; rw [← tripleIntegral_scale]
      exact tripleIntegral_congr fun tr => by split <;> grind only
    rw [hu_eq, hq_eq] at hint; grind only
  -- (c) `b + b*ψ + ψ * (e - b*ψ + A_ep) ≤ M`!
  have h_active : b + b * ψ + ψ * (e - b * ψ + A_ep) ≤ M := by
    let isAct : Fin K → R := fun u =>
      if degree μ W u = D ∧ (0 < W X u ∨ 0 < W Y u) then 1 else 0
    let isMiss : Fin K → R := fun u =>
      if degree μ W u = D ∧ ¬ (0 < W X u ∨ 0 < W Y u) then 1 else 0
    have hmiss_le : mean μ (fun u => price μ w u * isMiss u) ≤ b * ψ - A_ep := by
      have hpb := pair_budget_exact h hdensEq (y := X) (z := Y)
        (by rw [hSXY.1, hSXY.2.1]; grind only)
      have hle_pb : mean μ (fun u => price μ w u * isMiss u) ≤
          mean μ (fun u => if degree μ W u = m then 0
            else price μ w u * (1 - W X u - W Y u)) := by
        refine mean_mono (μ_nonneg_of_core h.toStepKKTCore) fun u => ?_
        by_cases hm : degree μ W u = D ∧ ¬ (0 < W X u ∨ 0 < W Y u)
        · have hneqm : degree μ W u ≠ m := by
            have := minDeg_lt_half_lt_maxDeg h.toStepKKTCore; grind only
          dsimp only [isMiss]; rw [ite_eq_left hm, ite_eq_right hneqm]
          have hWX0 : W X u = 0 := Std.le_antisymm (Std.not_lt.mp (fun p => hm.2 (Or.inl p))) (h.feas.2.1 X u).1
          have hWY0 : W Y u = 0 := Std.le_antisymm (Std.not_lt.mp (fun p => hm.2 (Or.inr p))) (h.feas.2.1 Y u).1
          rw [hWX0, hWY0]; grind only
        · dsimp only [isMiss]; rw [ite_eq_right hm]
          by_cases hdm : degree μ W u = m
          · rw [ite_eq_left hdm]; grind only
          · rw [ite_eq_right hdm]
            have hgt : m < degree μ W u := by have := minDeg_le h.hK μ W u; grind only
            have hdisj := exterior_disjoint_of_core h.toStepKKTCore (c := u) hSXY.2.2
              (by rw [hSXY.1, hSXY.2.1]; grind only)
            have := OrderedRing.mul_nonneg (price_nonneg_of_core h.toStepKKTCore u) (show 0 ≤ 1 - W X u - W Y u by grind only)
            grind only
      have hmul : b * ψ = K_bot h.hK μ W w X + K_bot h.hK μ W w Y - b := by
        dsimp only [ψ, f_eff]
        have a := mul_div_cancel_left_pos (b := K_bot h.hK μ W w X) hbne
        have b' := mul_div_cancel_left_pos (b := K_bot h.hK μ W w Y) hbne
        grind only
      have hD2 : β - m - 1 = 2 * v := by dsimp only [v]; grind only
      rw [hD2] at hpb
      dsimp only [A_ep]; grind only
    have hq_act_ge : e - (b * ψ - A_ep) ≤
        tripleIntegral (weightAt w) (fun tr =>
          if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then slots tr isAct else 0) := by
      have hsum_q : tripleIntegral (weightAt w) (fun tr =>
            if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then slots tr isAct else 0) +
          tripleIntegral (weightAt w) (fun tr =>
            if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then slots tr isMiss else 0) = e := by
        rw [← tripleIntegral_add]; dsimp only [e]; unfold massQ
        refine tripleIntegral_congr_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) fun tr htr => ?_
        by_cases hcond : hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr
        · rw [ite_eq_left hcond, ite_eq_left hcond, ite_eq_left hcond]
          obtain ⟨n12, n23, n31⟩ := (endpoint_triple_classes h.toStepKKTCore htD htr).2 hcond.2
          have hpair_add : ∀ u : Fin K, isAct u + isMiss u = (if degree μ W u = D then 1 else 0) := by
            intro u; dsimp only [isAct, isMiss]
            by_cases hu : degree μ W u = D
            · by_cases ha : 0 < W X u ∨ 0 < W Y u <;> simp only [hu, ha, and_true, and_false,
                not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> grind only
            · simp only [hu, false_and, ite_false]; grind only
          have htot_eq : slots tr isAct + slots tr isMiss =
              (if degree μ W tr.1 = D then (1 : R) else 0) +
              (if degree μ W tr.2.1 = D then (1 : R) else 0) +
              (if degree μ W tr.2.2 = D then (1 : R) else 0) := by
            unfold slots
            have a1 := hpair_add tr.1; have a2 := hpair_add tr.2.1; have a3 := hpair_add tr.2.2
            grind only
          rw [htot_eq]
          rcases hcond.1 with h1 | h2 | h3
          · have h2' : degree μ W tr.2.1 ≠ D := fun p => n12 ⟨h1, p⟩
            have h3' : degree μ W tr.2.2 ≠ D := fun p => n31 ⟨p, h1⟩
            simp [h1, h2', h3']; grind only
          · have h1' : degree μ W tr.1 ≠ D := fun p => n12 ⟨p, h2⟩
            have h3' : degree μ W tr.2.2 ≠ D := fun p => n23 ⟨h2, p⟩
            simp [h1', h2, h3']; grind only
          · have h1' : degree μ W tr.1 ≠ D := fun p => n31 ⟨h3, p⟩
            have h2' : degree μ W tr.2.1 ≠ D := fun p => n23 ⟨p, h3⟩
            simp [h1', h2', h3]; grind only
        · rw [ite_eq_right hcond, ite_eq_right hcond, ite_eq_right hcond]; grind only
      have hmiss_q_le : tripleIntegral (weightAt w) (fun tr =>
            if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then slots tr isMiss else 0) ≤
          mean μ (fun u => price μ w u * isMiss u) := by
        rw [← paid_marginal_eq h.toStepKKTCore isMiss]
        refine tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) fun tr _ => ?_
        split
        · exact Std.le_refl _
        · unfold slots; dsimp only [isMiss]
          have a : 0 ≤ (if degree μ W tr.1 = D ∧ ¬ (0 < W X tr.1 ∨ 0 < W Y tr.1) then (1 : R) else 0) := by split <;> grind only
          have b' : 0 ≤ (if degree μ W tr.2.1 = D ∧ ¬ (0 < W X tr.2.1 ∨ 0 < W Y tr.2.1) then (1 : R) else 0) := by split <;> grind only
          have c' : 0 ≤ (if degree μ W tr.2.2 = D ∧ ¬ (0 < W X tr.2.2 ∨ 0 < W Y tr.2.2) then (1 : R) else 0) := by split <;> grind only
          grind only
      grind only
    have hact_f : ∀ u : Fin K, ψ * isAct u ≤ f_eff u := fun u => by
      dsimp only [isAct]
      by_cases ha : degree μ W u = D ∧ (0 < W X u ∨ 0 < W Y u)
      · rw [ite_eq_left ha]
        rcases ha.2 with hXu | hYu
        · have h1 := hmin_ψ X u ⟨hSXY.1, ha.1, hXu⟩
          have hX1 := (hf_bounds X).2; grind only
        · have h1 := hmin_ψ Y u ⟨hSXY.2.1, ha.1, hYu⟩
          have hY1 := (hf_bounds Y).2; grind only
      · rw [ite_eq_right ha]; have := (hf_bounds u).1; grind only
    have hpt : ∀ tr : Triple K, 0 < weightAt w tr →
        (if hasTop h.hK μ W tr ∧ hasBot h.hK μ W tr then 1 + ψ else 0) +
        (if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then ψ * slots tr isAct else 0) ≤
        slots tr f_eff := by
      intro tr htr
      have f1 := (hf_bounds tr.1).1; have f2 := (hf_bounds tr.2.1).1; have f3 := (hf_bounds tr.2.2).1
      by_cases h1 : hasTop h.hK μ W tr
      · by_cases h2 : hasBot h.hK μ W tr
        · simp [h1,h2]
          have := hu_ge_1_add_ψ tr htr h2; grind only
        · simp [h1,h2]
          have a1 := hact_f tr.1; have a2 := hact_f tr.2.1; have a3 := hact_f tr.2.2
          unfold slots; grind only
      · simp only [h1, false_and, ite_false]; unfold slots; grind only
    have hint := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) hpt
    rw [tripleIntegral_add, htot_f] at hint
    have hu_eq : tripleIntegral (weightAt w)
          (fun tr => if hasTop h.hK μ W tr ∧ hasBot h.hK μ W tr then 1 + ψ else 0) =
        (1 + ψ) * b := by
      rw [hb_eq_u]; unfold massU; rw [← tripleIntegral_scale]
      exact tripleIntegral_congr fun tr => by split <;> grind only
    have hq_eq : tripleIntegral (weightAt w)
          (fun tr => if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then ψ * slots tr isAct else 0) =
        ψ * tripleIntegral (weightAt w)
          (fun tr => if hasTop h.hK μ W tr ∧ ¬ hasBot h.hK μ W tr then slots tr isAct else 0) := by
      rw [← tripleIntegral_scale]
      exact tripleIntegral_congr fun tr => by split <;> grind only
    rw [hu_eq, hq_eq] at hint
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left hq_act_ge hψ_bounds.1
    grind only
  exact ⟨hk_ep, hv_ep, b, ψ, e, z, Std.le_of_lt hbpos, hψ_bounds.1, hψ_bounds.2, he_nn,
    hA_le_bψ, hα_e_le_bz, h_base, h_active, h_one, h_two⟩

end Field2Spokes


section ActualSupport
open SimplexMassMaximizerRowCost HalfDensityMaximizerBridge

/-- This extraction keeps the support map and the jointly optimal kernel.
No conclusion about the price of a blocked bottom entry is used. -/
theorem halfSupport_to_stepCore {n : Nat} {β B : R} {Y : Step n}
    (small : β < 3/2) (half : HalfSupport β B Y) :
    ∃ (m : Nat) (e : Fin m → Fin n), (∀ a b, e a=e b → a=b) ∧
      (∀ i, 0 < Y.1 i ↔ ∃ k, e k=i) ∧
      let μ := fun k => Y.1 (e k)
      let W := fun k l => Y.2 (e k) (e l)
      ∃ (best : JointMax β (μ,W)) (w : List (R × Triple m)),
        StepKKTCore m μ best.1.1.2 W β (AdmissibleZero μ W β) w ∧
        density μ W=1/2 ∧ (∃ i, degree μ W i ≤ β/3) ∧
        (∀ i, rowCost μ W (price μ w) i = density μ W - β*totalMarkedMass w) ∧
        0 < (1/2-B/3)/B ∧ (1/2-B/3)/B ≤ totalMarkedMass w ∧ totalMarkedMass w ≤ 1/6 := by
  obtain ⟨m,e,inj,image,best,w,pos,rho,lo,face,rows,L,Ls,su⟩ := half
  refine ⟨m,e,inj,image,best,w,?_,rho,lo,fun i => (rows i).trans (by rw [rho]),L,Ls,su⟩
  exact ⟨StepKKTToMasterSelectedBridge.pos_of_fsum_one best.1.1.2,pos,best.1.2,face,
    Std.lt_of_lt_of_le L Ls,Std.le_of_eq rho.symm,small⟩

open ExtremalPriceCeilingAndBottomLaws.ThreeCellSubThreeHalvesControl in
/-- The bottom hypotheses really do permit a full edge with price sum
strictly below one. This control is not a half-density maximizer. -/
theorem threeCell_fullEdge_control :
    StepExtremalCore 3 μS μS_one WS βS (AdmissibleZero μS WS βS) wS ∧
    WS 0 1 = 1 ∧ price μS wS 0 + price μS wS 1 = 11/13 ∧
    price μS wS 0 + price μS wS 1 < 1 := by
  have three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have ⟨d0, d1, d2⟩ := WS_degs
  have raw (i : Fin 3) : μS i * price μS wS i =
      (9/62:R) * slots (0,1,2) (fun j => if i=j then (1:R) else 0)+0 := by
    rw [wS, cyclic_price, CommSemiring.mul_comm, price, Field.div_mul_cancel
      (by have := μS_pos i; grind only)]
    rfl
  have p0 := raw 0; have p1 := raw 1; have p2 := raw 2
  simp [μS, slots] at p0 p1 p2
  have p0' : price μS wS 0 = 9/26 := by grind only
  have p1' : price μS wS 1 = 1/2 := by grind only
  have p2' : price μS wS 2 = 1/2 := by grind only
  have htight : Tight μS WS βS (0, 1, 2) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [WS]; grind only
    · simp [WS]; grind only
    · simp [WS]; grind only
    · unfold slots βS; rw [d0, d1, d2]; grind only
  have hrot (t : Triple 3) (ht : Tight μS WS βS t) : Tight μS WS βS (rotate t) := by
    rcases t with ⟨a, b, d⟩
    exact ⟨⟨ht.1.2.1, ht.1.2.2, ht.1.1⟩, by
      have hs := ht.2; unfold slots at hs ⊢; dsimp [rotate]; grind only⟩
  have hv : ∀ z ∈ wS, 0 ≤ z.1 ∧ Tight μS WS βS z.2 := by
    intro z hz
    simp only [wS, wSRaw, cyclic, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨by grind only, htight⟩
    · exact ⟨by grind only, hrot _ htight⟩
    · exact ⟨by grind only, hrot _ (hrot _ htight)⟩
  have hsg : PairSigns WS (AdmissibleZero μS WS βS) (price μS wS) := by
    refine ⟨fun i j _ => ?_, fun i j hall hnf => ?_⟩
    · rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;> grind only
    · rcases hall with hpos | ha
      · rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;>
          first
          | (simp [WS] at hpos; grind only)
          | (simp [WS] at hnf; grind only)
          | grind only
      · exact (WS_admissibleZero_empty i j ha).elim
  have htot_mean := mean_price μS μS_pos wS
  have hface : FaceKKT μS μS_one WS βS (AdmissibleZero μS WS βS) wS := by
    refine ⟨hv, table_support μS WS βS wS hv, cyclic_weight wSRaw, fun i =>
      ⟨price_nonnegative μS μS_pos wS (fun z hz => (hv z hz).1) i, cyclic_first_price μS wSRaw i⟩,
      hsg, (table_test wS (fun _ => 1)).symm, htot_mean,
      paid_degree μS μS_pos WS βS wS (fun z hz => (hv z hz).2), fun a => ?_⟩
    have hinp : FaceStarInputs μS μS_one WS (AdmissibleZero μS WS βS) wS a :=
      ⟨marginal_test μS μS_pos wS, WS_box a, hsg.occupied a, hsg.nonfull a, htot_mean⟩
    exact ⟨hinp, face_star_filling hinp⟩
  have htot : totalMarkedMass wS = 9 / 62 := by
    change ((9 / 62 : R) / 3) * 1 + (((9 / 62 : R) / 3) * 1 + (((9 / 62 : R) / 3) * 1 + 0)) = 9 / 62
    grind only
  have hrc (i : Fin 3) : rowCost μS WS (price μS wS) i = density μS WS - βS * totalMarkedMass wS := by
    rw [WS_density, htot]
    change μS 0 * (WS i 0 * (1 - price μS wS 0)) +
        (μS 1 * (WS i 1 * (1 - price μS wS 1)) +
         (μS 2 * (WS i 2 * (1 - price μS wS 2)) + 0)) = 486 / 961 - βS * (9 / 62)
    rw [p0', p1', p2']
    rcases three i with rfl | rfl | rfl <;> (simp [μS, WS, βS]; grind only)
  let base : StepKKTCore 3 μS μS_one WS βS (AdmissibleZero μS WS βS) wS :=
    ⟨by omega, μS_pos, ⟨WS_symm, WS_box, WS_cap⟩, hface,
      by rw [htot]; grind only, by rw [WS_density]; grind only, by unfold βS; grind only⟩
  have bottom_ne (i : Fin 3) (bot : degree μS WS i = minDeg base.hK μS WS) : i≠0 := by
    intro eq; subst i
    have le := minDeg_le base.hK μS WS 1
    rw [d0] at bot; rw [d1] at le; grind only
  have bottom_price (i : Fin 3) (bot : degree μS WS i = minDeg base.hK μS WS) :
      price μS wS i=1/2 := by
    have ne := bottom_ne i bot
    rcases three i with eq|eq|eq
    · exact (ne eq).elim
    · simpa only [eq] using p1'
    · simpa only [eq] using p2'
  let l := botAnchor base.hK μS WS
  have q : price μS wS l = 1/2 := bottom_price l rfl
  refine ⟨⟨base, hrc, ?_, ?_, ?_⟩, by simp [WS], ?_, ?_⟩
  · intro i; change _ ≤ price μS wS l; rw [q]
    rcases three i with eq|eq|eq <;> subst i <;> grind only
  · intro i hi; exact (bottom_price i hi).trans q.symm
  · intro i blocked; change 1 ≤ price μS wS l + _
    rw [q]
    rcases three i with eq|eq|eq
    · subst i
      have ne := bottom_ne l rfl
      have pos : 0 < WS l 0 := by simp only [WS,ne,ite_false,or_true,ite_true]; grind only
      exact (blocked (Or.inl pos)).elim
    · subst i; grind only
    · subst i; grind only
  · grind only
  · grind only
end ActualSupport



section TopMarks
variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

private theorem ind_mass_pos {v : Triple K → R} (nn : ∀ t, 0 ≤ v t)
    {P : Triple K → Prop} [DecidablePred P] {t : Triple K} (hv : 0 < v t) (ht : P t) :
    0 < tripleIntegral v (fun z => if P z then 1 else 0) := by
  have f (i j k : Fin K) : 0 ≤ v (i,j,k) * (if P (i,j,k) then 1 else 0) :=
    OrderedRing.mul_nonneg (nn _) (by split <;> grind only)
  rcases t with ⟨i,j,k⟩
  apply (fsum_pos_iff (fun a => fsum_nonneg (fun b => fsum_nonneg (f a b)))).mpr
  refine ⟨i,(fsum_pos_iff (fun b => fsum_nonneg (f i b))).mpr ⟨j,(fsum_pos_iff (f i j)).mpr ⟨k,?_⟩⟩⟩
  rw [ite_eq_left ht,Semiring.mul_one]; exact hv

private theorem first_pos_of_price (h : StepKKTCore K μ one W β A w)
    {i : Fin K} (hp : 0 < price μ w i) : ∃ a b, 0 < weightAt w (i,a,b) := by
  apply Classical.byContradiction
  intro none
  have zero (a b : Fin K) : weightAt w (i,a,b) = 0 :=
    Std.le_antisymm (Std.not_lt.mp (fun pos => none ⟨a,b,pos⟩)) (h.face.table _).1
  have eq := (h.face.prices i).2
  simp only [zero,fsum_const,Semiring.mul_zero] at eq
  grind only

/-- Every positively paid top in Leaf 3 is on a marked triangle meeting the
bottom. This is a restriction on the support, not all-pair complementarity. -/
private theorem top_price_le (h : StepExtremalCore K μ one W β A w)
    (zero : massQ h.hK μ W w = 0) {i : Fin K} (di : degree μ W i = maxDeg h.hK μ W) :
    price μ w i ≤ 1 - price μ w (botAnchor h.hK μ W) := by
  have qb := (q_ge_half_lt_one h).2
  apply Std.not_lt.mp; intro expensive
  obtain ⟨a,b,hw⟩ := first_pos_of_price h.toStepKKTCore (i := i) (by grind only)
  have bot : hasBot h.hK μ W (i,a,b) := by
    apply Classical.byContradiction; intro no
    have pos : 0 < massQ h.hK μ W w :=
      ind_mass_pos (weightAt_nonneg_of_core h.toStepKKTCore) hw ⟨Or.inl di,no⟩
    grind only
  have occ := (tight_of_weight_pos h.face hw).1
  have sep := minDeg_lt_half_lt_maxDeg h.toStepKKTCore
  rcases bot with e | e | e
  · change degree μ W i = minDeg h.hK μ W at e; grind only
  · have eq := h.botPriceEq a e; have le := h.face.signs.occupied i a occ.1; grind only
  · have eq := h.botPriceEq b e; have le := h.face.signs.occupied b i occ.2.2; grind only

theorem stepKKT_anchorMarks (h : StepExtremalCore K μ one W β A w)
    (half : density μ W = 1/2) (leaf : Leaf3 (stepProfile h.hK μ one W β w)) :
    AnchorMarks (stepProfile h.hK μ one W β w) := by
  let x := stepProfile h.hK μ one W β w
  let D := maxDeg h.hK μ W
  let m := minDeg h.hK μ W
  let t := β-m-D
  let q := price μ w (botAnchor h.hK μ W)
  let s := totalMarkedMass w
  let c := 1/2-β*s
  let L : Fin K → R := fun k => if degree μ W k=D then q-price μ w k else 0
  let J : Fin K → R := fun k => if degree μ W k=D then 1 else 0
  have zero : massQ h.hK μ W w=0 := leaf.2
  have td : t < D := leaf.1.2
  have mt : m < t := leaf.1.1
  have ⟨ql,qu⟩ := q_ge_half_lt_one h
  have ln (k : Fin K) : 0 ≤ L k := by
    dsimp only [L]; split
    · have le := h.priceCeiling k; dsimp only [q]; grind only
    · exact Std.le_refl _
  have jn (k : Fin K) : 0 ≤ J k := by dsimp only [J]; split <;> grind only
  have count : massU h.hK μ W w ≤ mean μ (fun k => price μ w k * J k) := by
    rw [←paid_marginal_eq h.toStepKKTCore J]
    apply tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore)
    intro tr _
    have a := jn tr.1; have b := jn tr.2.1; have c' := jn tr.2.2
    unfold slots
    split
    · rename_i yes
      rcases yes.1 with di|di|di
      · have : J tr.1 = 1 := ite_eq_left di; grind only
      · have : J tr.2.1 = 1 := ite_eq_left di; grind only
      · have : J tr.2.2 = 1 := ite_eq_left di; grind only
    · grind only
  have alpha := (StepKKTToMasterSelectedBridge.faceKKT_topCount_bound h.hK h.hμ one h.feas
    h.face h.hs h.hdens h.hβ td).1
  rw [h.equalRowCost,half,zero] at alpha
  have buy := OrderedRing.mul_le_mul_of_nonneg_left
    (show D-c-s ≤ mean μ (fun k => price μ w k * J k) by grind only)
    (show 0 ≤ 2*q-1 by grind only)
  have weights : (2*q-1)*mean μ (fun k => price μ w k * J k) ≤ (1-q)*mean μ L := by
    rw [←mean_scale,←mean_scale]
    apply mean_mono (μ_nonneg_of_core h.toStepKKTCore)
    intro k
    by_cases di : degree μ W k=D
    · have pos := OrderedRing.mul_nonneg (show 0 ≤ q by grind only)
        (show 0 ≤ 1-q-price μ w k by have := top_price_le h zero di; grind only)
      simp only [J,L,di,ite_true]; grind only
    · simp only [J,L,di,ite_false]; grind only
  have miss (i : Fin K) (hi : IsBridge x i) :
      mean μ (fun k => L k*(1-W i k)) ≤ (1-q)*(β-m-1)-2*(3/2-β)*s := by
    have pos : 0 < mean μ (fun j => if degree μ W j=D then W i j else 0) := hi.2
    obtain ⟨j,_,hj⟩ := exists_of_mean_pos (μ_nonneg_of_core h.toStepKKTCore)
      (fun j => by split; exact (h.feas.2.1 i j).1; exact Std.le_refl _) pos
    by_cases dj : degree μ W j=D
    · rw [ite_eq_left dj] at hj
      have di : degree μ W i=t := hi.1
      have ds : degree μ W i + degree μ W j = β-m := by dsimp only [t] at di; grind only
      have mono : mean μ (fun k => L k*(1-W i k)) ≤ mean μ (fun k =>
          (q-price μ w k)*(1-W i k-W j k)) := by
        apply mean_mono (μ_nonneg_of_core h.toStepKKTCore)
        intro k
        by_cases dk : degree μ W k=D
        · have jk : W j k=0 := highMiss_of_half h half dj (dk ▸ td)
          simp only [L,dk,ite_true,jk]; grind only
        · simp only [L,dk,ite_false,Semiring.zero_mul]
          exact K_pair_integrand_nonneg h hj ds k
      have eq := K_pair_mean_eq h ds
      rw [half] at eq
      grind only
    · rw [ite_eq_right dj] at hj; exact (Std.lt_irrefl hj).elim
  refine ⟨StepKKTToMasterSelectedBridge.face_positiveMean h.hK h.hμ one W β w,trivial,
    fun k _ => ln k,fun _ _ => trivial,?_,fun _ _ sub old i j => sub i j (old i j),?_⟩
  · obtain ⟨_,⟨dD,_,_,_,dc,dq,_,_⟩⟩ := StepKKTToMasterSelectedBridge.faceState_coords h.hK μ one W β w
    change (2*q-1)*((StepKKTToMasterSelectedBridge.faceState h.hK μ one W β w).D -
      (StepKKTToMasterSelectedBridge.faceState h.hK μ one W β w).c - s) ≤ (1-q)*mean μ L
    rw [dD,dc]; exact Std.le_trans buy weights
  · intro i j hi hj
    refine ⟨?_,?_,?_⟩
    · have e := miss i hi
      change mean μ (fun k => L k*(1-W i k)) ≤ (1-q)*(D+t-1)-2*(3/2-β)*s
      dsimp only [t] at *; grind only
    · have e := miss j hj
      change mean μ (fun k => L k*(1-W j k)) ≤ (1-q)*(D+t-1)-2*(3/2-β)*s
      dsimp only [t] at *; grind only
    · intro ij k _
      by_cases dk : degree μ W k=D
      · apply Or.inr
        have di : degree μ W i=t := hi.1
        have dj : degree μ W j=t := hj.1
        exact exterior_disjoint_of_core h.toStepKKTCore ij (by dsimp only [t] at *; grind only)
      · exact Or.inl (show L k=0 from ite_eq_right dk)
end TopMarks



section ThirdRoot
variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

private theorem root_ranges {d s q x g : R}
    (dl : 36/1000 ≤ d) (du : d ≤ 55/1000) (sp : 0 < s) (su : 6*s ≤ 1)
    (qp : 1/2 ≤ q) (qu : q < 1) (gn : 0 ≤ g) (gx : g ≤ 2*x)
    (Kp : 2*d*s ≤ (1-q)*g) (cap : x ≤ (1/2+d)*s)
    (charge : x+d+2*g ≤ (1+2*d)*s) :
    3/150 ≤ s ∧ q ≤ 87/100 ∧ 35/500 ≤ x/s ∧ x/s ≤ 278/500 ∧
      0 ≤ g/s ∧ g/s ≤ 139/125 := by
  have ds := OrderedRing.mul_le_mul_of_nonneg_right dl (Std.le_of_lt sp)
  have us := OrderedRing.mul_le_mul_of_nonneg_right du (Std.le_of_lt sp)
  have half := OrderedRing.mul_le_mul_of_nonneg_right (show 1-q ≤ 1/2 by grind only) gn
  have ds2 := OrderedRing.mul_le_mul_of_nonneg_left (show 2*s ≤ 1 by grind only)
    (show 0 ≤ d by grind only)
  have gs : g ≤ s/2 := by grind only
  have qs := OrderedRing.mul_le_mul_of_nonneg_left gs (show 0 ≤ 1-q by grind only)
  refine ⟨by grind only,?_,(le_div_iff_pos sp).mpr (by grind only),
    (div_le_iff_pos sp).mpr (by grind only),(le_div_iff_pos sp).mpr (by grind only),
    (div_le_iff_pos sp).mpr (by grind only)⟩
  apply cancel_pos sp; grind only

/-- The seven intervals for the two Leaf 3 refutations hold on the whole
active interval. In particular the price ceiling here is numerical, not an
assumption: the bottom charge bounds `g/s`, and `K` then bounds `q`. -/
theorem stepKKT_leafThreeBox (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) {y : R} (active : Active (stepProfile h.hK μ one W β w) y)
    (leaf : Leaf3 (stepProfile h.hK μ one W β w)) :
    ∀ i, SlotField.inside (SlotBounds.Numeric.leafThreeBox i)
      (SlotField.coord (stepProfile h.hK μ one W β w) i) := by
  let x := stepProfile h.hK μ one W β w
  let d := 3/2-β
  let s := x.s
  let g := x.D+x.t-1
  let v := x.D-1/2
  let q := x.star.q
  have ba : 263/182 < β := active.above
  have bu : β ≤ 183/125 := active.masterHi
  have dl : (36/1000:R) ≤ d := by dsimp only [d]; grind only
  have du : d ≤ 55/1000 := by dsimp only [d]; grind only
  have sp : 0 < s := h.hs
  have su : 6*s ≤ 1 := by have a : 3*s < 1/2 := three_mul_s_lt_half_of_core h.toStepKKTCore; grind only
  have qp : 1/2 ≤ q ∧ q < 1 := q_ge_half_lt_one h
  have mt : x.m < x.t := leaf.1.1
  have td : x.t < x.D := leaf.1.2
  have zero : massQ h.hK μ W w=0 := leaf.2
  have eqβ : x.t=β-x.m-x.D := rfl
  have eqc : x.c=1/2-β*s := rfl
  have gn : 0 ≤ g := by
    have a : 1 < β-x.m := one_lt_D_add_t_of_half h half
    dsimp only [g]; grind only
  have gx : g ≤ 2*v := by dsimp only [g,v]; grind only
  have kg : 2*d*s ≤ (1-q)*g := by
    have a : 2*d*s ≤ (1-q)*(β-x.m-1) := K_nonneg_of_half h half
    dsimp only [g]; grind only
  have dc : x.D-(1/2-β*s) ≤ 2*s := by
    have a := maxDeg_sub_c_le_two_s h; rw [half] at a; exact a
  have cap : v ≤ (1/2+d)*s := by dsimp only [v,d]; grind only
  have ⟨un,_,rn,wn,parts⟩ := mass_nonneg_and_sum h.toStepKKTCore
  let b := botPaid h.hK μ W w
  have be : b=x.u+x.r := botPaid_eq_u_add_r h.toStepKKTCore mt
  have bc : b+(β-x.m-1-2*d*s) ≤ x.m-x.c := botPaid_add_e_le_m_sub_c h half mt
  have alpha := (StepKKTToMasterSelectedBridge.faceKKT_topCount_bound h.hK h.hμ one h.feas h.face
    h.hs h.hdens h.hβ td).1
  rw [h.equalRowCost,half,zero] at alpha
  change x.D-(1/2-β*s) ≤ s+x.u+0 at alpha
  change 0 ≤ x.u at un; change 0 ≤ x.r at rn; change 0 ≤ x.w at wn
  change x.u+x.q_m+x.r+x.w=x.s at parts; change x.q_m=0 at zero
  have charge : v+d+2*g ≤ (1+2*d)*s := by dsimp only [v,d,g] at *; grind only
  obtain ⟨sl,qu,xl,xu,gl,gu⟩ := root_ranges dl du sp su qp.1 qp.2 gn gx kg cap charge
  have bl : 0 ≤ (x.u+x.r)/s := (le_div_iff_pos sp).mpr (by grind only)
  have bh : (x.u+x.r)/s ≤ 1 := (div_le_iff_pos sp).mpr (by grind only)
  have wl : 0 ≤ x.w/s := (le_div_iff_pos sp).mpr (by grind only)
  have wu : x.w/s ≤ 1 := (div_le_iff_pos sp).mpr (by grind only)
  have xb : x.β = β := rfl
  intro i
  change SlotField.inside (SlotBounds.Numeric.leafThreeBox i) (SlotField.coord x i)
  rcases i with _|(_|(_|(_|(_|(_|(_|i))))))
  all_goals dsimp [SlotField.inside,SlotBounds.Numeric.leafThreeBox,SlotField.coord]
  all_goals dsimp only [s,d,v,g,q] at *; grind only
end ThirdRoot



section ThirdSpokes
variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

private theorem bottom_indicator (h : StepKKTCore K μ one W β A w)
    (mt : minDeg h.hK μ W < β-minDeg h.hK μ W-maxDeg h.hK μ W) :
    tripleIntegral (weightAt w) (fun tr => if hasBot h.hK μ W tr then 1 else 0) =
      botPaid h.hK μ W w := by
  rw [botPaid_eq_u_add_r h mt]; unfold massU massR; rw [←tripleIntegral_add]
  apply tripleIntegral_congr; intro tr
  by_cases a : hasTop h.hK μ W tr <;> by_cases b : hasBot h.hK μ W tr <;> simp [a,b] <;> grind only

private theorem replace_pair (h : StepKKTCore K μ one W β A w) {a b k i : Fin K}
    (ab : 0 < W a b) (sum : degree μ W a+degree μ W b+degree μ W k=β)
    (ia : 0 < W i a) (ib : 0 < W i b) : degree μ W i ≤ degree μ W k := by
  have cap := h.feas.2.2 (i,a,b) ⟨ia,ab,(h.feas.1 b i ▸ ib)⟩
  change degree μ W i+degree μ W a+degree μ W b ≤ β at cap; grind only

private theorem misses_corner (h : StepKKTCore K μ one W β A w)
    {i : Fin K} (high : β/3 < degree μ W i) {tr : Triple K} (pos : 0 < weightAt w tr) :
    W i tr.1=0 ∨ W i tr.2.1=0 ∨ W i tr.2.2=0 := by
  obtain ⟨occ,eq⟩ := tight_of_weight_pos h.face pos
  unfold slots at eq
  have a := (h.feas.2.1 i tr.1).1; have b := (h.feas.2.1 i tr.2.1).1
  have c := (h.feas.2.1 i tr.2.2).1
  apply Classical.byContradiction; intro bad
  have ia : 0 < W i tr.1 := by grind only
  have ib : 0 < W i tr.2.1 := by grind only
  have ic : 0 < W i tr.2.2 := by grind only
  have c' := replace_pair h occ.1 eq ia ib
  have a' := replace_pair h (k := tr.1) occ.2.1 (by grind only) ib ic
  have b' := replace_pair h (k := tr.2.1) occ.2.2 (by grind only) ic ia
  grind only

/-- Removing the bottom slot leaves at most one hit on a bottom triangle
and at most two on every other triangle when the row degree exceeds β/3. -/
theorem highRow_bottom_payment (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) (mt : minDeg h.hK μ W < β-minDeg h.hK μ W-maxDeg h.hK μ W)
    {i : Fin K} (high : β/3 < degree μ W i) (im : minDeg h.hK μ W < degree μ W i) :
    degree μ W i-(1/2-β*totalMarkedMass w)-2*totalMarkedMass w+botPaid h.hK μ W w ≤
      K_bot h.hK μ W w i := by
  let m := minDeg h.hK μ W
  let f (k : Fin K) := if degree μ W k=m then 0 else W i k
  have le (k) : f k ≤ W i k := by dsimp [f]; split; exact (h.feas.2.1 i k).1; exact Std.le_refl _
  have remove (k) (eq : degree μ W k=m) : f k=0 := ite_eq_left eq
  have slot (tr) (pos : 0 < weightAt w tr) :
      slots tr f ≤ 2-(if hasBot h.hK μ W tr then 1 else 0) := by
    have a := le tr.1; have b := le tr.2.1; have c := le tr.2.2
    have tight := tight_of_weight_pos h.face pos
    have occ := tight.1; have sum := tight.2; unfold slots at sum ⊢
    by_cases bot : hasBot h.hK μ W tr
    · rw [ite_eq_left bot]
      have pair {y z : Fin K} (yz : 0 < W y z) (ds : degree μ W y+degree μ W z = β-m) :
          W i y+W i z ≤ 1 := by
        have dis := exterior_disjoint_of_core h.toStepKKTCore (c := i) yz (by grind only)
        rw [h.feas.1 y i,h.feas.1 z i] at dis; exact dis
      rcases bot with d|d|d
      · rw [remove _ d]; have := pair occ.2.1 (by grind only); grind only
      · rw [remove _ d]; have := pair occ.2.2 (by grind only); grind only
      · rw [remove _ d]; have := pair occ.1 (by grind only); grind only
    · rw [ite_eq_right bot]
      have aa := (h.feas.2.1 i tr.1).2; have bb := (h.feas.2.1 i tr.2.1).2
      have cc := (h.feas.2.1 i tr.2.2).2
      rcases misses_corner h.toStepKKTCore high pos with z|z|z <;> grind only
  have agg := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) slot
  have two : tripleIntegral (weightAt w) (fun _ => (2:R)) = 2*totalMarkedMass w := by
    rw [h.face.total,←tripleIntegral_scale]; exact tripleIntegral_congr fun _ => by grind only
  rw [tripleIntegral_sub,two,bottom_indicator h.toStepKKTCore mt,paid_marginal_eq h.toStepKKTCore f] at agg
  have both : mean μ (fun k => price μ w k*f k)+K_bot h.hK μ W w i =
      degree μ W i-(1/2-β*totalMarkedMass w) := by
    rw [←half,←h.equalRowCost,←mean_price_mul_W h.toStepKKTCore]
    unfold K_bot; rw [←mean_add]; exact mean_congr fun k => by dsimp [f,m]; split <;> grind only
  grind only

private theorem pair_on_bottom (h : StepKKTCore K μ one W β A w)
    {tr : Triple K} (pos : 0 < weightAt w tr) (bot : hasBot h.hK μ W tr) (top : hasTop h.hK μ W tr)
    (f : Fin K → R) (nn : ∀ i, 0 ≤ f i) :
    ∃ H j, degree μ W H=maxDeg h.hK μ W ∧ degree μ W j=β-minDeg h.hK μ W-maxDeg h.hK μ W ∧
      0 < W H j ∧ f H+f j ≤ slots tr f := by
  obtain ⟨occ,eq⟩ := tight_of_weight_pos h.face pos
  have sep := minDeg_lt_half_lt_maxDeg h
  have mD : minDeg h.hK μ W≠maxDeg h.hK μ W := by grind only
  unfold slots at eq ⊢
  have n1 := nn tr.1; have n2 := nn tr.2.1; have n3 := nn tr.2.2
  rcases bot with b|b|b <;> rcases top with a|a|a
  all_goals first
    | exact (mD (b.symm.trans a)).elim
    | exact ⟨_,_,a,by grind only,occ.1,by grind only⟩
    | exact ⟨_,_,a,by grind only,occ.2.1,by grind only⟩
    | exact ⟨_,_,a,by grind only,occ.2.2,by grind only⟩
    | exact ⟨_,_,a,by grind only,(h.feas.1 _ _ ▸ occ.1),by grind only⟩
    | exact ⟨_,_,a,by grind only,(h.feas.1 _ _ ▸ occ.2.1),by grind only⟩
    | exact ⟨_,_,a,by grind only,(h.feas.1 _ _ ▸ occ.2.2),by grind only⟩

private theorem paid_ordinary (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) {H j : Fin K} (dH : degree μ W H=maxDeg h.hK μ W)
    (dj : degree μ W j=β-minDeg h.hK μ W-maxDeg h.hK μ W)
    (mt : minDeg h.hK μ W < degree μ W j) (high : β/3 < degree μ W j)
    (edge : 0 < W H j) {tr : Triple K} (pos : 0 < weightAt w tr)
    (nb : ¬hasBot h.hK μ W tr) (nt : ¬hasTop h.hK μ W tr)
    {gain : R} (upper : gain ≤ botPaid h.hK μ W w)
    (row : gain ≤ degree μ W j-(1/2-β*totalMarkedMass w)-2*totalMarkedMass w+botPaid h.hK μ W w) :
    gain ≤ slots tr (K_bot h.hK μ W w) + botPaid h.hK μ W w *
      slots tr (fun i => if degree μ W i=minDeg h.hK μ W then 0 else 1-W H i-W j i) := by
  let b := botPaid h.hK μ W w
  let k := K_bot h.hK μ W w
  let f (i : Fin K) := 1-W H i-W j i
  obtain ⟨occ,eq⟩ := tight_of_weight_pos h.face pos
  unfold slots at eq
  have ds : degree μ W H+degree μ W j=β-minDeg h.hK μ W := by grind only
  have nn (i : Fin K) (di : degree μ W i ≠ minDeg h.hK μ W) : 0 ≤ f i := by
    have a := minDeg_le h.hK μ W i
    have dis := exterior_disjoint_of_core h.toStepKKTCore (c := i) edge (by grind only)
    dsimp [f]; grind only
  have a : degree μ W tr.1 ≠ minDeg h.hK μ W := fun x => nb (.inl x)
  have b' : degree μ W tr.2.1 ≠ minDeg h.hK μ W := fun x => nb (.inr (.inl x))
  have c : degree μ W tr.2.2 ≠ minDeg h.hK μ W := fun x => nb (.inr (.inr x))
  have fa := nn _ a; have fb := nn _ b'; have fc := nn _ c
  have bn : 0 ≤ b := Std.le_of_lt (botPaid_pos h)
  have kn (i) : 0 ≤ k i := (K_bot_bounds h.toStepKKTCore i).1
  have ka := kn tr.1; have kb := kn tr.2.1; have kc := kn tr.2.2
  have na : degree μ W tr.1 ≠ maxDeg h.hK μ W := fun x => nt (.inl x)
  have nb' : degree μ W tr.2.1 ≠ maxDeg h.hK μ W := fun x => nt (.inr (.inl x))
  have nc : degree μ W tr.2.2 ≠ maxDeg h.hK μ W := fun x => nt (.inr (.inr x))
  have sw : slots tr (fun i => if degree μ W i=minDeg h.hK μ W then 0 else f i) =
      slots tr f := by simp [slots,a,b',c]
  change gain ≤ slots tr k+b*slots tr (fun i => if degree μ W i=minDeg h.hK μ W then 0 else f i)
  rw [sw]
  have close (u v z : Fin K) (uz : 0<W z u) (uv : 0<W u v) (vz : 0<W v z)
      (sum : degree μ W u+degree μ W v+degree μ W z=β)
      (nv : degree μ W v≠maxDeg h.hK μ W) (nz : degree μ W z≠maxDeg h.hK μ W)
      (miss : W j u=0) : 1 ≤ f u ∨ 1 ≤ f v ∨ 1 ≤ f z ∨ gain ≤ k u := by
    by_cases hit : 0<W H u
    · have offV : W H v=0 := by
        have n := (h.feas.2.1 H v).1; have l := le_maxDeg h.hK μ W z
        apply Std.le_antisymm _ n; apply Std.not_lt.mp; intro p
        have e := replace_pair h.toStepKKTCore uv sum hit p; grind only
      have offZ : W H z=0 := by
        have n := (h.feas.2.1 H z).1; have l := le_maxDeg h.hK μ W v
        apply Std.le_antisymm _ n; apply Std.not_lt.mp; intro p
        have e := replace_pair h.toStepKKTCore (k := v) uz (by grind only) p hit; grind only
      by_cases vv : 0 < W j v
      · by_cases zz : 0 < W j z
        · have lo := replace_pair h.toStepKKTCore (k := u) vz (by grind only) vv zz
          have hi : degree μ W u ≤ degree μ W j := by
            apply Std.not_lt.mp; intro opp
            have zero := highMiss_of_half h half dH (dj ▸ opp); rw [zero] at hit; exact Std.lt_irrefl hit
          have e := Std.le_antisymm hi lo
          have price := highRow_bottom_payment h half (by grind only) (i := u) (by grind only) (by grind only)
          exact .inr (.inr (.inr (by grind only)))
        · have n := (h.feas.2.1 j z).1
          exact .inr (.inr (.inl (by dsimp only [f]; grind only)))
      · have n := (h.feas.2.1 j v).1
        exact .inr (.inl (by dsimp only [f]; grind only))
    · have n := (h.feas.2.1 H u).1
      exact .inl (by dsimp only [f]; grind only)
  have alt : 1 ≤ slots tr f ∨ gain ≤ slots tr k := by
    unfold slots
    rcases misses_corner h.toStepKKTCore high pos with e|e|e
    · have := close _ _ _ occ.2.2 occ.1 occ.2.1 eq nb' nc e; grind only
    · have := close _ _ _ occ.1 occ.2.1 occ.2.2 (by grind only) nc na e; grind only
    · have := close _ _ _ occ.2.1 occ.2.2 occ.1 (by grind only) na nb' e; grind only
  rcases alt with full|paid
  · have times := OrderedRing.mul_le_mul_of_nonneg_left full bn
    have nk : 0 ≤ slots tr k := by unfold slots; grind only
    grind only
  · have times := OrderedRing.mul_nonneg bn (show 0 ≤ slots tr f by unfold slots; grind only)
    grind only
end ThirdSpokes



section ThirdBill
open Leaf4RawBills
variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

private theorem high_spoke (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) (leaf : Leaf3 (stepProfile h.hK μ one W β w))
    (zero : massR h.hK μ W w=0) (high : β/3 < β-minDeg h.hK μ W-maxDeg h.hK μ W) :
    let m := minDeg h.hK μ W
    let D := maxDeg h.hK μ W
    let s := totalMarkedMass w
    let c := 1/2-β*s
    let e := β-m-1-2*(3/2-β)*s
    let b := botPaid h.hK μ W w
    (e+b-(D-c-s))*massW h.hK μ W w ≤ b*(m-c-e-b) := by
  let m := minDeg h.hK μ W
  let D := maxDeg h.hK μ W
  let s := totalMarkedMass w
  let c := 1/2-β*s
  let t := β-m-D
  let e := β-m-1-2*(3/2-β)*s
  let b := botPaid h.hK μ W w
  let gain := e+b-(D-c-s)
  let k := K_bot h.hK μ W w
  have mt : m<t := leaf.1.1
  have td : t<D := leaf.1.2
  have kn (i) : 0 ≤ k i := (K_bot_bounds h.toStepKKTCore i).1
  have bn : 0 ≤ b := Std.le_of_lt (botPaid_pos h)
  have top {tr} (pos : 0 < weightAt w tr) (hb : hasBot h.hK μ W tr) : hasTop h.hK μ W tr := by
    apply Classical.byContradiction; intro no
    have a : 0 < massR h.hK μ W w :=
      ind_mass_pos (weightAt_nonneg_of_core h.toStepKKTCore) pos ⟨no,hb⟩
    grind only
  let S (i j : Fin K) := degree μ W i=D ∧ degree μ W j=t ∧ 0 < W i j
  have ex : ∃ H j, S H j := by
    let l := botAnchor h.hK μ W
    have qpos : 0 < price μ w l := by have := (q_ge_half_lt_one h).1; grind only
    obtain ⟨a,b',pos⟩ := first_pos_of_price h.toStepKKTCore qpos
    have hb : hasBot h.hK μ W (l,a,b') := .inl rfl
    obtain ⟨i,j,hi,hj,ed,_⟩ := pair_on_bottom h.toStepKKTCore pos hb (top pos hb) k kn
    exact ⟨i,j,hi,hj,ed⟩
  obtain ⟨H,j,⟨dH,dj,ed⟩,minimal⟩ := exists_min_on_fin_pair S (fun a z => k a+k z) ex
  let C := k H+k j
  let F (i : Fin K) := if degree μ W i=m then 0 else 1-W H i-W j i
  have ds : degree μ W H+degree μ W j=β-m := by dsimp only [t] at *; grind only
  have fn (i) : 0 ≤ F i := by
    unfold F; split
    · exact Std.le_refl _
    · rename_i ne; have lo := minDeg_le h.hK μ W i
      have cap := exterior_disjoint_of_core h.toStepKKTCore (c := i) ed (by grind only)
      grind only
  have upper : gain ≤ b := by
    have dx := maxDeg_sub_c_le_two_s h; rw [half] at dx
    dsimp only [gain,e,t,c,D,s,m] at *; grind only
  have bill (tr : Triple K) (pos : 0 < weightAt w tr) :
      (if hasBot h.hK μ W tr then C else 0)+
        (if ¬hasTop h.hK μ W tr ∧ ¬hasBot h.hK μ W tr then gain else 0) ≤
      slots tr k + b*slots tr F := by
    have snn (u : Fin K → R) (nn : ∀ i, 0 ≤ u i) : 0 ≤ slots tr u := by
      have a := nn tr.1; have b' := nn tr.2.1; have c' := nn tr.2.2; unfold slots; grind only
    have pf := OrderedRing.mul_nonneg bn (snn F fn)
    by_cases hb : hasBot h.hK μ W tr
    · obtain ⟨a,z,da,dz,edge,le⟩ := pair_on_bottom h.toStepKKTCore pos hb (top pos hb) k kn
      have floor : C ≤ k a+k z := minimal a z ⟨da,dz,edge⟩
      simp [hb]; grind only
    · by_cases ht : hasTop h.hK μ W tr
      · have pk := snn k kn; simp [hb,ht]; grind only
      · have row : gain ≤ degree μ W j-c-2*s+b := by dsimp only [gain,e,c,s,t] at *; grind only
        have pay := paid_ordinary h half dH dj (by grind only) (by grind only) ed pos hb ht upper row
        simp [hb,ht]; grind only
  have agg := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) bill
  have slice (P : Triple K → Prop) [DecidablePred P] (v : R) :
      tripleIntegral (weightAt w) (fun tr => if P tr then v else 0) =
        v*tripleIntegral (weightAt w) (fun tr => if P tr then 1 else 0) := by
    rw [←tripleIntegral_scale]; exact tripleIntegral_congr fun tr => by split <;> grind only
  rw [tripleIntegral_add,slice _ C,slice _ gain,bottom_indicator h.toStepKKTCore mt,
    tripleIntegral_add,tripleIntegral_scale,paid_marginal_eq h.toStepKKTCore k,
    paid_marginal_eq h.toStepKKTCore F] at agg
  have pair : C-b-e=mean μ (fun i => price μ w i*F i) := by
    rw [show C-b-e = mean μ (fun i => if degree μ W i=m then 0 else price μ w i*(1-W H i-W j i))
      from pair_budget_exact h half ds]
    exact mean_congr fun i => by dsimp only [F]; split <;> grind only
  have total : mean μ (fun i => price μ w i*k i) = b*(m-c) := by
    have z := mean_price_mul_K_bot h; rw [half] at z; exact z
  change C*b+gain*massW h.hK μ W w ≤ _ at agg
  rw [total,←pair] at agg
  change gain*massW h.hK μ W w ≤ b*(m-c-e-b); grind only

theorem stepKKT_highThirdBills (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) {y : R} (active : Active (stepProfile h.hK μ one W β w) y)
    (leaf : Leaf3 (stepProfile h.hK μ one W β w)) (zero : massR h.hK μ W w=0)
    (high : β/3 < β-minDeg h.hK μ W-maxDeg h.hK μ W) :
    HighThirdBills (stepProfile h.hK μ one W β w) := by
  let x := stepProfile h.hK μ one W β w
  have be : botPaid h.hK μ W w=x.u+x.r := botPaid_eq_u_add_r h.toStepKKTCore leaf.1.1
  have a := (StepKKTToMasterSelectedBridge.faceKKT_topCount_bound h.hK h.hμ one h.feas h.face
    h.hs h.hdens h.hβ leaf.1.2).1
  have z : massQ h.hK μ W w=0 := leaf.2
  rw [h.equalRowCost,half,z] at a
  have vv := V0_nonneg_of_core h; rw [half] at vv
  have v := V_nonneg_of_half h half
  have k := K_nonneg_of_half h half
  have e := Gamma_and_excess_of_half h half
  have b := high_spoke h half leaf zero high
  rw [be] at b
  refine ⟨stepKKT_leafThreeBox h half active leaf,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [State.A,State.α,State.V,State.V₀,State.N,State.Z,State.k,State.Γ,State.M,
    State.e,State.D,State.t,State.m,State.c,State.β,MarkedToLP.state,stepProfile,
    StepKKTToMasterSelectedBridge.faceBotProfile,Profile.t,anchorStar,x] at *
  all_goals grind only
end ThirdBill


section LowSpokes
variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

private theorem paid_hit_ordinary (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) {H j : Fin K} (dH : degree μ W H=maxDeg h.hK μ W)
    (dj : degree μ W j=β-minDeg h.hK μ W-maxDeg h.hK μ W)
    (edge : 0 < W H j) {tr : Triple K} (pos : 0 < weightAt w tr)
    (nb : ¬hasBot h.hK μ W tr) (nt : ¬hasTop h.hK μ W tr)
    {gain : R} (upper : gain ≤ botPaid h.hK μ W w)
    (gn : 0 ≤ gain) (row : gain ≤ β-minDeg h.hK μ W-1-2*(3/2-β)*totalMarkedMass w) :
    gain*slots tr (W H) ≤ slots tr (K_bot h.hK μ W w) + botPaid h.hK μ W w *
      slots tr (fun i => if degree μ W i=minDeg h.hK μ W then 0 else 1-W H i-W j i) := by
  let b := botPaid h.hK μ W w
  let k := K_bot h.hK μ W w
  let f (i : Fin K) := 1-W H i-W j i
  obtain ⟨occ,eq⟩ := tight_of_weight_pos h.face pos
  unfold slots at eq
  have ds : degree μ W H+degree μ W j=β-minDeg h.hK μ W := by grind only
  have nn (i : Fin K) (di : degree μ W i ≠ minDeg h.hK μ W) : 0 ≤ f i := by
    have a := minDeg_le h.hK μ W i
    have dis := exterior_disjoint_of_core h.toStepKKTCore (c := i) edge (by grind only)
    dsimp [f]; grind only
  have a : degree μ W tr.1 ≠ minDeg h.hK μ W := fun x => nb (.inl x)
  have b' : degree μ W tr.2.1 ≠ minDeg h.hK μ W := fun x => nb (.inr (.inl x))
  have c : degree μ W tr.2.2 ≠ minDeg h.hK μ W := fun x => nb (.inr (.inr x))
  have fa := nn _ a; have fb := nn _ b'; have fc := nn _ c
  have bn : 0 ≤ b := Std.le_of_lt (botPaid_pos h)
  have kn (i) : 0 ≤ k i := (K_bot_bounds h.toStepKKTCore i).1
  have ka := kn tr.1; have kb := kn tr.2.1; have kc := kn tr.2.2
  have na : degree μ W tr.1 ≠ maxDeg h.hK μ W := fun x => nt (.inl x)
  have nb' : degree μ W tr.2.1 ≠ maxDeg h.hK μ W := fun x => nt (.inr (.inl x))
  have nc : degree μ W tr.2.2 ≠ maxDeg h.hK μ W := fun x => nt (.inr (.inr x))
  have sw : slots tr (fun i => if degree μ W i=minDeg h.hK μ W then 0 else f i) =
      slots tr f := by simp [slots,a,b',c]
  change gain*slots tr (W H) ≤ slots tr k+b*slots tr (fun i => if degree μ W i=minDeg h.hK μ W then 0 else f i)
  rw [sw]
  have close (u v z : Fin K) (uz : 0<W z u) (uv : 0<W u v) (vz : 0<W v z)
      (sum : degree μ W u+degree μ W v+degree μ W z=β)
      (nv : degree μ W v≠maxDeg h.hK μ W) (nz : degree μ W z≠maxDeg h.hK μ W)
      (hit : 0<W H u) : 1 ≤ f u ∨ 1 ≤ f v ∨ 1 ≤ f z ∨ gain ≤ k u := by
      have offV : W H v=0 := by
        have n := (h.feas.2.1 H v).1; have l := le_maxDeg h.hK μ W z
        apply Std.le_antisymm _ n; apply Std.not_lt.mp; intro p
        have e := replace_pair h.toStepKKTCore uv sum hit p; grind only
      have offZ : W H z=0 := by
        have n := (h.feas.2.1 H z).1; have l := le_maxDeg h.hK μ W v
        apply Std.le_antisymm _ n; apply Std.not_lt.mp; intro p
        have e := replace_pair h.toStepKKTCore (k := v) uz (by grind only) p hit; grind only
      by_cases vv : 0 < W j v
      · by_cases zz : 0 < W j z
        · have lo := replace_pair h.toStepKKTCore (k := u) vz (by grind only) vv zz
          have hi : degree μ W u ≤ degree μ W j := by
            apply Std.not_lt.mp; intro opp
            have zero := highMiss_of_half h half dH (dj ▸ opp); rw [zero] at hit; exact Std.lt_irrefl hit
          have e := Std.le_antisymm hi lo
          have price := pair_K_bot_ge h half hit (by grind only)
          have bound := (K_bot_bounds h.toStepKKTCore H).2
          exact .inr (.inr (.inr (by grind only)))
        · have n := (h.feas.2.1 j z).1
          exact .inr (.inr (.inl (by dsimp only [f]; grind only)))
      · have n := (h.feas.2.1 j v).1
        exact .inr (.inl (by dsimp only [f]; grind only))
  have hitBound := OrderedRing.mul_le_mul_of_nonneg_left
    (top_slots_le_one_of_not_hasTop h.toStepKKTCore dH pos nt) gn
  have allK : 0 ≤ slots tr k := by unfold slots; grind only
  have allF : 0 ≤ b*slots tr f := OrderedRing.mul_nonneg bn (by unfold slots; grind only)
  by_cases some : 0<W H tr.1 ∨ 0<W H tr.2.1 ∨ 0<W H tr.2.2
  case neg =>
    have x := (h.feas.2.1 H tr.1).1; have y := (h.feas.2.1 H tr.2.1).1; have z := (h.feas.2.1 H tr.2.2).1
    have hh : slots tr (W H)=0 := by unfold slots; grind only
    rw [hh]; grind only
  have alt : 1 ≤ slots tr f ∨ gain ≤ slots tr k := by
    unfold slots
    rcases some with e|e|e
    · have := close _ _ _ occ.2.2 occ.1 occ.2.1 eq nb' nc e; grind only
    · have := close _ _ _ occ.1 occ.2.1 occ.2.2 (by grind only) nc na e; grind only
    · have := close _ _ _ occ.2.1 occ.2.2 occ.1 (by grind only) na nb' e; grind only
  rcases alt with full|paid
  · have times := OrderedRing.mul_le_mul_of_nonneg_left full bn
    have nk : 0 ≤ slots tr k := by unfold slots; grind only
    grind only
  · have times := OrderedRing.mul_nonneg bn (show 0 ≤ slots tr f by unfold slots; grind only)
    grind only
private theorem low_spoke (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) (leaf : Leaf3 (stepProfile h.hK μ one W β w))
    (zero : massR h.hK μ W w=0) :
    let m := minDeg h.hK μ W
    let D := maxDeg h.hK μ W
    let s := totalMarkedMass w
    let c := 1/2-β*s
    let e := β-m-1-2*(3/2-β)*s
    let b := botPaid h.hK μ W w
    e*(D-c-2*b) ≤ b*(m-c-e-b) := by
  let m := minDeg h.hK μ W
  let D := maxDeg h.hK μ W
  let s := totalMarkedMass w
  let c := 1/2-β*s
  let t := β-m-D
  let e := β-m-1-2*(3/2-β)*s
  let b := botPaid h.hK μ W w
  let gain := e
  let k := K_bot h.hK μ W w
  have mt : m<t := leaf.1.1
  have td : t<D := leaf.1.2
  have kn (i) : 0 ≤ k i := (K_bot_bounds h.toStepKKTCore i).1
  have bn : 0 ≤ b := Std.le_of_lt (botPaid_pos h)
  have top {tr} (pos : 0 < weightAt w tr) (hb : hasBot h.hK μ W tr) : hasTop h.hK μ W tr := by
    apply Classical.byContradiction; intro no
    have a : 0 < massR h.hK μ W w :=
      ind_mass_pos (weightAt_nonneg_of_core h.toStepKKTCore) pos ⟨no,hb⟩
    grind only
  let S (i j : Fin K) := degree μ W i=D ∧ degree μ W j=t ∧ 0 < W i j
  have ex : ∃ H j, S H j := by
    let l := botAnchor h.hK μ W
    have qpos : 0 < price μ w l := by have := (q_ge_half_lt_one h).1; grind only
    obtain ⟨a,b',pos⟩ := first_pos_of_price h.toStepKKTCore qpos
    have hb : hasBot h.hK μ W (l,a,b') := .inl rfl
    obtain ⟨i,j,hi,hj,ed,_⟩ := pair_on_bottom h.toStepKKTCore pos hb (top pos hb) k kn
    exact ⟨i,j,hi,hj,ed⟩
  obtain ⟨H,j,⟨dH,dj,ed⟩,minimal⟩ := exists_min_on_fin_pair S (fun a z => k a+k z) ex
  let C := k H+k j
  let F (i : Fin K) := if degree μ W i=m then 0 else 1-W H i-W j i
  have ds : degree μ W H+degree μ W j=β-m := by dsimp only [t] at *; grind only
  have fn (i) : 0 ≤ F i := by
    unfold F; split
    · exact Std.le_refl _
    · rename_i ne; have lo := minDeg_le h.hK μ W i
      have cap := exterior_disjoint_of_core h.toStepKKTCore (c := i) ed (by grind only)
      grind only
  have upper : gain ≤ b := e_le_botPaid h half
  have en : 0 ≤ gain := by
    have kg := K_nonneg_of_half h half
    have γ := one_lt_D_add_t_of_half h half
    have q := (q_ge_half_lt_one h).1
    have mul := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1-price μ w (botAnchor h.hK μ W) ≤ 1 by grind only)
      (show 0 ≤ β-minDeg h.hK μ W-1 by grind only)
    dsimp only [gain,e,s,m]; grind only
  let NB (tr : Triple K) := if ¬hasTop h.hK μ W tr ∧ ¬hasBot h.hK μ W tr then slots tr (W H) else 0
  have bill (tr : Triple K) (pos : 0 < weightAt w tr) :
      (if hasBot h.hK μ W tr then C else 0)+
        gain*NB tr ≤
      slots tr k + b*slots tr F := by
    have snn (u : Fin K → R) (nn : ∀ i, 0 ≤ u i) : 0 ≤ slots tr u := by
      have a := nn tr.1; have b' := nn tr.2.1; have c' := nn tr.2.2; unfold slots; grind only
    have pf := OrderedRing.mul_nonneg bn (snn F fn)
    by_cases hb : hasBot h.hK μ W tr
    · obtain ⟨a,z,da,dz,edge,le⟩ := pair_on_bottom h.toStepKKTCore pos hb (top pos hb) k kn
      have floor : C ≤ k a+k z := minimal a z ⟨da,dz,edge⟩
      simp [NB,hb]; grind only
    · by_cases ht : hasTop h.hK μ W tr
      · have pk := snn k kn; simp [NB,hb,ht]; grind only
      · have pay := paid_hit_ordinary h half dH dj ed pos hb ht upper en (Std.le_refl _)
        simp [NB,hb,ht]; grind only
  have agg := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) bill
  have slice (P : Triple K → Prop) [DecidablePred P] (v : R) :
      tripleIntegral (weightAt w) (fun tr => if P tr then v else 0) =
        v*tripleIntegral (weightAt w) (fun tr => if P tr then 1 else 0) := by
    rw [←tripleIntegral_scale]; exact tripleIntegral_congr fun tr => by split <;> grind only
  rw [tripleIntegral_add,slice _ C,tripleIntegral_scale,bottom_indicator h.toStepKKTCore mt,
    tripleIntegral_add,tripleIntegral_scale,paid_marginal_eq h.toStepKKTCore k,
    paid_marginal_eq h.toStepKKTCore F] at agg
  have pair : C-b-e=mean μ (fun i => price μ w i*F i) := by
    rw [show C-b-e = mean μ (fun i => if degree μ W i=m then 0 else price μ w i*(1-W H i-W j i))
      from pair_budget_exact h half ds]
    exact mean_congr fun i => by dsimp only [F]; split <;> grind only
  have total : mean μ (fun i => price μ w i*k i) = b*(m-c) := by
    have z := mean_price_mul_K_bot h; rw [half] at z; exact z
  change C*b+gain*tripleIntegral (weightAt w) NB ≤ _ at agg
  rw [total,←pair] at agg
  let f (i : Fin K) := if degree μ W i=m then 0 else W H i
  have le (i) : f i ≤ W H i := by dsimp [f]; split; exact (h.feas.2.1 H i).1; exact Std.le_refl _
  have count (tr) (pos : 0 < weightAt w tr) :
      slots tr f ≤ (if hasBot h.hK μ W tr then 1 else 0)+NB tr := by
    have a := le tr.1; have b' := le tr.2.1; have c' := le tr.2.2
    by_cases bot : hasBot h.hK μ W tr
    · simp [NB,bot]; obtain ⟨occ,eq⟩ := tight_of_weight_pos h.face pos
      unfold slots at eq ⊢
      have sep := minDeg_lt_half_lt_maxDeg h.toStepKKTCore
      have pair {y z : Fin K} (yz : 0<W y z) (ds : degree μ W y+degree μ W z=β-m) :
          W H y+W H z ≤ 1 := by
        have dis := exterior_disjoint_of_core h.toStepKKTCore (c := H) yz (by grind only)
        rw [h.feas.1 y H,h.feas.1 z H] at dis; exact dis
      rcases bot with b0|b0|b0
      · have f0 : f tr.1=0 := ite_eq_left b0; have cap := pair occ.2.1 (by grind only); grind only
      · have f0 : f tr.2.1=0 := ite_eq_left b0; have cap := pair occ.2.2 (by grind only); grind only
      · have f0 : f tr.2.2=0 := ite_eq_left b0; have cap := pair occ.1 (by grind only); grind only
    · have nt : ¬hasTop h.hK μ W tr := by
        intro top'; have mq : 0 < massQ h.hK μ W w :=
          ind_mass_pos (weightAt_nonneg_of_core h.toStepKKTCore) pos ⟨top',bot⟩
        have z : massQ h.hK μ W w=0 := leaf.2; grind only
      simp [NB,bot,nt]; unfold slots; grind only
  have integ := tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore) count
  rw [tripleIntegral_add,bottom_indicator h.toStepKKTCore mt,paid_marginal_eq h.toStepKKTCore f] at integ
  have both : mean μ (fun i => price μ w i*f i)+k H=D-c := by
    have id := mean_price_mul_W h.toStepKKTCore H; rw [h.equalRowCost,half,dH] at id
    rw [←id]; dsimp only [k,K_bot]; rw [←mean_add]
    exact mean_congr fun i => by dsimp only [f,m]; split <;> grind only
  have limit := (K_bot_bounds h.toStepKKTCore H).2
  have paid := OrderedRing.mul_le_mul_of_nonneg_left
    (show D-c-2*b ≤ tripleIntegral (weightAt w) NB by grind only) en
  change gain*(D-c-2*b) ≤ b*(m-c-e-b); grind only

end LowSpokes



section PositiveBottom
variable {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
  {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}

private theorem bottom_only_pair (h : StepKKTCore K μ one W β A w)
    (rpos : 0 < massR h.hK μ W w) :
    let m := minDeg h.hK μ W
    let t := β-m-maxDeg h.hK μ W
    ∃ a b, 0<W a b ∧ degree μ W a+degree μ W b=β-m ∧ t<degree μ W a ∧ t<degree μ W b := by
  obtain ⟨tr,pos,cls⟩ := exists_of_tripleIntegral_pos (weightAt_nonneg_of_core h)
    (f := fun tr => if ¬hasTop h.hK μ W tr ∧ hasBot h.hK μ W tr then (1:R) else 0)
    (fun tr => by split <;> grind only) rpos
  split at cls
  · rename_i yes; obtain ⟨nt,bt⟩ := yes
    have a : degree μ W tr.1≠maxDeg h.hK μ W := fun x => nt (.inl x)
    have b : degree μ W tr.2.1≠maxDeg h.hK μ W := fun x => nt (.inr (.inl x))
    have c : degree μ W tr.2.2≠maxDeg h.hK μ W := fun x => nt (.inr (.inr x))
    have a' := le_maxDeg h.hK μ W tr.1; have b' := le_maxDeg h.hK μ W tr.2.1
    have c' := le_maxDeg h.hK μ W tr.2.2
    obtain ⟨occ,eq⟩ := tight_of_weight_pos h.face pos; unfold slots at eq
    rcases bt with d|d|d
    · exact ⟨_,_,occ.2.1,by grind only,by grind only,by grind only⟩
    · exact ⟨_,_,occ.2.2,by grind only,by grind only,by grind only⟩
    · exact ⟨_,_,occ.1,by grind only,by grind only,by grind only⟩
  · exact (Std.lt_irrefl cls).elim

private theorem positive_bottom_moments (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) (leaf : Leaf3 (stepProfile h.hK μ one W β w))
    (pos : 0 < massR h.hK μ W w) :
    let x := stepProfile h.hK μ one W β w
    let q := x.star.q
    let d := 3/2-β
    let g := β-x.m-1
    let Kp := (1-q)*g-2*d*x.s
    let e := g-2*d*x.s
    let α := x.D-x.c-x.s
    let b := botPaid h.hK μ W w
    (2*q-1)*α ≤ (1-q)*Kp ∧ α+e ≤ b ∧ q*α ≤ (1-q)*(b-q*g) := by
  let x := stepProfile h.hK μ one W β w
  let q := price μ w (botAnchor h.hK μ W)
  let m := minDeg h.hK μ W
  let D := maxDeg h.hK μ W
  let g := β-m-1
  let d := 3/2-β
  let s := totalMarkedMass w
  let b := botPaid h.hK μ W w
  let α := D-(1/2-β*s)-s
  let e := g-2*d*s
  let Kp := (1-q)*g-2*d*s
  let J (i : Fin K) : R := if degree μ W i=D then 1 else 0
  let I (i : Fin K) : R := if degree μ W i=m then 1 else 0
  let L (i : Fin K) := if degree μ W i=D then q-price μ w i else 0
  have zero : massQ h.hK μ W w=0 := leaf.2
  have topα := (StepKKTToMasterSelectedBridge.faceKKT_topCount_bound h.hK h.hμ one h.feas h.face
    h.hs h.hdens h.hβ leaf.1.2).1
  rw [h.equalRowCost,half,zero] at topα
  have jn (i) : 0 ≤ J i := by dsimp only [J]; split <;> grind only
  have count : massU h.hK μ W w ≤ mean μ (fun i => price μ w i*J i) := by
    rw [←paid_marginal_eq h.toStepKKTCore J]
    apply tripleIntegral_mono_on_supp (weightAt_nonneg_of_core h.toStepKKTCore)
    intro tr _; unfold slots
    have a := jn tr.1; have b' := jn tr.2.1; have c := jn tr.2.2
    split
    · rename_i yes; rcases yes.1 with h1|h2|h3
      · have : J tr.1=1 := ite_eq_left h1; grind only
      · have : J tr.2.1=1 := ite_eq_left h2; grind only
      · have : J tr.2.2=1 := ite_eq_left h3; grind only
    · grind only
  change D-(1/2-β*s) ≤ s+massU h.hK μ W w+0 at topα
  have alpha : α ≤ mean μ (fun i => price μ w i*J i) := by
    change D-(1/2-β*s)-s ≤ _; grind only
  have ⟨ql,qu⟩ := q_ge_half_lt_one h
  have sep := minDeg_lt_half_lt_maxDeg h.toStepKKTCore
  obtain ⟨a,z,az,sum,da,dz⟩ := bottom_only_pair h.toStepKKTCore pos
  have ma (i : Fin K) (di : degree μ W i=D) : W a i=0 := by
    rw [h.feas.1 a i]; exact highMiss_of_half h half di da
  have mz (i : Fin K) (di : degree μ W i=D) : W z i=0 := by
    rw [h.feas.1 z i]; exact highMiss_of_half h half di dz
  have dis (i : Fin K) (nm : degree μ W i≠m) : W a i+W z i ≤ 1 := by
    have lo := minDeg_le h.hK μ W i
    exact exterior_disjoint_of_core h.toStepKKTCore az (by grind only)
  have lambdaTop : mean μ L ≤ Kp := by
    have comp : mean μ L ≤ mean μ (fun i => (q-price μ w i)*(1-W a i-W z i)) := by
      apply mean_mono (μ_nonneg_of_core h.toStepKKTCore); intro i
      by_cases hi : degree μ W i=D
      · dsimp only [L]; rw [ite_eq_left hi,ma i hi,mz i hi]; grind only
      · dsimp only [L]; rw [ite_eq_right hi]; exact K_pair_integrand_nonneg h az sum i
    have eq := K_pair_mean_eq h sum; rw [half] at eq
    dsimp only [Kp,g,d,q,s,m]; grind only
  have pay : mean μ (fun i => price μ w i*J i) ≤ b-e := by
    have comp : mean μ (fun i => price μ w i*J i) ≤ mean μ (fun i =>
        if degree μ W i=m then 0 else price μ w i*(1-W a i-W z i)) := by
      apply mean_mono (μ_nonneg_of_core h.toStepKKTCore); intro i
      by_cases hi : degree μ W i=D
      · have nm : degree μ W i≠m := by grind only
        dsimp only [J]; rw [ite_eq_left hi,ite_eq_right nm,ma i hi,mz i hi]; grind only
      · dsimp only [J]; rw [ite_eq_right hi,Semiring.mul_zero]
        split
        · exact Std.le_refl _
        · rename_i ne; exact OrderedRing.mul_nonneg (price_nonneg_of_core h.toStepKKTCore i)
            (by have := dis i ne; grind only)
    have eq := pair_budget_exact h half sum
    have ka := (K_bot_bounds h.toStepKKTCore a).2; have kz := (K_bot_bounds h.toStepKKTCore z).2
    dsimp only [b,e,g,d,m,s]; grind only
  have space : mean μ J ≤ mean μ I-g := by
    have comp : mean μ J ≤ mean μ (fun i => (1-W a i-W z i)+I i) := by
      apply mean_mono (μ_nonneg_of_core h.toStepKKTCore); intro i
      by_cases hi : degree μ W i=D
      · have nm : degree μ W i≠m := by grind only
        dsimp only [I,J]; rw [ite_eq_left hi,ite_eq_right nm,ma i hi,mz i hi]; grind only
      · dsimp only [J,I]; rw [ite_eq_right hi]
        split
        · have u := (h.feas.2.1 a i).2; have v := (h.feas.2.1 z i).2; grind only
        · rename_i ne; have := dis i ne; grind only
    rw [mean_add,mean_sub,mean_sub,mean_const μ one] at comp
    change mean μ J ≤ 1-degree μ W a-degree μ W z+mean μ I at comp
    dsimp only [g]; grind only
  have bot : b=q*mean μ I := by
    rw [←mean_scale]; apply mean_congr; intro i; dsimp only [I]; split
    · rename_i di; have a := h.botPriceEq i di; grind only
    · grind only
  have price : mean μ (fun i => price μ w i*J i) ≤ (1-q)*mean μ J := by
    rw [←mean_scale]; apply mean_mono (μ_nonneg_of_core h.toStepKKTCore); intro i
    dsimp only [J]; split
    · rename_i di; have := top_price_le h zero di; grind only
    · grind only
  have topbill := (stepKKT_anchorMarks h half leaf).2.2.2.2.1
  have coord := StepKKTToMasterSelectedBridge.faceState_coords h.hK μ one W β w
  obtain ⟨_,dD,_,_,_,dc,_,_,_⟩ := coord
  change (2*q-1)*((StepKKTToMasterSelectedBridge.faceState h.hK μ one W β w).D -
    (StepKKTToMasterSelectedBridge.faceState h.hK μ one W β w).c-s) ≤ (1-q)*mean μ L at topbill
  rw [dD,dc] at topbill
  have left := OrderedRing.mul_le_mul_of_nonneg_left lambdaTop (show 0 ≤ 1-q by grind only)
  have right := OrderedRing.mul_le_mul_of_nonneg_left space (show 0 ≤ 1-q by grind only)
  have times := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans alpha (Std.le_trans price right))
    (show 0 ≤ q by grind only)
  have prod := congrArg (fun z : R => (1-q)*z) bot
  change (2*q-1)*α ≤ (1-q)*Kp ∧ α+e ≤ b ∧ q*α ≤ (1-q)*(b-q*g)
  exact ⟨Std.le_trans topbill left,by grind only,by change (1-q)*b=(1-q)*(q*mean μ I) at prod; grind only⟩
end PositiveBottom



section EarlyBills
open SlotBounds SlotBounds.Numeric
attribute [local instance] Ring.intCast Semiring.natCast
variable {K : Nat} {μ : Fin K → R} {one : fsum μ=1} {W : Kernel K R}
  {β : R} {A : Mask K} {w : List (R × Triple K)}

private theorem low_quad {d s q v g α b e F : R} (sp : 0 < s) (su : 6*s ≤ 1)
    (dl : 36/1000 ≤ d) (qp : 1/2 ≤ q) (gn : 0 ≤ g) (k : 2*d*s ≤ (1-q)*g)
    (low : g+d/3 ≤ v) (a : α=v+(1/2-d)*s)
    (f : F=(3/2-3*d)*s-d) (ab : α ≤ b) (weak : e*(s+α) ≤ b*(F-b)) :
    e*(s+α) ≤ α*(F-α) := by
  have ds := OrderedRing.mul_le_mul_of_nonneg_right dl (Std.le_of_lt sp)
  have half := OrderedRing.mul_le_mul_of_nonneg_right (show 1-q ≤ 1/2 by grind only) gn
  have dsu := OrderedRing.mul_le_mul_of_nonneg_left su (show 0 ≤ d-36/1000 by grind only)
  have df : F ≤ b+α := by grind only
  have z := OrderedRing.mul_nonneg (show 0 ≤ b-α by grind only) (show 0 ≤ b+α-F by grind only)
  grind only

/-- Every polynomial in the early Leaf 3 dispatch is evaluated on the
coordinates of this profile. The low quadratic uses the weak top-hit bill. -/
theorem stepKKT_earlyRows (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) {y : R} (active : Active (stepProfile h.hK μ one W β w) y)
    (leaf : Leaf3 (stepProfile h.hK μ one W β w)) :
    SlotField.EarlyRows (stepProfile h.hK μ one W β w) := by
  let x := stepProfile h.hK μ one W β w
  let d := 3/2-x.β
  let q := x.star.q
  let s := x.s
  let b := botPaid h.hK μ W w
  let X := (x.D-1/2)/s
  let G := (x.D+x.t-1)/s
  let Y := X+1/2-d
  have sp : 0 < s := h.hs
  have sx : s*X=x.D-1/2 := mul_div_cancel_left_pos (Std.ne_of_lt sp).symm
  have sg : s*G=x.D+x.t-1 := mul_div_cancel_left_pos (Std.ne_of_lt sp).symm
  have t : x.t=x.β-x.m-x.D := rfl
  have c : x.c=1/2-x.β*s := rfl
  have m' : x.m=1/2-d-s*G := by dsimp only [d]; grind only
  have D' : x.D=1/2+s*X := by grind only
  have t' : x.t=1/2+s*(G-X) := by grind only
  have c' : x.c=1/2-(3/2-d)*s := by dsimp only [d]; grind only
  have α : x.D-x.c-s=s*Y := by dsimp only [Y]; grind only
  have g : β-x.m-1=s*G := by change x.β-x.m-1=s*G; grind only
  have d' : 3/2-β=d := rfl
  have v0 := V0_nonneg_of_core h; rw [half] at v0
  change 0 ≤ (q-3*s)*(x.D-1/2)-(3*(1/2)-β)*s at v0
  have v := V_nonneg_of_half h half
  change 0 ≤ (x.D-1/2)*(q-3*s)-d*s-(x.D-x.t)*(x.c-(1-q)*x.D) at v
  have k := K_nonneg_of_half h half
  change 2*d*s ≤ (1-q)*(β-x.m-1) at k
  have td : x.t < x.D := leaf.1.2
  have Krow : 0 ≤ (1-q)*G-2*d := by apply cancel_pos sp; rw [g] at k; grind only
  have sep : 0 ≤ 2*X-G := by apply cancel_pos sp; rw [t',D'] at td; grind only
  have V0row : 0 ≤ X*(q-3*s)-d := by
    rw [D'] at v0; apply cancel_pos sp; grind only
  have Vrow : 0 ≤ X*(q-3*s)-d-(2*X-G)*(q/2-s*((3/2-d)+(1-q)*X)) := by
    rw [D',t',c'] at v; apply cancel_pos sp; grind only
  have bcap := botPaid_add_e_le_m_sub_c h half leaf.1.1
  change b+(β-x.m-1-2*d*s) ≤ x.m-x.c at bcap
  have qp : 1/2 ≤ q ∧ q < 1 := q_ge_half_lt_one h
  have eval' (r : Row) : SlotField.value (SlotField.coord x) r.polynomial =
      SlotField.value (fun n => match n with
        | 0 => d | 1 => s | 2 => q | 3 => X | 4 => G
        | 5 => (x.u+x.r)/s | 6 => x.w/s | _ => 0) r.polynomial := rfl
  refine ⟨stepKKT_leafThreeBox h half active leaf,?_,?_⟩
  · intro pos r hr
    obtain ⟨a1,a2,a3⟩ := positive_bottom_moments h half leaf pos
    change (2*q-1)*(x.D-x.c-s) ≤ (1-q)*((1-q)*(β-x.m-1)-2*d*s) at a1
    change (x.D-x.c-s)+(β-x.m-1-2*d*s) ≤ b at a2
    change q*(x.D-x.c-s) ≤ (1-q)*(b-q*(β-x.m-1)) at a3
    rw [α,g] at a1 a2 a3
    rw [g,m',c'] at bcap
    have pay := OrderedRing.mul_le_mul_of_nonneg_left bcap (show 0 ≤ 1-q by grind only)
    have rk : (2*q-1)*Y ≤ (1-q)*((1-q)*G-2*d) := by apply cancel_pos sp; grind only
    have rc : 0 ≤ s*(3/2+3*d-Y-3*G)-d := by grind only
    have rs : 0 ≤ s*((1-q)*(3/2+d-(2+q)*G)-q*Y)-(1-q)*d := by grind only
    change 0 ≤ SlotField.value (SlotField.coord x) r.polynomial
    rw [eval']
    simp only [lsRRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals dsimp only [Row.polynomial,SlotField.value]
    all_goals dsimp only [Y] at rk rc rs; grind only
  · intro zero low r hr
    have lo := low_spoke h half leaf zero
    change (β-x.m-1-2*d*s)*(x.D-x.c-2*b) ≤ b*(x.m-x.c-(β-x.m-1-2*d*s)-b) at lo
    have hp := (StepKKTToMasterSelectedBridge.faceKKT_topCount_bound h.hK h.hμ one h.feas h.face
      h.hs h.hdens h.hβ td).1
    have q0 : massQ h.hK μ W w=0 := leaf.2
    rw [h.equalRowCost,half,q0] at hp
    change x.D-(1/2-β*s) ≤ s+x.u+0 at hp
    have be : b=x.u+x.r := botPaid_eq_u_add_r h.toStepKKTCore leaf.1.1
    have β' : β=x.β := rfl
    have su : 6*s ≤ 1 := by have a : 3*s < 1/2 := three_mul_s_lt_half_of_core h.toStepKKTCore; grind only
    have dl : 36/1000 ≤ d := by have hi := active.masterHi; change x.β ≤ 183/125 at hi; dsimp only [d]; grind only
    have gn : 0 ≤ β-x.m-1 := by have hi : 1 < β-x.m := one_lt_D_add_t_of_half h half; grind only
    let F := (3/2-3*d)*s-d
    have F' : x.m-x.c+(β-x.m-1-2*d*s)=F := by dsimp only [F,d] at *; grind only
    have paid := low_quad sp su dl qp.1 gn k (v := x.D-1/2) (α := x.D-x.c-s)
      (e := β-x.m-1-2*d*s) (F := F) (b := b)
      (by change x.t ≤ x.β/3 at low; dsimp only [d]; grind only)
      (by dsimp only [d]; grind only) rfl
      (by change x.r=0 at zero; grind only) (by rw [←F']; grind only)
    rw [α,g] at paid
    have quad : 0 ≤ Y*(s*(3/2-3*d-Y)-d)-s*(G-2*d)*(1+Y) := by
      apply cancel_pos sp; dsimp only [F] at paid; grind only
    change 0 ≤ SlotField.value (SlotField.coord x) r.polynomial
    rw [eval']
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    all_goals dsimp only [Row.polynomial,SlotField.value]
    all_goals dsimp only [Y] at quad; grind only
end EarlyBills



section EndpointAnchor
variable {K : Nat} {μ : Fin K → R} {one : fsum μ=1} {W : Kernel K R}
  {β : R} {A : Mask K} {w : List (R × Triple K)}

/-- In a finite endpoint, each occupied top-top edge has a common
minimum-degree neighbor. In particular its two top prices are at most `1-q`. -/
theorem endpoint_top_edge_price (h : StepExtremalCore K μ one W β A w)
    (ep : Endpoint (stepProfile h.hK μ one W β w)) {i j : Fin K}
    (di : degree μ W i=maxDeg h.hK μ W) (dj : degree μ W j=maxDeg h.hK μ W)
    (edge : 0 < W i j) :
    price μ w j ≤ 1-price μ w (botAnchor h.hK μ W) := by
  let D := maxDeg h.hK μ W
  let m := minDeg h.hK μ W
  have et : β-m-D=D := ep.2
  have dp : 1/2 < D := (minDeg_lt_half_lt_maxDeg h.toStepKKTCore).2
  have total : mean μ (fun k => W i k+W j k)=D+D := by
    rw [mean_add]; change degree μ W i+degree μ W j=D+D; rw [di,dj]
  obtain ⟨k,_,ck⟩ := exists_lt_of_mean_lt (μ_nonneg_of_core h.toStepKKTCore)
    (f := fun _ => 1) (g := fun k => W i k+W j k)
    (by rw [mean_const μ one,total]; grind only)
  have hi := (h.feas.2.1 i k).2; have hj := (h.feas.2.1 j k).2
  have ik : 0 < W i k := by grind only
  have jk : 0 < W j k := by grind only
  have cap := h.feas.2.2 (i,j,k) ⟨edge,jk,(h.feas.1 k i ▸ ik)⟩
  change degree μ W i+degree μ W j+degree μ W k ≤ β at cap
  have mn : m ≤ degree μ W k := minDeg_le h.hK μ W k
  have mk : degree μ W k=m := by change degree μ W i=D at di; change degree μ W j=D at dj; grind only
  have eq := h.botPriceEq k mk
  have pr := h.face.signs.occupied j k jk
  grind only

private noncomputable def coveredTop (x : Profile R) (i j k : x.star.V) : R :=
  if x.degree k=x.D ∧ (0<x.entry i k ∨ 0<x.entry j k) then 1 else 0

/-- Geometry still needed at a no-cut endpoint: an actual pair of top
anchors, its opposite-neighborhood purchase, coverage, and a deficit chord.
Paid and deficit masses are computed on the same pair, not independent scalars. -/
structure EndpointCoverData (x : Profile R) where
  left : x.star.V
  right : x.star.V
  left_top : x.degree left=x.D
  right_top : x.degree right=x.D
  edge : 0<x.entry left right
  ψ : R
  rows :
    let d := 3/2-x.β
    let r := (x.D-1/2)/d
    let q := x.star.q
    let a := 1-q
    let ae := 2*d*(r-x.s)
    let den := 1+3*r
    let v := q*r-x.s*den
    let Kp := 2*d*(a*r-x.s)
    let I := coveredTop x left right
    let π := x.star.μ.val (fun k => x.star.p k*I k)
    let lm := x.star.μ.val (fun k => (q-x.star.p k)*I k)
    0 ≤ ψ ∧ ψ ≤ 1 ∧ ψ*(x.s-ae) ≤ 2*(x.m-x.c)-x.s-3*ae ∧
      x.s*ψ+ae ≤ ψ*π ∧
      (2*lm*den ≤ (q-3*x.s+5*Kp)*den+2*v ∨
       2*lm*den ≤ (q-3*x.s+5*Kp)*den+2*(2*v-a*d*den^2))

theorem stepKKT_anchorPayments (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) (ep : Endpoint (stepProfile h.hK μ one W β w))
    (a : EndpointCoverData (stepProfile h.hK μ one W β w)) :
    AnchorPayments (stepProfile h.hK μ one W β w) := by
  let x := stepProfile h.hK μ one W β w
  let d := 3/2-β
  let q := x.star.q
  let s := x.s
  let r := (x.D-1/2)/d
  let I := coveredTop x a.left a.right
  let π := mean μ (fun k => price μ w k*I k)
  let lm := mean μ (fun k => (q-price μ w k)*I k)
  have dp : 0 < d := by have hi := h.hβ; dsimp only [d]; grind only
  have dr : d*r=x.D-1/2 := mul_div_cancel_left_pos (Std.ne_of_lt dp).symm
  have et : β-x.m-x.D=x.D := ep.2
  have c : x.c=1/2-β*s := rfl
  have qrange : 1/2 ≤ q ∧ q < 1 := q_ge_half_lt_one h
  have qp : 0 ≤ q := by grind only
  have kv := K_nonneg_of_half h half
  change 2*d*s ≤ (1-q)*(β-x.m-1) at kv
  have dr' : x.D=1/2+d*r := by grind only
  have m' : x.m=1/2-d-2*d*r := by dsimp only [d] at *; grind only
  have bv : β=3/2-d := by dsimp only [d]; grind only
  have v0 := V0_nonneg_of_core h; rw [half] at v0
  change 0 ≤ (q-3*s)*(x.D-1/2)-(3*(1/2)-β)*s at v0
  have aff := (Gamma_and_excess_of_half h half).2.2.2
  change (1-q)*(1/2-x.m)-(β-3*x.m)*s ≤ (x.D-x.m)*(x.c-q*x.m) at aff
  have ecap := e_le_botPaid h half
  rw [botPaid_eq_u_add_r h.toStepKKTCore ep.1] at ecap
  obtain ⟨_,qn,_,wn,parts⟩ := mass_nonneg_and_sum h.toStepKKTCore
  change 0 ≤ x.q_m at qn; change 0 ≤ x.w at wn
  change x.u+x.q_m+x.r+x.w=s at parts
  change β-x.m-1-2*d*s ≤ x.u+x.r at ecap
  have kp : s ≤ (1-q)*r := by rw [m',bv] at kv; apply cancel_pos dp; grind only
  have rn : 0 ≤ r := (le_div_iff_pos dp).mpr
    (by have lo : 1/2 < x.D := (minDeg_lt_half_lt_maxDeg h.toStepKKTCore).2; grind only)
  have qr := OrderedRing.mul_nonneg qp rn
  have ae0 := OrderedRing.mul_nonneg (Std.le_of_lt dp) (show 0 ≤ r-s by grind only)
  have costs : (2*q-1)*π ≤ (1-q)*lm := by
    dsimp only [π,lm]; rw [←mean_scale,←mean_scale]
    apply mean_mono (μ_nonneg_of_core h.toStepKKTCore)
    intro k
    dsimp only [I,coveredTop]; split
    · rename_i hit
      have pr : price μ w k ≤ 1-q := by
        rcases hit.2 with l|r'
        · exact endpoint_top_edge_price h ep a.left_top hit.1 l
        · exact endpoint_top_edge_price h ep a.right_top hit.1 r'
      have prod := OrderedRing.mul_nonneg qp (show 0 ≤ 1-q-price μ w k by grind only)
      grind only
    · grind only
  obtain ⟨lo,hi,opp,cov,cdf⟩ := a.rows
  refine ⟨qrange.1,Std.le_of_lt qrange.2,kp,?_,?_,?_,?_,a.ψ,π,lm,lo,hi,opp,cov,costs,cdf⟩
  · change 0 ≤ q*r-s*(1+3*r); rw [dr',bv] at v0; apply cancel_pos dp; grind only
  · change (1-q)*((1+3*r)-r) ≤ (x.c-q*x.m+2*s)*(1+3*r)
    rw [m',dr',bv] at aff; rw [m']; apply cancel_pos dp; grind only
  · change 0 ≤ 2*d*(r-s); grind only
  · change 2*d*(r-s) ≤ s; rw [m',bv] at ecap; grind only
end EndpointAnchor



section FreshShores
open VariationalSelectorBridge

/-- Quantities on both shores use the fresh S4 price, not the old marked
marginal. These are additional variation hypotheses, not consequences of KKT. -/
structure FreshCutVariationalData (x : Profile R) (k : x.Cut) where
  s4 : FreshCutBillsS4 x k
  price_nonneg : ∀ i, x.star.μ.typical i → 0 ≤ s4.v_cut i
  contacts : 0 < s4.Γ → OneShoreExit x (1-s4.A_cut) ∨ ∃ side : Bool,
    let a := s4.A_cut
    let q := 1-a
    let r := x.s/a
    let d := 3/2-x.β
    let v := x.D-1/2
    let f := x.D-x.m
    let g := 2*v
    let l := s4.ℓ
    let u := l-g
    let σ := s4.Γ/q
    let U := shoreWeight x k side q s4.v_cut
    let V := shoreWeight x k (!side) q s4.v_cut
    let costU := fun i => (x.D-x.degree i)*U i
    let costV := fun i => (x.D-x.degree i)*V i
    let Z := x.star.μ.val U
    let Z' := x.star.μ.val V
    Shore.Necessary q r d l ∧
      2*a*(Z+Z')=a*(q+(5*q-4)*r)-2*q*(d*(q+(1+q)*r)+(2*q-1)*l) ∧
      0 < u ∧ v*(q-3*x.s)-a*f*l-g*(Z+Z') ≤ u*Z ∧
      v*(q-3*x.s)-a*f*g-l*(Z+Z') ≤ u*(a*f-Z') ∧
      x.star.μ.val (fun i => costU i+costV i) ≤ q*v-f*x.s ∧
      (σ*(Z+a*(f-2*σ)) ≤ x.star.μ.val costU ∨ f*Z/2 ≤ x.star.μ.val costU) ∧
      f*(a*f-Z')/2 ≤ x.star.μ.val costV

private theorem scalar_cut_of_s4 {x : Profile R} {k : x.Cut}
    (μp : MeanPositive x.star.μ) (a : FreshCutBillsS4 x k) :
    FreshCutBills x a.A_cut a.ℓ a.h := by
  let g := fun i => a.v_cut i*a.indI i
  have prod := μp.congr a.intVIndI (g := fun i => a.indI i*g i) (fun i hi => by
    have eq := congrArg (fun z : R => a.v_cut i*z) (a.indI_01 i hi)
    dsimp only [g]; grind only)
  have ind := μp.congr a.intIndI a.indI_01
  have cs := μp.cauchy_sq (f := a.indI) (g := g) a.intIndI2 prod.1 a.intV2IndI
  rw [prod.2,a.mid_price,ind.2,a.indI_mass] at cs
  have up := OrderedRing.mul_le_mul_of_nonneg_left a.mid_second a.indI_nonneg
  have bound : 4*(x.s-a.b) ≤ 1-a.ℓ-a.h := by
    by_cases pos : 0 < x.s-a.b
    · apply cancel_pos pos
      dsimp only [g] at cs; grind only
    · have nn := a.indI_nonneg; grind only
  have bottom := a.bottom
  refine ⟨a.A_pos,a.A_le,a.balance,a.codegree,by rw [←bottom]; exact bound,?_,?_⟩
  · rw [←a.gapDef]; exact a.cheap
  · intro zero; rw [←bottom]; exact a.zeroPrices (a.gapDef.trans zero)

theorem stepKKT_freshCutAndContacts {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (h : StepKKTCore K μ one W β A w)
    {k : (stepProfile h.hK μ one W β w).Cut}
    (a : FreshCutVariationalData (stepProfile h.hK μ one W β w) k) :
    let x := stepProfile h.hK μ one W β w
    ∃ B ℓ H, FreshCutBills x B ℓ H ∧ (0 < x.c-(1-B)*x.m → MeasuredContacts x k B ℓ) := by
  let x := stepProfile h.hK μ one W β w
  let s := a.s4
  let B := s.A_cut
  let q := 1-B
  let r := x.s/B
  have μp : MeanPositive x.star.μ :=
    ⟨trivial,fun f _ hf => mean_nonneg (μ_nonneg_of_core h) (fun i => hf i trivial)⟩
  refine ⟨B,s.ℓ,s.h,scalar_cut_of_s4 μp s,?_⟩
  intro cheap
  rcases a.contacts (by rw [a.s4.gapDef]; exact cheap) with oneS | ⟨side,nec,total,u,z1,z2,pay,cu,cv⟩
  · exact Or.inl oneS
  · apply Or.inr
    have bp : 0 < B := s.A_pos
    have bs : B*r=x.s := mul_div_cancel_left_pos (b := x.s) (Std.ne_of_lt bp).symm
    have bal : B*(x.D-1/2)=(3/2-x.β)*x.s := s.balance
    have vr : x.D-1/2=(3/2-x.β)*r := by
      have scaled := congrArg (fun z : R => (3/2-x.β)*z) bs
      change (3/2-x.β)*(B*r)=(3/2-x.β)*x.s at scaled
      apply Std.le_antisymm <;> apply cancel_pos bp <;> grind only
    have qp : 0 < q := by have lo := nec.1.1; grind only
    have gap : s.Γ=x.c-q*x.m := s.gapDef
    have sep : x.m ≤ x.D := minDeg_le h.hK μ W (topAnchor h.hK μ W)
    have σ := OrderedRing.mul_nonneg (Std.le_of_lt cheap) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr qp))
    have c0 : 0 ≤ x.star.μ.val (fun i => (x.D-x.degree i)*shoreWeight x k (!side) q s.v_cut i) := by
      apply mean_nonneg (μ_nonneg_of_core h); intro i
      apply OrderedRing.mul_nonneg (by have d : x.degree i ≤ x.D := le_maxDeg h.hK μ W i; grind only)
      unfold shoreWeight; split
      · have d := s.v_le_q i trivial; grind only
      · exact Std.le_refl _
    refine ⟨r,s.v_cut,side,fun i hi => ⟨a.price_nonneg i hi,s.v_le_q i hi⟩,trivial,trivial,trivial,trivial,
      bs.symm,vr,nec,total,u,by grind only,?_,z1,z2,pay,?_,c0,cv⟩
    · rw [Field.div_eq_mul_inv]; exact σ
    · rw [←gap]; exact cu
end FreshShores



section Wings
open Leaf4RawBills
variable {K : Nat} {μ : Fin K → R} {one : fsum μ=1} {W : Kernel K R}
  {β : R} {A : Mask K} {w : List (R × Triple K)}

/-- Geometric inputs still required in addition to the three spread
purchases. The signed degree difference is defined by the joint marginals. -/
structure WingSpreadResidual (x : Profile R) where
  δ : R
  hi : x.star.V → R
  lo : x.star.V → R
  center : x.star.V → R
  signs : ∀ i, 0 ≤ hi i ∧ 0 ≤ lo i ∧ 0 ≤ center i ∧ (0 < center i → IsBridge x i)
  probe :
    let p := MarkedToLP.state x
    let M := x.star.μ.val
    let miss := fun i => p.s-δ-M (fun j => x.entry i j*center j)
    let C := M (fun i => hi i*miss i)+M (fun i => lo i*miss i)+
      p.b*M (fun i => x.star.f i*(hi i+lo i))
    let P := M (fun i => x.degree i*(hi i-lo i))
    M hi=p.w-δ ∧ M lo=p.w-δ ∧ M center=p.s-δ ∧ 0 ≤ P ∧
      C ≤ jWing p+gWing p*δ ∧ P ≤ C+(p.w-δ)*(p.A*unseen p/p.T)+3*(p.w-δ)*δ
  purchases :
    let p := MarkedToLP.state x
    let k := unseen p
    let U := p.s+p.b-δ
    let buy := fun (amt total D₀ l : R) => δ ≤ k/p.T ∨ δ*(amt+D₀+l-total) ≤ (amt+p.A*l)*k/p.T
    0 ≤ δ ∧ 0 ≤ p.E ∧ p.E ≤ 2*p.T*p.w+p.q*k/p.A ∧ (p.b-gWing p)*δ ≤ jWing p ∧
      buy (p.T*U/p.A) p.N p.Z 0 ∧ buy U (3*p.s) (p.m-p.c) p.b ∧
      buy (U/p.A) 1 p.m (p.b/p.q) ∧ buy (p.q*U/p.A) (1-3*p.s) p.c (p.A*p.b/p.q)
  spread : SpreadBills (MarkedToLP.state x) δ (x.star.μ.val (fun i => x.degree i*(hi i-lo i)))

theorem stepKKT_wingPackage (h : StepExtremalCore K μ one W β A w)
    (half : density μ W=1/2) {y : R} (active : Active (stepProfile h.hK μ one W β w) y)
    (leaf : Leaf3 (stepProfile h.hK μ one W β w)) (zero : massR h.hK μ W w=0)
    (high : β/3 < β-minDeg h.hK μ W-maxDeg h.hK μ W)
    (costly : 16/25 < price μ w (botAnchor h.hK μ W))
    (a : WingSpreadResidual (stepProfile h.hK μ one W β w)) :
    let x := stepProfile h.hK μ one W β w
    ∃ δ P, 0 ≤ δ ∧ WingOther (MarkedToLP.state x) δ ∧ WingMeasures x δ P ∧
      SpreadBills (MarkedToLP.state x) δ P := by
  let x := stepProfile h.hK μ one W β w
  let p := MarkedToLP.state x
  let δ := a.δ
  let P := x.star.μ.val (fun i => x.degree i*(a.hi i-a.lo i))
  obtain ⟨mh,ml,mc,pn,probe,row⟩ := a.probe
  obtain ⟨dn,en,eu,bill,p1,p2,p3,p4⟩ := a.purchases
  have mark : WingMeasures x δ P := by
    exact ⟨a.hi,a.lo,a.center,fun i _ => a.signs i,trivial,trivial,trivial,
      fun _ _ => trivial,trivial,trivial,trivial,trivial,mh,ml,mc,rfl,pn,probe,row⟩
  have wh : δ ≤ p.w := by
    have nn := mean_nonneg (μ_nonneg_of_core h.toStepKKTCore) (fun i => (a.signs i).1)
    change mean μ a.hi=p.w-δ at mh; grind only
  have T := stepKKT_highThirdBills h half active leaf zero high
  obtain ⟨box,kn,α,v0,v,_,pay,spoke⟩ := T
  have rz : x.r=0 := zero
  have qz : x.q_m=0 := leaf.2
  change p.α ≤ x.u+x.r at α
  change (3*p.x+p.d)*p.s ≤ p.A*p.x+p.M*(3*p.s-p.A+p.Γ) at pay
  change (p.e+(x.u+x.r)-p.α)*p.w ≤ (x.u+x.r)*(p.m-p.c-p.e-(x.u+x.r)) at spoke
  have bu : x.u=p.b := rfl
  rw [rz,bu] at α spoke
  have jq : 0 ≤ jWing p := by dsimp only [jWing,gWing]; grind only
  have kl : 0 ≤ unseen p := by change 2*p.d*p.s ≤ p.A*p.g at kn; unfold unseen; grind only
  have qlo : 16/25 < p.q := costly
  have qhi : p.q ≤ 87/100 := by
    have lim := (box 2).2.2
    change p.q*100 ≤ 87 at lim; grind only
  have dh : 9/250 ≤ p.d ∧ p.d ≤ 11/200 := by
    have lo : 263/182 < β := active.above; have hi : β ≤ 183/125 := active.masterHi
    change 9/250 ≤ 3/2-β ∧ 3/2-β ≤ 11/200; grind only
  have sp : 0 < p.s := h.hs
  have su : 6*p.s ≤ 1 := by have hi : 3*p.s < 1/2 := three_mul_s_lt_half_of_core h.toStepKKTCore; grind only
  obtain ⟨_,_,_,wn,parts⟩ := mass_nonneg_and_sum h.toStepKKTCore
  change x.u+x.q_m+x.r+x.w=x.s at parts; rw [qz,rz] at parts
  have part : p.s=p.b+p.w := by change x.s=x.u+x.w; grind only
  have t : x.t=x.β-x.m-x.D := rfl
  have g : p.g=β-x.m-1 := by change x.D+x.t-1=β-x.m-1; have e : x.β=β := rfl; grind only
  have xd : p.x=x.D-1/2 := rfl
  have c : x.c=1/2-β*p.s := rfl
  have d : p.d=3/2-β := rfl
  have xp : 0 ≤ p.x := by have lo : 1/2 < x.D := (minDeg_lt_half_lt_maxDeg h.toStepKKTCore).2; grind only
  have gp : 0 ≤ p.g := by have lo : 1 < β-x.m := one_lt_D_add_t_of_half h half; grind only
  have charge := botPaid_add_e_le_m_sub_c h half leaf.1.1
  rw [botPaid_eq_u_add_r h.toStepKKTCore leaf.1.1] at charge
  change (x.u+x.r)+(β-x.m-1-2*p.d*p.s) ≤ x.m-x.c at charge
  have pa : x.D-x.c-p.s ≤ x.u+x.r := by
    have e := (StepKKTToMasterSelectedBridge.faceKKT_topCount_bound h.hK h.hμ one h.feas h.face
      h.hs h.hdens h.hβ leaf.1.2).1
    have z : massQ h.hK μ W w=0 := leaf.2
    rw [h.equalRowCost,half,z] at e
    change x.D-(1/2-β*p.s) ≤ p.s+x.u+0 at e; grind only
  have ecap : p.x+p.d+2*p.g ≤ (1+2*p.d)*p.s := by grind only
  have ks : 2*p.d*p.s ≤ (1-p.q)*p.g := kn
  have hg := OrderedRing.mul_le_mul_of_nonneg_right (show 1-p.q ≤ 1 by grind only) gp
  have ds := OrderedRing.mul_le_mul_of_nonneg_left su (show 0 ≤ p.d by grind only)
  have ds' := OrderedRing.mul_le_mul_of_nonneg_right dh.1 (Std.le_of_lt sp)
  have halfg : p.g ≤ p.s/2 := by grind only
  have kg := OrderedRing.mul_le_mul_of_nonneg_right (show 1-p.q ≤ 9/25 by grind only) gp
  have small : unseen p ≤ (13/100)*p.s := by dsimp only [unseen,State.A]; grind only
  have sep : 0 ≤ p.k := by
    have td : x.t < x.D := leaf.1.2
    dsimp only [State.k,State.D,State.t,MarkedToLP.state,p]; grind only
  have large := maxDeg_sub_c_le_two_s h; rw [half] at large
  change x.D-(1/2-β*p.s) ≤ 2*p.s at large
  have ds'' := OrderedRing.mul_le_mul_of_nonneg_right dh.2 (Std.le_of_lt sp)
  have kcap : p.k ≤ 111/100*p.s := by dsimp only [State.k,State.D,State.t]; grind only
  have high' : x.β/3 < x.t := high
  have kh : p.k ≤ p.g+2*p.d/3 := by
    dsimp only [State.k,State.D,State.t,MarkedToLP.state,p]
    have eq : x.β=β := rfl; grind only
  have inv : p.s*(p.x/p.s)=p.x := mul_div_cancel_left_pos (Std.ne_of_lt sp).symm
  have vv : 0 ≤ p.V := v
  have vform : (3*p.x-p.k*(p.β+p.A*(p.x/p.s)))*p.s ≤ p.q*p.g/2-p.d*p.s := by
    dsimp only [State.V,State.V₀,State.N,State.Z,State.c,State.β,State.A,State.D,
      State.k,State.t] at vv ⊢
    have scale := congrArg (fun z : R => (2*p.x-p.g)*(1-p.q)*z) inv
    change (2*p.x-p.g)*(1-p.q)*(p.s*(p.x/p.s))=(2*p.x-p.g)*(1-p.q)*p.x at scale
    grind only
  refine ⟨δ,P,dn,?_,mark,a.spread⟩
  refine ⟨⟨Std.le_of_lt qlo,by grind only⟩,⟨(le_div_iff_pos sp).mpr (by grind only),
    (div_le_iff_pos sp).mpr (by grind only)⟩,dh,⟨(le_div_iff_pos sp).mpr (by grind only),
    (div_le_iff_pos sp).mpr small⟩,⟨(le_div_iff_pos sp).mpr (by grind only),
    (div_le_iff_pos sp).mpr kcap⟩,sp,su,part,by grind only,wn,kh,v,by grind only,en,eu,
    vform,⟨dn,wh⟩,jq,bill,p1,p2,p3,p4⟩
end Wings



section Assembly
open EndToEndBridgeV3 (realY0)
open SimplexMassMaximizerRowCost HalfDensityMaximizerBridge

/-- Precisely the eight non-Leaf-4 fields, with the original branches and
the original cut and vertex spaces. -/
structure NonLeaf4Bridges (x : Profile R) : Prop where
  pre : x.β ≤ 263/182 → PreselectionBills x
  old : MasterContext x realY0 → Endpoint x → x.β ≤ 145269/100000 → SpokePayments x
  anchors : MasterContext x realY0 → NoCutEndpoint x →
    Closed (145269/100000) x.β (1464/1000) → AnchorPayments x
  early : MasterContext x realY0 → Leaf3 x → (0 < x.r ∨ x.t ≤ x.β/3) → SlotField.EarlyRows x
  third : MasterContext x realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t → HighThirdBills x
  topMarks : MasterContext x realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t → 16/25 < x.star.q → AnchorMarks x
  fresh : MasterContext x realY0 → Endpoint x → 145269/100000 < x.β →
    ∀ k : x.Cut, x.globalCut k → Saturated x k → ∃ A ℓ H, FreshCutBills x A ℓ H ∧
      (0 < x.c-(1-A)*x.m → MeasuredContacts x k A ℓ)
  wings : MasterContext x realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t → 16/25 < x.star.q →
    IndependentBridges x → ∃ δ B, let p := MarkedToLP.state x
      0 ≤ δ ∧ WingOther p δ ∧ WingMeasures x δ B ∧ SpreadBills p δ B

/-- Only three branches still need their own geometric witnesses. -/
structure BranchVariation (x : Profile R) : Prop where
  endpoint : MasterContext x realY0 → NoCutEndpoint x → Closed (145269/100000) x.β (1464/1000) →
    Nonempty (EndpointCoverData x)
  cut : MasterContext x realY0 → Endpoint x → 145269/100000 < x.β →
    ∀ k : x.Cut, x.globalCut k → Saturated x k → Nonempty (FreshCutVariationalData x k)
  wing : MasterContext x realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t → 16/25 < x.star.q →
    IndependentBridges x → Nonempty (WingSpreadResidual x)

theorem stepKKT_nonLeaf4Bridges {K : Nat} {μ : Fin K → R} {one : fsum μ=1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (h : StepExtremalCore K μ one W β A w) (half : density μ W=1/2)
    (extras : BranchVariation (stepProfile h.hK μ one W β w)) :
    NonLeaf4Bridges (stepProfile h.hK μ one W β w) where
  pre := stepKKT_preselectionBills h half
  old := fun _ ep _ => stepKKT_spokePayments h half ep
  anchors := fun c ep band => stepKKT_anchorPayments h half ep.1 (Classical.choice (extras.endpoint c ep band))
  early := fun c leaf _ => stepKKT_earlyRows h half c.toActive leaf
  third := fun c leaf zero high => stepKKT_highThirdBills h half c.toActive leaf zero high
  topMarks := fun _ leaf _ _ _ => stepKKT_anchorMarks h half leaf
  fresh := fun c ep hi k cut sat => stepKKT_freshCutAndContacts h.toStepKKTCore
    (Classical.choice (extras.cut c ep hi k cut sat))
  wings := fun c leaf zero high q ind => stepKKT_wingPackage h half c.toActive leaf zero high q
    (Classical.choice (extras.wing c leaf zero high q ind))

/-- The optimizer, support injection, dual witness, two-sided mass bound
and output profile all use the same cells. The three bottom price laws
and three branch variations are displayed as premises, not inferred. -/
theorem halfSupport_to_nonLeaf4Bridges {n : Nat} {β B : R} {Y : Step n}
    (small : β < 3/2) (half : HalfSupport β B Y) :
    ∃ (m : Nat) (e : Fin m → Fin n), (∀ a b, e a=e b → a=b) ∧
      (∀ i, 0 < Y.1 i ↔ ∃ k, e k=i) ∧
      let μ := fun k => Y.1 (e k)
      let W := fun k l => Y.2 (e k) (e l)
      ∃ (best : JointMax β (μ,W)) (w : List (R × Triple m))
        (core : StepKKTCore m μ best.1.1.2 W β (AdmissibleZero μ W β) w),
        density μ W=1/2 ∧ (∃ i, degree μ W i ≤ β/3) ∧
        (∀ i, rowCost μ W (price μ w) i=1/2-β*totalMarkedMass w) ∧
        0 < (1/2-B/3)/B ∧ (1/2-B/3)/B ≤ totalMarkedMass w ∧ totalMarkedMass w ≤ 1/6 ∧
        let l := botAnchor core.hK μ W
        let x := stepProfile core.hK μ best.1.1.2 W β w
        (∀ i, price μ w i ≤ price μ w l) →
        (∀ i, degree μ W i=minDeg core.hK μ W → price μ w i=price μ w l) →
        (∀ i, ¬Allowed W (AdmissibleZero μ W β) l i → 1 ≤ price μ w l+price μ w i) →
        BranchVariation x → NonLeaf4Bridges x := by
  obtain ⟨m,e,inj,image,best,w,core,rho,lo,rows,L,Ls,us⟩ := halfSupport_to_stepCore small half
  refine ⟨m,e,inj,image,best,w,core,rho,lo,fun i => (rows i).trans (by rw [rho]),L,Ls,us,?_⟩
  intro l x ceil tied blocked extra
  exact stepKKT_nonLeaf4Bridges ⟨core,rows,ceil,tied,blocked⟩ rho extra
end Assembly


end Erdos1033.StepKKTToNonLeaf4Bills
