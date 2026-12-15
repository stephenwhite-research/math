import Std
import Erdos1033.FiniteGraphMoments
import Erdos1033.MasterGlueExhaustion
import Erdos1033.B1AndSharpControls
import Erdos1033.StructuralCore
import Erdos1033.MinimalPoly
import AsymptoticFiniteGraphBridge
import Leaf4RawBillsAndSeams

/-!
# Finite Simple Graphs to `StarLaws`, `B1`, and `Leaf4RawBills`

Bridges literal finite simple undirected graphs `G` on `Fin n` with
`4 * e(G) > n^2` directly into the real `Erdos1033` v3 structures:
- `Erdos1033.FiniteGraphMoments.FinGraph` ↔ `Erdos1033.FiniteBridge.SimpleGraph`
- `Erdos1033.FiniteBridge.{StepKernel, NormalizedCandidate}`
- `Erdos1033.MasterGlue.{Mean, Star, StarInputs, StarLaws, s2_star_filling}`
- `Erdos1033.B1.{Moment, markedProfile, TopRows, theoremA, theoremB, theoremC3}`
- `Erdos1033.Leaf4RawBills.{Moment, GraphRows, Sample, Marking, GraphonTests, C1341, theoremB, graphonBills}`

Everything in Sections 1–4 holds **already at finite `n`** with zero compactness
and zero measure theory. Section 5 proves that no rational finite-graph cap can
attain the septic root `y₀` and isolates the exact analytic `n → ∞` graphon
weak-compactness / KKT extraction boundary required to feed `MasterGlue.erdos1033_from_leaves`.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.FiniteGraphToStarLaws
open Lean.Grind
open Erdos1033.FiniteGraphMoments
open Erdos1033.FiniteBridge
open Erdos1033.MasterGlue
open Erdos1033.B1
open Erdos1033.Leaf4RawBills

/-! ## Section 0: Finite ordered-field sums, averages, and extrema on `Fin n` -/

section FiniteFieldSumsAlgebra
variable {F : Type} [Field F]
attribute [local instance] Semiring.natCast

private def lsum {α : Type} : List α → (α → F) → F
  | [], _ => 0
  | x :: xs, f => f x + lsum xs f

/-- Finite sum over `Fin n` in an arbitrary field `F`. -/
def fsum {n : Nat} (f : Fin n → F) : F := lsum (List.finRange n) f

/-- Uniform average `(1 / n) * ∑_{u : Fin n} f u` in a field `F`. -/
def fmean {n : Nat} (f : Fin n → F) : F := fsum f / (n : F)

private theorem lsum_congr {α : Type} (xs : List α) {f g : α → F}
    (h : ∀ x ∈ xs, f x = g x) : lsum xs f = lsum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lsum, lsum, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem lsum_add {α : Type} (xs : List α) (f g : α → F) :
    lsum xs (fun x => f x + g x) = lsum xs f + lsum xs g := by
  induction xs with
  | nil => simp only [lsum]; grind only
  | cons x xs ih => simp only [lsum, ih]; grind only

private theorem lsum_sub {α : Type} (xs : List α) (f g : α → F) :
    lsum xs (fun x => f x - g x) = lsum xs f - lsum xs g := by
  induction xs with
  | nil => simp only [lsum]; grind only
  | cons x xs ih => simp only [lsum, ih]; grind only

private theorem lsum_scale {α : Type} (xs : List α) (a : F) (f : α → F) :
    lsum xs (fun x => a * f x) = a * lsum xs f := by
  induction xs with
  | nil => simp only [lsum]; grind only
  | cons x xs ih => simp only [lsum, ih]; grind only

private theorem lsum_const {α : Type} (xs : List α) (a : F) :
    lsum xs (fun _ => a) = (xs.length : F) * a := by
  induction xs with
  | nil => simp only [lsum, List.length_nil, Semiring.natCast_zero]; grind only
  | cons x xs ih =>
    simp only [lsum, ih, List.length_cons, Semiring.natCast_succ]; grind only

private theorem lsum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → F) :
    lsum xs (fun x => lsum ys (f x)) = lsum ys (fun y => lsum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [lsum, lsum_const, Semiring.mul_zero]
  | cons x xs ih => simp only [lsum, ih, lsum_add]

private theorem lsum_indicator_not_mem {α : Type} [DecidableEq α] (xs : List α) (v : α)
    (hv : v ∉ xs) (a : F) : lsum xs (fun u => if v = u then a else 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : v ≠ x := fun h => hv (by simp [h])
    have hnot : v ∉ xs := fun h => hv (by simp [h])
    simp only [lsum, hne, ite_false, ih hnot]; grind only

private theorem lsum_indicator_mem {α : Type} [DecidableEq α] (xs : List α) (nodup : xs.Nodup)
    (v : α) (hv : v ∈ xs) (a : F) : lsum xs (fun u => if v = u then a else 0) = a := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
    obtain ⟨hfresh, hnd⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp hv with rfl | hmem
    · simp only [lsum, ite_true, lsum_indicator_not_mem xs v hfresh a]; grind only
    · have hne : v ≠ x := fun h => hfresh (h ▸ hmem)
      simp only [lsum, hne, ite_false, ih hnd hmem]; grind only

theorem fsum_congr {n : Nat} {f g : Fin n → F} (h : ∀ u, f u = g u) :
    fsum f = fsum g := lsum_congr _ (fun u _ => h u)

theorem fsum_add {n : Nat} (f g : Fin n → F) :
    fsum (fun u => f u + g u) = fsum f + fsum g := lsum_add ..

theorem fsum_sub {n : Nat} (f g : Fin n → F) :
    fsum (fun u => f u - g u) = fsum f - fsum g := lsum_sub ..

theorem fsum_scale {n : Nat} (a : F) (f : Fin n → F) :
    fsum (fun u => a * f u) = a * fsum f := lsum_scale ..

theorem fsum_const {n : Nat} (a : F) :
    fsum (n := n) (fun _ => a) = (n : F) * a := by
  simp only [fsum, lsum_const, List.length_finRange]

theorem fsum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    fsum (fun u => fsum (f u)) = fsum (fun v => fsum (fun u => f u v)) := lsum_swap ..

theorem fsum_indicator {n : Nat} (v : Fin n) (a : F) :
    fsum (fun u => if v = u then a else 0) = a :=
  lsum_indicator_mem (List.finRange n) (List.nodup_finRange n) v (List.mem_finRange v) a

theorem fsum_indicator_mul {n : Nat} (v : Fin n) (g : Fin n → F) :
    fsum (fun u => (if v = u then (1 : F) else 0) * g u) = g v := by
  have h : ∀ u : Fin n, (if v = u then (1 : F) else 0) * g u =
      if v = u then g v else 0 := by
    intro u
    by_cases heq : v = u
    · subst heq; simp only [ite_true]; grind only
    · simp only [heq, ite_false]; grind only
  rw [fsum_congr h, fsum_indicator]

theorem fmean_congr {n : Nat} {f g : Fin n → F} (h : ∀ u, f u = g u) :
    fmean f = fmean g := by simp only [fmean, fsum_congr h]

theorem fmean_add {n : Nat} (f g : Fin n → F) :
    fmean (fun u => f u + g u) = fmean f + fmean g := by
  simp only [fmean, fsum_add, Field.div_eq_mul_inv]; grind only

theorem fmean_sub {n : Nat} (f g : Fin n → F) :
    fmean (fun u => f u - g u) = fmean f - fmean g := by
  simp only [fmean, fsum_sub, Field.div_eq_mul_inv]; grind only

theorem fmean_scale {n : Nat} (a : F) (f : Fin n → F) :
    fmean (fun u => a * f u) = a * fmean f := by
  simp only [fmean, fsum_scale, Field.div_eq_mul_inv]; grind only

theorem fmean_swap {m n : Nat} (f : Fin m → Fin n → F) :
    fmean (fun u => fmean (f u)) = fmean (fun v => fmean (fun u => f u v)) := by
  simp only [fmean, Field.div_eq_mul_inv]
  have h1 : fsum (fun u => fsum (f u) * (n : F)⁻¹) = (n : F)⁻¹ * fsum (fun u => fsum (f u)) := by
    rw [← fsum_scale]; exact fsum_congr (fun u => by grind only)
  have h2 : fsum (fun v => fsum (fun u => f u v) * (m : F)⁻¹) =
      (m : F)⁻¹ * fsum (fun v => fsum (fun u => f u v)) := by
    rw [← fsum_scale]; exact fsum_congr (fun v => by grind only)
  rw [h1, h2, fsum_swap]; grind only

end FiniteFieldSumsAlgebra

section FiniteFieldSumsOrder
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]
attribute [local instance] Semiring.natCast

omit [Std.LawfulOrderLT F] in
private theorem lsum_mono {α : Type} (xs : List α) {f g : α → F}
    (h : ∀ x ∈ xs, f x ≤ g x) : lsum xs f ≤ lsum xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    exact OrderedAdd.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

omit [Std.LawfulOrderLT F] in
private theorem lsum_nonneg {α : Type} (xs : List α) {f : α → F}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ lsum xs f := by
  have h0 := lsum_mono xs (f := fun _ => (0 : F)) h
  simpa only [lsum_const, Semiring.mul_zero] using h0

private theorem lsum_pos_iff {α : Type} (xs : List α) {f : α → F}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 < lsum xs f ↔ ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => simp only [lsum, List.not_mem_nil, false_and, exists_false]; grind only
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail := lsum_nonneg xs (fun y hy => h y (by simp [hy]))
    simp only [lsum, List.mem_cons]
    constructor
    · intro hpos
      by_cases hfx : 0 < f x
      · exact ⟨x, .inl rfl, hfx⟩
      · obtain ⟨y, hy, hfy⟩ := (ih (fun y hy => h y (by simp [hy]))).mp (by grind only)
        exact ⟨y, .inr hy, hfy⟩
    · rintro ⟨y, rfl | hy, hfy⟩
      · grind only
      · have := (ih (fun z hz => h z (by simp [hz]))).mpr ⟨y, hy, hfy⟩
        grind only

omit [Std.LawfulOrderLT F] in
theorem fsum_mono {n : Nat} {f g : Fin n → F} (h : ∀ u, f u ≤ g u) :
    fsum f ≤ fsum g := lsum_mono _ (fun u _ => h u)

omit [Std.LawfulOrderLT F] in
theorem fsum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ u, 0 ≤ f u) :
    0 ≤ fsum f := lsum_nonneg _ (fun u _ => h u)

theorem fsum_pos_iff {n : Nat} {f : Fin n → F} (h : ∀ u, 0 ≤ f u) :
    0 < fsum f ↔ ∃ u, 0 < f u := by
  simpa only [fsum, List.mem_finRange, true_and] using
    lsum_pos_iff (List.finRange n) (fun u _ => h u)

theorem fsum_eq_zero_iff {n : Nat} {f : Fin n → F} (h : ∀ u, 0 ≤ f u) :
    fsum f = 0 ↔ ∀ u, f u = 0 := by
  constructor
  · intro hz u
    have hnn := h u
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < fsum f := (fsum_pos_iff h).mpr ⟨u, by grind only⟩
    grind only
  · intro hall
    rw [fsum_congr hall, fsum_const]; grind only

private theorem npos_field {n : Nat} (hn : 0 < n) : (0 : F) < (n : F) :=
  OrderedRing.pos_natCast_of_pos (R := F) n hn

private theorem div_mul_cancel_pos {a b : F} (hb : 0 < b) : a / b * b = a :=
  Field.div_mul_cancel (by grind only)

private theorem le_div_iff_pos {a b c : F} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hmul := div_mul_cancel_pos (a := b) hc
  constructor
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc)
    rw [hmul] at this; exact this
  · intro h
    apply Std.not_lt.mp; intro hlt
    have := OrderedRing.mul_lt_mul_of_pos_right hlt hc
    rw [hmul] at this; grind only

private theorem div_le_iff_pos {a b c : F} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hmul : (a / c) * c = a := div_mul_cancel_pos hc
  constructor
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc)
    rw [hmul] at this; exact this
  · intro h
    apply Std.not_lt.mp; intro hlt
    have := OrderedRing.mul_lt_mul_of_pos_right hlt hc
    rw [hmul] at this; grind only

theorem fmean_const {n : Nat} (hn : 0 < n) (a : F) :
    fmean (n := n) (fun _ => a) = a := by
  have hp : (0 : F) < (n : F) := npos_field hn
  have hne : (n : F) ≠ 0 := by grind only
  simp only [fmean, fsum_const, Field.div_eq_mul_inv]
  rw [CommSemiring.mul_comm (n : F) a, Semiring.mul_assoc, Field.mul_inv_cancel hne]
  grind only

theorem fmean_mono {n : Nat} (hn : 0 < n) {f g : Fin n → F} (h : ∀ u, f u ≤ g u) :
    fmean f ≤ fmean g := by
  have hp : (0 : F) < (n : F) := npos_field hn
  have hinv : (0 : F) ≤ (n : F)⁻¹ :=
    Std.not_lt.mp (fun hneg => by
      have hm := OrderedRing.mul_lt_mul_of_pos_left hneg hp
      have hc := Field.mul_inv_cancel (show (n : F) ≠ 0 by grind only)
      grind only)
  simp only [fmean, Field.div_eq_mul_inv]
  exact OrderedRing.mul_le_mul_of_nonneg_right (fsum_mono h) hinv

theorem fmean_nonneg {n : Nat} (hn : 0 < n) {f : Fin n → F} (h : ∀ u, 0 ≤ f u) :
    0 ≤ fmean f := by
  have hm := fmean_mono hn (f := fun _ => (0 : F)) h
  rwa [fmean_const hn] at hm

theorem fmean_pos_iff {n : Nat} (hn : 0 < n) {f : Fin n → F} (h : ∀ u, 0 ≤ f u) :
    0 < fmean f ↔ ∃ u, 0 < f u := by
  have hp : (0 : F) < (n : F) := npos_field hn
  have hmul : fmean f * (n : F) = fsum f := div_mul_cancel_pos hp
  constructor
  · intro hpos
    have hs : 0 < fsum f := by
      rw [← hmul]
      exact OrderedRing.mul_pos hpos hp
    exact (fsum_pos_iff h).mp hs
  · intro hex
    have hs : 0 < fsum f := (fsum_pos_iff h).mpr hex
    apply Std.not_le.mp; intro hle
    have := OrderedRing.mul_le_mul_of_nonneg_right hle (Std.le_of_lt hp)
    grind only

theorem fmean_eq_zero_iff {n : Nat} (hn : 0 < n) {f : Fin n → F} (h : ∀ u, 0 ≤ f u) :
    fmean f = 0 ↔ ∀ u, f u = 0 := by
  have hp : (0 : F) < (n : F) := npos_field hn
  have hmul : fmean f * (n : F) = fsum f := div_mul_cancel_pos hp
  constructor
  · intro hz
    have hsz : fsum f = 0 := by rw [← hmul, hz]; grind only
    exact (fsum_eq_zero_iff h).mp hsz
  · intro hall
    rw [fmean_congr hall, fmean_const hn]

theorem fmean_var_identity {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    fmean (fun u => (f u - fmean f) * (f u - fmean f)) =
      fmean (fun u => f u * f u) - fmean f * fmean f := by
  let μ := fmean f
  have hpt : ∀ u : Fin n, (f u - μ) * (f u - μ) =
      f u * f u - (2 * μ) * f u + μ * μ := fun u => by grind only
  rw [fmean_congr hpt, fmean_add, fmean_sub, fmean_scale, fmean_const hn]
  dsimp only [μ]; grind only

/-- Finite-`n` Cauchy–Schwarz (`Var(f) ≥ 0`) and exact constant-function equality case. -/
theorem fmean_cauchy {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    fmean f * fmean f ≤ fmean (fun u => f u * f u) := by
  have hv : 0 ≤ fmean (fun u => (f u - fmean f) * (f u - fmean f)) :=
    fmean_nonneg hn (fun u => by
      have : 0 ≤ (f u - fmean f) ^ 2 := OrderedRing.sq_nonneg
      grind only)
  rw [fmean_var_identity hn f] at hv; grind only

theorem fmean_cauchy_eq {n : Nat} (hn : 0 < n) (f : Fin n → F)
    (heq : fmean f * fmean f = fmean (fun u => f u * f u)) :
    ∀ u, f u = fmean f := by
  have hv : fmean (fun u => (f u - fmean f) * (f u - fmean f)) = 0 := by
    rw [fmean_var_identity hn f]; grind only
  have hnn : ∀ u : Fin n, 0 ≤ (f u - fmean f) * (f u - fmean f) := fun u => by
    have : 0 ≤ (f u - fmean f) ^ 2 := OrderedRing.sq_nonneg
    grind only
  intro u
  have hu := (fmean_eq_zero_iff hn hnn).mp hv u
  apply Classical.byContradiction
  intro hne
  have hne0 : f u - fmean f ≠ 0 := by grind only
  have := congrArg ((f u - fmean f)⁻¹ * ·) hu
  rw [← Semiring.mul_assoc, Field.inv_mul_cancel hne0] at this
  grind only

end FiniteFieldSumsOrder

section FiniteExtrema
variable {F : Type} [LE F] [Std.IsLinearOrder F]

open Classical in
/-- Nonempty list minimum and maximum for attaining `m = min d` and `D = max d` on `Fin n`. -/
private noncomputable def lmin {α : Type} (f : α → F) : (a : α) → List α → F
  | a, [] => f a
  | a, b :: xs =>
    let rest := lmin f b xs
    if f a ≤ rest then f a else rest

private theorem lmin_spec {α : Type} (f : α → F) (a : α) (xs : List α) :
    (∀ x ∈ a :: xs, lmin f a xs ≤ f x) ∧ ∃ x ∈ a :: xs, f x = lmin f a xs := by
  induction xs generalizing a with
  | nil => exact ⟨fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact Std.le_refl _,
                  ⟨a, by simp, rfl⟩⟩
  | cons b xs ih =>
    obtain ⟨hle, ⟨w, hw, hfw⟩⟩ := ih b
    dsimp only [lmin]
    split
    · rename_i h
      refine ⟨fun x hx => ?_, ⟨a, by simp, rfl⟩⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Std.le_refl _
      · exact Std.le_trans h (hle x hmem)
    · rename_i h
      refine ⟨fun x hx => ?_, ⟨w, List.mem_cons_of_mem a hw, hfw⟩⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · have htot : f x ≤ lmin f b xs ∨ lmin f b xs ≤ f x := Std.le_total
        rcases htot with h1 | h2
        · exact absurd h1 h
        · exact h2
      · exact hle x hmem

open Classical in
private noncomputable def lmax {α : Type} (f : α → F) : (a : α) → List α → F
  | a, [] => f a
  | a, b :: xs =>
    let rest := lmax f b xs
    if rest ≤ f a then f a else rest

private theorem lmax_spec {α : Type} (f : α → F) (a : α) (xs : List α) :
    (∀ x ∈ a :: xs, f x ≤ lmax f a xs) ∧ ∃ x ∈ a :: xs, f x = lmax f a xs := by
  induction xs generalizing a with
  | nil => exact ⟨fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact Std.le_refl _,
                  ⟨a, by simp, rfl⟩⟩
  | cons b xs ih =>
    obtain ⟨hle, ⟨w, hw, hfw⟩⟩ := ih b
    dsimp only [lmax]
    split
    · rename_i h
      refine ⟨fun x hx => ?_, ⟨a, by simp, rfl⟩⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Std.le_refl _
      · exact Std.le_trans (hle x hmem) h
    · rename_i h
      refine ⟨fun x hx => ?_, ⟨w, List.mem_cons_of_mem a hw, hfw⟩⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · have htot : lmax f b xs ≤ f x ∨ f x ≤ lmax f b xs := Std.le_total
        rcases htot with h1 | h2
        · exact absurd h1 h
        · exact h2
      · exact hle x hmem

/-- Minimum value of `f : Fin n → F` on nonempty `Fin n`. -/
noncomputable def fmin {n : Nat} (hn : 0 < n) (f : Fin n → F) : F :=
  lmin f ⟨0, hn⟩ (List.finRange n)

/-- Maximum value of `f : Fin n → F` on nonempty `Fin n`. -/
noncomputable def fmax {n : Nat} (hn : 0 < n) (f : Fin n → F) : F :=
  lmax f ⟨0, hn⟩ (List.finRange n)

theorem fmin_spec {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    (∀ u, fmin hn f ≤ f u) ∧ ∃ u, f u = fmin hn f := by
  obtain ⟨hle, ⟨w, _, hfw⟩⟩ := lmin_spec f ⟨0, hn⟩ (List.finRange n)
  exact ⟨fun u => hle u (List.mem_cons_of_mem _ (List.mem_finRange u)), ⟨w, hfw⟩⟩

theorem fmax_spec {n : Nat} (hn : 0 < n) (f : Fin n → F) :
    (∀ u, f u ≤ fmax hn f) ∧ ∃ u, f u = fmax hn f := by
  obtain ⟨hle, ⟨w, _, hfw⟩⟩ := lmax_spec f ⟨0, hn⟩ (List.finRange n)
  exact ⟨fun u => hle u (List.mem_cons_of_mem _ (List.mem_finRange u)), ⟨w, hfw⟩⟩

end FiniteExtrema

/-! ## Section 1: Exact Mantel, Neighbor-Sum Bounds, Bollobás–Erdős Base, and `1/4`-Thinning -/

section MantelAndThinning

/-- Exact conversion from `FiniteGraphMoments.FinGraph n` to `FiniteBridge.SimpleGraph n`. -/
def toSimpleGraph {n : Nat} (G : FinGraph n) : SimpleGraph n where
  adj := G.adj
  symm := G.symm
  loopless := G.loopless

/-- Exact conversion from `FiniteBridge.SimpleGraph n` to `FiniteGraphMoments.FinGraph n`. -/
def ofSimpleGraph {n : Nat} (G : SimpleGraph n) : FinGraph n where
  adj := G.adj
  symm := G.symm
  loopless := G.loopless

private theorem vsum_eq_sum_map {n : Nat} (f : Fin n → Nat) :
    vsum f = ((List.finRange n).map f).sum := by
  have aux : ∀ (l : List (Fin n)), (l.map f).sum =
      match l with | [] => 0 | a :: t => f a + (t.map f).sum := by
    intro l; cases l <;> rfl
  unfold vsum
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

theorem toSimpleGraph_deg {n : Nat} (G : FinGraph n) (u : Fin n) :
    (toSimpleGraph G).degree u = G.deg u := by
  rw [(toSimpleGraph G).degree_eq_sum u, FinGraph.deg, vsum_eq_sum_map]
  rfl

theorem toSimpleGraph_edgeCount {n : Nat} (G : FinGraph n) :
    (toSimpleGraph G).edgeCount = G.edgeCount := by
  have h1 := (toSimpleGraph G).degree_sum
  have h2 := G.handshake
  have h3 : (toSimpleGraph G).degreeSum = vsum G.deg := by
    rw [(toSimpleGraph G).degreeSum_eq_sum, vsum_eq_sum_map]
    congr 1; apply List.map_congr_left
    intro u _; exact toSimpleGraph_deg G u
  omega

theorem toSimpleGraph_triangle {n : Nat} (G : FinGraph n) (u v w : Fin n) :
    (toSimpleGraph G).Triangle u v w ↔ G.Triangle u v w := by
  simp only [SimpleGraph.Triangle, FinGraph.Triangle, toSimpleGraph, G.symm w u]
  grind only

theorem toSimpleGraph_score {n : Nat} (G : FinGraph n) (u v w : Fin n) :
    (toSimpleGraph G).score u v w = G.triDegSum u v w := by
  simp only [SimpleGraph.score, FinGraph.triDegSum, toSimpleGraph_deg]

theorem toSimpleGraph_maxTriDegSum {n : Nat} (G : FinGraph n) :
    (toSimpleGraph G).maxTriangleDegreeSum = G.maxTriDegSum := by
  apply Nat.le_antisymm
  · apply ((toSimpleGraph G).max_le_iff G.maxTriDegSum).mpr
    intro u v w ht
    rw [toSimpleGraph_score]
    exact (G.maxTriDegSum_le_iff G.maxTriDegSum).mp (Nat.le_refl _) u v w
      ((toSimpleGraph_triangle G u v w).mp ht)
  · apply (G.maxTriDegSum_le_iff (toSimpleGraph G).maxTriangleDegreeSum).mpr
    intro u v w ht
    rw [← toSimpleGraph_score]
    exact ((toSimpleGraph G).max_le_iff _).mp (Nat.le_refl _) u v w
      ((toSimpleGraph_triangle G u v w).mpr ht)

/-- Exact equivalence between `n^2 < 4 * e(G)` and the natural floor threshold `n^2 / 4 < e(G)`. -/
theorem mantel_threshold_iff {n : Nat} (G : FinGraph n) :
    n ^ 2 < 4 * G.edgeCount ↔ n ^ 2 / 4 < G.edgeCount := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4), Nat.mul_comm G.edgeCount 4]

/-- Mantel's theorem on `FinGraph n`: `4 * e(G) > n^2` forces `0 < n`, `0 < e(G)`,
positive triangle count, and an ordered triangle witness `u < v < w`. -/
theorem mantel_triangle_existence {n : Nat} (G : FinGraph n) (he : n ^ 2 < 4 * G.edgeCount) :
    0 < n ∧ 0 < G.edgeCount ∧ 0 < G.triCount ∧
      ∃ u v w : Fin n, u < v ∧ v < w ∧ G.Triangle u v w := by
  have he' : n ^ 2 / 4 < G.edgeCount := (mantel_threshold_iff G).mp he
  have htri : 0 < G.triCount := G.mantel he'
  obtain ⟨u, v, w, huv, hvw, hT⟩ := G.mantel_witness he'
  exact ⟨Nat.zero_lt_of_lt u.isLt, by omega, htri, u, v, w, huv, hvw, hT⟩

private theorem codeg_pos_iff {n : Nat} (G : FinGraph n) (u v : Fin n) :
    0 < G.codeg u v ↔ ∃ w : Fin n, G.adj u w = true ∧ G.adj v w = true := by
  have h : G.codeg u v = ((List.finRange n).map
      (fun w => (if G.adj u w then 1 else 0) * (if G.adj v w then 1 else 0))).sum := by
    rw [FinGraph.codeg, vsum_eq_sum_map]; rfl
  rw [h]
  constructor
  · intro hpos
    apply Classical.byContradiction
    intro hno
    have hz : ∀ w ∈ List.finRange n,
        (if G.adj u w then 1 else 0) * (if G.adj v w then 1 else 0) = 0 := by
      intro w _
      cases ha : G.adj u w <;> cases hb : G.adj v w <;> simp_all
    have hsum0 : ∀ l : List (Fin n),
        (l.map (fun w => (if G.adj u w then 1 else 0) * (if G.adj v w then 1 else 0))).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
        exact hz w (List.mem_finRange w)
    have hzero := hsum0 (List.finRange n)
    omega
  · rintro ⟨w, huw, hvw⟩
    have hmem : 1 ∈ (List.finRange n).map
        (fun x => (if G.adj u x then 1 else 0) * (if G.adj v x then 1 else 0)) := by
      refine List.mem_map.mpr ⟨w, List.mem_finRange w, ?_⟩
      simp [huw, hvw]
    have hle_aux : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum := by
      intro l x hx; induction l with
      | nil => cases hx
      | cons a t ih =>
        rcases List.mem_cons.mp hx with rfl | hmem'
        · simp [List.sum_cons]
        · have := ih hmem'; simp [List.sum_cons]; omega
    have hle := hle_aux _ 1 hmem
    omega

/-- Any edge `(u, v)` with `deg u + deg v > n` forces a common neighbor `w`
forming a triangle with `deg w ≥ 2`. -/
theorem neighbor_sum_gt_n_forces_triangle {n : Nat} (G : FinGraph n)
    {u v : Fin n} (huv : G.adj u v = true) (hsum : n < G.deg u + G.deg v) :
    0 < G.codeg u v ∧ ∃ w : Fin n, G.Triangle u v w ∧ 2 ≤ G.deg w := by
  have hbal := G.degree_codegree_balance u v
  have hcodeg : 0 < G.codeg u v := by omega
  obtain ⟨w, huw, hvw⟩ := (codeg_pos_iff G u v).mp hcodeg
  have hne : u ≠ v := by rintro rfl; simp [G.loopless] at huv
  have hwu : G.adj w u = true := (G.symm w u).trans huw
  have hwv : G.adj w v = true := (G.symm w v).trans hvw
  have hdegw : 2 ≤ G.deg w := by
    have hrat : (2 : Rat) ≤ (G.deg w : Rat) := by
      have hcast : (G.deg w : Rat) = fsum (F := Rat) (fun x => if G.adj w x then 1 else 0) := by
        rw [FinGraph.deg, vsum_eq_sum_map]
        have aux : ∀ l : List (Fin n),
            (((l.map (fun x => if G.adj w x then (1 : Nat) else 0)).sum : Nat) : Rat) =
              lsum (F := Rat) l (fun x => if G.adj w x then 1 else 0) := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            rw [List.map_cons, List.sum_cons, Rat.natCast_add, ih, lsum]
            cases G.adj w a <;> simp
        exact aux (List.finRange n)
      rw [hcast]
      have hle := fsum_mono (F := Rat)
        (f := fun x => (if u = x then (1 : Rat) else 0) + (if v = x then 1 else 0))
        (g := fun x => if G.adj w x then 1 else 0)
        (fun x => by
          by_cases hux : u = x
          · subst hux
            have hvx : v ≠ u := Ne.symm hne
            simp [hwu, hvx]; grind only
          · by_cases hvx : v = x
            · subst hvx; simp [hwv, hux]; grind only
            · cases G.adj w x <;> simp [hux, hvx] <;> grind only)
      rw [fsum_add, fsum_indicator, fsum_indicator] at hle
      exact Rat.le_trans (by grind only : (2 : Rat) ≤ 1 + 1) hle
    exact Rat.natCast_le_natCast.mp hrat
  exact ⟨hcodeg, w, ⟨huv, huw, hvw⟩, hdegw⟩

/-- Exact Mantel neighbor-sum obstruction: a triangle-free graph on `Fin n` has
`deg u + deg v ≤ n` on every edge and `4 * e(G) ≤ n^2`. -/
theorem triangleFree_neighbor_sum_le {n : Nat} (G : FinGraph n)
    (htf : ∀ u v w : Fin n, ¬ G.Triangle u v w) :
    (∀ u v : Fin n, G.adj u v = true → G.deg u + G.deg v ≤ n) ∧ 4 * G.edgeCount ≤ n ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    apply Classical.byContradiction
    intro hgt
    obtain ⟨_, w, hT, _⟩ := neighbor_sum_gt_n_forces_triangle G huv (by omega)
    exact htf u v w hT
  · apply Classical.byContradiction
    intro hgt
    obtain ⟨_, _, _, u, v, w, _, _, hT⟩ := mantel_triangle_existence G (by omega)
    exact htf u v w hT

/-- Bollobás–Erdős / Mantel degree-sum base on literal `FinGraph n`:
`4 * e(G) > n^2` forces an edge with `n * (deg u + deg v) ≥ 4 * e(G) > n^2` and
hence an actual triangle `(u, v, w)` with `n * triDegSum u v w ≥ 4 * e(G) + 2 * n`
and `maxTriDegSum ≥ n + 3`. -/
theorem bollobas_erdos_degree_sum_base {n : Nat} (G : FinGraph n)
    (he : n ^ 2 < 4 * G.edgeCount) :
    4 * G.edgeCount ^ 2 ≤ n * vsum (fun v => (G.deg v) ^ 2) ∧
    n * G.edgeCount < vsum (fun v => (G.deg v) ^ 2) ∧
    (∃ u v w : Fin n, G.Triangle u v w ∧
      4 * G.edgeCount ≤ n * (G.deg u + G.deg v) ∧
      n < G.deg u + G.deg v ∧
      2 ≤ G.deg w ∧
      4 * G.edgeCount + 2 * n ≤ n * G.triDegSum u v w) ∧
    n + 3 ≤ G.maxTriDegSum := by
  obtain ⟨hn, hepos, _, _, _, _, _, _, _⟩ := mantel_triangle_existence G he
  have hcs : 4 * G.edgeCount ^ 2 ≤ n * vsum (fun v => (G.deg v) ^ 2) := by
    rw [← G.degree_sum_square]; exact G.degree_cauchy_schwarz
  have hstrict : n * G.edgeCount < vsum (fun v => (G.deg v) ^ 2) := by
    have h1 : n ^ 2 * G.edgeCount < 4 * G.edgeCount ^ 2 := by
      have := Nat.mul_lt_mul_of_pos_right he hepos
      have hsq : 4 * G.edgeCount * G.edgeCount = 4 * G.edgeCount ^ 2 := by grind
      rw [hsq] at this; exact this
    have h2 : n * (n * G.edgeCount) < n * vsum (fun v => (G.deg v) ^ 2) := by
      have : n * (n * G.edgeCount) = n ^ 2 * G.edgeCount := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_left h2
  -- By averaging `n * (deg u + deg v)` over all edges, some edge exceeds `4 * e`.
  have hexEdge : ∃ u v : Fin n, G.adj u v = true ∧ 4 * G.edgeCount ≤ n * (G.deg u + G.deg v) := by
    apply Classical.byContradiction
    intro hno
    have hlt : ∀ u v : Fin n, G.adj u v = true → n * (G.deg u + G.deg v) + 1 ≤ 4 * G.edgeCount := by
      intro u v huv
      have : ¬ 4 * G.edgeCount ≤ n * (G.deg u + G.deg v) := fun h => hno ⟨u, v, huv, h⟩
      omega
    -- Compare via `fsum` over `Rat` to avoid duplicating private `sum2` lemmas.
    have hsum_id : fsum (F := Rat) (fun u => fsum (fun v =>
        (if G.adj u v then (1 : Rat) else 0) * ((G.deg u : Rat) + (G.deg v : Rat)))) =
        2 * (vsum (fun v => (G.deg v) ^ 2) : Rat) := by
      have hcast_deg : ∀ u : Fin n,
          fsum (F := Rat) (fun v => if G.adj u v then 1 else 0) = (G.deg u : Rat) := by
        intro u
        rw [FinGraph.deg, vsum_eq_sum_map]
        have aux : ∀ l : List (Fin n),
            lsum (F := Rat) l (fun v => if G.adj u v then 1 else 0) =
              (((l.map (fun v => if G.adj u v then (1 : Nat) else 0)).sum : Nat) : Rat) := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            rw [lsum, List.map_cons, List.sum_cons, Rat.natCast_add, ih]
            cases G.adj u a <;> simp
        exact aux (List.finRange n)
      have hcast_sq : fsum (F := Rat) (fun u => (G.deg u : Rat) * (G.deg u : Rat)) =
          (vsum (fun v => (G.deg v) ^ 2) : Rat) := by
        rw [vsum_eq_sum_map]
        have aux : ∀ l : List (Fin n),
            lsum (F := Rat) l (fun u => (G.deg u : Rat) * (G.deg u : Rat)) =
              (((l.map (fun v => (G.deg v) ^ 2)).sum : Nat) : Rat) := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            rw [lsum, List.map_cons, List.sum_cons, Rat.natCast_add, ih,
                Nat.pow_two, Rat.natCast_mul]
        exact aux (List.finRange n)
      have hsplit : ∀ u : Fin n,
          fsum (F := Rat) (fun v => (if G.adj u v then (1 : Rat) else 0) *
            ((G.deg u : Rat) + (G.deg v : Rat))) =
          (G.deg u : Rat) * fsum (fun v => if G.adj u v then 1 else 0) +
          fsum (fun v => (if G.adj u v then (1 : Rat) else 0) * (G.deg v : Rat)) := by
        intro u
        rw [← fsum_scale, ← fsum_add]
        exact fsum_congr (fun v => by grind only)
      rw [fsum_congr hsplit, fsum_add, fsum_congr (fun u => by rw [hcast_deg u])]
      have hswap : fsum (F := Rat) (fun u => fsum (fun v =>
          (if G.adj u v then (1 : Rat) else 0) * (G.deg v : Rat))) =
          fsum (fun v => (G.deg v : Rat) * (G.deg v : Rat)) := by
        rw [fsum_swap]
        apply fsum_congr; intro v
        rw [fsum_congr (fun u => by rw [G.symm u v]),
            fsum_congr (fun u => by grind only : ∀ u, (if G.adj v u then (1 : Rat) else 0) *
              (G.deg v : Rat) = (G.deg v : Rat) * (if G.adj v u then 1 else 0)),
            fsum_scale, hcast_deg v]
      rw [hswap, hcast_sq]; grind only
    have hsum_edges : fsum (F := Rat) (fun u => fsum (fun v => if G.adj u v then (1 : Rat) else 0)) =
        2 * (G.edgeCount : Rat) := by
      have hcast_deg : ∀ u : Fin n,
          fsum (F := Rat) (fun v => if G.adj u v then 1 else 0) = (G.deg u : Rat) := by
        intro u
        rw [FinGraph.deg, vsum_eq_sum_map]
        have aux : ∀ l : List (Fin n),
            lsum (F := Rat) l (fun v => if G.adj u v then 1 else 0) =
              (((l.map (fun v => if G.adj u v then (1 : Nat) else 0)).sum : Nat) : Rat) := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            rw [lsum, List.map_cons, List.sum_cons, Rat.natCast_add, ih]
            cases G.adj u a <;> simp
        exact aux (List.finRange n)
      have hcast_hand : fsum (F := Rat) (fun u => (G.deg u : Rat)) = (vsum G.deg : Rat) := by
        rw [vsum_eq_sum_map]
        have aux : ∀ l : List (Fin n),
            lsum (F := Rat) l (fun u => (G.deg u : Rat)) =
              (((l.map G.deg).sum : Nat) : Rat) := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih => rw [lsum, List.map_cons, List.sum_cons, Rat.natCast_add, ih]
        exact aux (List.finRange n)
      rw [fsum_congr hcast_deg, hcast_hand, G.handshake, Rat.natCast_mul]; rfl
    have hbound : fsum (F := Rat) (fun u => fsum (fun v =>
        (n : Rat) * ((if G.adj u v then (1 : Rat) else 0) * ((G.deg u : Rat) + (G.deg v : Rat))) +
        (if G.adj u v then (1 : Rat) else 0))) ≤
        fsum (F := Rat) (fun u => fsum (fun v =>
          (4 * (G.edgeCount : Rat)) * (if G.adj u v then (1 : Rat) else 0))) := by
      apply fsum_mono; intro u
      apply fsum_mono; intro v
      cases huv : G.adj u v with
      | false => simp; grind only
      | true =>
        have h := Rat.natCast_le_natCast.mpr (hlt u v huv)
        simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at h
        simp only [ite_true]; grind only
    simp only [fsum_add, fsum_scale] at hbound
    rw [hsum_id, hsum_edges] at hbound
    have hcsR := Rat.natCast_le_natCast.mpr hcs
    simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at hcsR
    have heR : (0 : Rat) < (G.edgeCount : Rat) := Rat.natCast_pos.mpr hepos
    grind only
  obtain ⟨u, v, huv, huv_ge⟩ := hexEdge
  have hgt_n : n < G.deg u + G.deg v := by
    have : n * n < n * (G.deg u + G.deg v) := by
      have : n * n = n ^ 2 := by grind
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨_, w, hT, hdegw⟩ := neighbor_sum_gt_n_forces_triangle G huv hgt_n
  have htri_ge : 4 * G.edgeCount + 2 * n ≤ n * G.triDegSum u v w := by
    have : 2 * n ≤ n * G.deg w := by
      calc 2 * n = n * 2 := Nat.mul_comm 2 n
      _ ≤ n * G.deg w := Nat.mul_le_mul_left n hdegw
    unfold FinGraph.triDegSum
    grind
  have hmax : n + 3 ≤ G.maxTriDegSum := by
    have hle := (G.maxTriDegSum_le_iff G.maxTriDegSum).mp (Nat.le_refl _) u v w hT
    have hstep : n + 3 ≤ G.triDegSum u v w := by
      unfold FinGraph.triDegSum; omega
    omega
  exact ⟨hcs, hstrict, ⟨u, v, w, hT, huv_ge, hgt_n, hdegw, htri_ge⟩, hmax⟩

/-- Rational thinning factor `λ = n^2 / (4 * e(G))` normalizing edge density to `1/4`. -/
def thinningFactor {n : Nat} (G : FinGraph n) : Rat :=
  ((n : Rat) ^ 2) / (4 * (G.edgeCount : Rat))

/-- Exact rational equal-cell thinned kernel `W(u, v) = (n^2 / (4 * e(G))) * 1_{adj u v}`
using the real upstream `FiniteBridge.StepKernel`. -/
def finGraphThinnedKernel {n : Nat} (G : FinGraph n) (he : n ^ 2 < 4 * G.edgeCount) :
    StepKernel n :=
  (toSimpleGraph G).equalCellKernel (by rw [toSimpleGraph_edgeCount]; exact (mantel_threshold_iff G).mp he)

/-- Real upstream `FiniteBridge.NormalizedCandidate` built directly from a literal `FinGraph n`. -/
def finGraphNormalized {n : Nat} (G : FinGraph n) (he : n ^ 2 < 4 * G.edgeCount) :
    NormalizedCandidate :=
  (toSimpleGraph G).normalized (by rw [toSimpleGraph_edgeCount]; exact (mantel_threshold_iff G).mp he)

theorem thinningFactor_eq_simpleGraph {n : Nat} (G : FinGraph n) :
    thinningFactor G = (toSimpleGraph G).thinning := by
  simp only [thinningFactor, SimpleGraph.thinning, toSimpleGraph_edgeCount]
  grind only

/-- Exact thinning factor bounds `0 < λ < 1`, exact normalization identity `λ * 4e = n^2`,
and agreement with `Erdos1033.StructuralCore.finiteThinning`. -/
theorem thinning_bounds {n : Nat} (G : FinGraph n) (he : n ^ 2 < 4 * G.edgeCount) :
    0 < thinningFactor G ∧ thinningFactor G < 1 ∧
    thinningFactor G * (4 * (G.edgeCount : Rat)) = (n : Rat) ^ 2 ∧
    (0 < (4 * G.edgeCount : Rat) →
      (n : Rat) * (G.maxTriDegSum : Rat) / (4 * (G.edgeCount : Rat)) =
        thinningFactor G * ((G.maxTriDegSum : Rat) / (n : Rat))) := by
  obtain ⟨hn, hepos, _, _, _, _, _, _, _⟩ := mantel_triangle_existence G he
  have hnp : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have hep : (0 : Rat) < 4 * (G.edgeCount : Rat) := by
    have := Rat.natCast_pos.mpr hepos; grind only
  have hlt : (n : Rat) ^ 2 < 4 * (G.edgeCount : Rat) := by
    have := Rat.natCast_lt_natCast.mpr he
    simp only [Rat.natCast_pow, Rat.natCast_mul, Rat.natCast_ofNat] at this
    exact this
  have hcancel : thinningFactor G * (4 * (G.edgeCount : Rat)) = (n : Rat) ^ 2 :=
    Rat.div_mul_cancel (by grind only)
  have hpos : 0 < thinningFactor G :=
    (Rat.lt_div_iff hep).mpr (by have := OrderedRing.mul_pos hnp hnp; grind only)
  have hlt1 : thinningFactor G < 1 :=
    (Rat.div_lt_iff hep).mpr (by grind only)
  refine ⟨hpos, hlt1, hcancel, ?_⟩
  intro _
  have hni := Rat.mul_inv_cancel (n : Rat) (by grind only)
  simp only [thinningFactor, Rat.div_def]
  grind only

/-- Exact link between `thinningFactor`, `finGraphNormalized`, and
`Erdos1033.StructuralCore.finiteThinning` (integer-cleared density & cap transfer). -/
theorem thinning_matches_structuralCore {n : Nat} (G : FinGraph n)
    (he : n ^ 2 < 4 * G.edgeCount) {capNum capDen : Int}
    (hc : 0 ≤ capNum) (hd : 0 < capDen)
    (hcap : capDen * (G.maxTriDegSum : Int) ≤ capNum * (n : Int)) :
    (0 < (n : Int) * (n : Int) ∧
      (n : Int) * (n : Int) < 4 * (G.edgeCount : Int) ∧
      4 * ((n : Int) * (n : Int) * (G.edgeCount : Int)) =
        (4 * (G.edgeCount : Int)) * ((n : Int) * (n : Int)) ∧
      capDen * ((n : Int) * (G.maxTriDegSum : Int)) ≤ capNum * (4 * (G.edgeCount : Int))) ∧
    (finGraphNormalized G he).β = thinningFactor G * ((G.maxTriDegSum : Rat) / (n : Rat)) ∧
    (finGraphNormalized G he).β ≤ (capNum : Rat) / (capDen : Rat) := by
  have hne := mantel_triangle_existence G he
  have hnInt : (0 : Int) < (n : Int) := Int.natCast_pos.mpr hne.1
  have heInt : (n : Int) * (n : Int) < 4 * (G.edgeCount : Int) := by
    have h := Int.ofNat_lt.mpr he
    simpa [Nat.pow_two, Int.natCast_mul] using h
  have hsc := Erdos1033.StructuralCore.finiteThinning (n : Int) (G.edgeCount : Int)
    (G.maxTriDegSum : Int) capNum capDen hnInt heInt hc hd hcap
  have he' : n ^ 2 / 4 < (toSimpleGraph G).edgeCount := by
    rw [toSimpleGraph_edgeCount]; exact (mantel_threshold_iff G).mp he
  have hcap_eq := (toSimpleGraph G).normalized_cap he'
  rw [toSimpleGraph_maxTriDegSum, toSimpleGraph_edgeCount] at hcap_eq
  obtain ⟨_, _, _, hmatch⟩ := thinning_bounds G he
  have hep : (0 : Rat) < 4 * (G.edgeCount : Rat) := by
    have := Rat.natCast_pos.mpr hne.2.1; grind only
  have hβ_eq : (finGraphNormalized G he).β =
      thinningFactor G * ((G.maxTriDegSum : Rat) / (n : Rat)) := by
    change ((toSimpleGraph G).normalized he').β = _
    rw [hcap_eq, hmatch hep]
  have hβ_le : (finGraphNormalized G he).β ≤ (capNum : Rat) / (capDen : Rat) := by
    change ((toSimpleGraph G).normalized he').β ≤ _
    rw [hcap_eq]
    have hscR := Rat.intCast_le_intCast.mpr hsc.2.2.2
    simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_ofNat] at hscR
    have hdR : (0 : Rat) < (capDen : Rat) := Rat.intCast_pos.mpr hd
    apply (div_le_iff_pos hep).mpr
    have hmul : (capNum : Rat) / (capDen : Rat) * (4 * (G.edgeCount : Rat)) =
        ((capNum : Rat) * (4 * (G.edgeCount : Rat))) / (capDen : Rat) := by
      simp only [Rat.div_def]; grind only
    rw [hmul]
    exact (le_div_iff_pos hdR).mpr (by grind only)
  exact ⟨hsc, hβ_eq, hβ_le⟩

private theorem stepKernel_degree_eq_fmean_aux {n : Nat} (K : StepKernel n) (u : Fin n) :
    K.degree u = fmean (K.W u) := by
  unfold StepKernel.degree fmean fsum
  congr 1
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a t ih => exact congrArg (K.W u a + ·) ih

private theorem stepKernel_mean_eq_fmean_aux {n : Nat} (K : StepKernel n) :
    K.mean = fmean K.degree := by
  unfold StepKernel.mean fmean fsum
  congr 1
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a t ih => exact congrArg (K.degree a + ·) ih

private theorem stepKernel_triangleDensity_eq_fmean_aux {n : Nat} (K : StepKernel n) :
    K.triangleDensity =
      fmean (fun u => fmean (fun v => fmean (K.triangleMassAt u v))) := by
  have hsum :
      K.triangleDensity =
        fsum (fun u => fsum (fun v => fsum (K.triangleMassAt u v))) / (n : Rat) ^ 3 := by
    have hrs : ∀ {rsFn : List (Fin n) → (Fin n → Rat) → Rat} {l g},
        (∀ g, rsFn [] g = 0) → (∀ a t g, rsFn (a :: t) g = g a + rsFn t g) →
        rsFn l g = lsum l g := by
      intro rsFn l g hnil hcons
      induction l with
      | nil => rw [hnil]; rfl
      | cons a t ih => rw [hcons, ih]; rfl
    unfold StepKernel.triangleDensity fsum
    congr 1
    apply Eq.trans
    · apply hrs
      · intro _; rfl
      · intro _ _ _; rfl
    · apply lsum_congr; intro i _
      apply Eq.trans
      · apply hrs
        · intro _; rfl
        · intro _ _ _; rfl
      · apply lsum_congr; intro j _
        apply hrs
        · intro _; rfl
        · intro _ _ _; rfl
  rw [hsum]
  simp only [fmean, Rat.div_def]
  have pull1 : ∀ u : Fin n,
      fsum (fun v => fsum (K.triangleMassAt u v) * (n : Rat)⁻¹) =
        (n : Rat)⁻¹ * fsum (fun v => fsum (K.triangleMassAt u v)) := by
    intro u
    rw [← fsum_scale]; exact fsum_congr (fun v => by grind only)
  have pull2 : fsum (fun u =>
      fsum (fun v => fsum (K.triangleMassAt u v) * (n : Rat)⁻¹) * (n : Rat)⁻¹) =
      ((n : Rat)⁻¹ * (n : Rat)⁻¹) * fsum (fun u =>
        fsum (fun v => fsum (K.triangleMassAt u v))) := by
    rw [fsum_congr (fun u => by rw [pull1 u]), ← fsum_scale]
    exact fsum_congr (fun u => by grind only)
  rw [pull2]
  have hpow : ((n : Rat) ^ 3)⁻¹ = (n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹ := by
    by_cases hz : (n : Rat) = 0
    · rw [hz, show (0 : Rat) ^ 3 = 0 by grind only, Rat.inv_zero]; grind only
    · have h3 : (n : Rat) ^ 3 ≠ 0 := by
        have h2 : (n : Rat) * (n : Rat) ≠ 0 := fun h => by
          have := congrArg ((n : Rat)⁻¹ * ·) h
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hz] at this
          grind only
        intro h
        have h' : (n : Rat) * ((n : Rat) * (n : Rat)) = 0 := by grind only
        have := congrArg ((n : Rat)⁻¹ * ·) h'
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hz] at this
        grind only
      have hmul : (n : Rat) ^ 3 * ((n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹) = 1 := by
        have h1 := Rat.mul_inv_cancel (n : Rat) hz
        have h2 : (n : Rat) ^ 3 * ((n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹) =
            ((n : Rat) * (n : Rat)⁻¹) * ((n : Rat) * (n : Rat)⁻¹) * ((n : Rat) * (n : Rat)⁻¹) := by
          grind only
        rw [h2, h1]; grind only
      have hc := congrArg (· * ((n : Rat) ^ 3)⁻¹) hmul
      have h3c := Rat.mul_inv_cancel ((n : Rat) ^ 3) h3
      have hre : (n : Rat) ^ 3 * ((n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹) * ((n : Rat) ^ 3)⁻¹ =
          ((n : Rat) ^ 3 * ((n : Rat) ^ 3)⁻¹) * ((n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹) := by
        grind only
      rw [hre, h3c] at hc
      grind only
  rw [hpow]; grind only

/-- Exact finite-`n` edge-weight scaling laws for `W = finGraphThinnedKernel G he`:
looplessness, `[0,1]` box, exact triangle preservation, exact unordered edge density `1/4`,
exact mean degree `1/2`, exact degree and triangle-degree-sum scaling, and exact
`λ^3`-scaled triangle density. -/
theorem thinned_kernel_laws {n : Nat} (G : FinGraph n) (he : n ^ 2 < 4 * G.edgeCount) :
    let W := finGraphThinnedKernel G he
    let lam := thinningFactor G
    (∀ u, W.W u u = 0) ∧
    (∀ u v, W.W u v = if G.adj u v then lam else 0) ∧
    (∀ u v w, 0 < W.triangleMassAt u v w ↔ G.Triangle u v w) ∧
    W.mean = 1 / 2 ∧
    fmean (fun u => fmean (W.W u)) / 2 = 1 / 4 ∧
    (∀ u, W.degree u = lam * ((G.deg u : Rat) / (n : Rat))) ∧
    (∀ u v w, W.degree u + W.degree v + W.degree w =
      lam * ((G.triDegSum u v w : Rat) / (n : Rat))) ∧
    W.triangleDensity = lam ^ 3 * (6 * (G.triCount : Rat) / (n : Rat) ^ 3) := by
  have he' : n ^ 2 / 4 < (toSimpleGraph G).edgeCount := by
    rw [toSimpleGraph_edgeCount]; exact (mantel_threshold_iff G).mp he
  have hlam : (toSimpleGraph G).thinning = thinningFactor G :=
    (thinningFactor_eq_simpleGraph G).symm
  have hdiag : ∀ u, (finGraphThinnedKernel G he).W u u = 0 :=
    (toSimpleGraph G).thinned_diagonal he'
  have hentry : ∀ u v, (finGraphThinnedKernel G he).W u v =
      if G.adj u v then thinningFactor G else 0 := by
    intro u v
    change (toSimpleGraph G).thinning * ((if G.adj u v then (1 : Nat) else 0 : Nat) : Rat) = _
    rw [hlam]
    cases G.adj u v <;> simp
  have hsupp : ∀ u v w, 0 < (finGraphThinnedKernel G he).triangleMassAt u v w ↔
      G.Triangle u v w := by
    intro u v w
    exact ((toSimpleGraph G).thinned_support he' u v w).trans (toSimpleGraph_triangle G u v w)
  have hmean : (finGraphThinnedKernel G he).mean = 1 / 2 :=
    (toSimpleGraph G).thinned_mean he'
  have hed : fmean (fun u => fmean ((finGraphThinnedKernel G he).W u)) / 2 = 1 / 4 := by
    have hm : fmean (fun u => fmean ((finGraphThinnedKernel G he).W u)) =
        (finGraphThinnedKernel G he).mean := by
      rw [stepKernel_mean_eq_fmean_aux]
      exact fmean_congr (fun u => (stepKernel_degree_eq_fmean_aux _ u).symm)
    rw [hm, hmean]; grind only
  have hdeg : ∀ u, (finGraphThinnedKernel G he).degree u =
      thinningFactor G * ((G.deg u : Rat) / (n : Rat)) := by
    intro u
    have h := (toSimpleGraph G).thinned_degree he' u
    rw [toSimpleGraph_deg, hlam] at h
    change ((toSimpleGraph G).equalCellKernel he').degree u = _
    rw [h, Rat.div_def, Rat.div_def]; grind only
  have htriDeg : ∀ u v w,
      (finGraphThinnedKernel G he).degree u + (finGraphThinnedKernel G he).degree v +
      (finGraphThinnedKernel G he).degree w =
      thinningFactor G * ((G.triDegSum u v w : Rat) / (n : Rat)) := by
    intro u v w
    rw [hdeg u, hdeg v, hdeg w]
    simp only [FinGraph.triDegSum, Rat.natCast_add, Rat.div_def]
    grind only
  have htdens : (finGraphThinnedKernel G he).triangleDensity =
      thinningFactor G ^ 3 * (6 * (G.triCount : Rat) / (n : Rat) ^ 3) := by
    have hpt : ∀ u v w : Fin n, (finGraphThinnedKernel G he).triangleMassAt u v w =
        thinningFactor G ^ 3 * (if G.Triangle u v w then (1 : Rat) else 0) := by
      intro u v w
      simp only [StepKernel.triangleMassAt, hentry, FinGraph.Triangle]
      rw [G.symm w u]
      cases G.adj u v <;> cases G.adj v w <;> cases G.adj u w <;> simp <;> grind only
    have hord : fsum (F := Rat) (fun u => fsum (fun v => fsum (fun w =>
        if G.Triangle u v w then (1 : Rat) else 0))) = (G.orderedTriangleCount : Rat) := by
      have castNat : ∀ (l : List (Fin n)) (g : Fin n → Nat),
          lsum (F := Rat) l (fun x => (g x : Rat)) = (((l.map g).sum : Nat) : Rat) := by
        intro l g; induction l with
        | nil => rfl
        | cons a t ih => rw [lsum, List.map_cons, List.sum_cons, Rat.natCast_add, ih]
      have castVsum : ∀ (g : Fin n → Nat),
          fsum (F := Rat) (fun x => (g x : Rat)) = (vsum g : Rat) := by
        intro g; rw [vsum_eq_sum_map]; exact castNat _ g
      have step3 : ∀ u v : Fin n,
          fsum (F := Rat) (fun w => if G.Triangle u v w then (1 : Rat) else 0) =
            (vsum (fun w => if G.Triangle u v w then 1 else 0) : Rat) := by
        intro u v
        rw [← castVsum]
        apply fsum_congr; intro w; split <;> rfl
      have step2 : ∀ u : Fin n,
          fsum (F := Rat) (fun v => fsum (fun w => if G.Triangle u v w then (1 : Rat) else 0)) =
            (vsum (fun v => vsum (fun w => if G.Triangle u v w then 1 else 0)) : Rat) := by
        intro u
        rw [fsum_congr (step3 u), castVsum]
      rw [fsum_congr step2, castVsum]; rfl
    rw [stepKernel_triangleDensity_eq_fmean_aux]
    have hre : fmean (fun u => fmean (fun v => fmean ((finGraphThinnedKernel G he).triangleMassAt u v))) =
        thinningFactor G ^ 3 *
          fmean (fun u => fmean (fun v => fmean (fun w =>
            if G.Triangle u v w then (1 : Rat) else 0))) := by
      rw [fmean_congr (fun u => fmean_congr (fun v => fmean_congr (fun w => hpt u v w)))]
      simp only [fmean_scale]
    rw [hre]
    have hmean_ord : fmean (fun u => fmean (fun v => fmean (fun w =>
        if G.Triangle u v w then (1 : Rat) else 0))) =
        6 * (G.triCount : Rat) / (n : Rat) ^ 3 := by
      have h3 : fmean (fun u => fmean (fun v => fmean (fun w =>
          if G.Triangle u v w then (1 : Rat) else 0))) =
          fsum (fun u => fsum (fun v => fsum (fun w =>
            if G.Triangle u v w then (1 : Rat) else 0))) / (n : Rat) ^ 3 := by
        simp only [fmean, Rat.div_def]
        have pull1 : ∀ u : Fin n,
            fsum (fun v => fsum (fun w => if G.Triangle u v w then (1 : Rat) else 0) * (n : Rat)⁻¹) =
              (n : Rat)⁻¹ * fsum (fun v => fsum (fun w => if G.Triangle u v w then (1 : Rat) else 0)) := by
          intro u; rw [← fsum_scale]; exact fsum_congr (fun v => by grind only)
        have pull2 : fsum (fun u =>
            fsum (fun v => fsum (fun w => if G.Triangle u v w then (1 : Rat) else 0) * (n : Rat)⁻¹) *
              (n : Rat)⁻¹) =
            ((n : Rat)⁻¹ * (n : Rat)⁻¹) * fsum (fun u => fsum (fun v =>
              fsum (fun w => if G.Triangle u v w then (1 : Rat) else 0))) := by
          rw [fsum_congr (fun u => by rw [pull1 u]), ← fsum_scale]
          exact fsum_congr (fun u => by grind only)
        rw [pull2]
        have hnp : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr (mantel_triangle_existence G he).1
        have hnz : (n : Rat) ≠ 0 := by grind only
        have hpow : ((n : Rat) ^ 3)⁻¹ = (n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹ := by
          have h3p : (0 : Rat) < (n : Rat) ^ 3 := by
            have := OrderedRing.mul_pos (OrderedRing.mul_pos hnp hnp) hnp; grind only
          have h1 := Rat.mul_inv_cancel (n : Rat) hnz
          have hmul : (n : Rat) ^ 3 * ((n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹) = 1 := by
            have h2 : (n : Rat) ^ 3 * ((n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹) =
                ((n : Rat) * (n : Rat)⁻¹) * ((n : Rat) * (n : Rat)⁻¹) * ((n : Rat) * (n : Rat)⁻¹) := by
              grind only
            rw [h2, h1]; grind only
          have hc := congrArg (· * ((n : Rat) ^ 3)⁻¹) hmul
          have h3c := Rat.mul_inv_cancel ((n : Rat) ^ 3) (by grind only)
          have hre' : (n : Rat) ^ 3 * ((n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹) * ((n : Rat) ^ 3)⁻¹ =
              ((n : Rat) ^ 3 * ((n : Rat) ^ 3)⁻¹) * ((n : Rat)⁻¹ * (n : Rat)⁻¹ * (n : Rat)⁻¹) := by
            grind only
          rw [hre', h3c] at hc; grind only
        rw [hpow]; grind only
      rw [h3, hord, G.ordered_triangle_count, Rat.natCast_mul]; rfl
    rw [hmean_ord]
  exact ⟨hdiag, hentry, hsupp, hmean, hed, hdeg, htriDeg, htdens⟩

/-- Strict cap reduction under exact `1/4`-thinning: if every triangle of `G` has
degree sum `≤ β * n`, then the thinned kernel has cap `β_W ≤ λ * β < β` (strictly
smaller than `β`!) and satisfies the explicit Bollobás–Erdős floor `1 + n / (2e) ≤ β_W`. -/
theorem thinned_cap_strict_reduction {n : Nat} (G : FinGraph n)
    (he : n ^ 2 < 4 * G.edgeCount) {β : Rat}
    (hcap : (G.maxTriDegSum : Rat) ≤ β * (n : Rat)) :
    let cand := finGraphNormalized G he
    let lam := thinningFactor G
    1 + (n : Rat) / (2 * (G.edgeCount : Rat)) ≤ cand.β ∧
    cand.β ≤ lam * β ∧
    cand.β < β ∧
    ∀ u v w : Fin n, G.Triangle u v w →
      cand.K.degree u + cand.K.degree v + cand.K.degree w < β := by
  have he' : n ^ 2 / 4 < (toSimpleGraph G).edgeCount := by
    rw [toSimpleGraph_edgeCount]; exact (mantel_threshold_iff G).mp he
  obtain ⟨hn, hepos, _, _, _, _, _, _, _⟩ := mantel_triangle_existence G he
  have hnp : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have hep : (0 : Rat) < (G.edgeCount : Rat) := Rat.natCast_pos.mpr hepos
  obtain ⟨hlam_pos, hlam_lt1, _, hlam_match⟩ := thinning_bounds G he
  have hcand_β : (finGraphNormalized G he).β =
      (n : Rat) * (G.maxTriDegSum : Rat) / (4 * (G.edgeCount : Rat)) := by
    have h := (toSimpleGraph G).normalized_cap he'
    rw [toSimpleGraph_maxTriDegSum, toSimpleGraph_edgeCount] at h
    exact h
  have hbe := (bollobas_erdos_degree_sum_base G he).2.2.1
  obtain ⟨u₀, v₀, w₀, hT₀, _, _, _, htri_ge⟩ := hbe
  have hmax_ge : 4 * G.edgeCount + 2 * n ≤ n * G.maxTriDegSum := by
    have hle := (G.maxTriDegSum_le_iff G.maxTriDegSum).mp (Nat.le_refl _) u₀ v₀ w₀ hT₀
    exact Nat.le_trans htri_ge (Nat.mul_le_mul_left n hle)
  have hfloor : 1 + (n : Rat) / (2 * (G.edgeCount : Rat)) ≤ (finGraphNormalized G he).β := by
    rw [hcand_β]
    have hR := Rat.natCast_le_natCast.mpr hmax_ge
    simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hR
    have h4ep : (0 : Rat) < 4 * (G.edgeCount : Rat) := by grind only
    have hdiv := Rat.div_mul_cancel (a := (n : Rat)) (b := 2 * (G.edgeCount : Rat)) (by grind only)
    apply (le_div_iff_pos h4ep).mpr
    have : (1 + (n : Rat) / (2 * (G.edgeCount : Rat))) * (4 * (G.edgeCount : Rat)) =
        4 * (G.edgeCount : Rat) + 2 * ((n : Rat) / (2 * (G.edgeCount : Rat)) *
          (2 * (G.edgeCount : Rat))) := by grind only
    rw [this, hdiv]; exact hR
  have hβ_pos : 0 < β := by
    have hmax_pos : (0 : Rat) < (G.maxTriDegSum : Rat) := by
      have := (bollobas_erdos_degree_sum_base G he).2.2.2
      exact Rat.natCast_pos.mpr (by omega)
    have : 0 < β * (n : Rat) := Std.lt_of_lt_of_le hmax_pos hcap
    apply Classical.byContradiction
    intro hle
    have := OrderedRing.mul_le_mul_of_nonneg_right (show β ≤ 0 by grind only) (Std.le_of_lt hnp)
    grind only
  have hβ_le : (finGraphNormalized G he).β ≤ thinningFactor G * β := by
    rw [hcand_β, hlam_match (by grind only)]
    have hdiv : (G.maxTriDegSum : Rat) / (n : Rat) ≤ β := (div_le_iff_pos hnp).mpr hcap
    exact OrderedRing.mul_le_mul_of_nonneg_left hdiv (Std.le_of_lt hlam_pos)
  have hβ_lt : (finGraphNormalized G he).β < β := by
    have := OrderedRing.mul_lt_mul_of_pos_right hlam_lt1 hβ_pos
    grind only
  refine ⟨hfloor, hβ_le, hβ_lt, ?_⟩
  intro u v w hT
  have hsupp : 0 < (finGraphNormalized G he).K.triangleMassAt u v w :=
    ((thinned_kernel_laws G he).2.2.1 u v w).mpr hT
  have hle := (finGraphNormalized G he).cap u v w hsupp
  exact Std.lt_of_le_of_lt hle hβ_lt

end MantelAndThinning

/-! ## Section 2: Finite-`n` Attainment Floor and Variance–Triangle Inequality (`3126` §2) -/

section AttainmentFloor

theorem stepKernel_degree_eq_fmean {n : Nat} (K : StepKernel n) (u : Fin n) :
    K.degree u = fmean (K.W u) := stepKernel_degree_eq_fmean_aux K u

theorem stepKernel_mean_eq_fmean {n : Nat} (K : StepKernel n) :
    K.mean = fmean K.degree := stepKernel_mean_eq_fmean_aux K

theorem stepKernel_triangleDensity_eq_fmean {n : Nat} (K : StepKernel n) :
    K.triangleDensity =
      fmean (fun u => fmean (fun v => fmean (K.triangleMassAt u v))) :=
  stepKernel_triangleDensity_eq_fmean_aux K

/-- Exact finite-`n` Goodman / variance–triangle inequality (`3126` §2):
for ANY `StepKernel n` with `mean = 1/2`, `2 * Var(d) ≤ T(K)`. -/
theorem stepKernel_triangle_ge_two_var {n : Nat} (hn : 0 < n) (K : StepKernel n)
    (hmean : K.mean = 1 / 2) :
    2 * fmean (fun u => (K.degree u - 1 / 2) * (K.degree u - 1 / 2)) ≤ K.triangleDensity := by
  rw [stepKernel_triangleDensity_eq_fmean]
  have hpt : ∀ u v w : Fin n,
      K.W u v * (K.W u w + K.W v w - 1) ≤ K.triangleMassAt u v w := by
    intro u v w
    have huv := K.box u v
    have huw := K.box u w
    have hvw := K.box v w
    have h0 : 0 ≤ (1 - K.W u w) * (1 - K.W v w) :=
      OrderedRing.mul_nonneg (by grind only) (by grind only)
    have h1 : K.W u w + K.W v w - 1 ≤ K.W u w * K.W v w := by grind only
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 huv.1
    simp only [StepKernel.triangleMassAt, K.symm w u]
    grind only
  have havg : fmean (fun u => fmean (fun v => fmean (fun w => K.W u v * (K.W u w + K.W v w - 1)))) ≤
      fmean (fun u => fmean (fun v => fmean (K.triangleMassAt u v))) :=
    fmean_mono hn (fun u => fmean_mono hn (fun v => fmean_mono hn (hpt u v)))
  have hinner : ∀ u v : Fin n,
      fmean (fun w => K.W u v * (K.W u w + K.W v w - 1)) =
        K.W u v * (K.degree u + K.degree v - 1) := by
    intro u v
    rw [fmean_scale, fmean_sub, fmean_add, fmean_const hn,
        ← stepKernel_degree_eq_fmean K u, ← stepKernel_degree_eq_fmean K v]
  have hmid : fmean (fun u => fmean (fun v => K.W u v * (K.degree u + K.degree v - 1))) =
      2 * fmean (fun u => K.degree u * K.degree u) - 1 / 2 := by
    have hsplit : ∀ u : Fin n,
        fmean (fun v => K.W u v * (K.degree u + K.degree v - 1)) =
          (K.degree u - 1) * fmean (K.W u) + fmean (fun v => K.W u v * K.degree v) := by
      intro u
      rw [← fmean_scale, ← fmean_add]
      exact fmean_congr (fun v => by grind only)
    rw [fmean_congr hsplit, fmean_add,
        fmean_congr (fun u => by rw [← stepKernel_degree_eq_fmean K u])]
    have hswap : fmean (fun u => fmean (fun v => K.W u v * K.degree v)) =
        fmean (fun v => K.degree v * K.degree v) := by
      rw [fmean_swap]
      apply fmean_congr; intro v
      rw [fmean_congr (fun u => by rw [K.symm u v]),
          fmean_congr (fun u => by grind only : ∀ u, K.W v u * K.degree v = K.degree v * K.W v u),
          fmean_scale, ← stepKernel_degree_eq_fmean K v]
    rw [hswap]
    have hm : fmean K.degree = 1 / 2 := by rw [← stepKernel_mean_eq_fmean, hmean]
    have hsub : fmean (fun u => (K.degree u - 1) * K.degree u) =
        fmean (fun u => K.degree u * K.degree u) - fmean K.degree := by
      rw [← fmean_sub]; exact fmean_congr (fun u => by grind only)
    rw [hsub, hm]; grind only
  have hvar : fmean (fun u => (K.degree u - 1 / 2) * (K.degree u - 1 / 2)) =
      fmean (fun u => K.degree u * K.degree u) - 1 / 4 := by
    have hm : fmean K.degree = 1 / 2 := by rw [← stepKernel_mean_eq_fmean, hmean]
    have hv := fmean_var_identity hn K.degree
    rw [hm] at hv
    grind only
  rw [fmean_congr (fun u => fmean_congr (hinner u)), hmid] at havg
  rw [hvar]; grind only

/-- Weighted Mantel inequality on any triangle-free subset `H ⊆ Fin n` of a `StepKernel n`:
the internal ordered edge density `E_HH` satisfies `2 * E_HH ≤ m_H^2` (unordered `≤ m_H^2 / 4`). -/
theorem stepKernel_weighted_mantel {n : Nat} (hn : 0 < n) (K : StepKernel n)
    (H : Fin n → Bool)
    (htf : ∀ u v w : Fin n, H u = true → H v = true → H w = true → K.triangleMassAt u v w = 0) :
    let ind : Fin n → Rat := fun u => if H u then 1 else 0
    let mH := fmean ind
    let EHH := fmean (fun u => ind u * fmean (fun v => ind v * K.W u v))
    2 * EHH ≤ mH * mH := by
  intro ind mH EHH
  let dH : Fin n → Rat := fun u => fmean (fun v => ind v * K.W u v)
  have hind_nn : ∀ u, 0 ≤ ind u := fun u => by dsimp [ind]; cases H u <;> decide
  have hdH_nn : ∀ u, 0 ≤ dH u := fun u =>
    fmean_nonneg hn (fun v => OrderedRing.mul_nonneg (hind_nn v) (K.box u v).1)
  have hmH_nn : 0 ≤ mH := fmean_nonneg hn hind_nn
  have hEHH_nn : 0 ≤ EHH := fmean_nonneg hn (fun u => OrderedRing.mul_nonneg (hind_nn u) (hdH_nn u))
  -- Step 1: on every occupied internal pair `(u, v)` in `H`, `dH u + dH v ≤ mH`.
  have hpair : ∀ u v : Fin n, H u = true → H v = true → 0 < K.W u v → dH u + dH v ≤ mH := by
    intro u v hu hv hpos
    dsimp [dH, mH]
    rw [← fmean_add]
    apply fmean_mono hn; intro w
    cases hw : H w with
    | false => simp [ind, hw]; grind only
    | true =>
      have ht0 := htf u v w hu hv hw
      simp only [StepKernel.triangleMassAt] at ht0
      have hprod0 : K.W v w * K.W w u = 0 := by
        have := congrArg ((K.W u v)⁻¹ * ·) ht0
        rw [← Semiring.mul_assoc, ← Semiring.mul_assoc,
            Field.inv_mul_cancel (by grind only : K.W u v ≠ 0)] at this
        grind only
      have hzero : K.W v w = 0 ∨ K.W w u = 0 := by
        by_cases h1 : K.W v w = 0
        · exact .inl h1
        · have := congrArg ((K.W v w)⁻¹ * ·) hprod0
          rw [← Semiring.mul_assoc, Field.inv_mul_cancel h1] at this
          exact .inr (by grind only)
      have bu := K.box u w
      have bv := K.box v w
      rw [K.symm w u] at hzero
      simp only [ind, hw, ite_true]
      rcases hzero with h1 | h2 <;> grind only
  -- Step 2: integrate `ind u * ind v * W u v * (dH u + dH v) ≤ ind u * ind v * W u v * mH`.
  have hint : 2 * fmean (fun u => ind u * (dH u * dH u)) ≤ mH * EHH := by
    have hle : fmean (fun u => fmean (fun v =>
        ind u * ind v * K.W u v * (dH u + dH v))) ≤
        fmean (fun u => fmean (fun v => ind u * ind v * K.W u v * mH)) := by
      apply fmean_mono hn; intro u
      apply fmean_mono hn; intro v
      cases hu : H u with
      | false => simp [ind, hu]
      | true =>
        cases hv : H v with
        | false => simp [ind, hv]
        | true =>
          have bw := K.box u v
          by_cases hpos : 0 < K.W u v
          · have hp := hpair u v hu hv hpos
            have := OrderedRing.mul_le_mul_of_nonneg_left hp bw.1
            simp only [ind, hu, hv, ite_true]; grind only
          · have hw0 : K.W u v = 0 := by grind only
            simp [hw0]
    have hlhs : fmean (fun u => fmean (fun v =>
        ind u * ind v * K.W u v * (dH u + dH v))) =
        2 * fmean (fun u => ind u * (dH u * dH u)) := by
      have hsplit : ∀ u : Fin n,
          fmean (fun v => ind u * ind v * K.W u v * (dH u + dH v)) =
            (ind u * dH u) * fmean (fun v => ind v * K.W u v) +
            fmean (fun v => ind v * dH v * (ind u * K.W u v)) := by
        intro u
        rw [← fmean_scale, ← fmean_add]
        exact fmean_congr (fun v => by grind only)
      rw [fmean_congr hsplit, fmean_add]
      have hfirst : fmean (fun u => (ind u * dH u) * fmean (fun v => ind v * K.W u v)) =
          fmean (fun u => ind u * (dH u * dH u)) :=
        fmean_congr (fun u => by dsimp [dH]; grind only)
      have hsecond : fmean (fun u => fmean (fun v => ind v * dH v * (ind u * K.W u v))) =
          fmean (fun v => ind v * (dH v * dH v)) := by
        rw [fmean_swap]
        apply fmean_congr; intro v
        rw [fmean_scale]
        have hsym : fmean (fun u => ind u * K.W u v) = dH v :=
          fmean_congr (fun u => by rw [K.symm u v])
        rw [hsym]; grind only
      rw [hfirst, hsecond]; grind only
    have hrhs : fmean (fun u => fmean (fun v => ind u * ind v * K.W u v * mH)) = mH * EHH := by
      dsimp [EHH]
      rw [← fmean_scale]
      apply fmean_congr; intro u
      rw [← fmean_scale]
      have : fmean (fun v => ind u * ind v * K.W u v * mH) =
          fmean (fun v => mH * (ind u * (ind v * K.W u v))) :=
        fmean_congr (fun v => by grind only)
      rw [this, fmean_scale]
    rw [hlhs, hrhs] at hle; exact hle
  -- Step 3: weighted Cauchy–Schwarz `EHH^2 ≤ mH * fmean (ind * dH^2)`.
  have hcs : EHH * EHH ≤ mH * fmean (fun u => ind u * (dH u * dH u)) := by
    by_cases hm0 : mH = 0
    · have hind0 : ∀ u, ind u = 0 := (fmean_eq_zero_iff hn hind_nn).mp hm0
      have hE0 : EHH = 0 := by
        dsimp [EHH]
        rw [fmean_congr (fun u => by rw [hind0 u]; grind only : ∀ u, ind u * fmean (fun v => ind v * K.W u v) = 0),
            fmean_const hn]
      rw [hm0, hE0]; grind only
    · have hmp : 0 < mH := by grind only
      let μ := EHH / mH
      have hμ : μ * mH = EHH := div_mul_cancel_pos hmp
      have hnn : 0 ≤ fmean (fun u => ind u * ((dH u - μ) * (dH u - μ))) :=
        fmean_nonneg hn (fun u => OrderedRing.mul_nonneg (hind_nn u) (by
          have : 0 ≤ (dH u - μ) ^ 2 := OrderedRing.sq_nonneg; grind only))
      have hexp : fmean (fun u => ind u * ((dH u - μ) * (dH u - μ))) =
          fmean (fun u => ind u * (dH u * dH u)) - 2 * μ * EHH + (μ * μ) * mH := by
        have hpt : ∀ u, ind u * ((dH u - μ) * (dH u - μ)) =
            ind u * (dH u * dH u) - (2 * μ) * (ind u * dH u) + (μ * μ) * ind u :=
          fun u => by grind only
        rw [fmean_congr hpt, fmean_add, fmean_sub, fmean_scale, fmean_scale]
      rw [hexp] at hnn
      have hmul := OrderedRing.mul_le_mul_of_nonneg_left hnn (Std.le_of_lt hmp)
      have hnorm : mH * (fmean (fun u => ind u * (dH u * dH u)) - 2 * μ * EHH + (μ * μ) * mH) =
          mH * fmean (fun u => ind u * (dH u * dH u)) - EHH * EHH := by
        have h1 : mH * (2 * μ * EHH) = 2 * (μ * mH) * EHH := by grind only
        have h2 : mH * ((μ * μ) * mH) = (μ * mH) * (μ * mH) := by grind only
        grind only
      grind only
  -- Step 4: combine `2 * EHH^2 ≤ 2 * mH * fmean(ind * dH^2) ≤ mH^2 * EHH`.
  by_cases hE0 : EHH = 0
  · rw [hE0]; have : 0 ≤ mH * mH := OrderedRing.mul_nonneg hmH_nn hmH_nn; grind only
  · have hEp : 0 < EHH := by grind only
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hint hmH_nn
    have h2 : 2 * (EHH * EHH) ≤ (mH * mH) * EHH := by grind only
    apply Classical.byContradiction
    intro hbad
    have h3 := OrderedRing.mul_lt_mul_of_pos_right (show mH * mH < 2 * EHH by grind only) hEp
    grind only

/-- Exact finite-`n` attainment floor (`3126` §2), holding uniformly in `n`:
for ANY `NormalizedCandidate` with `β < 3/2` and `δ₀ = (3/2 - β) / 3`:
1. `K` is triangle-free on `H = {u | d(u) > 1/2 - δ₀}`,
2. `m_L ≥ 4 * δ₀` (low-degree mass floor),
3. `T(K) ≥ 8 * δ₀^3` (uniform positive triangle-density floor, independent of `n`!),
4. degree is nonconstant, and
5. `1 < β` (without any lower-bound hypothesis). -/
theorem stepKernel_attainment_floor (cand : NormalizedCandidate) (hβ : cand.β < 3 / 2) :
    let δ₀ := (3 / 2 - cand.β) / 3
    let L : Fin cand.n → Bool := fun u => decide (cand.K.degree u ≤ 1 / 2 - δ₀)
    let mL := fmean (fun u => if L u then (1 : Rat) else 0)
    0 < δ₀ ∧
    (∀ u v w : Fin cand.n, L u = false → L v = false → L w = false →
      cand.K.triangleMassAt u v w = 0) ∧
    4 * δ₀ ≤ mL ∧
    8 * δ₀ ^ 3 ≤ cand.K.triangleDensity ∧
    (∃ u v : Fin cand.n, cand.K.degree u ≠ cand.K.degree v) ∧
    1 < cand.β := by
  intro δ₀ L mL
  have hn := cand.pos
  have hδ : 0 < δ₀ := by dsimp [δ₀]; grind only
  have htf : ∀ u v w : Fin cand.n, L u = false → L v = false → L w = false →
      cand.K.triangleMassAt u v w = 0 := by
    intro u v w hu hv hw
    have hu' : 1 / 2 - δ₀ < cand.K.degree u := by
      have : ¬ cand.K.degree u ≤ 1 / 2 - δ₀ := by simpa [L] using hu
      grind only
    have hv' : 1 / 2 - δ₀ < cand.K.degree v := by
      have : ¬ cand.K.degree v ≤ 1 / 2 - δ₀ := by simpa [L] using hv
      grind only
    have hw' : 1 / 2 - δ₀ < cand.K.degree w := by
      have : ¬ cand.K.degree w ≤ 1 / 2 - δ₀ := by simpa [L] using hw
      grind only
    have hnn : 0 ≤ cand.K.triangleMassAt u v w :=
      OrderedRing.mul_nonneg
        (OrderedRing.mul_nonneg (cand.K.box u v).1 (cand.K.box v w).1) (cand.K.box w u).1
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < cand.K.triangleMassAt u v w := by grind only
    have hcap := cand.cap u v w hpos
    dsimp [δ₀] at hu' hv' hw'; grind only
  -- Split `1/2 = mean(d) = E_HH + E_HL + E_LH + E_LL ≤ (1 - mL)^2 / 2 + 2 * mL * (1/2 - δ₀)`!
  -- Wait: even simpler! `E_HL + E_LL = fmean_{u ∈ L} d(u) ≤ mL * (1/2 - δ₀)`, and by symmetry
  -- `E_LH = E_HL ≤ fmean_{u ∈ L} d(u) ≤ mL * (1/2 - δ₀)`!
  -- So `1/2 = E_HH + E_HL + E_LH + E_LL ≤ (1 - mL)^2 / 2 + 2 * mL * (1/2 - δ₀)`!
  -- Wait: `E_LH + E_LL = E_L`, and `E_HL ≤ E_L`, so `E_HL + E_LH + E_LL ≤ 2 * E_L ≤ 2 * mL * (1/2 - δ₀)`!
  -- Check algebra: `1/2 ≤ (1 - mL)^2 / 2 + mL * (1 - 2*δ₀) = 1/2 - mL + mL^2/2 + mL - 2*δ₀*mL = 1/2 + mL*(mL/2 - 2*δ₀)`!
  -- Rearranging: `0 ≤ mL * (mL / 2 - 2 * δ₀)`! Since `0 < mL`, `4 * δ₀ ≤ mL`!!
  let H : Fin cand.n → Bool := fun u => !(L u)
  let indL : Fin cand.n → Rat := fun u => if L u then 1 else 0
  let indH : Fin cand.n → Rat := fun u => if H u then 1 else 0
  have hpart : ∀ u, indH u + indL u = 1 := fun u => by
    dsimp [indH, indL, H]
    rcases Bool.eq_false_or_eq_true (L u) with hu | hu <;> simp [hu] <;> grind only
  have hmH_eq : fmean indH = 1 - mL := by
    have h := fmean_congr hpart
    rw [fmean_add, fmean_const hn] at h
    dsimp [mL, indL] at *; grind only
  have htfH : ∀ u v w : Fin cand.n, H u = true → H v = true → H w = true →
      cand.K.triangleMassAt u v w = 0 := by
    intro u v w hu hv hw
    apply htf u v w <;> (dsimp [H] at *; simp_all)
  have hmantel := stepKernel_weighted_mantel hn cand.K H htfH
  let EHH := fmean (fun u => indH u * fmean (fun v => indH v * cand.K.W u v))
  have hEHH : 2 * EHH ≤ (1 - mL) * (1 - mL) := by
    dsimp only at hmantel
    rw [hmH_eq] at hmantel
    exact hmantel
  have hL_deg : fmean (fun u => indL u * cand.K.degree u) ≤ mL * (1 / 2 - δ₀) := by
    have hpt : ∀ u, indL u * cand.K.degree u ≤ indL u * (1 / 2 - δ₀) := by
      intro u
      cases hu : L u with
      | false => simp [indL, hu]
      | true =>
        have hle : cand.K.degree u ≤ 1 / 2 - δ₀ := by simpa [L] using hu
        simp [indL, hu, hle]
    have h := fmean_mono hn hpt
    have hrhs : fmean (fun u => indL u * (1 / 2 - δ₀)) = mL * (1 / 2 - δ₀) := by
      rw [fmean_congr (fun u => by grind only : ∀ u, indL u * (1 / 2 - δ₀) = (1 / 2 - δ₀) * indL u),
          fmean_scale]
      dsimp [mL, indL]; grind only
    rw [hrhs] at h; exact h
  have hsplit : (1 / 2 : Rat) ≤ EHH + 2 * fmean (fun u => indL u * cand.K.degree u) := by
    have hm1 : fmean cand.K.degree = 1 / 2 := by
      rw [← stepKernel_mean_eq_fmean, cand.normalized]
    have hpt : ∀ u v : Fin cand.n,
        cand.K.W u v ≤ indH u * (indH v * cand.K.W u v) +
          indL u * cand.K.W u v + indL v * cand.K.W u v := by
      intro u v
      have bw := (cand.K.box u v).1
      dsimp [indH, indL, H]
      rcases Bool.eq_false_or_eq_true (L u) with hu | hu <;>
        rcases Bool.eq_false_or_eq_true (L v) with hv | hv <;> simp [hu, hv] <;> grind only
    have havg : fmean (fun u => fmean (cand.K.W u)) ≤
        fmean (fun u => fmean (fun v => indH u * (indH v * cand.K.W u v) +
          indL u * cand.K.W u v + indL v * cand.K.W u v)) :=
      fmean_mono hn (fun u => fmean_mono hn (hpt u))
    have hlhs : fmean (fun u => fmean (cand.K.W u)) = 1 / 2 := by
      rw [fmean_congr (fun u => (stepKernel_degree_eq_fmean cand.K u).symm), hm1]
    have hrhs : fmean (fun u => fmean (fun v => indH u * (indH v * cand.K.W u v) +
          indL u * cand.K.W u v + indL v * cand.K.W u v)) =
        EHH + 2 * fmean (fun u => indL u * cand.K.degree u) := by
      simp only [fmean_add, fmean_scale]
      have hterm1 : fmean (fun u => indH u * fmean (fun v => indH v * cand.K.W u v)) = EHH := rfl
      have hterm2 : fmean (fun u => indL u * fmean (cand.K.W u)) =
          fmean (fun u => indL u * cand.K.degree u) :=
        fmean_congr (fun u => by rw [stepKernel_degree_eq_fmean])
      have hterm3 : fmean (fun u => fmean (fun v => indL v * cand.K.W u v)) =
          fmean (fun v => indL v * cand.K.degree v) := by
        rw [fmean_swap]
        apply fmean_congr; intro v
        rw [fmean_scale, fmean_congr (fun u => cand.K.symm u v), ← stepKernel_degree_eq_fmean]
      rw [hterm1, hterm2, hterm3]; grind only
    rw [hlhs, hrhs] at havg; exact havg
  -- `0 < mL`: since `0 < K.triangleDensity`, some triangle exists, and it cannot lie inside `H`.
  have hmL_pos : 0 < mL := by
    obtain ⟨u, v, w, hpos⟩ := (cand.K.triangle_density_pos_iff hn).mp cand.positiveTriangleMass
    have hnn : ∀ x : Fin cand.n, 0 ≤ indL x := fun x => by dsimp [indL]; cases h : L x <;> decide
    apply (fmean_pos_iff hn hnn).mpr
    by_cases hu : L u = true
    · exact ⟨u, by simp [indL, hu]; decide⟩
    by_cases hv : L v = true
    · exact ⟨v, by simp [indL, hv]; decide⟩
    by_cases hw : L w = true
    · exact ⟨w, by simp [indL, hw]; decide⟩
    have h0 := htf u v w (Bool.eq_false_iff.mpr hu) (Bool.eq_false_iff.mpr hv)
      (Bool.eq_false_iff.mpr hw)
    grind only
  have hmL_ge : 4 * δ₀ ≤ mL := by
    have hquad : 0 ≤ mL * (mL - 4 * δ₀) := by grind only
    apply Classical.byContradiction
    intro hlt
    have := OrderedRing.mul_lt_mul_of_pos_left (show mL - 4 * δ₀ < 0 by grind only) hmL_pos
    grind only
  -- Variance floor: `T ≥ 2 * Var(d) ≥ 2 * fmean(indL * δ₀^2) = 2 * mL * δ₀^2 ≥ 8 * δ₀^3`.
  have hvar_ge : mL * (δ₀ * δ₀) ≤
      fmean (fun u => (cand.K.degree u - 1 / 2) * (cand.K.degree u - 1 / 2)) := by
    have hpt : ∀ u : Fin cand.n,
        (δ₀ * δ₀) * indL u ≤ (cand.K.degree u - 1 / 2) * (cand.K.degree u - 1 / 2) := by
      intro u
      cases hu : L u with
      | false =>
        simp [indL, hu]
        have : 0 ≤ (cand.K.degree u - 1 / 2) ^ 2 := OrderedRing.sq_nonneg
        grind only
      | true =>
        have hle : cand.K.degree u ≤ 1 / 2 - δ₀ := by simpa [L] using hu
        have hdiff : δ₀ ≤ 1 / 2 - cand.K.degree u := by grind only
        have hsq := OrderedRing.mul_le_mul_of_nonneg_left hdiff (Std.le_of_lt hδ)
        have hsq2 := OrderedRing.mul_le_mul_of_nonneg_right hdiff (by grind only : 0 ≤ 1 / 2 - cand.K.degree u)
        simp only [indL, hu, ite_true]; grind only
    have h := fmean_mono hn hpt
    rw [fmean_scale] at h
    dsimp [mL, indL] at *; grind only
  have htri_ge : 8 * δ₀ ^ 3 ≤ cand.K.triangleDensity := by
    have hgood := stepKernel_triangle_ge_two_var hn cand.K cand.normalized
    have hstep := OrderedRing.mul_le_mul_of_nonneg_right hmL_ge
      (OrderedRing.mul_nonneg (Std.le_of_lt hδ) (Std.le_of_lt hδ))
    grind only
  have hnonconst : ∃ u v : Fin cand.n, cand.K.degree u ≠ cand.K.degree v := by
    apply Classical.byContradiction
    intro hall
    have hconst : ∀ u v : Fin cand.n, cand.K.degree u = cand.K.degree v := by
      intro u v
      apply Classical.byContradiction
      intro hne; exact hall ⟨u, v, hne⟩
    have h0 : cand.K.degree ⟨0, hn⟩ = 1 / 2 := by
      have hm : fmean cand.K.degree = 1 / 2 := by
        rw [← stepKernel_mean_eq_fmean, cand.normalized]
      rw [fmean_congr (fun u => hconst u ⟨0, hn⟩), fmean_const hn] at hm
      exact hm
    have hv0 : fmean (fun u => (cand.K.degree u - 1 / 2) * (cand.K.degree u - 1 / 2)) = 0 := by
      have hz : ∀ u : Fin cand.n, (cand.K.degree u - 1 / 2) * (cand.K.degree u - 1 / 2) = 0 := by
        intro u; rw [hconst u ⟨0, hn⟩, h0]; grind only
      rw [fmean_congr hz, fmean_const hn]
    have hpos : 0 < mL * (δ₀ * δ₀) :=
      OrderedRing.mul_pos hmL_pos (OrderedRing.mul_pos hδ hδ)
    grind only
  -- `1 < cand.β`: since `2 * Var(d) > 0`, `fmean_{u,v} W u v * (d u + d v - 1) = 2 * Var(d) > 0`,
  -- so some pair `(u, v)` has `W u v > 0` and `d u + d v > 1`; then `fmean_w W u w * W v w ≥ d u + d v - 1 > 0`,
  -- giving `w` with `W u v * W v w * W w u > 0` and `1 < d u + d v + d w ≤ β`!
  have hβ_gt1 : 1 < cand.β := by
    have hvar_pos : 0 < fmean (fun u => (cand.K.degree u - 1 / 2) * (cand.K.degree u - 1 / 2)) :=
      Std.lt_of_lt_of_le (OrderedRing.mul_pos hmL_pos (OrderedRing.mul_pos hδ hδ)) hvar_ge
    have hpair_avg : fmean (fun u => fmean (fun v =>
        cand.K.W u v * (cand.K.degree u + cand.K.degree v - 1))) =
        2 * fmean (fun u => (cand.K.degree u - 1 / 2) * (cand.K.degree u - 1 / 2)) := by
      have hsplit : ∀ u : Fin cand.n,
          fmean (fun v => cand.K.W u v * (cand.K.degree u + cand.K.degree v - 1)) =
            (cand.K.degree u - 1) * fmean (cand.K.W u) +
            fmean (fun v => cand.K.W u v * cand.K.degree v) := by
        intro u
        rw [← fmean_scale, ← fmean_add]
        exact fmean_congr (fun v => by grind only)
      rw [fmean_congr hsplit, fmean_add,
          fmean_congr (fun u => by rw [← stepKernel_degree_eq_fmean cand.K u])]
      have hswap : fmean (fun u => fmean (fun v => cand.K.W u v * cand.K.degree v)) =
          fmean (fun v => cand.K.degree v * cand.K.degree v) := by
        rw [fmean_swap]
        apply fmean_congr; intro v
        rw [fmean_congr (fun u => by rw [cand.K.symm u v]),
            fmean_congr (fun u => by grind only : ∀ u, cand.K.W v u * cand.K.degree v =
              cand.K.degree v * cand.K.W v u),
            fmean_scale, ← stepKernel_degree_eq_fmean cand.K v]
      rw [hswap]
      have hm : fmean cand.K.degree = 1 / 2 := by
        rw [← stepKernel_mean_eq_fmean, cand.normalized]
      have hsub : fmean (fun u => (cand.K.degree u - 1) * cand.K.degree u) =
          fmean (fun u => cand.K.degree u * cand.K.degree u) - fmean cand.K.degree := by
        rw [← fmean_sub]; exact fmean_congr (fun u => by grind only)
      have hv := fmean_var_identity hn cand.K.degree
      rw [hm] at hsub hv
      grind only
    have hex_pair : ∃ u v : Fin cand.n, 0 < cand.K.W u v ∧ 1 < cand.K.degree u + cand.K.degree v := by
      apply Classical.byContradiction
      intro hno
      have hle : ∀ u v : Fin cand.n,
          cand.K.W u v * (cand.K.degree u + cand.K.degree v - 1) ≤ 0 := by
        intro u v
        have bw := cand.K.box u v
        by_cases hpos : 0 < cand.K.W u v
        · have hle1 : cand.K.degree u + cand.K.degree v ≤ 1 := by
            apply Classical.byContradiction
            intro hgt; exact hno ⟨u, v, hpos, by grind only⟩
          have := OrderedRing.mul_le_mul_of_nonneg_left (show cand.K.degree u + cand.K.degree v - 1 ≤ 0 by grind only) bw.1
          grind only
        · have hw0 : cand.K.W u v = 0 := by grind only
          rw [hw0]; grind only
      have havg_le := fmean_mono hn (fun u => fmean_mono hn (hle u))
      rw [fmean_congr (fun _ => fmean_const hn 0), fmean_const hn] at havg_le
      grind only
    obtain ⟨u, v, huv_pos, hsum_gt1⟩ := hex_pair
    have hcn : cand.K.degree u + cand.K.degree v - 1 ≤
        fmean (fun w => cand.K.W u w * cand.K.W v w) := by
      have hpt : ∀ w, cand.K.W u w + cand.K.W v w - 1 ≤ cand.K.W u w * cand.K.W v w := by
        intro w
        have bu := cand.K.box u w; have bv := cand.K.box v w
        have : 0 ≤ (1 - cand.K.W u w) * (1 - cand.K.W v w) :=
          OrderedRing.mul_nonneg (by grind only) (by grind only)
        grind only
      have h := fmean_mono hn hpt
      rw [fmean_sub, fmean_add, fmean_const hn,
          ← stepKernel_degree_eq_fmean cand.K u, ← stepKernel_degree_eq_fmean cand.K v] at h
      exact h
    have hcn_pos : 0 < fmean (fun w => cand.K.W u w * cand.K.W v w) := by grind only
    have hnn_w : ∀ w, 0 ≤ cand.K.W u w * cand.K.W v w := fun w =>
      OrderedRing.mul_nonneg (cand.K.box u w).1 (cand.K.box v w).1
    obtain ⟨w, hw_pos⟩ := (fmean_pos_iff hn hnn_w).mp hcn_pos
    have ht_pos : 0 < cand.K.triangleMassAt u v w := by
      simp only [StepKernel.triangleMassAt, cand.K.symm w u]
      have : cand.K.W u v * cand.K.W v w * cand.K.W u w =
          cand.K.W u v * (cand.K.W u w * cand.K.W v w) := by grind only
      rw [this]; exact OrderedRing.mul_pos huv_pos hw_pos
    have hcap := cand.cap u v w ht_pos
    have hdw_nn : 0 ≤ cand.K.degree w := by
      rw [stepKernel_degree_eq_fmean]; exact fmean_nonneg hn (fun x => (cand.K.box w x).1)
    grind only
  exact ⟨hδ, htf, hmL_ge, htri_ge, hnonconst, hβ_gt1⟩

/-- Direct finite-`n` attainment floor applied to any literal `FinGraph n` with
`4 * e(G) > n^2` and `maxTriDegSum ≤ β * n` (`β < 3/2`). -/
theorem finGraph_attainment_floor {n : Nat} (G : FinGraph n)
    (he : n ^ 2 < 4 * G.edgeCount) {β : Rat}
    (hcap : (G.maxTriDegSum : Rat) ≤ β * (n : Rat)) (hβ : β < 3 / 2) :
    let cand := finGraphNormalized G he
    let δ₀ := (3 / 2 - cand.β) / 3
    let L : Fin cand.n → Bool := fun u => decide (cand.K.degree u ≤ 1 / 2 - δ₀)
    0 < δ₀ ∧
    4 * δ₀ ≤ fmean (fun u => if L u then (1 : Rat) else 0) ∧
    8 * δ₀ ^ 3 ≤ cand.K.triangleDensity ∧
    1 < cand.β := by
  have hlt := (thinned_cap_strict_reduction G he hcap).2.2.1
  have h := stepKernel_attainment_floor (finGraphNormalized G he) (Std.lt_trans hlt hβ)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end AttainmentFloor

/-! ## Section 3: Finite-`n` `MasterGlue.Mean`, Common-Price Laws (1), `0 < s < 1/6`, and Real `MasterGlue.StarLaws` (2) -/

section FiniteMasterGlue
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]
attribute [local instance] Semiring.natCast

/-- Real `Erdos1033.MasterGlue.Mean (Fin n) F` given by the uniform average on `Fin n`. -/
def finiteMean {n : Nat} (hn : 0 < n) (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] : MasterGlue.Mean (Fin n) F where
  val := fmean
  integrable := fun _ => True
  typical := fun _ => True
  affine := fun a b k _ _ heq => by
    refine ⟨trivial, ?_⟩
    rw [fmean_congr (fun u => heq u trivial), fmean_add, fmean_add,
        fmean_scale, fmean_scale, fmean_const hn]

/-- Total mass of a finite triple measure `τ : Fin n → Fin n → Fin n → F`. -/
def triMass {n : Nat} (τ : Fin n → Fin n → Fin n → F) : F :=
  fsum (fun u => fsum (fun v => fsum (fun w => τ u v w)))

/-- Evaluation of a triple observable `H` against a finite triple weight `τ`. -/
def triEval {n : Nat} (τ : Fin n → Fin n → Fin n → F) (H : Fin n → Fin n → Fin n → F) : F :=
  fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * H u v w)))

/-- Summed-slot marginal vertex price `p_τ : Fin n → F` induced by `τ` with respect to
the uniform vertex measure `finiteMean` (`(1/n) * ∑ p_τ * g = ∑ τ * (g u + g v + g w)`). -/
def marginalPrice {n : Nat} (τ : Fin n → Fin n → Fin n → F) (u : Fin n) : F :=
  (n : F) * (fsum (fun v => fsum (fun w => τ u v w)) +
    fsum (fun v => fsum (fun w => τ v u w)) +
    fsum (fun v => fsum (fun w => τ v w u)))

/-- Automatic finite-`n` `PaidMarginal` identity: for ANY triple weight `τ` and ANY vertex
test `g : Fin n → F`, integrating `marginalPrice τ * g` under `finiteMean` equals evaluating
`g u + g v + g w` against `τ`. -/
theorem finite_paid_marginal {n : Nat} (hn : 0 < n)
    (τ : Fin n → Fin n → Fin n → F) (g : Fin n → F) :
    (finiteMean hn F).val (fun u => marginalPrice τ u * g u) =
      triEval τ (fun u v w => g u + g v + g w) := by
  have hp : (0 : F) < (n : F) := npos_field hn
  have hni : (n : F) * (n : F)⁻¹ = 1 := Field.mul_inv_cancel (by grind only)
  change fmean (fun u => marginalPrice τ u * g u) = _
  simp only [fmean, marginalPrice, Field.div_eq_mul_inv]
  have hcancel : fsum (fun u => (n : F) * (fsum (fun v => fsum (fun w => τ u v w)) +
      fsum (fun v => fsum (fun w => τ v u w)) +
      fsum (fun v => fsum (fun w => τ v w u))) * g u) * (n : F)⁻¹ =
      fsum (fun u => (fsum (fun v => fsum (fun w => τ u v w)) +
        fsum (fun v => fsum (fun w => τ v u w)) +
        fsum (fun v => fsum (fun w => τ v w u))) * g u) := by
    have hre : ∀ u : Fin n,
        (n : F) * (fsum (fun v => fsum (fun w => τ u v w)) +
          fsum (fun v => fsum (fun w => τ v u w)) +
          fsum (fun v => fsum (fun w => τ v w u))) * g u =
        (n : F) * ((fsum (fun v => fsum (fun w => τ u v w)) +
          fsum (fun v => fsum (fun w => τ v u w)) +
          fsum (fun v => fsum (fun w => τ v w u))) * g u) := fun u => by grind only
    rw [fsum_congr hre, fsum_scale]
    have : (n : F) * fsum (fun u => (fsum (fun v => fsum (fun w => τ u v w)) +
        fsum (fun v => fsum (fun w => τ v u w)) +
        fsum (fun v => fsum (fun w => τ v w u))) * g u) * (n : F)⁻¹ =
      ((n : F) * (n : F)⁻¹) * fsum (fun u => (fsum (fun v => fsum (fun w => τ u v w)) +
        fsum (fun v => fsum (fun w => τ v u w)) +
        fsum (fun v => fsum (fun w => τ v w u))) * g u) := by grind only
    rw [this, hni]; grind only
  rw [hcancel]
  have hsplit : ∀ u : Fin n,
      (fsum (fun v => fsum (fun w => τ u v w)) +
        fsum (fun v => fsum (fun w => τ v u w)) +
        fsum (fun v => fsum (fun w => τ v w u))) * g u =
      fsum (fun v => fsum (fun w => τ u v w * g u)) +
      fsum (fun v => fsum (fun w => τ v u w * g u)) +
      fsum (fun v => fsum (fun w => τ v w u * g u)) := by
    intro u
    have h1 : fsum (fun v => fsum (fun w => τ u v w)) * g u =
        fsum (fun v => fsum (fun w => τ u v w * g u)) := by
      rw [CommSemiring.mul_comm, ← fsum_scale]
      apply fsum_congr; intro v
      rw [← fsum_scale]; exact fsum_congr (fun w => by grind only)
    have h2 : fsum (fun v => fsum (fun w => τ v u w)) * g u =
        fsum (fun v => fsum (fun w => τ v u w * g u)) := by
      rw [CommSemiring.mul_comm, ← fsum_scale]
      apply fsum_congr; intro v
      rw [← fsum_scale]; exact fsum_congr (fun w => by grind only)
    have h3 : fsum (fun v => fsum (fun w => τ v w u)) * g u =
        fsum (fun v => fsum (fun w => τ v w u * g u)) := by
      rw [CommSemiring.mul_comm, ← fsum_scale]
      apply fsum_congr; intro v
      rw [← fsum_scale]; exact fsum_congr (fun w => by grind only)
    rw [← h1, ← h2, ← h3]; grind only
  rw [fsum_congr hsplit, fsum_add, fsum_add]
  have hs2 : fsum (fun u => fsum (fun v => fsum (fun w => τ v u w * g u))) =
      fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * g v))) := by
    rw [fsum_swap]
  have hs3 : fsum (fun u => fsum (fun v => fsum (fun w => τ v w u * g u))) =
      fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * g w))) := by
    rw [fsum_swap]
    apply fsum_congr; intro v
    rw [fsum_swap]
  rw [hs2, hs3]
  unfold triEval
  have hrhs : fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * (g u + g v + g w)))) =
      fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * g u))) +
      fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * g v))) +
      fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * g w))) := by
    have hpt : ∀ u v w : Fin n, τ u v w * (g u + g v + g w) =
        τ u v w * g u + τ u v w * g v + τ u v w * g w := fun u v w => by grind only
    simp only [hpt, fsum_add]
  rw [hrhs]

theorem finite_marginal_total {n : Nat} (hn : 0 < n) (τ : Fin n → Fin n → Fin n → F) :
    (finiteMean hn F).val (marginalPrice τ) = 3 * triMass τ := by
  have h := finite_paid_marginal hn τ (fun _ => (1 : F))
  have hlhs : (finiteMean hn F).val (fun u => marginalPrice τ u * 1) =
      (finiteMean hn F).val (marginalPrice τ) :=
    fmean_congr (fun u => by grind only)
  rw [hlhs] at h
  rw [h]
  unfold triEval triMass
  have h3 : ∀ u v w : Fin n, τ u v w * ((1 : F) + 1 + 1) = 3 * τ u v w :=
    fun u v w => by grind only
  simp only [h3, fsum_scale]

theorem finite_marginal_paid_degree_le {n : Nat} (hn : 0 < n)
    (τ : Fin n → Fin n → Fin n → F) (hτ : ∀ u v w, 0 ≤ τ u v w)
    (d : Fin n → F) (β : F)
    (hcap : ∀ u v w, 0 < τ u v w → d u + d v + d w ≤ β) :
    (finiteMean hn F).val (fun u => marginalPrice τ u * d u) ≤ β * triMass τ := by
  rw [finite_paid_marginal hn τ d]
  unfold triEval triMass
  have hle : fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * (d u + d v + d w)))) ≤
      fsum (fun u => fsum (fun v => fsum (fun w => β * τ u v w))) := by
    apply fsum_mono; intro u; apply fsum_mono; intro v; apply fsum_mono; intro w
    have hnn := hτ u v w
    by_cases hpos : 0 < τ u v w
    · have := OrderedRing.mul_le_mul_of_nonneg_left (hcap u v w hpos) hnn
      grind only
    · have hz : τ u v w = 0 := by grind only
      rw [hz]; grind only
  simp only [fsum_scale] at hle; exact hle

theorem finite_marginal_paid_degree_eq {n : Nat} (hn : 0 < n)
    (τ : Fin n → Fin n → Fin n → F) (hτ : ∀ u v w, 0 ≤ τ u v w)
    (d : Fin n → F) (β : F)
    (htight : ∀ u v w, 0 < τ u v w → d u + d v + d w = β) :
    (finiteMean hn F).val (fun u => marginalPrice τ u * d u) = β * triMass τ := by
  rw [finite_paid_marginal hn τ d]
  unfold triEval triMass
  have heq : fsum (fun u => fsum (fun v => fsum (fun w => τ u v w * (d u + d v + d w)))) =
      fsum (fun u => fsum (fun v => fsum (fun w => β * τ u v w))) := by
    apply fsum_congr; intro u; apply fsum_congr; intro v; apply fsum_congr; intro w
    have hnn := hτ u v w
    by_cases hpos : 0 < τ u v w
    · rw [htight u v w hpos]; grind only
    · have hz : τ u v w = 0 := by grind only
      rw [hz]; grind only
  simp only [fsum_scale] at heq; exact heq

/-- Exact finite-`n` `0 < 3s < 1/2` (`0 < s < 1/6`) theorem (`3126` §2.1):
if `p = marginalPrice τ` comes from a nonnegative triple measure `τ` of mass `s > 0`
satisfying the pair cap `p u + p v ≤ 1` on every triangle of `τ`, then `3 * s ≤ 1/2`;
if in addition `W(1 - p) = c` on a nonconstant-degree kernel `W`, then strictly `3 * s < 1/2`! -/
theorem finite_price_mass_lt_half {n : Nat} (hn : 0 < n)
    (W : Fin n → Fin n → F) (τ : Fin n → Fin n → Fin n → F)
    (hτ : ∀ u v w, 0 ≤ τ u v w) (hs : 0 < triMass τ)
    (hcap : ∀ u v w, 0 < τ u v w →
      marginalPrice τ u + marginalPrice τ v ≤ 1 ∧
      marginalPrice τ v + marginalPrice τ w ≤ 1 ∧
      marginalPrice τ w + marginalPrice τ u ≤ 1)
    (c : F) (hrow : ∀ u, fmean (fun v => W u v * (1 - marginalPrice τ v)) = c)
    (hnonconst : ∃ u v : Fin n, fmean (W u) ≠ fmean (W v)) :
    0 < 3 * triMass τ ∧ 3 * triMass τ < 1 / 2 := by
  let p := marginalPrice τ
  let s := triMass τ
  have hmean_p : fmean p = 3 * s := finite_marginal_total hn τ
  have hp2_le : fmean (fun u => p u * p u) ≤ (3 / 2) * s := by
    have hle := finite_marginal_paid_degree_le hn τ hτ p (3 / 2) (fun u v w hpos => by
      obtain ⟨h1, h2, h3⟩ := hcap u v w hpos; grind only)
    exact hle
  have hcs := fmean_cauchy hn p
  rw [hmean_p] at hcs
  have hle_half : 3 * s ≤ 1 / 2 := by
    apply Classical.byContradiction
    intro hgt
    have := OrderedRing.mul_lt_mul_of_pos_right (show 1 / 2 < 3 * s by grind only)
      (show 0 < 3 * s by grind only)
    grind only
  refine ⟨by grind only, ?_⟩
  apply Classical.byContradiction
  intro hnotlt
  have heq_half : 3 * s = 1 / 2 := by grind only
  have hcs_eq : fmean p * fmean p = fmean (fun u => p u * p u) := by
    rw [hmean_p]
    have heq_rhs : (3 / 2 : F) * s = (3 * s) * (3 * s) := by
      have : (3 / 2 : F) * s = (3 * s) * (1 / 2 : F) := by grind only
      rw [this, ← heq_half]
    rw [heq_rhs] at hp2_le
    exact Std.le_antisymm hcs hp2_le
  have hp_const : ∀ u, p u = 1 / 2 := by
    intro u
    have h := fmean_cauchy_eq hn p hcs_eq u
    rw [hmean_p, heq_half] at h; exact h
  have hd_const : ∀ u, fmean (W u) = 2 * c := by
    intro u
    have hr := hrow u
    have h1 : ∀ v, W u v * (1 - p v) = (1 / 2) * W u v := fun v => by
      rw [hp_const v]; grind only
    rw [fmean_congr h1, fmean_scale] at hr
    grind only
  obtain ⟨u, v, hne⟩ := hnonconst
  exact hne (by rw [hd_const u, hd_const v])

/-- Finite-`n` common-price kernel data matching `3126` §2.1 Eq. (1). -/
structure FiniteCommonPrice {n : Nat} (hn : 0 < n) (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] where
  W : Fin n → Fin n → F
  symm : ∀ u v, W u v = W v u
  box : ∀ u v, 0 ≤ W u v ∧ W u v ≤ 1
  meanHalf : fmean (fun u => fmean (W u)) = 1 / 2
  p : Fin n → F
  pBox : ∀ u, 0 ≤ p u ∧ p u ≤ 1
  β : F
  s : F
  c : F
  priceMass : fmean p = 3 * s
  paidDegree : fmean (fun u => p u * fmean (W u)) = β * s
  rowBalance : ∀ u, fmean (fun v => W u v * (1 - p v)) = c

namespace FiniteCommonPrice
variable {n : Nat} {hn : 0 < n} (G : FiniteCommonPrice hn F)

/-- Degree function `d u = (1/n) ∑_v W(u, v)` of the finite kernel. -/
def deg (u : Fin n) : F := fmean (G.W u)

/-- Exact Eq. (1) constant `c = 1/2 - β * s` proved directly on `Fin n`. -/
theorem row_balance_c : G.c = 1 / 2 - G.β * G.s := by
  have havg : fmean (fun u => fmean (fun v => G.W u v * (1 - G.p v))) = G.c := by
    rw [fmean_congr G.rowBalance, fmean_const hn]
  have hswap : fmean (fun u => fmean (fun v => G.W u v * (1 - G.p v))) =
      1 / 2 - G.β * G.s := by
    rw [fmean_swap]
    have h1 : ∀ v : Fin n, fmean (fun u => G.W u v * (1 - G.p v)) =
        (1 - G.p v) * G.deg v := by
      intro v
      rw [fmean_congr (fun u => by rw [G.symm u v]; grind only : ∀ u, G.W u v * (1 - G.p v) =
            (1 - G.p v) * G.W v u), fmean_scale]
      rfl
    rw [fmean_congr h1]
    have h2 : ∀ v : Fin n, (1 - G.p v) * G.deg v = G.deg v - G.p v * G.deg v :=
      fun v => by grind only
    have hmean_deg : fmean G.deg = 1 / 2 := G.meanHalf
    have hpaid : fmean (fun v => G.p v * G.deg v) = G.β * G.s := G.paidDegree
    rw [fmean_congr h2, fmean_sub, hmean_deg, hpaid]
  rw [← havg, hswap]

/-- Exact Eq. (1) paid row identity `(W π)(u) = d(u) - c` on `Fin n`. -/
theorem paid_row (u : Fin n) : fmean (fun v => G.W u v * G.p v) = G.deg u - G.c := by
  have h := G.rowBalance u
  have hsub : ∀ v, G.W u v * (1 - G.p v) = G.W u v - G.W u v * G.p v :=
    fun v => by grind only
  rw [fmean_congr hsub, fmean_sub] at h
  dsimp [deg]; grind only

/-- Exact Eq. (2) first identity `(W λ)(u) = c - (1 - q) * d(u)` for `λ = q - p` on `Fin n`. -/
theorem lambda_row (q : F) (u : Fin n) :
    fmean (fun v => G.W u v * (q - G.p v)) = G.c - (1 - q) * G.deg u := by
  have hpt : ∀ v, G.W u v * (q - G.p v) = q * G.W u v - G.W u v * G.p v :=
    fun v => by grind only
  rw [fmean_congr hpt, fmean_sub, fmean_scale, G.paid_row u]
  dsimp [deg]; grind only

/-- Exact finite-`n` degree bounds `c ≤ d(u) ≤ c + 3s` (and strict `c ≤ m < 1/2 < D ≤ c + 3s < 1`
when `1 < β`, `0 < s`, `3s < 1/2`, and `d` is nonconstant). -/
theorem degree_range (u : Fin n) : G.c ≤ G.deg u ∧ G.deg u ≤ G.c + 3 * G.s := by
  have h1 : 0 ≤ fmean (fun v => G.W u v * G.p v) :=
    fmean_nonneg hn (fun v => OrderedRing.mul_nonneg (G.box u v).1 (G.pBox v).1)
  have h2 : fmean (fun v => G.W u v * G.p v) ≤ fmean G.p :=
    fmean_mono hn (fun v => by
      have := OrderedRing.mul_le_mul_of_nonneg_right (G.box u v).2 (G.pBox v).1
      grind only)
  rw [G.paid_row u] at h1 h2
  rw [G.priceMass] at h2
  exact ⟨by grind only, by grind only⟩

theorem extrema_bounds (hβ : 1 < G.β) (hs0 : 0 < G.s) (hs1 : 3 * G.s < 1 / 2)
    (hnonconst : ∃ u v : Fin n, G.deg u ≠ G.deg v) :
    let m := fmin hn G.deg
    let D := fmax hn G.deg
    G.c ≤ m ∧ m < 1 / 2 ∧ 1 / 2 < D ∧ D ≤ G.c + 3 * G.s ∧ G.c + 3 * G.s < 1 := by
  intro m D
  obtain ⟨hm_le, ⟨u₀, hu₀⟩⟩ := fmin_spec hn G.deg
  obtain ⟨hD_ge, ⟨u₁, hu₁⟩⟩ := fmax_spec hn G.deg
  have hcm : G.c ≤ m := by dsimp only [m]; rw [← hu₀]; exact (G.degree_range u₀).1
  have hDc : D ≤ G.c + 3 * G.s := by dsimp only [D]; rw [← hu₁]; exact (G.degree_range u₁).2
  have hc3s : G.c + 3 * G.s < 1 := by
    rw [G.row_balance_c]
    have h1 := OrderedRing.mul_lt_mul_of_pos_right hβ hs0
    grind only
  have hm_lt : m < 1 / 2 := by
    apply Classical.byContradiction
    intro hge
    have hall : ∀ u, 1 / 2 ≤ G.deg u := fun u => Std.le_trans (by grind only) (hm_le u)
    have hdiff0 : fmean (fun u => G.deg u - 1 / 2) = 0 := by
      have hmd : fmean G.deg = 1 / 2 := G.meanHalf
      rw [fmean_sub, hmd, fmean_const hn]; grind only
    have heq := (fmean_eq_zero_iff hn (fun u => by have := hall u; grind only)).mp hdiff0
    obtain ⟨u, v, hne⟩ := hnonconst
    have hu := heq u; have hv := heq v; exact hne (by grind only)
  have hD_gt : 1 / 2 < D := by
    apply Classical.byContradiction
    intro hle
    have hall : ∀ u, G.deg u ≤ 1 / 2 := fun u => Std.le_trans (hD_ge u) (by grind only)
    have hdiff0 : fmean (fun u => 1 / 2 - G.deg u) = 0 := by
      have hmd : fmean G.deg = 1 / 2 := G.meanHalf
      rw [fmean_sub, fmean_const hn, hmd]; grind only
    have heq := (fmean_eq_zero_iff hn (fun u => by have := hall u; grind only)).mp hdiff0
    obtain ⟨u, v, hne⟩ := hnonconst
    have hu := heq u; have hv := heq v; exact hne (by grind only)
  exact ⟨hcm, hm_lt, hD_gt, hDc, hc3s⟩

/-- Two-carrier total-mass invariance (`3126` §2.1) proved in 6 lines on `Fin n`:
if `p'` is any other price on the same kernel `W` with `fmean p' = 3 * s'`,
`W(1 - p') = 1/2 - β * s'`, and `β ≠ 3/2`, then `s' = s`. -/
theorem two_carrier_same_s (p' : Fin n → F) (s' : F)
    (hβ_ne : G.β ≠ 3 / 2)
    (hp' : fmean p' = 3 * s')
    (hrow' : ∀ u, fmean (fun v => G.W u v * (1 - p' v)) = 1 / 2 - G.β * s') :
    s' = G.s := by
  have hL : fmean (fun u => (1 - p' u) * fmean (fun v => G.W u v * (1 - G.p v))) =
      (1 - 3 * s') * (1 / 2 - G.β * G.s) := by
    rw [fmean_congr (fun u => by rw [G.rowBalance u, G.row_balance_c]),
        fmean_congr (fun u => by grind only : ∀ u, (1 - p' u) * (1 / 2 - G.β * G.s) =
          (1 / 2 - G.β * G.s) * (1 - p' u)),
        fmean_scale, fmean_sub, fmean_const hn, hp']
    grind only
  have hR : fmean (fun u => (1 - G.p u) * fmean (fun v => G.W u v * (1 - p' v))) =
      (1 - 3 * G.s) * (1 / 2 - G.β * s') := by
    rw [fmean_congr (fun u => by rw [hrow' u]),
        fmean_congr (fun u => by grind only : ∀ u, (1 - G.p u) * (1 / 2 - G.β * s') =
          (1 / 2 - G.β * s') * (1 - G.p u)),
        fmean_scale, fmean_sub, fmean_const hn, G.priceMass]
    grind only
  have hsym : fmean (fun u => (1 - p' u) * fmean (fun v => G.W u v * (1 - G.p v))) =
      fmean (fun u => (1 - G.p u) * fmean (fun v => G.W u v * (1 - p' v))) := by
    have h1 : ∀ u, (1 - p' u) * fmean (fun v => G.W u v * (1 - G.p v)) =
        fmean (fun v => (1 - p' u) * (G.W u v * (1 - G.p v))) :=
      fun u => (fmean_scale ..).symm
    have h2 : ∀ u, (1 - G.p u) * fmean (fun v => G.W u v * (1 - p' v)) =
        fmean (fun v => (1 - G.p u) * (G.W u v * (1 - p' v))) :=
      fun u => (fmean_scale ..).symm
    rw [fmean_congr h1, fmean_congr h2, fmean_swap]
    apply fmean_congr; intro u; apply fmean_congr; intro v
    rw [G.symm v u]; grind only
  rw [hL, hR] at hsym
  have hfac : (3 / 2 - G.β) * (s' - G.s) = 0 := by grind only
  have hne : 3 / 2 - G.β ≠ 0 := by grind only
  have := congrArg ((3 / 2 - G.β)⁻¹ * ·) hfac
  rw [← Semiring.mul_assoc, Field.inv_mul_cancel hne] at this
  grind only

/-- Exact finite-`n` `ω`-common-neighbor lower bound (`3126` §2.1):
for EVERY pair `(u, v)`, the `(1 - p)`-weighted common-neighbor integral is at least
`2 * (3/2 - β) * s`. -/
theorem omega_common_neighbor_bound (u v : Fin n) :
    2 * (3 / 2 - G.β) * G.s ≤ fmean (fun w => G.W u w * G.W v w * (1 - G.p w)) := by
  have hpt : ∀ w : Fin n,
      (G.W u w + G.W v w - 1) * (1 - G.p w) ≤ G.W u w * G.W v w * (1 - G.p w) := by
    intro w
    have bu := G.box u w; have bv := G.box v w; have bp := G.pBox w
    have h1 : 0 ≤ (1 - G.W u w) * (1 - G.W v w) :=
      OrderedRing.mul_nonneg (by grind only) (by grind only)
    exact OrderedRing.mul_le_mul_of_nonneg_right (by grind only) (by grind only)
  have havg := fmean_mono hn hpt
  have hlhs : fmean (fun w => (G.W u w + G.W v w - 1) * (1 - G.p w)) =
      2 * (3 / 2 - G.β) * G.s := by
    have hsplit : ∀ w, (G.W u w + G.W v w - 1) * (1 - G.p w) =
        G.W u w * (1 - G.p w) + G.W v w * (1 - G.p w) - (1 - G.p w) := fun w => by grind only
    rw [fmean_congr hsplit, fmean_sub, fmean_add, G.rowBalance u, G.rowBalance v,
        fmean_sub, fmean_const hn, G.priceMass, G.row_balance_c]
    grind only
  rw [hlhs] at havg; exact havg

/-- Exact finite-`n` occupied-pair degree-sum cap (`3126` §2.1):
when `0 < s` and `β < 3/2`, every occupied edge `0 < W(u, v)` has a common neighbor `w`
and hence satisfies `d(u) + d(v) ≤ β - m`! -/
theorem occupied_pair_degree_sum_le
    (hs : 0 < G.s) (hβ : G.β < 3 / 2)
    (htriCap : ∀ u v w : Fin n, 0 < G.W u v * G.W v w * G.W w u →
      G.deg u + G.deg v + G.deg w ≤ G.β)
    {u v : Fin n} (huv : 0 < G.W u v) :
    G.deg u + G.deg v ≤ G.β - fmin hn G.deg := by
  have hpos : 0 < fmean (fun w => G.W u w * G.W v w * (1 - G.p w)) :=
    Std.lt_of_lt_of_le (OrderedRing.mul_pos (by grind only) hs) (G.omega_common_neighbor_bound u v)
  have hnn : ∀ w, 0 ≤ G.W u w * G.W v w * (1 - G.p w) := fun w =>
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (G.box u w).1 (G.box v w).1)
      (by have := (G.pBox w).2; grind only)
  obtain ⟨w, hw_pos⟩ := (fmean_pos_iff hn hnn).mp hpos
  have hprod_pos : 0 < G.W u w * G.W v w := by
    have h1 := OrderedRing.mul_nonneg (G.box u w).1 (G.box v w).1
    have h2 : 0 ≤ 1 - G.p w := by have := (G.pBox w).2; grind only
    apply Classical.byContradiction
    intro hle
    have hz : G.W u w * G.W v w = 0 := by grind only
    rw [hz] at hw_pos; grind only
  have ht_pos : 0 < G.W u v * G.W v w * G.W w u := by
    rw [G.symm w u]
    have : G.W u v * G.W v w * G.W u w = G.W u v * (G.W u w * G.W v w) := by grind only
    rw [this]; exact OrderedRing.mul_pos huv hprod_pos
  have hcap := htriCap u v w ht_pos
  have hm := (fmin_spec hn G.deg).1 w
  grind only

/-- Build the REAL `Erdos1033.MasterGlue.Star F` on `V := Fin n` anchored at a vertex `x₀`. -/
def toMasterStar (x₀ : Fin n) (q : F) (oldWindowPrice : (Fin n → F) → Prop) :
    MasterGlue.Star F where
  V := Fin n
  μ := finiteMean hn F
  p := G.p
  f := G.W x₀
  q := q
  oldWindowPrice := oldWindowPrice

/-- Prove the REAL `Erdos1033.MasterGlue.StarInputs` on `Fin n` directly from the finite kernel. -/
theorem toMasterStarInputs (x₀ : Fin n) (q : F) (oldWindowPrice : (Fin n → F) → Prop)
    (hwin : oldWindowPrice G.p)
    (hcomp : ∀ v : Fin n, (0 < G.W x₀ v → q + G.p v ≤ 1) ∧ (G.W x₀ v < 1 → 1 ≤ q + G.p v)) :
    MasterGlue.StarInputs (G.toMasterStar x₀ q oldWindowPrice) (G.deg x₀) G.c G.s where
  windows := hwin
  spoke := fun v _ => ⟨G.box x₀ v, (hcomp v).1, (hcomp v).2⟩
  intF := trivial
  intRow := trivial
  intP := trivial
  degree := rfl
  row := G.rowBalance x₀
  total := G.priceMass

/-- Fire the REAL `Erdos1033.MasterGlue.s2_star_filling` directly on `Fin n`, producing
the REAL `MasterGlue.StarLaws` (`filling`, `gamma`, and `excess`)! -/
theorem toMasterStarLaws (x₀ : Fin n) (q : F) (oldWindowPrice : (Fin n → F) → Prop)
    (hwin : oldWindowPrice G.p)
    (hcomp : ∀ v : Fin n, (0 < G.W x₀ v → q + G.p v ≤ 1) ∧ (G.W x₀ v < 1 → 1 ≤ q + G.p v)) :
    MasterGlue.StarLaws (G.toMasterStar x₀ q oldWindowPrice) (G.deg x₀) G.c G.s :=
  MasterGlue.s2_star_filling (G.toMasterStarInputs x₀ q oldWindowPrice hwin hcomp)

/-- Direct finite-`n` consequences of `MasterGlue.StarLaws`: `Γ = c - q * m ≥ 0`,
and if `∀ v, p v ≤ q` and `d x₀ < 1` (e.g. loopless `W x₀ x₀ = 0`), then `1/2 ≤ q`! -/
theorem starLaws_gamma_nonneg_and_q_ge_half (x₀ : Fin n) (q : F)
    (oldWindowPrice : (Fin n → F) → Prop) (hwin : oldWindowPrice G.p)
    (hcomp : ∀ v : Fin n, (0 < G.W x₀ v → q + G.p v ≤ 1) ∧ (G.W x₀ v < 1 → 1 ≤ q + G.p v))
    (hpq : ∀ v, G.p v ≤ q) (hdeg_lt1 : G.deg x₀ < 1) :
    0 ≤ G.c - q * G.deg x₀ ∧ 1 / 2 ≤ q := by
  have sl := G.toMasterStarLaws x₀ q oldWindowPrice hwin hcomp
  have hγ : 0 ≤ G.c - q * G.deg x₀ := by
    have hγ_eq : G.c - q * G.deg x₀ = fmean (fun v => MasterGlue.posPart (1 - q - G.p v)) := sl.gamma
    rw [hγ_eq]
    exact fmean_nonneg hn (fun v => by unfold MasterGlue.posPart; split <;> grind only)
  have hq : 1 / 2 ≤ q := by
    apply Classical.byContradiction
    intro hlt
    have hall : ∀ v, G.W x₀ v = 1 := fun v =>
      (sl.filling v trivial).1 (by dsimp [FiniteCommonPrice.toMasterStar]; have := hpq v; grind only)
    have hd1 : G.deg x₀ = 1 := by
      dsimp [deg]; rw [fmean_congr hall, fmean_const hn]
    grind only
  exact ⟨hγ, hq⟩

end FiniteCommonPrice
end FiniteMasterGlue

/-! ## Section 4: Direct Finite-`n` Bridge to Real `Leaf4RawBills` and Real `B1` Marked-Measure Theorems -/

section FiniteLeaf4Bridge
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]
attribute [local instance] Semiring.natCast

/-- Real `Leaf4RawBills.Moment (Fin k) F` from any nonnegative weight vector `wt : Fin k → F`. -/
def finiteRawMoment {k : Nat} (wt : Fin k → F) (hwt : ∀ i, 0 ≤ wt i) :
    Leaf4RawBills.Moment (Fin k) F where
  val f := fsum (fun i => wt i * f i)
  add f g := by
    rw [← fsum_add]; exact fsum_congr (fun i => by grind only)
  scale c f := by
    rw [← fsum_scale]; exact fsum_congr (fun i => by grind only)
  mono h := fsum_mono (fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (hwt i))

/-- Real uniform vertex `Leaf4RawBills.Moment (Fin n) F` on nonempty `Fin n` (with `mass = 1`). -/
def finiteVertexRawMoment {n : Nat} (hn : 0 < n) : Leaf4RawBills.Moment (Fin n) F where
  val := fmean
  add := fmean_add
  scale := fmean_scale
  mono := fmean_mono hn

theorem finiteVertexRawMoment_mass {n : Nat} (hn : 0 < n) :
    (finiteVertexRawMoment (F := F) hn).mass = 1 :=
  fmean_const hn 1

/-- Vertex marginal price induced by a finite weighted family of marked triangles
`mark : Fin k → Leaf4RawBills.Mark (Fin n)` with weights `wt : Fin k → F`. -/
def markMarginalPrice {n k : Nat} (mark : Fin k → Leaf4RawBills.Mark (Fin n))
    (wt : Fin k → F) (u : Fin n) : F :=
  (n : F) * fsum (fun idx => wt idx *
    ((if (mark idx).i = u then (1 : F) else 0) +
     (if (mark idx).j = u then (1 : F) else 0) +
     (if (mark idx).l = u then (1 : F) else 0)))

/-- Automatic finite-`n` `Leaf4RawBills.Marking.marginal`: for ANY finite weighted family of
marked triangles, summing `Mark.total f` against `wt` equals the uniform vertex average of
`markMarginalPrice * f`! -/
theorem markMarginalPrice_marginal {n k : Nat} (hn : 0 < n)
    (mark : Fin k → Leaf4RawBills.Mark (Fin n)) (wt : Fin k → F) (hwt : ∀ i, 0 ≤ wt i)
    (f : Fin n → F) :
    (finiteRawMoment wt hwt).val (fun idx => (mark idx).total f) =
      (finiteVertexRawMoment hn).val (fun u => markMarginalPrice mark wt u * f u) := by
  have hp : (0 : F) < (n : F) := npos_field hn
  have hni : (n : F) * (n : F)⁻¹ = 1 := Field.mul_inv_cancel (by grind only)
  change fsum (fun idx => wt idx * (f (mark idx).i + f (mark idx).j + f (mark idx).l)) =
    fmean (fun u => markMarginalPrice mark wt u * f u)
  simp only [fmean, markMarginalPrice, Field.div_eq_mul_inv]
  have hcancel : fsum (fun u => (n : F) * fsum (fun idx => wt idx *
      ((if (mark idx).i = u then (1 : F) else 0) +
       (if (mark idx).j = u then (1 : F) else 0) +
       (if (mark idx).l = u then (1 : F) else 0))) * f u) * (n : F)⁻¹ =
      fsum (fun u => fsum (fun idx => wt idx *
        ((if (mark idx).i = u then (1 : F) else 0) +
         (if (mark idx).j = u then (1 : F) else 0) +
         (if (mark idx).l = u then (1 : F) else 0))) * f u) := by
    have hre : ∀ u : Fin n,
        (n : F) * fsum (fun idx => wt idx *
          ((if (mark idx).i = u then (1 : F) else 0) +
           (if (mark idx).j = u then (1 : F) else 0) +
           (if (mark idx).l = u then (1 : F) else 0))) * f u =
        (n : F) * (fsum (fun idx => wt idx *
          ((if (mark idx).i = u then (1 : F) else 0) +
           (if (mark idx).j = u then (1 : F) else 0) +
           (if (mark idx).l = u then (1 : F) else 0))) * f u) := fun u => by grind only
    rw [fsum_congr hre, fsum_scale]
    have : (n : F) * fsum (fun u => fsum (fun idx => wt idx *
        ((if (mark idx).i = u then (1 : F) else 0) +
         (if (mark idx).j = u then (1 : F) else 0) +
         (if (mark idx).l = u then (1 : F) else 0))) * f u) * (n : F)⁻¹ =
      ((n : F) * (n : F)⁻¹) * fsum (fun u => fsum (fun idx => wt idx *
        ((if (mark idx).i = u then (1 : F) else 0) +
         (if (mark idx).j = u then (1 : F) else 0) +
         (if (mark idx).l = u then (1 : F) else 0))) * f u) := by grind only
    rw [this, hni]; grind only
  rw [hcancel]
  have hpush : ∀ u : Fin n,
      fsum (fun idx => wt idx *
        ((if (mark idx).i = u then (1 : F) else 0) +
         (if (mark idx).j = u then (1 : F) else 0) +
         (if (mark idx).l = u then (1 : F) else 0))) * f u =
      fsum (fun idx => wt idx *
        ((if (mark idx).i = u then (1 : F) else 0) * f u +
         (if (mark idx).j = u then (1 : F) else 0) * f u +
         (if (mark idx).l = u then (1 : F) else 0) * f u)) := by
    intro u
    rw [CommSemiring.mul_comm, ← fsum_scale]
    exact fsum_congr (fun idx => by grind only)
  rw [fsum_congr hpush, fsum_swap]
  apply fsum_congr; intro idx
  rw [fsum_scale, fsum_add, fsum_add,
      fsum_indicator_mul (mark idx).i f,
      fsum_indicator_mul (mark idx).j f,
      fsum_indicator_mul (mark idx).l f]

theorem markMarginalPrice_mass {n k : Nat} (hn : 0 < n)
    (mark : Fin k → Leaf4RawBills.Mark (Fin n)) (wt : Fin k → F) (hwt : ∀ i, 0 ≤ wt i) :
    fmean (markMarginalPrice mark wt) = 3 * (finiteRawMoment wt hwt).mass := by
  have h := markMarginalPrice_marginal hn mark wt hwt (fun _ => (1 : F))
  change fsum (fun idx => wt idx * ((1 : F) + 1 + 1)) =
    fmean (fun u => markMarginalPrice mark wt u * 1) at h
  rw [fmean_congr (fun u => by grind only : ∀ u, markMarginalPrice mark wt u * 1 =
        markMarginalPrice mark wt u)] at h
  rw [← h]
  change _ = 3 * fsum (fun idx => wt idx * 1)
  rw [← fsum_scale]; exact fsum_congr (fun idx => by grind only)

/-- Build the REAL `Leaf4RawBills.GraphRows` directly on `Fin n` from `FiniteCommonPrice`,
top/bottom anchor vertices `xTop, xBot : Fin n`, and bottom-spoke complementarity (via `StarLaws`)! -/
theorem finite_leaf4_graphRows {n : Nat} (hn : 0 < n)
    (G : FiniteCommonPrice hn F) (st : Leaf4RawBills.State F)
    (xTop xBot : Fin n) (bridge : Fin n → Prop)
    (hβ : G.β = st.β) (hs : G.s = st.s)
    (hD : G.deg xTop = st.D) (hm : G.deg xBot = st.m)
    (hcomp : ∀ v : Fin n,
      (0 < G.W xBot v → st.q + G.p v ≤ 1) ∧ (G.W xBot v < 1 → 1 ≤ st.q + G.p v))
    (hvert : Leaf4RawBills.VertexLaws st
      { deg := G.deg, price := G.p, top := G.W xTop, bottom := G.W xBot, bridge := bridge }) :
    Leaf4RawBills.GraphRows st
      { deg := G.deg, price := G.p, top := G.W xTop, bottom := G.W xBot, bridge := bridge }
      (finiteVertexRawMoment hn) := by
  have hc : G.c = st.c := by
    rw [G.row_balance_c, hβ, hs]; rfl
  have sl := G.toMasterStarLaws xBot st.q (fun _ => True) trivial hcomp
  refine
    { vertex := hvert
      one := finiteVertexRawMoment_mass hn
      mean := G.meanHalf
      priceMass := by rw [← hs]; exact G.priceMass
      paidDegree := by rw [← hβ, ← hs]; exact G.paidDegree
      topDegree := hD
      topPaid := by
        change fmean (fun v => G.p v * G.W xTop v) = st.D - st.c
        rw [fmean_congr (fun v => by grind only : ∀ v, G.p v * G.W xTop v = G.W xTop v * G.p v),
            G.paid_row xTop, hD, hc]
      bottomDegree := hm
      bottomPaid := by
        change fmean (fun v => G.p v * G.W xBot v) = st.m - st.c
        rw [fmean_congr (fun v => by grind only : ∀ v, G.p v * G.W xBot v = G.W xBot v * G.p v),
            G.paid_row xBot, hm, hc]
      filling := fun v => sl.filling v trivial }

/-- End-to-end finite-`n` invocation of the REAL `Leaf4RawBills.{C1341, theoremB, graphonBills}`:
given `FiniteCommonPrice` on `Fin n` whose price `G.p` is the marginal of a finite weighted
marked-triangle family `mark : Fin k → Mark (Fin n)`, all Leaf 4 raw bills and `GraphonTests`
follow directly on `Fin n` without any measure-theoretic assumptions! -/
theorem finite_leaf4_bills {n k : Nat} (hn : 0 < n)
    (G : FiniteCommonPrice hn F) (st : Leaf4RawBills.State F)
    (xTop xBot : Fin n) (bridge : Fin n → Prop)
    (mark : Fin k → Leaf4RawBills.Mark (Fin n)) (wt : Fin k → F) (hwt : ∀ i, 0 ≤ wt i)
    (hp_eq : ∀ u, G.p u = markMarginalPrice mark wt u)
    (hβ : G.β = st.β) (hs : G.s = st.s)
    (hD : G.deg xTop = st.D) (hm : G.deg xBot = st.m)
    (hcomp : ∀ v : Fin n,
      (0 < G.W xBot v → st.q + G.p v ≤ 1) ∧ (G.W xBot v < 1 → 1 ≤ st.q + G.p v))
    (hvert : Leaf4RawBills.VertexLaws st
      { deg := G.deg, price := G.p, top := G.W xTop, bottom := G.W xBot, bridge := bridge })
    (htight : ∀ idx, Leaf4RawBills.MarkLaws st
      { deg := G.deg, price := G.p, top := G.W xTop, bottom := G.W xBot, bridge := bridge }
      (mark idx))
    (hmass : (finiteRawMoment wt hwt).mass = st.s)
    (hmixed : (finiteRawMoment wt hwt).val (fun idx => (mark idx).kind.b) = st.b)
    (hneither : (finiteRawMoment wt hwt).val (fun idx => (mark idx).kind.w) = st.w) :
    let obs : Leaf4RawBills.Observables (Fin n) F :=
      { deg := G.deg, price := G.p, top := G.W xTop, bottom := G.W xBot, bridge := bridge }
    let samp : Leaf4RawBills.Sample (Fin k) (Fin n) F :=
      { ν := finiteRawMoment wt hwt, mark := mark }
    (0 ≤ st.A * st.V + st.q * st.M * st.E - st.T * (st.F * st.Q + st.M * st.w)) ∧
    (0 ≤ Leaf4RawBills.twice st samp obs.deg + st.T * samp.Pn obs.deg ∧
     0 ≤ st.M * Leaf4RawBills.twice st samp obs.deg + st.T * st.F * samp.Pn obs.deg) := by
  intro obs samp
  have hrows : Leaf4RawBills.GraphRows st obs (finiteVertexRawMoment hn) :=
    finite_leaf4_graphRows hn G st xTop xBot bridge hβ hs hD hm hcomp hvert
  have hmark : Leaf4RawBills.Marking st obs (finiteVertexRawMoment hn) samp :=
    { tight := htight
      marginal := fun f => by
        rw [markMarginalPrice_marginal hn mark wt hwt f]
        exact fmean_congr (fun u => by
          change markMarginalPrice mark wt u * f u = G.p u * f u
          rw [hp_eq u])
      mass := hmass
      mixed := hmixed
      neither := hneither }
  exact ⟨Leaf4RawBills.C1341 hrows hmark, Leaf4RawBills.theoremB hrows hmark⟩

end FiniteLeaf4Bridge

section FiniteB1Bridge

/-- Real `Erdos1033.B1.Moment (B1.Triangle P)` from any finite weighted family of `B1.Triangle P`. -/
def finiteB1TriangleMoment {P : B1.Base} {k : Nat}
    (tri : Fin k → B1.Triangle P) (wt : Fin k → Rat) (hwt : ∀ i, 0 ≤ wt i) :
    B1.Moment (B1.Triangle P) where
  eval f := fsum (fun idx => wt idx * f (tri idx))
  add f g := by
    rw [← fsum_add]; exact fsum_congr (fun idx => by grind only)
  scale c f := by
    rw [← fsum_scale]; exact fsum_congr (fun idx => by grind only)
  mono h := fsum_mono (fun idx => OrderedRing.mul_le_mul_of_nonneg_left (h (tri idx)) (hwt idx))

/-- Exact finite-`n` derivation of the REAL `Erdos1033.B1.TopRows P μ_tri low` (`vRow`, `eRow`,
and `missRow`) directly from finite-`n` vertex data (`slot : Fin n → B1.Slot P`), `StarLaws`,
and finite marginal coupling! Note that `eRow` and `missRow` hold with EXACT EQUALITY at finite `n`. -/
theorem finite_b1_topRows {P : B1.Base} (hP : P.Valid) {n k : Nat} (hn : 0 < n)
    (slot : Fin n → B1.Slot P)
    (tri : Fin k → B1.Triangle P) (wt : Fin k → Rat) (hwt : ∀ i, 0 ≤ wt i)
    (hmarg : ∀ g : B1.Slot P → Rat,
      (finiteB1TriangleMoment tri wt hwt).eval (fun j => g j.x + g j.y + g j.z) =
        fmean (fun u => (slot u).p * g (slot u)))
    (hmean_d : fmean (fun u => (slot u).d) = 1 / 2)
    (hmean_p : fmean (fun u => (slot u).p) = 3 * (finiteB1TriangleMoment tri wt hwt).mass)
    (hpaid_d : fmean (fun u => (slot u).p * (slot u).d) =
      P.β * (finiteB1TriangleMoment tri wt hwt).mass)
    (htop_d : fmean (fun u => (slot u).hit) = P.D)
    (htop_p : fmean (fun u => (slot u).p * (slot u).hit) =
      P.D - (B1.markedProfile P (finiteB1TriangleMoment tri wt hwt)).c)
    (hstar_gamma : (B1.markedProfile P (finiteB1TriangleMoment tri wt hwt)).Γ =
      fmean (fun u => max (P.A - (slot u).p) 0))
    (hstar_excess : fmean (fun u => max ((slot u).p - P.A) 0) =
      (B1.markedProfile P (finiteB1TriangleMoment tri wt hwt)).Eall) :
    let μ := finiteB1TriangleMoment tri wt hwt
    let low := fmean (fun u => (slot u).hit * max (P.A - (slot u).p) 0)
    B1.TopRows P μ low := by
  intro μ low
  let prof := B1.markedProfile P μ
  have hdom := hP.domain
  have hsplit (u : Fin n) := B1.price_split hdom.1 (by unfold B1.Base.A; grind only)
    (by have := hP.half; unfold B1.Base.A; grind only) (slot u).price.1 (slot u).price.2
  have hN : fmean (fun u => P.q - (slot u).p) = prof.N := by
    rw [fmean_sub, fmean_const hn, hmean_p]; rfl
  have hZD : fmean (fun u => (slot u).hit * (P.q - (slot u).p)) = prof.ZD := by
    have hpt : ∀ u, (slot u).hit * (P.q - (slot u).p) =
        P.q * (slot u).hit - (slot u).p * (slot u).hit := fun u => by grind only
    rw [fmean_congr hpt, fmean_sub, fmean_scale, htop_d, htop_p]
    dsimp [prof, B1.markedProfile, B1.Profile.ZD, B1.Base.A]; grind only
  have hV : fmean (fun u => (P.q - (slot u).p) * (slot u).v) = prof.V := by
    have hpt : ∀ u, (P.q - (slot u).p) * (slot u).v =
        P.D * (P.q - (slot u).p) - (P.q * (slot u).d - (slot u).p * (slot u).d) -
        P.dp * ((slot u).hit * (P.q - (slot u).p)) := fun u => by
      dsimp [B1.Slot.v]; grind only
    rw [fmean_congr hpt, fmean_sub, fmean_sub, fmean_scale, fmean_scale, hN, hZD]
    have hmid : fmean (fun u => P.q * (slot u).d - (slot u).p * (slot u).d) =
        P.q * (1 / 2) - P.β * μ.mass := by
      rw [fmean_sub, fmean_scale, hmean_d, hpaid_d]
    rw [hmid]
    have hcons := prof.row_conservation.2.2
    rw [hcons]
    dsimp [prof, B1.markedProfile]; grind only
  -- 1. `vRow`: `μ.eval vBill ≤ prof.V`
  have hvRow : μ.eval B1.Triangle.vBill ≤ prof.V := by
    have heq : μ.eval B1.Triangle.vBill =
        fmean (fun u => (slot u).p * (slot u).charge) := hmarg B1.Slot.charge
    rw [heq, ← hV]
    apply fmean_mono hn; intro u
    have hvnn := ((slot u).deficit hP).1
    have hpr : (slot u).p * (slot u).r ≤ P.q - (slot u).p := by
      have hs := (hsplit u).2.2.2.2.1
      have hmn : 0 ≤ max (P.A - (slot u).p) 0 := by grind
      have hqa : 0 ≤ P.q / P.A :=
        Rat.le_of_mul_le_mul_right (by rw [Rat.div_mul_cancel (by grind only)]; grind only) hdom.1
      have := OrderedRing.mul_nonneg hqa hmn
      dsimp [B1.Slot.r]; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_right hpr hvnn
    dsimp [B1.Slot.charge]; grind only
  -- 2. `eRow`: `μ.eval gBill = prof.Estar`
  have heRow : μ.eval B1.Triangle.gBill = prof.Estar := by
    have htot : μ.eval (fun j => j.x.G + j.y.G + j.z.G) = prof.Eall := by
      rw [hmarg B1.Slot.G]
      rw [fmean_congr (fun u => by
        change (slot u).p * B1.excess P.A (slot u).p = max ((slot u).p - P.A) 0
        rw [Rat.mul_comm]
        exact (hsplit u).2.2.2.2.2)]
      exact hstar_excess
    have hbotG : ∀ j : B1.Triangle P, j.role.b * j.z.G = (P.T / P.q) * j.role.b := by
      intro j
      have hsort := j.sorted
      cases hk : j.role with
      | mixed =>
        rw [hk] at hsort
        have hG : j.z.G = P.T / P.q := by
          have hs := B1.price_split hdom.1 (by unfold B1.Base.A; grind only)
            (by have := hP.half; unfold B1.Base.A; grind only) j.z.price.1 j.z.price.2
          have h1 := hs.2.2.2.2.2
          rw [hsort.2.2.2.2.2] at h1
          have hmax : max (P.q - P.A) 0 = P.T := by
            have := hdom.2.2.1; dsimp [B1.Base.A, B1.Base.T] at *; grind
          rw [hmax] at h1
          have hcancel := Rat.div_mul_cancel (a := P.T) (b := P.q) (by grind only)
          have heq' : j.z.G * P.q = (P.T / P.q) * P.q := by
            dsimp [B1.Slot.G]; rw [hsort.2.2.2.2.2, h1, hcancel]
          have := congrArg (· * P.q⁻¹) heq'
          rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel P.q (by grind only)] at this
          grind only
        simp [B1.Role.b, hG]
      | wing _ | center _ | high | low => simp [B1.Role.b]
    have hsplit_g : ∀ j : B1.Triangle P,
        j.gBill = (j.x.G + j.y.G + j.z.G) - (P.T / P.q) * j.role.b := by
      intro j
      have hb := hbotG j
      dsimp [B1.Triangle.gBill]; grind only
    rw [show μ.eval B1.Triangle.gBill = μ.eval (fun j => (j.x.G + j.y.G + j.z.G) -
          (P.T / P.q) * j.role.b) from congrArg μ.eval (funext hsplit_g),
        μ.sub, μ.scale, htot]
    change prof.Eall - P.T / P.q * prof.b = prof.Eall - P.T * prof.b / P.q
    simp only [Rat.div_def]; grind only
  -- 3. `missRow`: `μ.eval missBill + (P.q / P.A) * (prof.Γ - low) = prof.N - prof.ZD`
  have hmissRow : μ.eval B1.Triangle.missBill + (P.q / P.A) * (prof.Γ - low) ≤ prof.N - prof.ZD := by
    have hmiss : μ.eval B1.Triangle.missBill =
        fmean (fun u => (slot u).p * (slot u).miss) := hmarg B1.Slot.miss
    have hgam_low : prof.Γ - low =
        fmean (fun u => (1 - (slot u).hit) * max (P.A - (slot u).p) 0) := by
      rw [hstar_gamma]; dsimp [low]
      rw [← fmean_sub]
      exact fmean_congr (fun u => by grind only)
    have hlhs : μ.eval B1.Triangle.missBill + (P.q / P.A) * (prof.Γ - low) =
        fmean (fun u => (1 - (slot u).hit) * (P.q - (slot u).p)) := by
      rw [hmiss, hgam_low, ← fmean_scale, ← fmean_add]
      apply fmean_congr; intro u
      have hs := (hsplit u).2.2.2.2.1
      dsimp [B1.Slot.miss, B1.Slot.r]; grind only
    have hrhs : fmean (fun u => (1 - (slot u).hit) * (P.q - (slot u).p)) = prof.N - prof.ZD := by
      have hpt : ∀ u, (1 - (slot u).hit) * (P.q - (slot u).p) =
          (P.q - (slot u).p) - (slot u).hit * (P.q - (slot u).p) := fun u => by grind only
      rw [fmean_congr hpt, fmean_sub, hN, hZD]
    rw [hlhs, hrhs]; exact Rat.le_refl
  exact ⟨hvRow, heRow, hmissRow⟩

/-- Direct finite-`n` invocation of ALL THREE real `Erdos1033.B1` theorems (`theoremA`,
`theoremB`, `theoremC3`) on a finite weighted family of triangles on `Fin n`! -/
theorem finite_b1_theorems {P : B1.Base} (hP : P.Valid) {n k : Nat} (hn : 0 < n)
    (slot : Fin n → B1.Slot P)
    (tri : Fin k → B1.Triangle P) (wt : Fin k → Rat) (hwt : ∀ i, 0 ≤ wt i)
    (hmarg : ∀ g : B1.Slot P → Rat,
      (finiteB1TriangleMoment tri wt hwt).eval (fun j => g j.x + g j.y + g j.z) =
        fmean (fun u => (slot u).p * g (slot u)))
    (hmean_d : fmean (fun u => (slot u).d) = 1 / 2)
    (hmean_p : fmean (fun u => (slot u).p) = 3 * (finiteB1TriangleMoment tri wt hwt).mass)
    (hpaid_d : fmean (fun u => (slot u).p * (slot u).d) =
      P.β * (finiteB1TriangleMoment tri wt hwt).mass)
    (htop_d : fmean (fun u => (slot u).hit) = P.D)
    (htop_p : fmean (fun u => (slot u).p * (slot u).hit) =
      P.D - (B1.markedProfile P (finiteB1TriangleMoment tri wt hwt)).c)
    (hstar_gamma : (B1.markedProfile P (finiteB1TriangleMoment tri wt hwt)).Γ =
      fmean (fun u => max (P.A - (slot u).p) 0))
    (hstar_excess : fmean (fun u => max ((slot u).p - P.A) 0) =
      (B1.markedProfile P (finiteB1TriangleMoment tri wt hwt)).Eall)
    {θ H₀ : Rat} (hθ : P.F / 2 ≤ θ) (hθ' : θ ≤ P.F)
    (hH₀ : H₀ ≤ (finiteB1TriangleMoment tri wt hwt).eval B1.Triangle.hRate) :
    let μ := finiteB1TriangleMoment tri wt hwt
    let prof := B1.markedProfile P μ
    let low := fmean (fun u => (slot u).hit * max (P.A - (slot u).p) 0)
    prof.Aright θ ≤ prof.Aleft θ ∧
    prof.Bfloor H₀ ≤ low ∧
    prof.C3right ≤ prof.V := by
  have hrows := finite_b1_topRows hP hn slot tri wt hwt hmarg hmean_d hmean_p hpaid_d
    htop_d htop_p hstar_gamma hstar_excess
  exact ⟨B1.theoremA hP _ hrows hθ hθ',
         B1.theoremB hP _ hrows hH₀,
         B1.theoremC3 hP _ hrows⟩

end FiniteB1Bridge

/-! ## Section 5: Explicit Isolation of the Analytic Weak-Compactness Boundary (`n → ∞`) -/

section AnalyticBoundary

/-- Rational-root obstruction in the septic root bracket `[yLo, yHi]`:
if `r : Rat` lies in `[yLo, yHi]` and `Erdos1033.P r = 0`, then `r.den ∣ 384`, forcing
`384 * r` to be an integer strictly between `562` and `563` — impossible! -/
theorem no_rational_root_in_y0_bracket (r : Rat)
    (hlo : (Erdos1033.yLo : Rat) ≤ r) (hhi : r ≤ (Erdos1033.yHi : Rat)) :
    Erdos1033.P r ≠ 0 := by
  intro hroot
  have hpos : (r.den : Int) > 0 := Int.natCast_pos.mpr r.den_pos
  have hreq : r = (r.num : Rat) / (r.den : Rat) := by
    have hc : ((r.den : Int) : Rat) = (r.den : Rat) := rfl
    rw [← hc, ← Rat.divInt_eq_div, Rat.num_divInt_den]
  have hcl : (Erdos1033.cleared r.num (r.den : Int) : Rat) = 0 := by
    rw [Erdos1033.clearedIdentity r.num (r.den : Int) hpos]
    have hcast : ((r.den : Int) : Rat) = (r.den : Rat) := rfl
    rw [hcast, ← hreq, hroot]; grind only
  have hclInt : Erdos1033.cleared r.num (r.den : Int) = 0 := by
    exact Rat.intCast_inj.mp hcl
  -- Every term except `384 * k^7` in `cleared k d` is divisible by `d`, so `d ∣ 384 * k^7`.
  have hdvd_int : (r.den : Int) ∣ 384 * r.num ^ 7 := by
    refine ⟨-(1744 * r.num ^ 6 - 832 * r.num ^ 5 * (r.den : Int) -
      86712 * r.num ^ 4 * (r.den : Int) ^ 2 + 379016 * r.num ^ 3 * (r.den : Int) ^ 3 -
      697963 * r.num ^ 2 * (r.den : Int) ^ 4 + 617212 * r.num * (r.den : Int) ^ 5 -
      215708 * (r.den : Int) ^ 6), ?_⟩
    unfold Erdos1033.cleared at hclInt
    grind only
  have hdvd_nat : r.den ∣ 384 * r.num.natAbs ^ 7 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_int
    have h384 : Int.natAbs 384 = 384 := rfl
    simpa only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, h384] using h1
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ 7) :=
    (Nat.Coprime.symm r.reduced).pow_right 7
  have hden_dvd : r.den ∣ 384 := hcop.dvd_of_dvd_mul_right hdvd_nat
  obtain ⟨q, hq⟩ := hden_dvd
  -- Then `384 * r = (r.num * q : Int)` is an integer strictly between `562` and `563`!
  let m : Int := r.num * (q : Int)
  have h384r : (384 : Rat) * r = (m : Rat) := by
    rw [hreq]
    have hqR : (384 : Rat) = (r.den : Rat) * (q : Rat) := by
      have : ((384 : Nat) : Rat) = (r.den : Rat) * (q : Rat) := by
        rw [← Rat.natCast_mul, ← hq]
      exact this
    have hd_nz : (r.den : Rat) ≠ 0 := by
      have := Rat.natCast_pos.mpr r.den_pos; grind only
    have hcancel := Rat.mul_inv_cancel (r.den : Rat) hd_nz
    dsimp [m]
    rw [hqR, Rat.intCast_mul, Rat.div_def]
    have hqCast : ((q : Int) : Rat) = (q : Rat) := rfl
    rw [hqCast]; grind only
  have hlo384 : (562 : Rat) < (384 : Rat) * (Erdos1033.yLo : Rat) := by decide +kernel
  have hhi384 : (384 : Rat) * (Erdos1033.yHi : Rat) < (563 : Rat) := by decide +kernel
  have hm_lo : (562 : Rat) < (m : Rat) := by rw [← h384r]; grind only
  have hm_hi : (m : Rat) < (563 : Rat) := by rw [← h384r]; grind only
  have h1 : (562 : Int) < m := Rat.intCast_lt_intCast.mp hm_lo
  have h2 : m < (563 : Int) := Rat.intCast_lt_intCast.mp hm_hi
  omega

/-- Consequence for literal finite simple graphs: because `(finGraphNormalized G he).β` is
always rational `(n * maxTriDegSum) / (4 * e)`, no single finite graph on `Fin n` can attain
the irrational septic root `y₀`, showing concretely why passing to an `n → ∞` graphon limit is
mathematically necessary for extremal attainment. -/
theorem no_finite_graph_attains_septic_root {n : Nat} (G : FinGraph n)
    (he : n ^ 2 < 4 * G.edgeCount)
    (hlo : (Erdos1033.yLo : Rat) ≤ (finGraphNormalized G he).β)
    (hhi : (finGraphNormalized G he).β ≤ (Erdos1033.yHi : Rat)) :
    Erdos1033.P (finGraphNormalized G he).β ≠ 0 :=
  no_rational_root_in_y0_bracket (finGraphNormalized G he).β hlo hhi

/-- Exact minimal analytic boundary separating finite-`n` combinatorics (Sections 1–4, fully
proved in pure Lean 4) from the `n → ∞` graphon-limit / weak-* KKT step (`3126` §§2–2.2):
1. Cut-norm / Szemerédi weak-compactness extracting a minimizing selected graphon with
   positive triangle density (backed by the finite-`n` uniform floor `8 * δ₀^3 ≤ T(K)`
   already proved in `stepKernel_attainment_floor`).
2. Hahn–Banach separation on the attaining limit producing the common star price `p ∈ L^∞`,
   bottom-twin spoke `f` / price `q`, and marked-triangle limit measure feeding
   `MasterGlue.Selected` (whose `StarLaws` then follow purely algebraically via
   `MasterGlue.s2_star_filling`). -/
structure AnalyticCompactnessBoundary (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] (y₀ : F) where
  Cand : Type
  profile : Cand → MasterGlue.Profile F
  rootLower : ∀ j, FiniteBridge.scalar F (FiniteBridge.rootBox j).lo ≤ y₀
  rootUpper : y₀ < 1463878 / 1000000
  /-- Weak-compactness & variational selection: any finite normalized step kernel
  (`E(K) = 1/4`, `T(K) ≥ 8 δ₀^3 > 0` when `β < 3/2`) induces a selected limit profile
  with no larger cap. -/
  extractLimit : ∀ a : NormalizedCandidate, ∃ c : Cand, (profile c).β ≤ FiniteBridge.scalar F a.β
  /-- Variational KKT / S2–S4 extraction on any active limit profile (`263/182 < β < y₀`). -/
  selected : ∀ c : Cand, MasterGlue.Active (profile c) y₀ → MasterGlue.Selected (profile c)

/-- End-to-end bridge from literal `FinGraph n` (`4 * e(G) > n^2`) to the full Erdős 1033
lower bound at every bisection precision `j : Nat`:
- Sections 1–2 (pure finite-`n` Mantel, `1/4`-thinning, and uniform attainment floor, PROVED)
- + `AnalyticCompactnessBoundary` (isolated `n → ∞` graphon limit + KKT selection)
- + `MasterGlue.erdos1033_from_leaves` (PROVED in `MasterGlueExhaustion.lean`). -/
theorem finite_graph_lower_bound_from_boundary
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] {y₀ : F}
    (B : AnalyticCompactnessBoundary F y₀)
    (refute : ∀ c : B.Cand, (B.profile c).β < y₀ → MasterGlue.Refutations (B.profile c) y₀)
    {n : Nat} (G : FinGraph n) (he : n ^ 2 < 4 * G.edgeCount) (j : Nat) :
    (FiniteBridge.rootBox j).lo ≤ (n : Rat) * (G.maxTriDegSum : Rat) / (4 * (G.edgeCount : Rat)) ∧
    (FiniteBridge.rootBox j).lo ≤ (G.maxTriDegSum : Rat) / (n : Rat) := by
  have hno_limit : ¬ ∃ c : B.Cand, (B.profile c).β < y₀ :=
    MasterGlue.erdos1033_from_leaves B.profile y₀ B.rootUpper B.selected refute
  have hcont : FiniteBridge.ContinuousNormalizedContradiction :=
    FiniteBridge.continuous_of_master (fun c => (B.profile c).β) y₀
      B.rootLower B.extractLimit hno_limit
  have he' : n ^ 2 / 4 < (toSimpleGraph G).edgeCount := by
    rw [toSimpleGraph_edgeCount]; exact (mantel_threshold_iff G).mp he
  have hlb := FiniteBridge.finite_lower_bound hcont (toSimpleGraph G) he' j
  rw [toSimpleGraph_maxTriDegSum, toSimpleGraph_edgeCount] at hlb
  have hrat_le : (n : Rat) * (G.maxTriDegSum : Rat) / (4 * (G.edgeCount : Rat)) ≤
      (G.maxTriDegSum : Rat) / (n : Rat) := by
    obtain ⟨hn, hepos, _, _, _, _, _, _, _⟩ := mantel_triangle_existence G he
    obtain ⟨_, hlam_lt1, _, hmatch⟩ := thinning_bounds G he
    have hep : (0 : Rat) < 4 * (G.edgeCount : Rat) := by
      have := Rat.natCast_pos.mpr hepos; grind only
    rw [hmatch hep]
    have hnn : 0 ≤ (G.maxTriDegSum : Rat) / (n : Rat) := by
      have hnp : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
      exact (le_div_iff_pos hnp).mpr (by have := Rat.natCast_nonneg (a := G.maxTriDegSum); grind only)
    have := OrderedRing.mul_le_mul_of_nonneg_right (Rat.le_of_lt hlam_lt1) hnn
    grind only
  exact ⟨hlb, Rat.le_trans hlb hrat_le⟩

end AnalyticBoundary

end Erdos1033.FiniteGraphToStarLaws
