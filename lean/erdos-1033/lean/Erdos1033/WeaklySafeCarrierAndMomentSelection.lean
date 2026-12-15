import Erdos1033.HalfSupportToMarkedInputsBridge

/-!
# Weakly-Safe Carrier Farkas, Lexicographic Degree-Moment Selection, and Minimum-Twin Reduction

Three finite-dimensional variational results on positive-support half-density
step-graphon maximizers, proved strictly in pure core Lean over `Real1033`:

1. **Weakly-Safe Carrier Farkas (`weakly_safe_carrier_kkt`, `reprice_on_weakly_safe_carrier`)**:
   On any positive-mass `JointMax β (μ, W)` with `0 < β`, and any symmetric
   carrier `C ⊇ supp(W)` whose carrier triples all satisfy `slots t d ≤ β`
   (explicitly allowing newly tight carrier triples outside `supp(W)`), conic
   Farkas over carrier-tight triples yields a stationary cyclic weight table `v`
   with `CarrierKKT` (nonnegative prices, carrier pair signs, mass balance, paid
   degree, and constant `rowCost = density - β * s'`). At `density = 1/2` and
   `β < 3/2`, symmetry against any old stationary price `p` forces `s' = s`,
   `mean μ (p' - p) = 0`, and `W (p' - p) = 0`.
2. **Lexicographic Degree-Moment Selection & Price Invariance (Finite `2935`)**:
   Using compactness (`feasible_compact`) and continuity of every degree moment
   `degMoment X k = mean X.1 (fun i => (degree X.1 X.2 i)^k)`, there exists a
   lexicographically moment-maximal `LexSelected β Y` (maximizing `M_2, M_3, …`).
   At `density = 1/2` and `β < 3/2`, any `JointMax β` with a low vertex (`d ≤ β/3`)
   has `M_2 > 1/4`, forcing every `LexSelected` maximizer to contain an occupied
   triangle (hence a low vertex and `HalfSupport`). For any `g` with `mean μ g = 0`
   and `W g = 0` on a positive-support `LexSelected` maximizer, two-sided mass
   reweighting `(1 ± δ g) μ` preserves degrees, feasibility, and density, forcing
   all moments `mean μ (g * d^j) = 0` and (by Lagrange polynomial elimination)
   identical total price mass on every degree level and every degree band
   `B : R → Prop`.
3. **Minimum-Twin Reduction & Unconditional `unique_bottom_marked` Trigger**:
   Every `EqualRowCostFaceKKT` with `β < 3/2` unconditionally satisfies the
   opposite-edge bound `0 < W j k → d_j + d_k ≤ β - minDeg` via the positive
   `(1 - p)`-weighted common-neighbor count `(3 - 2β)s > 0`. Collapsing the
   entire minimum-degree class `L` into one twin cell of mass `μ(L)` preserves
   all degrees, density, every degree moment, `JointMax`, and `LexSelected`,
   produces a feasible collapsed step-graphon unconditionally for every
   `β ≤ 14641/10000` (including all `β < realY0`, and for general `β < 3/2`
   whenever `2*m + D ≤ β` or `L` is independent), triggers
   `HalfSupportToMarkedInputsBridge.unique_bottom_marked` unconditionally (3 of 4
   `MarkedGeometry` inputs), and yields exact pointwise bottom-price invariance
   `p' (botAnchor) = p (botAnchor)` under every weakly-safe carrier repricing.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

noncomputable section
namespace Erdos1033.WeaklySafeCarrierAndMomentSelection

open Lean.Grind Classical Real1033Compactness FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT
open SimplexMassMaximizerRowCost HalfDensityMaximizerBridge
open StepKKTToMasterSelectedBridge
open SupportIndexedMarkLawsAndMoments HalfSupportToMarkedInputsBridge
open MasterGlue UpperCutoffAndLowerStripBridge
open EndToEndBridgeV3 (realY0)

local notation "R" => Real1033

/-!
================================================================================
SECTION 0: COMMON ALGEBRAIC & LIMIT HELPERS
================================================================================
-/

section Helpers

variable {n : Nat}

private theorem linR (μ f g : Mass n) (a b : R) :
    mean μ (fun i => a * f i + b * g i) = a * mean μ f + b * mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => a * (μ i * f i) + b * (μ i * g i)) (fun _ => by grind only),
    fsum_add, fsum_scale, fsum_scale]

private theorem linL (u v f : Mass n) (a b : R) :
    mean (fun i => a * u i + b * v i) f = a * mean u f + b * mean v f := by
  unfold mean
  rw [fsum_congr (g := fun i => a * (u i * f i) + b * (v i * f i)) (fun _ => by grind only),
    fsum_add, fsum_scale, fsum_scale]

private theorem affineR (μ f g : Mass n) (t : R) :
    mean μ (fun i => f i + t * g i) = mean μ f + t * mean μ g := by
  simpa only [Semiring.one_mul] using linR μ f g 1 t

private theorem affineL (μ v f : Mass n) (t : R) :
    mean (massRay μ v t) f = mean μ f + t * mean v f := by
  unfold massRay
  simpa only [Semiring.one_mul] using linL μ v f 1 t

private theorem mean_const_eq (μ : Mass n) (one : fsum μ = 1) (b : R) :
    mean μ (fun _ => b) = b := by
  unfold mean
  rw [fsum_congr (g := fun i => b * μ i) (fun _ => by grind only), fsum_scale, one, Semiring.mul_one]

private theorem mean_zero_right (μ : Mass n) : mean μ (fun _ => 0) = 0 := by
  unfold mean; simp only [Semiring.mul_zero, fsum_const]

private theorem mean_zero_left (f : Mass n) : mean (fun _ => 0) f = 0 := by
  unfold mean; simp only [Semiring.zero_mul, fsum_const, Semiring.mul_zero]

private theorem mean_one_right (μ : Mass n) : mean μ (fun _ => 1) = fsum μ := by
  unfold mean; simp only [Semiring.mul_one]

private theorem mean_scale_right (μ f : Mass n) (a : R) :
    mean μ (fun i => a * f i) = a * mean μ f := by
  simpa only [Semiring.zero_mul, AddCommMonoid.add_zero] using linR μ f f a 0

private theorem mean_add_right (μ f g : Mass n) :
    mean μ (fun i => f i + g i) = mean μ f + mean μ g := by
  simpa only [Semiring.one_mul] using linR μ f g 1 1

private theorem mean_sub_right (μ f g : Mass n) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  have h := linR μ f g 1 (-1)
  have eq : (fun i => f i - g i) = (fun i => 1 * f i + (-1) * g i) :=
    funext fun _ => by grind only
  rw [eq, h]; grind only

private theorem mean_swap_eq (μ : Mass n) (f : Fin n → Fin n → R) :
    mean μ (fun i => mean μ (f i)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (μ i) (fun j => μ j * f i j)).symm), fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; apply fsum_congr; intro i; grind only

private theorem mean_mono_nn {μ f g : Mass n} (nn : ∀ i, 0 ≤ μ i) (h : ∀ i, f i ≤ g i) :
    mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (nn i)

private theorem mean_bounds_unit {μ : Mass n} (s : Simplex μ) {f : Mass n}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ mean μ f ∧ mean μ f ≤ 1 := by
  refine ⟨fsum_nonneg fun i => OrderedRing.mul_nonneg (s.1 i) (hf i).1, ?_⟩
  rw [← s.2]
  exact fsum_mono fun i => by
    simpa only [Semiring.mul_one] using OrderedRing.mul_le_mul_of_nonneg_left (hf i).2 (s.1 i)

private theorem density_bounds_step {X : Step n} {β : R} (h : FeasibleSimplexStep n β X) :
    0 ≤ density X.1 X.2 ∧ density X.1 X.2 ≤ 1 :=
  mean_bounds_unit h.1 fun i => mean_bounds_unit h.1 (h.2.2.1 i)

private theorem sumLimit {f : Nat → Mass n} {g : Mass n}
    (h : ∀ i, Tendsto (fun m => f m i) (g i)) : Tendsto (fun m => fsum (f m)) (fsum g) := by
  unfold fsum
  generalize List.finRange n = l
  induction l with
  | nil => exact tendsto_const 0
  | cons i l ih => exact tendsto_add (h i) ih

private theorem mulLimit {f g : Nat → R} {a b : R} (hf : Tendsto f a) (hg : Tendsto g b) :
    Tendsto (fun m => f m * g m) (a * b) := by
  have small : Tendsto (fun m => (f m - a) * (g m - b)) 0 := by
    intro ε he
    obtain ⟨N, hN⟩ := hf 1 OrderedRing.zero_lt_one
    obtain ⟨M, hM⟩ := hg ε he
    refine ⟨N + M, fun m hm => ?_⟩
    have h := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt (hN m (by omega)))
      (absR_nonneg (g m - b))
    rw [show (f m - a) * (g m - b) - 0 = (f m - a) * (g m - b) by grind only, absR_mul]
    rw [Semiring.one_mul] at h
    exact Std.lt_of_le_of_lt h (hM m (by omega))
  have cv := tendsto_add (tendsto_add small (tendsto_const_mul b hf)) (tendsto_const_mul a hg)
  have cv' := tendsto_sub cv (tendsto_const (a * b))
  have eqn : (0 + b * a + a * b) - (a * b) = a * b := by grind only
  rw [eqn] at cv'
  exact tendsto_congr (fun _ => by grind only) cv'

private theorem meanLimit {u f : Nat → Mass n} {μ g : Mass n}
    (hu : ∀ i, Tendsto (fun m => u m i) (μ i)) (hf : ∀ i, Tendsto (fun m => f m i) (g i)) :
    Tendsto (fun m => mean (u m) (f m)) (mean μ g) :=
  sumLimit fun i => mulLimit (hu i) (hf i)

private def tiny (k : Nat) : R := ((k + 1 : Nat) : R)⁻¹

private theorem tiny_pos (k : Nat) : 0 < tiny k :=
  Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.pos_natCast_of_pos _ (Nat.zero_lt_succ k))

private theorem tiny_lim : Tendsto tiny 0 := by
  intro ε he
  obtain ⟨N, hN⟩ := archimedean ε⁻¹
  refine ⟨N, fun k hk => absR_lt_iff.mpr ⟨by have := tiny_pos k; grind only, ?_⟩⟩
  have lt : (N : R) < ((k + 1 : Nat) : R) :=
    Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hk))
  have dn : (0 : R) < ((k + 1 : Nat) : R) := OrderedRing.pos_natCast_of_pos _ (Nat.zero_lt_succ k)
  have inv := Field.inv_mul_cancel (a := ((k + 1 : Nat) : R)) (Ne.symm (Std.ne_of_lt dn))
  have can := Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt he))
  have gap := OrderedRing.mul_lt_mul_of_pos_left (Std.lt_trans hN lt) he
  apply Std.not_le.mp; intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_right bad (Std.le_of_lt dn)
  unfold tiny at this; grind only

private def Tail (P : Nat → Prop) := ∃ N, ∀ k ≥ N, P k
private theorem tAll {P : Nat → Prop} (h : ∀ k, P k) : Tail P := ⟨0, fun k _ => h k⟩
private theorem tBoth {P Q : Nat → Prop} (a : Tail P) (b : Tail Q) :
    Tail (fun k => P k ∧ Q k) := by
  obtain ⟨N, h⟩ := a; obtain ⟨M, g⟩ := b
  exact ⟨N + M, fun k hk => ⟨h k (by omega), g k (by omega)⟩⟩
private theorem tMap {P Q : Nat → Prop} (h : Tail P) (f : ∀ k, P k → Q k) : Tail Q := by
  obtain ⟨N, hN⟩ := h; exact ⟨N, fun k hk => f k (hN k hk)⟩
private theorem tFin {m : Nat} {P : Nat → Fin m → Prop} (h : ∀ i, Tail (fun k => P k i)) :
    Tail (fun k => ∀ i, P k i) := by
  have aux (l : List (Fin m)) : Tail (fun k => ∀ i ∈ l, P k i) := by
    induction l with
    | nil => exact tAll (by simp)
    | cons i l ih => exact tMap (tBoth (h i) ih) fun _ hh j hj =>
        (List.mem_cons.mp hj).elim (fun e => e ▸ hh.1) (hh.2 j)
  exact tMap (aux (List.finRange m)) fun _ hh i => hh i (List.mem_finRange _)

private theorem ltTail {u : Nat → R} {a b : R} (cv : Tendsto u a) (lt : a < b) :
    Tail (fun k => u k < b) := by
  obtain ⟨N, hN⟩ := cv (b - a) (by grind only)
  exact ⟨N, fun k hk => by have := (absR_lt_iff.mp (hN k hk)).2; grind only⟩

private theorem posTail {u : Nat → R} {a : R} (cv : Tendsto u a) (p : 0 < a) :
    Tail (fun k => 0 < u k) := by
  obtain ⟨N, hN⟩ := cv a p
  exact ⟨N, fun k hk => by have := (absR_lt_iff.mp (hN k hk)).1; grind only⟩

private theorem affLim (a b : R) : Tendsto (fun k => a + tiny k * b) a := by
  have h := tendsto_add (tendsto_const a) (mulLimit tiny_lim (tendsto_const b))
  simpa only [Semiring.zero_mul, AddCommMonoid.add_zero] using h

private theorem slotsRay (μ v : Mass n) (W H : Kernel n R) (t : R) (q : Triple n) :
    slots q (degree (massRay μ v t) (perturb W H t)) =
      slots q (degree μ W) + t * (slots q (degSlope μ v W H) + t * slots q (degree v H)) := by
  simp only [slots, degree_ray]; grind only

private theorem atoms_congr_r {I : Type} (xs : List (R × I)) {f g : I → R}
    (h : ∀ z ∈ xs, f z.2 = g z.2) : atoms xs f = atoms xs g := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change z.1 * f z.2 + atoms xs f = z.1 * g z.2 + atoms xs g
    rw [h z (by simp), ih (fun w hw => h w (by simp [hw]))]

private theorem atoms_zero_r {I : Type} (xs : List (R × I)) : atoms xs (fun _ => (0 : R)) = 0 := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change z.1 * 0 + atoms xs (fun _ => 0) = 0
    rw [ih, Semiring.mul_zero]; grind only

private theorem atoms_const_r {I : Type} (xs : List (R × I)) (c : R) :
    atoms xs (fun _ => c) = c * atoms xs (fun _ => 1) := by
  induction xs with
  | nil => change 0 = c * 0; grind only
  | cons z xs ih =>
    change z.1 * c + atoms xs (fun _ => c) = c * (z.1 * 1 + atoms xs (fun _ => 1))
    rw [ih]; grind only

private theorem atoms_nonneg_r {I : Type} (xs : List (R × I)) {f : I → R}
    (h : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 ≤ f z.2) : 0 ≤ atoms xs f := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons z xs ih =>
    have hz := h z (by simp)
    have h1 := OrderedRing.mul_nonneg hz.1 hz.2
    have h2 := ih (fun w hw => h w (by simp [hw]))
    change 0 ≤ z.1 * f z.2 + atoms xs f; grind only

private theorem atoms_le_r {I : Type} (xs : List (R × I)) {f g : I → R}
    (h : ∀ z ∈ xs, 0 ≤ z.1 ∧ f z.2 ≤ g z.2) : atoms xs f ≤ atoms xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons z xs ih =>
    have a := h z (by simp)
    exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left a.2 a.1)
      (ih fun w hw => h w (by simp [hw]))

private theorem atoms_tab_r {T : Type} {d : Nat} (y : Mass d) (r : Fin d → T) (f : T → R) :
    atoms ((List.finRange d).map fun i => (y i, r i)) f = fsum (fun i => y i * f (r i)) := by
  unfold fsum; generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (fun z => y i * f (r i) + z) ih

private def takeLeft {T U : Type} (l : List (R × (T ⊕ U))) : List (R × T) :=
  l.filterMap fun (a, t) => match t with
    | .inl x => some (a, x)
    | .inr _ => none

private theorem left_atoms {T U : Type} (l : List (R × (T ⊕ U))) (f : T → R) :
    atoms (takeLeft l) f = atoms l (Sum.elim f (fun _ => 0)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨a, t | u⟩ := z
    · exact congrArg (fun q => a * f t + q) ih
    · change atoms (takeLeft l) f = a * 0 + atoms l (Sum.elim f (fun _ => 0))
      rw [ih, Semiring.mul_zero, AddCommMonoid.zero_add]

private theorem left_support {T U : Type} (l : List (R × (T ⊕ U))) :
    ∀ z ∈ takeLeft l, (z.1, Sum.inl z.2) ∈ l := by
  induction l with
  | nil => simp [takeLeft]
  | cons z l ih =>
    obtain ⟨a, t | u⟩ := z
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ hw)
    · exact fun w hw => List.mem_cons_of_mem _ (ih w hw)

private theorem index_of_mem {T : Type} {l : List T} {a : T} (h : a ∈ l) :
    ∃ i : Fin l.length, l.get i = a := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h; exact ⟨⟨i, hi⟩, e⟩

private def delta (a i : Fin n) : R := if a = i then 1 else 0
private def transfer (a b : Fin n) : Mass n := fun i => delta a i - delta b i

private theorem delta_eval (a : Fin n) (f : Mass n) : mean (delta a) f = f a :=
  fsum_indicator_mul a f

private theorem transfer_eval (a b : Fin n) (f : Mass n) : mean (transfer a b) f = f a - f b := by
  have lin := linL (delta a) (delta b) f 1 (-1)
  rw [delta_eval, delta_eval] at lin
  have eq : transfer a b = (fun i => 1 * delta a i + (-1) * delta b i) :=
    funext fun _ => by unfold transfer; grind only
  rw [eq, lin]; grind only

private theorem transfer_zero (a b : Fin n) : fsum (transfer a b) = 0 := by
  have h := transfer_eval a b (fun _ => 1); rw [mean_one_right] at h; grind only

private theorem conicDual {T : Type} {d : Nat} (ts : List T) (B : T → Mass d) (c : Mass d)
    (no : ∀ x : Mass d, (∀ i, 0 ≤ x i) → (∀ t ∈ ts, mean (B t) x ≤ 0) → mean c x ≤ 0) :
    ∃ w : List (R × T), (∀ z ∈ w, 0 ≤ z.1 ∧ z.2 ∈ ts) ∧ ∀ i, c i ≤ atoms w (fun t => B t i) := by
  let l : List (T ⊕ Fin d) := ts.map Sum.inl ++ (List.finRange d).map Sum.inr
  let row : T ⊕ Fin d → Mass d := Sum.elim B (fun i k => -(delta i k))
  let M := fun (i : Fin l.length) => row (l.get i)
  obtain ⟨y, hy, eq⟩ := (farkas M c).mp (by
    rintro ⟨x, hx, pos⟩
    apply (Std.not_lt_of_ge (no x ?_ ?_)) pos
    · intro i
      obtain ⟨k, e⟩ := index_of_mem (l := l) (a := Sum.inr i) (by simp [l])
      have h := hx k; change mean (row (l.get k)) x ≤ 0 at h
      rw [e] at h; change mean (fun j => -(delta i j)) x ≤ 0 at h
      have rule := linL (delta i) (delta i) x (-1) 0
      have ar : (fun j => -(delta i j)) = (fun j => (-1 : R) * delta i j + 0 * delta i j) :=
        funext fun _ => by grind only
      rw [ar, rule, delta_eval] at h; grind only
    · intro t ht
      obtain ⟨k, e⟩ := index_of_mem (l := l) (a := Sum.inl t) (by simp [l, ht])
      have h := hx k; change mean (row (l.get k)) x ≤ 0 at h; rw [e] at h; exact h)
  let u := (List.finRange l.length).map fun i => (y i, l.get i)
  have supp (z) (hz : z ∈ u) : 0 ≤ z.1 ∧ z.2 ∈ l := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact ⟨hy i, List.get_mem ..⟩
  refine ⟨takeLeft u, fun z hz => ?_, fun i => ?_⟩
  · have h := supp _ (left_support u z hz)
    exact ⟨h.1, by simpa [l] using h.2⟩
  · rw [left_atoms]
    have le := atoms_le_r u (f := fun z => row z i) (g := Sum.elim (fun t => B t i) (fun _ => 0))
      (by rintro ⟨a, t | j⟩ hz
          · exact ⟨(supp _ hz).1, Std.le_refl _⟩
          · refine ⟨(supp _ hz).1, ?_⟩; change -delta j i ≤ 0
            unfold delta; split <;> grind only)
    rw [atoms_tab_r] at le
    exact (eq i) ▸ le

private theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  rcases Std.le_total (a := (0 : R)) (b := x) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind only) (show 0 ≤ -x by grind only)
    grind only

private theorem sq_pos_of_ne_zero {x : R} (hne : x ≠ 0) : 0 < x * x := by
  rcases Std.lt_trichotomy x 0 with hlt | heq | hgt
  · have := OrderedRing.mul_pos (show 0 < -x by grind only) (show 0 < -x by grind only)
    grind only
  · exact (hne heq).elim
  · exact OrderedRing.mul_pos hgt hgt

private theorem fsum_image_eq {r K : Nat} (e : Fin r → Fin K) (inj : ∀ a b, e a = e b → a = b)
    (P : Fin K → Prop) (img : ∀ i, P i ↔ ∃ j, e j = i) (g : Fin K → R) :
    fsum (fun j : Fin r => g (e j)) = fsum (fun i : Fin K => if P i then g i else 0) := by
  have slice (i : Fin K) :
      (fsum fun j : Fin r => if e j = i then g (e j) else 0) = if P i then g i else 0 := by
    by_cases hP : P i
    · rw [ite_eq_left hP]
      obtain ⟨q, rfl⟩ := (img i).mp hP
      calc
        _ = fsum (fun j : Fin r => if q = j then g (e q) else 0) := by
          apply fsum_congr; intro j
          by_cases eq : q = j
          · subst j; simp only [ite_true]
          · have neq : e j ≠ e q := fun x => eq (inj _ _ x).symm
            simp only [eq, neq, ite_false]
        _ = g (e q) := fsum_indicator q _
    · rw [ite_eq_right hP]
      have off (j : Fin r) : e j ≠ i := fun x => hP ((img i).mpr ⟨j, x⟩)
      simp only [off, ite_false, fsum_const, Semiring.mul_zero]
  calc
    fsum (fun j : Fin r => g (e j))
      = fsum (fun j : Fin r => fsum fun i : Fin K => if e j = i then g (e j) else 0) :=
          fsum_congr fun j => (fsum_indicator (e j) (g (e j))).symm
    _ = fsum (fun i : Fin K => fsum fun j : Fin r => if e j = i then g (e j) else 0) :=
          fsum_swap _
    _ = fsum (fun i : Fin K => if P i then g i else 0) := fsum_congr slice

private theorem fsum_succ_split {r : Nat} (f : Fin (r + 1) → R) :
    fsum f = f 0 + fsum (fun j : Fin r => f j.succ) := by
  have h1 : fsum f =
      fsum (fun u : Fin (r + 1) =>
        (if (0 : Fin (r + 1)) = u then f 0 else 0) +
        (if (0 : Fin (r + 1)) ≠ u then f u else 0)) := by
    apply fsum_congr; intro u
    by_cases hu : (0 : Fin (r + 1)) = u
    · subst u; simp only [ite_true, ne_eq, not_true_eq_false, ite_false]; grind only
    · simp only [hu, ite_false, ne_eq, not_false_eq_true, ite_true]; grind only
  rw [h1, fsum_add, fsum_indicator]
  have h2 := fsum_image_eq (e := Fin.succ)
    (fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (P := fun u : Fin (r + 1) => (0 : Fin (r + 1)) ≠ u)
    (fun u => by
      constructor
      · intro hne
        cases u with
        | mk v hv =>
          cases v with
          | zero => exact (hne rfl).elim
          | succ w => exact ⟨⟨w, Nat.lt_of_succ_lt_succ hv⟩, rfl⟩
      · rintro ⟨j, rfl⟩ h
        exact Nat.succ_ne_zero j.1 (congrArg Fin.val h).symm)
    f
  rw [h2]; congr 1; apply fsum_congr; intro u
  by_cases hu : (0 : Fin (r + 1)) ≠ u
  · exact (ite_eq_left hu).trans (ite_eq_left hu).symm
  · exact (ite_eq_right hu).trans (ite_eq_right hu).symm

end Helpers

/-!
================================================================================
SECTION 1: WEAKLY-SAFE CARRIER FARKAS AND REPRICING INVARIANCE
================================================================================
-/

section WeaklySafeCarrierFarkas

variable {n : Nat}

/-- A symmetric carrier `C` containing `supp(W)` whose carrier triples all have
degree sum at most `β`, explicitly permitting newly tight carrier triples. -/
structure WeaklySafeCarrier (μ : Mass n) (W : Kernel n R) (β : R) (C : Mask n) : Prop where
  symm : Mirrored C
  contains : ∀ i j, 0 < W i j → C i j
  safe : ∀ t, TriangleOn C t → slots t (degree μ W) ≤ β

/-- A triple on the carrier `C` achieving equality `slots t d = β` (need not be
occupied in `W`). -/
def CarrierTight (μ : Mass n) (W : Kernel n R) (β : R) (C : Mask n) (t : Triple n) : Prop :=
  TriangleOn C t ∧ slots t (degree μ W) = β

/-- First-order box-admissible kernel perturbations supported on the carrier `C`. -/
structure CarrierBox (W : Kernel n R) (C : Mask n) (H : Kernel n R) : Prop where
  symm : Symmetric H
  lower : ∀ i j, C i j → W i j = 0 → 0 ≤ H i j
  upper : ∀ i j, W i j = 1 → H i j ≤ 0
  frozen : ∀ i j, ¬ C i j → H i j = 0

/-- Complementary pair signs on a carrier `C`. -/
structure CarrierPairSigns (W : Kernel n R) (C : Mask n) (p : Mass n) : Prop where
  occupied : ∀ i j, 0 < W i j → p i + p j ≤ 1
  nonfull : ∀ i j, C i j → W i j < 1 → 1 ≤ p i + p j

theorem CarrierPairSigns.fractional {W : Kernel n R} {C : Mask n} {p : Mass n}
    (ws : ∀ i j, 0 < W i j → C i j) (sg : CarrierPairSigns W C p)
    {i j : Fin n} (hpos : 0 < W i j) (hnf : W i j < 1) : p i + p j = 1 :=
  Std.le_antisymm (sg.occupied i j hpos) (sg.nonfull i j (ws i j hpos) hnf)

theorem CarrierPairSigns.filling {W : Kernel n R} {C : Mask n} {p : Mass n}
    (box : Box W) (sg : CarrierPairSigns W C p) (a i : Fin n) :
    (C a i → p i < 1 - p a → W a i = 1) ∧ (1 - p a < p i → W a i = 0) := by
  constructor
  · intro hC hlt
    apply Std.le_antisymm (box a i).2
    apply Std.not_lt.mp; intro hnf
    have := sg.nonfull a i hC hnf; grind only
  · intro hgt
    apply Std.le_antisymm _ (box a i).1
    apply Std.not_lt.mp; intro hpos
    have := sg.occupied a i hpos; grind only

/-- Full stationary KKT certificate on a weakly-safe carrier `C`, allowing mass
on all `CarrierTight` triples. -/
structure CarrierKKT (μ : Mass n) (one : fsum μ = 1) (W : Kernel n R) (β : R)
    (C : Mask n) (w : List (R × Triple n)) : Prop where
  support : ∀ z ∈ w, 0 ≤ z.1 ∧ CarrierTight μ W β C z.2
  table : ∀ t, 0 ≤ weightAt w t ∧ (¬ CarrierTight μ W β C t → weightAt w t = 0)
  rotation : ∀ t, weightAt w (rotate t) = weightAt w t
  prices : ∀ i, 0 ≤ price μ w i ∧
    price μ w i = (3 / μ i) * fsum fun j => fsum fun k => weightAt w (i, j, k)
  signs : CarrierPairSigns W C (price μ w)
  total : totalMarkedMass w = tripleIntegral (weightAt w) (fun _ => 1)
  balance : mean μ (price μ w) = 3 * totalMarkedMass w
  paid : mean μ (fun i => price μ w i * degree μ W i) = β * totalMarkedMass w
  rowConst : ∀ i, rowCost μ W (price μ w) i = density μ W - β * totalMarkedMass w

/-- Every `Compatible` opening face `A` induces a `WeaklySafeCarrier` on `Allowed W A`. -/
theorem compatible_weaklySafe {μ : Mass n} {W : Kernel n R} {β : R} {A : Mask n}
    (sym : Symmetric W) (cap : Capped μ W β) (comp : Compatible μ W β A) :
    WeaklySafeCarrier μ W β (Allowed W A) := by
  refine ⟨fun i j h => h.elim (fun p => .inl (sym i j ▸ p)) (fun a => .inr (comp.symm i j a)),
    fun i j p => .inl p, fun t ht => ?_⟩
  rcases comp.slack t ht with occ | lt
  · exact cap t occ
  · exact Std.le_of_lt lt

private theorem carrier_lower_zero {W H : Kernel n R} {C : Mask n}
    (b : CarrierBox W C H) (i j : Fin n) (z : W i j = 0) : 0 ≤ H i j := by
  by_cases hC : C i j
  · exact b.lower i j hC z
  · rw [b.frozen i j hC]; exact Std.le_refl _

private theorem carrier_strict_stationarity {μ v : Mass n} {W H : Kernel n R}
    {β : R} {C : Mask n} (best : JointMax β (μ, W))
    (zero : fsum v = 0) (fixed : ∀ i, μ i = 0 → v i = 0)
    (ws : WeaklySafeCarrier μ W β C) (b : CarrierBox W C H)
    (strict : ∀ t, CarrierTight μ W β C t → slots t (degSlope μ v W H) < 0) :
    rhoSlope μ v W H ≤ 0 := by
  let X := fun k : Nat => (massRay μ v (tiny k), perturb W H (tiny k))
  have base := best.1
  have cv : JointLimit X (μ, W) := ⟨fun i => affLim _ _, fun i j => affLim _ _⟩
  have mpos : Tail fun k => ∀ i, 0 ≤ (X k).1 i := by
    apply tFin; intro i
    by_cases p : 0 < μ i
    · exact tMap (posTail (cv.1 i) p) fun _ => Std.le_of_lt
    · have h := base.1.1 i
      have z : μ i = 0 := by change 0 ≤ μ i at h; grind only
      exact tAll fun k => by change 0 ≤ μ i + tiny k * v i; rw [fixed i z, z]; grind only
  have boxes : Tail fun k => Box (X k).2 := by
    apply tFin; intro i; apply tFin; intro j
    have bd : 0 ≤ W i j ∧ W i j ≤ 1 := base.2.2.1 i j
    apply tBoth
    · by_cases p : 0 < W i j
      · exact tMap (posTail (cv.2 i j) p) fun _ => Std.le_of_lt
      · have z : W i j = 0 := by grind only
        exact tAll fun k => by
          change 0 ≤ W i j + tiny k * H i j
          have := OrderedRing.mul_nonneg (Std.le_of_lt (tiny_pos k)) (carrier_lower_zero b i j z)
          grind only
    · by_cases p : W i j < 1
      · exact tMap (ltTail (cv.2 i j) p) fun _ => Std.le_of_lt
      · exact tAll fun k => by
          change W i j + tiny k * H i j ≤ 1
          have := OrderedRing.mul_le_mul_of_nonneg_left (b.upper i j (by grind only))
            (Std.le_of_lt (tiny_pos k))
          grind only
  have caps (q : Triple n) : Tail fun k => Occupied (X k).2 q →
      slots q (degree (X k).1 (X k).2) ≤ β := by
    by_cases app : TriangleOn C q
    · have leβ := ws.safe q app
      by_cases eq : slots q (degree μ W) = β
      · exact tMap (ltTail (affLim (slots q (degSlope μ v W H)) (slots q (degree v H)))
          (strict q ⟨app, eq⟩)) fun k neg _ => by
            change slots q (degree (massRay μ v _) (perturb W H _)) ≤ β
            rw [slotsRay, eq]
            have := OrderedRing.mul_lt_mul_of_pos_left neg (tiny_pos k); grind only
      · have lt : slots q (degree μ W) < β := Std.lt_of_le_of_ne leβ eq
        exact tMap (ltTail (tendsto_add (tendsto_add (degree_limit cv q.1)
          (degree_limit cv q.2.1)) (degree_limit cv q.2.2)) lt) fun _ h _ => Std.le_of_lt h
    · exact tAll fun k occ => by
        have edge i j (p : 0 < (X k).2 i j) : C i j := by
          apply byContradiction; intro no
          have np : ¬ 0 < W i j := fun z => no (ws.contains i j z)
          have nn : 0 ≤ W i j := (base.2.2.1 i j).1
          change 0 < W i j + tiny k * H i j at p
          rw [b.frozen i j no] at p; grind only
        exact (app ⟨edge _ _ occ.1, edge _ _ occ.2.1, edge _ _ occ.2.2⟩).elim
  have ct := tFin fun i => tFin fun j => tFin fun k => caps (i, j, k)
  obtain ⟨N, hN⟩ := tBoth mpos (tBoth boxes ct)
  have feas (k) (hk : N ≤ k) : FeasibleSimplexStep n β (X k) := by
    obtain ⟨nn, box, cap⟩ := hN k hk
    refine ⟨⟨nn, ?_⟩, fun i j => ?_, box, fun ⟨i, j, k'⟩ => cap i j k'⟩
    · change fsum (fun i => μ i + tiny k * v i) = 1
      rw [fsum_add, fsum_scale, zero]; have one : fsum μ = 1 := base.1.2; grind only
    · change W i j + tiny k * H i j = W j i + tiny k * H j i
      rw [show W i j = W j i from base.2.1 i j, b.symm i j]
  have lim := (directional_derivatives μ v W H best.1.2.1
    (fun k => Ne.symm (Std.ne_of_lt (tiny_pos k))) tiny_lim).2
  have inc : StrictlyIncreasing (fun k => N + k) := fun _ _ ij => Nat.add_lt_add_left ij N
  apply tendsto_le_const (tendsto_subseq lim inc)
  intro k
  have le := best.2 _ (feas (N + k) (by omega))
  change density (massRay μ v _) (perturb W H _) ≤ density μ W at le
  have nonpos := OrderedRing.mul_le_mul_of_nonneg_right
    (show density (X (N + k)).1 (X (N + k)).2 - density μ W ≤ 0 from by
      change density (massRay μ v _) (perturb W H _) - _ ≤ 0; grind only)
    (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (tiny_pos (N + k))))
  simpa only [Field.div_eq_mul_inv, Semiring.zero_mul] using nonpos

/-- Weak first-order stationarity on a weakly-safe carrier `C` with `0 < β`:
subtracting a small multiple of `W` makes every `CarrierTight` cap strict
(even newly tight unoccupied triples) while preserving `CarrierBox` and a
strictly positive objective slope. -/
theorem carrier_joint_stationarity {μ v : Mass n} {W H : Kernel n R} {β : R} {C : Mask n}
    (best : JointMax β (μ, W)) (hp : ∀ i, 0 < μ i) (hβ : 0 < β) (zero : fsum v = 0)
    (ws : WeaklySafeCarrier μ W β C) (b : CarrierBox W C H)
    (caps : ∀ t, CarrierTight μ W β C t → slots t (degSlope μ v W H) ≤ 0) :
    rhoSlope μ v W H ≤ 0 := by
  apply Std.not_lt.mp; intro improve
  let a := rhoSlope μ v W H / 2
  have ha : 0 < a := by dsimp [a]; grind only
  let J := perturb H W (-a)
  have newBox : CarrierBox W C J := by
    refine ⟨fun i j => ?_, fun i j hC hw => ?_, fun i j hw => ?_, fun i j hC => ?_⟩
    · unfold J perturb; rw [b.symm i j, show W i j = W j i from best.1.2.1 i j]
    · unfold J perturb; rw [hw]; have := b.lower i j hC hw; grind only
    · unfold J perturb; rw [hw]; have := b.upper i j hw; grind only
    · have np : ¬ 0 < W i j := fun p => hC (ws.contains i j p)
      have nn : 0 ≤ W i j := (best.1.2.2.1 i j).1
      unfold J perturb; rw [b.frozen i j hC, show W i j = 0 by grind only]; grind only
  have strict (t) (ht : CarrierTight μ W β C t) : slots t (degSlope μ v W J) < 0 := by
    have d i : degree μ J i = degree μ H i + (-a) * degree μ W i := affineR μ (H i) (W i) (-a)
    have eq : slots t (degSlope μ v W J) = slots t (degSlope μ v W H) - a * slots t (degree μ W) := by
      simp only [slots, degSlope, d]; grind only
    rw [eq, ht.2]; have := OrderedRing.mul_pos ha hβ; have := caps t ht; grind only
  have bad := carrier_strict_stationarity best zero
    (fun i e => ((Std.ne_of_lt (hp i)) e.symm).elim) ws newBox strict
  have le := (density_bounds_step best.1).2
  change density μ W ≤ 1 at le
  have loss := OrderedRing.mul_le_mul_of_nonneg_left le (Std.le_of_lt ha)
  have dj : rhoSlope μ v W J = rhoSlope μ v W H - a * density μ W := by
    unfold rhoSlope J; rw [density_perturb]; grind only
  rw [dj] at bad; dsimp only [a] at loss bad; grind only

private abbrev Dir (n : Nat) := Mass n × Kernel n R

private def dirsPair (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i, ·)

private theorem pairs_mem (p : Pair n) : p ∈ dirsPair n :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private def spike (i j k l : Fin n) : R := delta i k * delta j l + delta j k * delta i l

private def generators (n : Nat) : List (Dir n) :=
  (dirsPair n).map (fun p => (transfer p.1 p.2, fun _ _ => 0)) ++
  (dirsPair n).map (fun p => (fun _ => 0, spike p.1 p.2)) ++
  (dirsPair n).map (fun p => (fun _ => 0, fun k l => -spike p.1 p.2 k l))

private def blendV {d : Nat} (x : Mass d) (D : Fin d → Dir n) : Mass n :=
  fun i => fsum fun k => x k * (D k).1 i

private def blendH {d : Nat} (x : Mass d) (D : Fin d → Dir n) : Kernel n R :=
  fun i j => fsum fun k => x k * (D k).2 i j

private theorem meanSum {d : Nat} (μ : Mass n) (x : Mass d) (D : Fin d → Mass n) :
    mean μ (fun i => fsum fun k => x k * D k i) = fsum (fun k => x k * mean μ (D k)) := by
  unfold mean
  rw [fsum_congr (g := fun i => fsum fun k => μ i * (x k * D k i)) (fun _ => (fsum_scale ..).symm),
    fsum_swap]
  apply fsum_congr; intro k; rw [← fsum_scale]; apply fsum_congr; intro i; grind only

private theorem blendPay {d : Nat} (x : Mass d) (D : Fin d → Dir n) (f : Mass n) :
    mean (blendV x D) f = fsum fun k => x k * mean (D k).1 f := by
  have flip (a b : Mass n) : mean a b = mean b a := fsum_congr fun _ => by grind only
  rw [flip, show mean f (blendV x D) = _ from meanSum f x (fun k => (D k).1)]
  exact fsum_congr fun k => congrArg (x k * ·) (flip _ _)

private theorem blendCap {d : Nat} (μ : Mass n) (W : Kernel n R) (x : Mass d)
    (D : Fin d → Dir n) (q : Triple n) :
    slots q (degSlope μ (blendV x D) W (blendH x D)) =
      mean (fun k => slots q (degSlope μ (D k).1 W (D k).2)) x := by
  have s (i) : degSlope μ (blendV x D) W (blendH x D) i =
      fsum fun k => x k * degSlope μ (D k).1 W (D k).2 i := by
    unfold degSlope degree
    rw [blendPay, show mean μ (blendH x D i) = fsum (fun k => x k * mean μ ((D k).2 i))
      from meanSum μ x (fun k => (D k).2 i), ← fsum_add]
    exact fsum_congr fun _ => by grind only
  simp only [slots, s, ← fsum_add]; apply fsum_congr; intro k; grind only

private theorem blendCost {d : Nat} (μ : Mass n) (W : Kernel n R) (x : Mass d)
    (D : Fin d → Dir n) :
    rhoSlope μ (blendV x D) W (blendH x D) / 2 =
      mean (fun k => rhoSlope μ (D k).1 W (D k).2 / 2) x := by
  have deg i : degree μ (blendH x D) i = fsum fun k => x k * degree μ (D k).2 i :=
    meanSum μ x (fun k => (D k).2 i)
  have dens : density μ (blendH x D) = fsum fun k => x k * density μ (D k).2 := by
    unfold density; rw [funext deg]; exact meanSum ..
  unfold rhoSlope
  rw [blendPay, dens]
  symm
  rw [show mean (fun k => (2 * mean (D k).1 (degree μ W) + density μ (D k).2) / 2) x =
      fsum (fun k => x k * mean (D k).1 (degree μ W) + (2 : R)⁻¹ * (x k * density μ (D k).2)) from
      fsum_congr fun _ => by grind only, fsum_add, fsum_scale]
  grind only

private theorem carrier_genDual {μ : Mass n} {W : Kernel n R} {β : R} {C : Mask n}
    (best : JointMax β (μ, W)) (hp : ∀ i, 0 < μ i) (hβ : 0 < β)
    (ws : WeaklySafeCarrier μ W β C) :
    ∃ w : List (R × Triple n), (∀ z ∈ w, 0 ≤ z.1 ∧ CarrierTight μ W β C z.2) ∧
      ∀ D ∈ generators n, fsum D.1 = 0 → CarrierBox W C D.2 →
        rhoSlope μ D.1 W D.2 / 2 ≤ atoms w (fun t => slots t (degSlope μ D.1 W D.2)) := by
  let l := (generators n).filter (fun D => decide (fsum D.1 = 0 ∧ CarrierBox W C D.2))
  let ts := ((List.finRange n).flatMap (fun i => (dirsPair n).map (i, ·))).filter
    (fun q => decide (CarrierTight μ W β C q))
  have mem (q : Triple n) : q ∈ ts ↔ CarrierTight μ W β C q := by
    have h : q ∈ (List.finRange n).flatMap (fun i => (dirsPair n).map (i, ·)) :=
      List.mem_flatMap.mpr ⟨q.1, List.mem_finRange _, List.mem_map.mpr ⟨q.2, pairs_mem _, rfl⟩⟩
    simp only [ts, List.mem_filter, decide_eq_true_eq]; exact ⟨And.right, fun a => ⟨h, a⟩⟩
  let D := fun k : Fin l.length => l.get k
  have ok k : fsum (D k).1 = 0 ∧ CarrierBox W C (D k).2 := by
    have h : D k ∈ l := List.get_mem ..; exact of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨w, hs, eq⟩ := conicDual ts (fun q k => slots q (degSlope μ (D k).1 W (D k).2))
    (fun k => rhoSlope μ (D k).1 W (D k).2 / 2) (by
      intro x nn caps
      have zero : fsum (blendV x D) = 0 := by
        rw [← mean_one_right, blendPay]
        simp only [mean_one_right, fun k => (ok k).1, Semiring.mul_zero, fsum_const]
      have box : CarrierBox W C (blendH x D) := by
        refine ⟨fun i j => fsum_congr (fun k => congrArg (x k * ·) ((ok k).2.symm i j)),
          fun i j hC hw => fsum_nonneg (fun k => OrderedRing.mul_nonneg (nn k) ((ok k).2.lower i j hC hw)),
          fun i j hw => ?_, fun i j hC => ?_⟩
        · have h := fsum_mono (g := fun _ : Fin l.length => (0 : R)) (fun k => by
            simpa only [Semiring.mul_zero] using
              OrderedRing.mul_le_mul_of_nonneg_left ((ok k).2.upper i j hw) (nn k))
          unfold blendH; simpa only [fsum_const, Semiring.mul_zero] using h
        · unfold blendH; simp only [fun k => (ok k).2.frozen i j hC, Semiring.mul_zero, fsum_const]
      have h := carrier_joint_stationarity best hp hβ zero ws box (fun q hq => by
        rw [blendCap]; exact caps q ((mem q).mpr hq))
      rw [← blendCost]; grind only)
  refine ⟨w, fun z hz => ⟨(hs z hz).1, (mem _).mp (hs z hz).2⟩, ?_⟩
  intro v hv zero box
  obtain ⟨k, hk⟩ := index_of_mem (l := l) (a := v) (by simp [l, hv, zero, box])
  have e : D k = v := hk
  simpa only [e] using eq k

private theorem paidRow_eq (μ p : Mass n) (W : Kernel n R) (i : Fin n) :
    mean μ (fun j => p j * W i j) = degree μ W i - rowCost μ W p i := by
  unfold degree rowCost mean
  rw [← fsum_sub]; exact fsum_congr fun _ => by grind only

private theorem transferResidual {μ : Mass n} {W : Kernel n R} (sym : Symmetric W)
    (p : Mass n) (i j : Fin n) :
    let v := transfer i j
    let H : Kernel n R := fun _ _ => 0
    rhoSlope μ v W H / 2 - mean μ (fun k => p k * degSlope μ v W H k) =
      rowCost μ W p i - rowCost μ W p j := by
  dsimp only
  have d0 (k : Fin n) : degree μ (fun _ _ => 0) k = 0 := mean_zero_right μ
  have cost : rhoSlope μ (transfer i j) W (fun _ _ => 0) = 2 * (degree μ W i - degree μ W j) := by
    unfold rhoSlope density; rw [transfer_eval, funext d0, mean_zero_right]; grind only
  have dp k : p k * degSlope μ (transfer i j) W (fun _ _ => 0) k =
      1 * (p k * W i k) + (-1) * (p k * W j k) := by
    unfold degSlope
    rw [d0, show degree (transfer i j) W k = W k i - W k j from transfer_eval i j (W k),
      sym k i, sym k j]
    grind only
  rw [cost, funext dp, linR, paidRow_eq, paidRow_eq]; grind only

private theorem weightedDelta (μ p : Mass n) (i : Fin n) :
    mean μ (fun k => delta i k * p k) = μ i * p i := by
  unfold mean
  rw [fsum_congr (g := fun k => delta i k * (μ k * p k)) (fun _ => by grind only)]
  exact fsum_indicator_mul i _

private theorem spikePaid (μ p : Mass n) (i j : Fin n) :
    mean μ (fun k => p k * degree μ (spike i j) k) = μ i * μ j * (p i + p j) := by
  have de (k : Fin n) : mean μ (delta k) = μ k := by
    simpa only [Semiring.mul_one] using weightedDelta μ (fun _ => 1) k
  have point k : p k * degree μ (spike i j) k =
      μ j * (delta i k * p k) + μ i * (delta j k * p k) := by
    unfold degree spike; rw [linR, de, de]; grind only
  rw [funext point, linR, weightedDelta, weightedDelta]; grind only

private theorem spikeResidual (μ p : Mass n) (W : Kernel n R) (i j : Fin n) (a : R) :
    let H := fun k l => a * spike i j k l
    rhoSlope μ (fun _ => 0) W H / 2 - mean μ (fun k => p k * degSlope μ (fun _ => 0) W H k) =
      a * (μ i * μ j) * (1 - p i - p j) := by
  dsimp only
  have d0 (k : Fin n) : degree (fun _ => 0) W k = 0 := mean_zero_left _
  have den := spikePaid μ (fun _ => 1) i j
  simp only [Semiring.one_mul] at den
  have cost := (scale_kernel μ (spike i j) a).2
  change density μ (spike i j) = _ at den
  have point k : p k * degSlope μ (fun _ => 0) W (fun k l => a * spike i j k l) k =
      a * (p k * degree μ (spike i j) k) + 0 * (p k * degree μ (spike i j) k) := by
    unfold degSlope; rw [d0, (scale_kernel μ (spike i j) a).1]; grind only
  unfold rhoSlope; rw [mean_zero_left, cost, den, funext point, linR, spikePaid]; grind only

private theorem carrier_spikeBox {μ : Mass n} {W : Kernel n R} {C : Mask n} {β : R}
    (sym : Symmetric W) (ws : WeaklySafeCarrier μ W β C) (i j : Fin n) (a : R)
    (hC : C i j) (lo : W i j = 0 → 0 ≤ a) (hi : W i j = 1 → a ≤ 0) :
    CarrierBox W C (fun k l => a * spike i j k l) := by
  let hit := fun k l => (k = i ∧ l = j) ∨ (k = j ∧ l = i)
  have off k l (h : ¬ hit k l) : spike i j k l = 0 := by
    unfold hit at h; unfold spike delta; split <;> split <;> split <;> split <;> grind only
  have nn (k l) : 0 ≤ spike i j k l := by
    have d (v u : Fin n) : 0 ≤ delta v u := by unfold delta; split <;> grind only
    have := OrderedRing.mul_nonneg (d i k) (d j l)
    have := OrderedRing.mul_nonneg (d j k) (d i l); unfold spike; grind only
  have w k l (h : hit k l) : W k l = W i j := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact sym _ _
  refine ⟨fun k l => by unfold spike; grind only,
    fun k l _ hw => ?_, fun k l hw => ?_, fun k l hno => ?_⟩
  · by_cases h : hit k l
    · exact OrderedRing.mul_nonneg (lo ((w _ _ h).symm.trans hw)) (nn _ _)
    · rw [off _ _ h, Semiring.mul_zero]; exact Std.le_refl _
  · by_cases h : hit k l
    · simpa only [Semiring.zero_mul] using OrderedRing.mul_le_mul_of_nonneg_right
        (hi ((w _ _ h).symm.trans hw)) (nn _ _)
    · rw [off _ _ h, Semiring.mul_zero]; exact Std.le_refl _
  · rw [off, Semiring.mul_zero]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hno hC
    · exact hno (ws.symm _ _ hC)

private theorem carrier_rawMarks {μ : Mass n} {W : Kernel n R} {β : R} {C : Mask n}
    (best : JointMax β (μ, W)) (hp : ∀ i, 0 < μ i) (hβ : 0 < β)
    (ws : WeaklySafeCarrier μ W β C) :
    ∃ w : List (R × Triple n), (∀ z ∈ w, 0 ≤ z.1 ∧ CarrierTight μ W β C z.2) ∧
      CarrierPairSigns W C (price μ w) ∧
      ∀ i j, rowCost μ W (price μ w) i = rowCost μ W (price μ w) j := by
  obtain ⟨w, hs, eq⟩ := carrier_genDual best hp hβ ws
  let p := price μ w
  have residual (v : Mass n) (H : Kernel n R) (mem : (v, H) ∈ generators n) (z : fsum v = 0)
      (b : CarrierBox W C H) :
      rhoSlope μ v W H / 2 - mean μ (fun k => p k * degSlope μ v W H k) ≤ 0 := by
    have h := eq (v, H) mem z b
    change rhoSlope μ v W H / 2 ≤ atoms w _ at h
    rw [← marginal_test μ hp] at h; unfold p; grind only
  have edge (i j : Fin n) (a : R) (sign : a = 1 ∨ a = -1) (hC : C i j)
      (lo : W i j = 0 → 0 ≤ a) (hi : W i j = 1 → a ≤ 0) : a * (μ i * μ j) * (1 - p i - p j) ≤ 0 := by
    rw [← spikeResidual μ p W i j a]
    apply residual _ _ _ (by rw [fsum_const, Semiring.mul_zero])
      (carrier_spikeBox best.1.2.1 ws i j a hC lo hi)
    rcases sign with rfl | rfl
    · simp only [Semiring.one_mul, generators, List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨(i, j), pairs_mem _, rfl⟩))
    · have eqn : (fun k l => (-1 : R) * spike i j k l) = (fun k l => -spike i j k l) :=
        funext fun _ => funext fun _ => by grind only
      rw [eqn]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(i, j), pairs_mem _, rfl⟩)
  have transferLe (i j : Fin n) : rowCost μ W p i ≤ rowCost μ W p j := by
    have h := residual (transfer i j) (fun _ _ => 0)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(i, j), pairs_mem _, rfl⟩)))
      (transfer_zero i j)
      ⟨fun _ _ => rfl, fun _ _ _ _ => Std.le_refl _, fun _ _ _ => Std.le_refl _, fun _ _ _ => rfl⟩
    rw [transferResidual best.1.2.1 p] at h; grind only
  refine ⟨w, hs, ⟨?_, ?_⟩, fun i j => Std.le_antisymm (transferLe i j) (transferLe j i)⟩
  · intro i j pos; change p i + p j ≤ 1
    have h := edge i j (-1) (.inr rfl) (ws.contains i j pos)
      (fun z => ((Std.ne_of_lt pos) z.symm).elim) (fun _ => by grind only)
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_pos (OrderedRing.mul_pos (hp i) (hp j)) (show 0 < p i + p j - 1 by grind only)
    grind only
  · intro i j hC nf; change 1 ≤ p i + p j
    have h := edge i j 1 (.inl rfl) hC (fun _ => by grind only) (fun e => ((Std.ne_of_lt nf) e).elim)
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_pos (OrderedRing.mul_pos (hp i) (hp j)) (show 0 < 1 - p i - p j by grind only)
    grind only

private theorem carrier_cyclicSupport {μ : Mass n} {W : Kernel n R} {β : R} {C : Mask n}
    (w : List (R × Triple n)) (hs : ∀ z ∈ w, 0 ≤ z.1 ∧ CarrierTight μ W β C z.2) :
    ∀ z ∈ cyclic w, 0 ≤ z.1 ∧ CarrierTight μ W β C z.2 := by
  have rot (t) (h : CarrierTight μ W β C t) : CarrierTight μ W β C (rotate t) := by
    refine ⟨⟨h.1.2.1, h.1.2.2, h.1.1⟩, ?_⟩
    have e := h.2; unfold slots rotate at *; grind only
  induction w with
  | nil => simp [cyclic]
  | cons z w ih =>
    obtain ⟨b, t⟩ := z
    have h := hs (b, t) (by simp)
    have nn : 0 ≤ b / 3 := by have hb : 0 ≤ b := h.1; grind only
    intro v hv; simp only [cyclic, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · exact ⟨nn, h.2⟩
    · exact ⟨nn, rot _ h.2⟩
    · exact ⟨nn, rot _ (rot _ h.2)⟩
    · exact ih (fun z hz => hs z (by simp [hz])) _ hv

private theorem carrier_table_support {μ : Mass n} {W : Kernel n R} {β : R} {C : Mask n}
    (w : List (R × Triple n)) (hs : ∀ z ∈ w, 0 ≤ z.1 ∧ CarrierTight μ W β C z.2)
    (t : Triple n) : 0 ≤ weightAt w t ∧ (¬ CarrierTight μ W β C t → weightAt w t = 0) := by
  constructor
  · exact atoms_nonneg_r w fun z hz => ⟨(hs z hz).1, by split <;> grind only⟩
  · intro hnt
    unfold weightAt
    rw [atoms_congr_r w (g := fun _ => (0 : R)) (fun z hz => by
      have hne : t ≠ z.2 := fun eq => hnt (eq ▸ (hs z hz).2)
      simp only [hne, ite_false]), atoms_zero_r]

private theorem carrier_paid_degree {μ : Mass n} (hp : ∀ i, 0 < μ i) (W : Kernel n R) (β : R)
    (C : Mask n) (w : List (R × Triple n)) (hs : ∀ z ∈ w, CarrierTight μ W β C z.2) :
    mean μ (fun i => price μ w i * degree μ W i) = β * totalMarkedMass w := by
  rw [marginal_test μ hp w (degree μ W),
    atoms_congr_r w (g := fun _ => β) (fun z hz => (hs z hz).2),
    atoms_const_r]
  rfl

private theorem carrier_avg_rowCost {μ : Mass n} (hp : ∀ i, 0 < μ i) {W : Kernel n R}
    (sym : Symmetric W) (β : R) (C : Mask n) (w : List (R × Triple n))
    (hs : ∀ z ∈ w, CarrierTight μ W β C z.2) :
    mean μ (rowCost μ W (price μ w)) = density μ W - β * totalMarkedMass w := by
  have hrow : ∀ i, rowCost μ W (price μ w) i = degree μ W i - mean μ (fun j => price μ w j * W i j) :=
    fun i => by rw [paidRow_eq]; grind only
  rw [funext hrow, mean_sub_right, mean_swap_eq]
  have hrev : ∀ j, mean μ (fun i => price μ w j * W i j) = price μ w j * degree μ W j := fun j => by
    rw [show (fun i => price μ w j * W i j) = (fun i => price μ w j * W j i)
      from funext fun i => by rw [sym i j], mean_scale_right]
    rfl
  rw [funext hrev, carrier_paid_degree hp W β C w hs]
  rfl

/-- **Weakly-Safe Carrier Farkas**: on any positive-mass `JointMax β (μ, W)`
with `0 < β` and any `WeaklySafeCarrier μ W β C` (allowing newly tight carrier
triples), there exists a cyclic nonnegative weight table `v` supported on
`CarrierTight μ W β C` satisfying full stationary `CarrierKKT`. -/
theorem weakly_safe_carrier_kkt {μ : Mass n} {W : Kernel n R} {β : R} {C : Mask n}
    (best : JointMax β (μ, W)) (hp : ∀ i, 0 < μ i) (hβ : 0 < β)
    (ws : WeaklySafeCarrier μ W β C) :
    ∃ v : List (R × Triple n), CarrierKKT μ best.1.1.2 W β C v := by
  obtain ⟨u, su, pu, rows⟩ := carrier_rawMarks best hp hβ ws
  let v := cyclic u
  have sv := carrier_cyclicSupport u su
  have pp : price μ v = price μ u := funext (cyclic_price μ u)
  have sg : CarrierPairSigns W C (price μ v) := pp ▸ pu
  have bal := mean_price μ hp v
  have paid := carrier_paid_degree hp W β C v (fun z hz => (sv z hz).2)
  have avg := carrier_avg_rowCost hp best.1.2.1 β C v (fun z hz => (sv z hz).2)
  have rconst : ∀ i, rowCost μ W (price μ v) i = density μ W - β * totalMarkedMass v := fun i => by
    have eq : rowCost μ W (price μ v) = (fun _ => rowCost μ W (price μ v) i) := by
      rw [pp]; exact funext fun j => rows j i
    rwa [eq, mean_const_eq μ best.1.1.2] at avg
  exact ⟨v, sv, carrier_table_support v sv, cyclic_weight u,
    fun i => ⟨price_nonnegative μ hp v (fun z hz => (sv z hz).1) i, cyclic_first_price μ u i⟩,
    sg, (table_test v _).symm, bal, paid, rconst⟩

/-- **Weakly-Safe Carrier Repricing**: comparing the fresh `CarrierKKT` price `p'`
on any weakly-safe carrier `C` against any old stationary price `p` at
`density = 1/2` and `0 < β < 3/2` forces `s' = s`, `mean μ (p' - p) = 0`, and
`W (p' - p) = 0`. -/
theorem reprice_on_weakly_safe_carrier {μ p : Mass n} {W : Kernel n R} {β s : R} {C : Mask n}
    (best : JointMax β (μ, W)) (hp : ∀ i, 0 < μ i) (hβ : 0 < β) (below : β < 3 / 2)
    (half : density μ W = 1 / 2)
    (oldBal : mean μ p = 3 * s) (oldRows : ∀ i, rowCost μ W p i = 1 / 2 - β * s)
    (ws : WeaklySafeCarrier μ W β C) :
    ∃ v : List (R × Triple n),
      CarrierKKT μ best.1.1.2 W β C v ∧
      totalMarkedMass v = s ∧
      mean μ (fun i => price μ v i - p i) = 0 ∧
      (∀ i, mean μ (fun k => W i k * (price μ v k - p k)) = 0) ∧
      (∀ i, rowCost μ W (price μ v) i = 1 / 2 - β * totalMarkedMass v) := by
  obtain ⟨v, ck⟩ := weakly_safe_carrier_kkt best hp hβ ws
  have one := best.1.1.2
  have pair (x y : Mass n) (sx c : R) (mass : mean μ x = 3 * sx)
      (row : ∀ i, rowCost μ W y i = c) :
      mean μ (fun i => mean μ (fun k => (1 - x i) * (W i k * (1 - y k)))) = c * (1 - 3 * sx) := by
    have inner (i) : mean μ (fun k => (1 - x i) * (W i k * (1 - y k))) = c * (1 - x i) := by
      rw [mean_scale_right]; change (1 - x i) * rowCost μ W y i = _; rw [row]; grind only
    rw [funext inner, mean_scale_right, mean_sub_right, mean_const_eq μ one 1, mass]
  have common (i) : rowCost μ W (price μ v) i = 1 / 2 - β * totalMarkedMass v :=
    (ck.rowConst i).trans (congrArg (· - β * totalMarkedMass v) half)
  have left := pair p (price μ v) s _ oldBal common
  have right := pair (price μ v) p (totalMarkedMass v) _ ck.balance oldRows
  rw [mean_swap_eq] at left
  have flip (i k) : (1 - p k) * (W k i * (1 - price μ v i)) =
      (1 - price μ v i) * (W i k * (1 - p k)) := by
    rw [show W k i = W i k from best.1.2.1 k i]; grind only
  rw [show (fun j => mean μ (fun i => (1 - p i) * (W i j * (1 - price μ v j)))) =
    (fun j => mean μ (fun i => (1 - price μ v j) * (W j i * (1 - p i)))) from
      funext fun j => congrArg (mean μ) (funext (flip j))] at left
  have bal := left.symm.trans right
  have zero : (3 / 2 - β) * (totalMarkedMass v - s) = 0 := by grind only
  have nz : (3 / 2 : R) - β ≠ 0 := by grind only
  have seq : totalMarkedMass v = s := by
    have cancel := congrArg (fun r : R => ((3 / 2 : R) - β)⁻¹ * r) zero
    change ((3 / 2 : R) - β)⁻¹ * ((3 / 2 - β) * (totalMarkedMass v - s)) =
      ((3 / 2 : R) - β)⁻¹ * 0 at cancel
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel nz, Semiring.one_mul, Semiring.mul_zero] at cancel
    grind only
  refine ⟨v, ck, seq, ?_, ?_, common⟩
  · rw [mean_sub_right, ck.balance, oldBal, seq]; grind only
  · intro i
    have hpt : (fun k => W i k * (price μ v k - p k)) =
        (fun k => price μ v k * W i k - p k * W i k) := funext fun _ => by grind only
    rw [hpt, mean_sub_right, paidRow_eq, paidRow_eq, common i, oldRows i, seq]; grind only

/-- Specialization of `reprice_on_weakly_safe_carrier` to any existing `FaceKKT`
witness with positive mass (automatically discharging `0 < β`). -/
theorem reprice_faceKKT_on_weakly_safe_carrier {μ : Mass n} {W : Kernel n R} {β : R}
    {A C : Mask n} {w : List (R × Triple n)}
    (best : JointMax β (μ, W)) (hp : ∀ i, 0 < μ i) (below : β < 3 / 2)
    (half : density μ W = 1 / 2)
    (old : FaceKKT μ best.1.1.2 W β A w) (hpos : 0 < totalMarkedMass w)
    (oldRows : ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w)
    (ws : WeaklySafeCarrier μ W β C) :
    ∃ v : List (R × Triple n),
      CarrierKKT μ best.1.1.2 W β C v ∧
      totalMarkedMass v = totalMarkedMass w ∧
      mean μ (fun i => price μ v i - price μ w i) = 0 ∧
      (∀ i, mean μ (fun k => W i k * (price μ v k - price μ w k)) = 0) ∧
      (∀ i, rowCost μ W (price μ v) i = 1 / 2 - β * totalMarkedMass v) := by
  have hβ : 0 < β := by
    have hex : ∃ z ∈ w, 0 < z.1 := by
      have aux : ∀ l : List (R × Triple n), (∀ z ∈ l, 0 ≤ z.1) → 0 < atoms l (fun _ => (1 : R)) →
          ∃ z ∈ l, 0 < z.1 := by
        intro l
        induction l with
        | nil => intro _ h; exact (Std.lt_irrefl h).elim
        | cons z zs ih =>
          intro hnn hlt
          change 0 < z.1 * 1 + atoms zs (fun _ => (1 : R)) at hlt
          by_cases hz : 0 < z.1
          · exact ⟨z, List.mem_cons_self, hz⟩
          · have hz0 : z.1 = 0 := Std.le_antisymm (Std.not_lt.mp hz) (hnn z List.mem_cons_self)
            rw [hz0, Semiring.zero_mul, AddCommMonoid.zero_add] at hlt
            obtain ⟨y, hy, hpy⟩ := ih (fun u hu => hnn u (List.mem_cons_of_mem _ hu)) hlt
            exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩
      exact aux w (fun z hz => (old.support z hz).1) hpos
    obtain ⟨⟨c, a, b, d⟩, hmem, _⟩ := hex
    have ht := (old.support (c, (a, b, d)) hmem).2
    have hdeg_pos (u v : Fin n) (huv : 0 < W u v) : 0 < degree μ W u := by
      unfold degree mean
      exact (fsum_pos_iff (fun k => OrderedRing.mul_nonneg (Std.le_of_lt (hp k))
        (best.1.2.2.1 u k).1)).mpr ⟨v, OrderedRing.mul_pos (hp v) huv⟩
    have h1 := hdeg_pos a b ht.1.1
    have h2 := hdeg_pos b d ht.1.2.1
    have h3 := hdeg_pos d a ht.1.2.2
    have hsc := ht.2; unfold slots at hsc; grind only
  exact reprice_on_weakly_safe_carrier best hp hβ below half old.balance oldRows ws

end WeaklySafeCarrierFarkas

/-!
================================================================================
SECTION 2: LEXICOGRAPHIC DEGREE-MOMENT SELECTION & PRICE INVARIANCE (FINITE 2935)
================================================================================
-/

section LexicographicMomentSelection

/-- Natural-number power on `Real1033`. -/
def powR (x : R) : Nat → R
  | 0 => 1
  | k + 1 => x * powR x k

theorem powR_bounds {x : R} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : Nat) :
    0 ≤ powR x k ∧ powR x k ≤ 1 := by
  induction k with
  | zero => exact ⟨Std.le_of_lt OrderedRing.zero_lt_one, Std.le_refl _⟩
  | succ k ih =>
    refine ⟨OrderedRing.mul_nonneg h0 ih.1, ?_⟩
    have hm := OrderedRing.mul_le_mul_of_nonneg_left ih.2 h0
    rw [Semiring.mul_one] at hm
    exact Std.le_trans hm h1

theorem powR_limit {f : Nat → R} {a : R} (hf : Tendsto f a) (k : Nat) :
    Tendsto (fun m => powR (f m) k) (powR a k) := by
  induction k with
  | zero => exact tendsto_const 1
  | succ k ih => exact mulLimit hf ih

/-- The `k`-th degree moment `M_k(μ, W) = Σ_i μ_i (d_i)^k`. -/
def degMoment {n : Nat} (X : Step n) (k : Nat) : R :=
  mean X.1 (fun i => powR (degree X.1 X.2 i) k)

theorem degMoment_bounds {n : Nat} {β : R} {X : Step n}
    (h : FeasibleSimplexStep n β X) (k : Nat) :
    0 ≤ degMoment X k ∧ degMoment X k ≤ 1 :=
  mean_bounds_unit h.1 fun i => by
    have hd := mean_bounds_unit h.1 (h.2.2.1 i)
    exact powR_bounds hd.1 hd.2 k

theorem degMoment_limit {n : Nat} {X : Nat → Step n} {Y : Step n}
    (h : JointLimit X Y) (k : Nat) :
    Tendsto (fun m => degMoment (X m) k) (degMoment Y k) :=
  meanLimit h.1 fun i => powR_limit (degree_limit h i) k

/-- Nested lexicographic moment-maximizing sets: `LexMax β 0 = JointMax β`, and
`LexMax β (k + 1)` maximizes `degMoment · (k + 2)` over `LexMax β k`. -/
def LexMax {n : Nat} (β : R) : Nat → Step n → Prop
  | 0 => JointMax β
  | k + 1 => fun X => LexMax β k X ∧ ∀ Y : Step n, LexMax β k Y → degMoment Y (k + 2) ≤ degMoment X (k + 2)

/-- A step-graphon maximizing `(M_2, M_3, …)` lexicographically over all `JointMax β` steps. -/
def LexSelected {n : Nat} (β : R) (X : Step n) : Prop :=
  ∀ k, LexMax β k X

theorem lexMax_mono {n : Nat} {β : R} {j k : Nat} (hjk : j ≤ k) {X : Step n}
    (h : LexMax β k X) : LexMax β j X := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih h.1

theorem lexMax_jointMax {n : Nat} {β : R} {k : Nat} {X : Step n}
    (h : LexMax β k X) : JointMax β X :=
  lexMax_mono (Nat.zero_le k) h

theorem lexSelected_jointMax {n : Nat} {β : R} {X : Step n}
    (h : LexSelected β X) : JointMax β X :=
  h 0

theorem jointMax_closed {n : Nat} {β : R} {X : Nat → Step n} {Y : Step n}
    (ok : ∀ m, JointMax β (X m)) (lim : JointLimit X Y) : JointMax β Y := by
  refine ⟨feasible_closed (fun m => (ok m).1) lim, fun Z hZ => ?_⟩
  exact tendsto_const_le (density_limit lim) (fun m => (ok m).2 Z hZ)

theorem lexMax_closed {n : Nat} {β : R} (k : Nat) {X : Nat → Step n} {Y : Step n}
    (ok : ∀ m, LexMax β k (X m)) (lim : JointLimit X Y) : LexMax β k Y := by
  induction k with
  | zero => exact jointMax_closed ok lim
  | succ k ih =>
    refine ⟨ih (fun m => (ok m).1), fun Z hZ => ?_⟩
    exact tendsto_const_le (degMoment_limit lim (k + 2)) (fun m => (ok m).2 Z hZ)

private theorem closed_step_maximizer {n : Nat} {β : R} {S : Step n → Prop} {F : Step n → R}
    (sub : ∀ X, S X → FeasibleSimplexStep n β X)
    (ne : ∃ X, S X)
    (closed : ∀ X Y, (∀ m, S (X m)) → JointLimit X Y → S Y)
    (bounds : ∀ X, S X → 0 ≤ F X ∧ F X ≤ 1)
    (cont : ∀ X Y, JointLimit X Y → Tendsto (fun m => F (X m)) (F Y)) :
    ∃ X, S X ∧ ∀ Y, S Y → F Y ≤ F X := by
  let Fam := fun U : Kernel 1 R => ∃ X : Step n, S X ∧ F X = U 0 0
  have only (i : Fin 1) : i = 0 := by omega
  obtain ⟨X₀, h₀⟩ := ne
  have neFam : ∃ U, Fam U := ⟨fun _ _ => F X₀, X₀, h₀, rfl⟩
  have boxFam : ∀ U, Fam U → Box U := by
    rintro U ⟨X, hX, e⟩ i j; rw [only i, only j, ← e]; exact bounds X hX
  have closedFam : ClosedFamily Fam := by
    intro U V ok cv
    let X := fun m => (ok m).choose
    have hX : ∀ m, S (X m) := fun m => (ok m).choose_spec.1
    obtain ⟨φ, Y, hi, _, lim⟩ := feasible_compact X (fun m => sub _ (hX m))
    exact ⟨Y, closed _ Y (fun m => hX (φ m)) lim,
      tendsto_unique (cont _ Y lim) (tendsto_congr
        (fun m => (ok (φ m)).choose_spec.2.symm) (tendsto_subseq (cv 0 0) hi))⟩
  let μ₁ : Mass 1 := fun _ => 1
  have val (U : Kernel 1 R) : density μ₁ U = U 0 0 := by
    change 1 * (1 * U 0 0 + 0) + 0 = U 0 0; grind only
  obtain ⟨U, hu, hmax⟩ := closed_family_maximizer μ₁ (fun _ => OrderedRing.zero_lt_one)
    (show (1 : R) + 0 = 1 by grind only) Fam neFam boxFam closedFam
  obtain ⟨X, hX, eq⟩ := hu
  refine ⟨X, hX, fun Y hY => ?_⟩
  have le := hmax (fun _ _ => F Y) ⟨Y, hY, rfl⟩
  rwa [val, val, ← eq] at le

theorem exists_lexMax {n : Nat} (hn : 0 < n) (β : R) (k : Nat) :
    ∃ X : Step n, LexMax β k X := by
  induction k with
  | zero => exact exists_global_maximizer hn β
  | succ k ih =>
    exact closed_step_maximizer (S := LexMax β k) (F := fun X => degMoment X (k + 2))
      (fun _ h => (lexMax_jointMax h).1) ih (fun _ _ ok lim => lexMax_closed k ok lim)
      (fun _ h => degMoment_bounds (lexMax_jointMax h).1 (k + 2))
      (fun _ _ lim => degMoment_limit lim (k + 2))

/-- **Existence of a lexicographically degree-moment maximal step-graphon** for
every `n > 0` and cap `β` via compactness of `FeasibleSimplexStep n β`. -/
theorem exists_lex_selected {n : Nat} (hn : 0 < n) (β : R) :
    ∃ Y : Step n, LexSelected β Y := by
  let seq : Nat → Step n := fun m => (exists_lexMax hn β m).choose
  have hseq : ∀ m, LexMax β m (seq m) := fun m => (exists_lexMax hn β m).choose_spec
  obtain ⟨φ, Y, inc, _, lim⟩ := feasible_compact seq (fun m => (lexMax_jointMax (hseq m)).1)
  have hge : ∀ m, m ≤ φ m := fun m => by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (inc m (m + 1) (Nat.lt_succ_self m)))
  refine ⟨Y, fun k => ?_⟩
  have shift : StrictlyIncreasing (fun m => k + m) := fun _ _ ij => Nat.add_lt_add_left ij k
  have lim' : JointLimit (fun m => seq (φ (k + m))) Y :=
    ⟨fun i => tendsto_subseq (lim.1 i) shift, fun i j => tendsto_subseq (lim.2 i j) shift⟩
  exact lexMax_closed k (fun m => lexMax_mono (Nat.le_trans (Nat.le_add_right k m) (hge (k + m)))
    (hseq (φ (k + m)))) lim'

/-- Any half-density step-graphon with a positive-mass vertex of degree `≤ β/3`
at `β < 3/2` has strictly positive degree variance (`M_2 > 1/4`). -/
theorem degMoment_two_gt_quarter_of_low {n : Nat} {β : R} {Y : Step n}
    (feas : FeasibleSimplexStep n β Y) (half : density Y.1 Y.2 = 1 / 2)
    (below : β < 3 / 2) (low : ∃ i, 0 < Y.1 i ∧ degree Y.1 Y.2 i ≤ β / 3) :
    1 / 4 < degMoment Y 2 := by
  obtain ⟨i₀, hi₀, hdi₀⟩ := low
  let d := degree Y.1 Y.2
  have hexp : mean Y.1 (fun i => (d i - 1 / 2) * (d i - 1 / 2)) = degMoment Y 2 - 1 / 4 := by
    have hpt : (fun i => (d i - 1 / 2) * (d i - 1 / 2)) =
        (fun i => (powR (d i) 2 + (-1 : R) * d i) + 1 / 4) := funext fun i => by
      simp only [powR]; grind only
    rw [hpt, mean_add_right, mean_add_right, mean_scale_right, mean_const_eq Y.1 feas.1.2]
    change degMoment Y 2 + (-1 : R) * density Y.1 Y.2 + 1 / 4 = _
    rw [half]; grind only
  have hnn : ∀ i, 0 ≤ Y.1 i * ((d i - 1 / 2) * (d i - 1 / 2)) := fun i =>
    OrderedRing.mul_nonneg (feas.1.1 i) (sq_nonneg _)
  have hpos : 0 < mean Y.1 (fun i => (d i - 1 / 2) * (d i - 1 / 2)) :=
    (fsum_pos_iff hnn).mpr ⟨i₀, OrderedRing.mul_pos hi₀ (sq_pos_of_ne_zero (by grind only))⟩
  rw [hexp] at hpos; grind only

/-- Mantel / Cauchy–Schwarz converse: any half-density feasible step-graphon
with `M_2 > 1/4` cannot be triangle-free on its positive support, so it
necessarily has a positive-mass vertex of degree `≤ β/3`. -/
theorem low_of_degMoment_two_gt_quarter {n : Nat} {β : R} {Y : Step n}
    (feas : FeasibleSimplexStep n β Y) (half : density Y.1 Y.2 = 1 / 2)
    (hgt : 1 / 4 < degMoment Y 2) :
    ∃ i, 0 < Y.1 i ∧ degree Y.1 Y.2 i ≤ β / 3 := by
  by_cases hex : ∃ t : Triple n, 0 < Y.1 t.1 ∧ 0 < Y.1 t.2.1 ∧ 0 < Y.1 t.2.2 ∧ Occupied Y.2 t
  · obtain ⟨⟨a, b, c⟩, ha, hb, hc, hocc⟩ := hex
    have hcap := feas.2.2.2 (a, b, c) hocc
    unfold slots at hcap
    by_cases h1 : degree Y.1 Y.2 a ≤ β / 3
    · exact ⟨a, ha, h1⟩
    · by_cases h2 : degree Y.1 Y.2 b ≤ β / 3
      · exact ⟨b, hb, h2⟩
      · exact ⟨c, hc, by grind only⟩
  · exfalso
    have hpair : ∀ i j, Y.1 i * Y.1 j * Y.2 i j * (degree Y.1 Y.2 i + degree Y.1 Y.2 j) ≤
        Y.1 i * Y.1 j * Y.2 i j := fun i j => by
      by_cases hi : 0 < Y.1 i
      · by_cases hj : 0 < Y.1 j
        · by_cases hij : 0 < Y.2 i j
          · have hdisj : ∀ k, Y.1 k * (Y.2 i k + Y.2 j k) ≤ Y.1 k * 1 := fun k => by
              by_cases hk : 0 < Y.1 k
              · have hsum : Y.2 i k + Y.2 j k ≤ 1 := by
                  by_cases hik : 0 < Y.2 i k
                  · by_cases hjk : 0 < Y.2 j k
                    · exact (hex ⟨(i, j, k), hi, hj, hk, hij, hjk, by rw [feas.2.1]; exact hik⟩).elim
                    · have hz : Y.2 j k = 0 := Std.le_antisymm (Std.not_lt.mp hjk) (feas.2.2.1 j k).1
                      have hb := (feas.2.2.1 i k).2; rw [hz]; grind only
                  · have hz : Y.2 i k = 0 := Std.le_antisymm (Std.not_lt.mp hik) (feas.2.2.1 i k).1
                    have hb := (feas.2.2.1 j k).2; rw [hz]; grind only
                exact OrderedRing.mul_le_mul_of_nonneg_left hsum (Std.le_of_lt hk)
              · have hz : Y.1 k = 0 := Std.le_antisymm (Std.not_lt.mp hk) (feas.1.1 k)
                rw [hz]; grind only
            have hdeg : degree Y.1 Y.2 i + degree Y.1 Y.2 j ≤ 1 := by
              have hle := fsum_mono hdisj
              have hlhs : fsum (fun k => Y.1 k * (Y.2 i k + Y.2 j k)) =
                  degree Y.1 Y.2 i + degree Y.1 Y.2 j := by
                change mean Y.1 (fun k => Y.2 i k + Y.2 j k) = _; exact mean_add_right ..
              have hrhs : fsum (fun k => Y.1 k * (1 : R)) = 1 := by
                change mean Y.1 (fun _ => 1) = 1; rw [mean_one_right, feas.1.2]
              rwa [hlhs, hrhs] at hle
            have hwt : 0 ≤ Y.1 i * Y.1 j * Y.2 i j :=
              OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt hi) (Std.le_of_lt hj))
                (Std.le_of_lt hij)
            simpa only [Semiring.mul_one] using OrderedRing.mul_le_mul_of_nonneg_left hdeg hwt
          · have hz : Y.2 i j = 0 := Std.le_antisymm (Std.not_lt.mp hij) (feas.2.2.1 i j).1
            rw [hz]; grind only
        · have hz : Y.1 j = 0 := Std.le_antisymm (Std.not_lt.mp hj) (feas.1.1 j)
          rw [hz]; grind only
      · have hz : Y.1 i = 0 := Std.le_antisymm (Std.not_lt.mp hi) (feas.1.1 i)
        rw [hz]; grind only
    have hsum := fsum_mono fun i => fsum_mono (hpair i)
    have hlhs : fsum (fun i => fsum (fun j =>
        Y.1 i * Y.1 j * Y.2 i j * (degree Y.1 Y.2 i + degree Y.1 Y.2 j))) =
        2 * degMoment Y 2 := by
      have h1 : (fun i => fsum fun j =>
          Y.1 i * Y.1 j * Y.2 i j * (degree Y.1 Y.2 i + degree Y.1 Y.2 j)) =
          (fun i => Y.1 i * (degree Y.1 Y.2 i * degree Y.1 Y.2 i) +
            fsum fun j => Y.1 j * (Y.1 i * Y.2 j i * degree Y.1 Y.2 j)) := funext fun i => by
        rw [fsum_congr (g := fun j =>
          (Y.1 i * degree Y.1 Y.2 i) * (Y.1 j * Y.2 i j) +
            Y.1 j * (Y.1 i * Y.2 j i * degree Y.1 Y.2 j))
          (fun j => by rw [feas.2.1 i j]; grind only), fsum_add, fsum_scale]
        change (Y.1 i * degree Y.1 Y.2 i) * degree Y.1 Y.2 i + _ = _
        grind only
      rw [h1, fsum_add, fsum_swap]
      have h2 : fsum (fun j => fsum fun i => Y.1 j * (Y.1 i * Y.2 j i * degree Y.1 Y.2 j)) =
          fsum (fun j => Y.1 j * (degree Y.1 Y.2 j * degree Y.1 Y.2 j)) := by
        apply fsum_congr; intro j
        rw [fsum_congr (g := fun i => (Y.1 j * degree Y.1 Y.2 j) * (Y.1 i * Y.2 j i))
          (fun _ => by grind only), fsum_scale]
        change (Y.1 j * degree Y.1 Y.2 j) * degree Y.1 Y.2 j = _
        grind only
      rw [h2]
      have hm2 : degMoment Y 2 = fsum (fun i => Y.1 i * (degree Y.1 Y.2 i * degree Y.1 Y.2 i)) := by
        unfold degMoment mean; apply fsum_congr; intro i; simp only [powR]; grind only
      rw [hm2]; grind only
    have hrhs : fsum (fun i => fsum (fun j => Y.1 i * Y.1 j * Y.2 i j)) = density Y.1 Y.2 := by
      unfold density degree mean
      apply fsum_congr; intro i; rw [← fsum_scale]; apply fsum_congr; intro j; grind only
    rw [hlhs, hrhs, half] at hsum
    grind only

/-- **Existence of a lexicographically degree-moment maximal `HalfSupport`**:
whenever there exists any half-density `JointMax β Y₀` with a low vertex at
`β ≤ B < 3/2`, a `LexSelected β Y` exists and automatically inherits half
density, a low vertex, and full `HalfSupport β B Y`. -/
theorem exists_lex_selected_half_support {n : Nat} (hn : 0 < n) {β B : R}
    (bp : 0 < B) (small : B < 3 / 2) (bb : β ≤ B) {Y₀ : Step n}
    (best₀ : JointMax β Y₀) (half₀ : density Y₀.1 Y₀.2 = 1 / 2)
    (low₀ : ∃ i, 0 < Y₀.1 i ∧ degree Y₀.1 Y₀.2 i ≤ β / 3) :
    ∃ Y : Step n, LexSelected β Y ∧ JointMax β Y ∧ density Y.1 Y.2 = 1 / 2 ∧
      (∃ i, 0 < Y.1 i ∧ degree Y.1 Y.2 i ≤ β / 3) ∧ HalfSupport β B Y := by
  obtain ⟨Y, hlex⟩ := exists_lex_selected hn β
  have best : JointMax β Y := hlex 0
  have half : density Y.1 Y.2 = 1 / 2 :=
    half₀ ▸ Std.le_antisymm (best₀.2 Y best.1) (best.2 Y₀ best₀.1)
  have hm2_0 := degMoment_two_gt_quarter_of_low best₀.1 half₀ (by grind only) low₀
  have hm2_le : degMoment Y₀ 2 ≤ degMoment Y 2 := (hlex 1).2 Y₀ best₀
  have low := low_of_degMoment_two_gt_quarter best.1 half (Std.lt_of_lt_of_le hm2_0 hm2_le)
  exact ⟨Y, hlex, best, half, low, refresh_on_support bp small bb best half low⟩

/-- **Transfer of `LexSelected` along any injective embedding**: if `Y : Step n`
is `LexSelected β` and `Z : Step m` is feasible with an injection
`e : Fin m → Fin n`, identical density, and identical degree moments, then `Z`
is `LexSelected β` on `Step m` (handles both positive-support restriction and
minimum-twin collapse uniformly). -/
theorem lexSelected_of_embed {m n : Nat} {β : R} {Y : Step n} {Z : Step m}
    (e : Fin m → Fin n) (inj : ∀ a b, e a = e b → a = b)
    (hY : LexSelected β Y) (hZf : FeasibleSimplexStep m β Z)
    (hdens : density Z.1 Z.2 = density Y.1 Y.2)
    (hmom : ∀ k, degMoment Z k = degMoment Y k) :
    LexSelected β Z := by
  have hm : 0 < m := pos_of_fsum_one hZf.1.2
  let m0 : Fin m := ⟨0, hm⟩
  let proj : Fin n → Fin m := fun i => if h : ∃ a, e a = i then h.choose else m0
  have proj_e (a : Fin m) : proj (e a) = a := by
    have h : ∃ b, e b = e a := ⟨a, rfl⟩
    dsimp [proj]; rw [dite_eq_left h]; exact inj _ _ h.choose_spec
  let lift : Step m → Step n := fun T =>
    (fun i => if h : ∃ a, e a = i then T.1 h.choose else 0,
     fun i j => T.2 (proj i) (proj j))
  have lift_mean (T : Step m) (f : Mass m) :
      mean (lift T).1 (fun i => f (proj i)) = mean T.1 f := by
    have h1 := fsum_image_eq e inj (fun i => ∃ a, e a = i) (fun _ => Iff.rfl)
      (fun i => (lift T).1 i * f (proj i))
    have hleft : fsum (fun a : Fin m => (lift T).1 (e a) * f (proj (e a))) = mean T.1 f := by
      unfold mean; apply fsum_congr; intro a
      have h : ∃ b, e b = e a := ⟨a, rfl⟩
      dsimp [lift]; rw [dite_eq_left h, inj _ _ h.choose_spec, proj_e]
    rw [← hleft, h1]; unfold mean; apply fsum_congr; intro i
    by_cases h : ∃ a, e a = i
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; dsimp [lift]; rw [dite_eq_right h]; grind only
  have lift_deg (T : Step m) (i : Fin n) :
      degree (lift T).1 (lift T).2 i = degree T.1 T.2 (proj i) :=
    lift_mean T (T.2 (proj i))
  have lift_dens (T : Step m) : density (lift T).1 (lift T).2 = density T.1 T.2 := by
    unfold density; rw [funext (lift_deg T)]; exact lift_mean T (degree T.1 T.2)
  have lift_mom (T : Step m) (k : Nat) : degMoment (lift T) k = degMoment T k := by
    unfold degMoment; rw [show (fun i => powR (degree (lift T).1 (lift T).2 i) k) =
      (fun i => powR (degree T.1 T.2 (proj i)) k) from funext fun i => by rw [lift_deg]]
    exact lift_mean T (fun a => powR (degree T.1 T.2 a) k)
  have lift_feas (T : Step m) (hT : FeasibleSimplexStep m β T) : FeasibleSimplexStep n β (lift T) := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i j => hT.2.1 (proj i) (proj j),
      fun i j => hT.2.2.1 (proj i) (proj j), fun t occ => ?_⟩
    · dsimp [lift]; split
      · exact hT.1.1 _
      · exact Std.le_refl _
    · have h := lift_mean T (fun _ => 1)
      rw [mean_one_right, mean_one_right, hT.1.2] at h; exact h
    · have h := hT.2.2.2 (proj t.1, proj t.2.1, proj t.2.2) occ
      unfold slots at h ⊢; rw [lift_deg, lift_deg, lift_deg]; exact h
  have aux (k : Nat) : LexMax β k Z ∧ ∀ T : Step m, LexMax β k T → LexMax β k (lift T) := by
    induction k with
    | zero =>
      have hZ0 : JointMax β Z := ⟨hZf, fun T hT => by
        rw [hdens, ← lift_dens T]; exact (hY 0).2 (lift T) (lift_feas T hT)⟩
      refine ⟨hZ0, fun T hT => ⟨lift_feas T hT.1, fun U hU => ?_⟩⟩
      have hTZ : density T.1 T.2 = density Z.1 Z.2 :=
        Std.le_antisymm (hZ0.2 T hT.1) (hT.2 Z hZf)
      rw [lift_dens T, hTZ, hdens]; exact (hY 0).2 U hU
    | succ k ih =>
      have hZ1 : LexMax β (k + 1) Z := ⟨ih.1, fun T hT => by
        rw [hmom (k + 2), ← lift_mom T (k + 2)]
        exact (hY (k + 1)).2 (lift T) (ih.2 T hT)⟩
      refine ⟨hZ1, fun T hT => ⟨ih.2 T hT.1, fun U hU => ?_⟩⟩
      have hZT : degMoment Z (k + 2) ≤ degMoment T (k + 2) := hT.2 Z ih.1
      rw [lift_mom T (k + 2)]
      exact Std.le_trans ((hY (k + 1)).2 U hU) (by rw [← hmom (k + 2)]; exact hZT)
  exact fun k => (aux k).1

/-- **All-moment orthogonality (`2935`)**: on any positive-support `LexSelected β (μ, W)`,
every `g` with `mean μ g = 0` and `W g = 0` is orthogonal to every degree power
`d^j` (`∀ j : Nat, mean μ (g * d^j) = 0`). -/
theorem degree_moment_orthogonality {n : Nat} {β : R} {μ g : Mass n} {W : Kernel n R}
    (hlex : LexSelected β (μ, W)) (hp : ∀ i, 0 < μ i)
    (hmean : mean μ g = 0) (hker : ∀ i, mean μ (fun k => W i k * g k) = 0) :
    ∀ j : Nat, mean μ (fun i => g i * powR (degree μ W i) j) = 0 := by
  have base := (hlex 0).1
  let M : R := 1 + fsum (fun i => absR (g i))
  have hM_ge : 1 ≤ M := by
    have hnn := fsum_nonneg (fun i => absR_nonneg (g i)); unfold M; grind only
  have hM_pos : 0 < M := by grind only
  let δ : R := M⁻¹
  have hδ_pos : 0 < δ := Field.IsOrdered.inv_pos_iff.mpr hM_pos
  have habs_lt (i : Fin n) : absR (g i) < M := by
    have hle : absR (g i) ≤ fsum (fun k => absR (g k)) := by
      rw [← fsum_indicator i (absR (g i))]
      exact fsum_mono fun k => by
        by_cases e : i = k
        · subst k; simp only [ite_true]; exact Std.le_refl _
        · simp only [e, ite_false]; exact absR_nonneg (g k)
    unfold M; grind only
  have h1 : mean μ (fun i => g i * degree μ W i) = 0 := by
    have h1' : mean μ (fun i => g i * degree μ W i) =
        mean μ (fun i => mean μ (fun k => g i * W i k)) := by
      congr 1; funext i; unfold degree; rw [mean_scale_right]
    rw [h1', mean_swap_eq]
    have hinner : ∀ k, mean μ (fun i => g i * W i k) = 0 := fun k => by
      have eq : (fun i => g i * W i k) = (fun i => W k i * g i) :=
        funext fun i => by rw [show W i k = W k i from base.2.1 i k]; grind only
      rw [eq, hker k]
    rw [funext hinner, mean_zero_right]
  let rew : R → Step n := fun s => (fun i => μ i * (1 + s * g i), W)
  have rew_mean (s : R) (f : Mass n) :
      mean (rew s).1 f = mean μ f + s * mean μ (fun i => g i * f i) := by
    unfold rew mean
    rw [fsum_congr (g := fun i => μ i * f i + s * (μ i * (g i * f i)))
      (fun _ => by grind only), fsum_add, fsum_scale]
  have rew_deg (s : R) (i : Fin n) : degree (rew s).1 (rew s).2 i = degree μ W i := by
    unfold degree
    rw [rew_mean]
    have eq : (fun k => g k * W i k) = (fun k => W i k * g k) := funext fun _ => by grind only
    rw [eq, hker i]; grind only
  have rew_dens (s : R) : density (rew s).1 (rew s).2 = density μ W := by
    unfold density; rw [funext (rew_deg s), rew_mean, h1]; grind only
  have rew_mom (s : R) (k : Nat) :
      degMoment (rew s) k = degMoment (μ, W) k + s * mean μ (fun i => g i * powR (degree μ W i) k) := by
    unfold degMoment
    rw [show (fun i => powR (degree (rew s).1 (rew s).2 i) k) =
      (fun i => powR (degree μ W i) k) from funext fun i => by rw [rew_deg]]
    exact rew_mean s _
  have rew_joint (s : R) (hs : absR s ≤ δ) : JointMax β (rew s) := by
    have hpos_fac (i : Fin n) : 0 ≤ 1 + s * g i := by
      have hmul := OrderedRing.mul_le_mul_of_nonneg_right hs (absR_nonneg (g i))
      have hlt := OrderedRing.mul_lt_mul_of_pos_left (habs_lt i) hδ_pos
      have hcan : δ * M = 1 := Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt hM_pos))
      rw [hcan] at hlt
      have hab : absR (s * g i) < 1 := by rw [absR_mul]; exact Std.lt_of_le_of_lt hmul hlt
      have hb := absR_lt_iff.mp hab
      grind only
    have hfeas : FeasibleSimplexStep n β (rew s) := by
      refine ⟨⟨fun i => OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (hpos_fac i), ?_⟩,
        base.2.1, base.2.2.1, fun t occ => ?_⟩
      · have h := rew_mean s (fun _ => 1)
        rw [mean_one_right, mean_one_right, base.1.2,
          show (fun i => g i * (1 : R)) = g from funext fun _ => by grind only, hmean] at h
        grind only
      · unfold slots; rw [rew_deg, rew_deg, rew_deg]; exact base.2.2.2 t occ
    exact ⟨hfeas, fun T hT => by rw [rew_dens]; exact (hlex 0).2 T hT⟩
  have hlex_both : ∀ k, LexMax β k (rew δ) ∧ LexMax β k (rew (-δ)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨rew_joint δ (by rw [absR]; rw [ite_eq_left (Std.le_of_lt hδ_pos)]; exact Std.le_refl _),
        rew_joint (-δ) (by rw [absR_neg, absR, ite_eq_left (Std.le_of_lt hδ_pos)]; exact Std.le_refl _)⟩
    | succ k ih =>
      have hle_pos := (hlex (k + 1)).2 (rew δ) ih.1
      have hle_neg := (hlex (k + 1)).2 (rew (-δ)) ih.2
      rw [rew_mom δ (k + 2)] at hle_pos
      rw [rew_mom (-δ) (k + 2)] at hle_neg
      have hI : mean μ (fun i => g i * powR (degree μ W i) (k + 2)) = 0 := by
        apply Std.le_antisymm
        · apply Std.not_lt.mp; intro hgt
          have := OrderedRing.mul_pos hδ_pos hgt; grind only
        · apply Std.not_lt.mp; intro hlt
          have := OrderedRing.mul_pos hδ_pos (show 0 < -mean μ (fun i => g i * powR (degree μ W i) (k + 2))
            by grind only)
          grind only
      refine ⟨⟨ih.1, fun U hU => ?_⟩, ⟨ih.2, fun U hU => ?_⟩⟩
      · rw [rew_mom δ (k + 2), hI]; have := (hlex (k + 1)).2 U hU; grind only
      · rw [rew_mom (-δ) (k + 2), hI]; have := (hlex (k + 1)).2 U hU; grind only
  intro j
  cases j with
  | zero =>
    simpa only [powR, Semiring.mul_one] using hmean
  | succ j =>
    cases j with
    | zero =>
      have eq : (fun i => g i * powR (degree μ W i) 1) = (fun i => g i * degree μ W i) :=
        funext fun i => by simp only [powR]; grind only
      rw [eq]; exact h1
    | succ k =>
      have hle_pos := (hlex (k + 1)).2 (rew δ) (hlex_both k).1
      have hle_neg := (hlex (k + 1)).2 (rew (-δ)) (hlex_both k).2
      rw [rew_mom δ (k + 2)] at hle_pos
      rw [rew_mom (-δ) (k + 2)] at hle_neg
      apply Std.le_antisymm
      · apply Std.not_lt.mp; intro hgt
        have := OrderedRing.mul_pos hδ_pos hgt; grind only
      · apply Std.not_lt.mp; intro hlt
        have := OrderedRing.mul_pos hδ_pos (show 0 < -mean μ (fun i => g i * powR (degree μ W i) (k + 2))
          by grind only)
        grind only

private def polyProd (S : List R) (x : R) : R :=
  S.foldr (fun r acc => (x - r) * acc) 1

private theorem polyProd_eq_zero_of_mem {S : List R} {x : R} (hx : x ∈ S) :
    polyProd S x = 0 := by
  induction S with
  | nil => cases hx
  | cons r rs ih =>
    change (x - r) * polyProd rs x = 0
    rcases List.mem_cons.mp hx with rfl | hrs
    · grind only
    · rw [ih hrs, Semiring.mul_zero]

private theorem polyProd_ne_zero_of_forall_ne {S : List R} {x : R} (hne : ∀ r ∈ S, r ≠ x) :
    polyProd S x ≠ 0 := by
  induction S with
  | nil => change (1 : R) ≠ 0; grind only
  | cons r rs ih =>
    change (x - r) * polyProd rs x ≠ 0
    have h1 : x - r ≠ 0 := by have := hne r (by simp); grind only
    have h2 : polyProd rs x ≠ 0 := ih fun u hu => hne u (by simp [hu])
    intro hzero
    have := congrArg (fun z : R => (x - r)⁻¹ * z) hzero
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel h1, Semiring.one_mul, Semiring.mul_zero] at this
    exact h2 this

private theorem mean_polyProd_zero {n : Nat} {μ g d : Mass n}
    (hm : ∀ j : Nat, mean μ (fun i => g i * powR (d i) j) = 0) (S : List R) :
    ∀ j : Nat, mean μ (fun i => g i * polyProd S (d i) * powR (d i) j) = 0 := by
  induction S with
  | nil =>
    intro j
    have eq : (fun i => g i * polyProd [] (d i) * powR (d i) j) = (fun i => g i * powR (d i) j) :=
      funext fun i => by change g i * 1 * _ = _; grind only
    rw [eq]; exact hm j
  | cons r rs ih =>
    intro j
    have eq : (fun i => g i * polyProd (r :: rs) (d i) * powR (d i) j) =
        (fun i => g i * polyProd rs (d i) * powR (d i) (j + 1) -
          r * (g i * polyProd rs (d i) * powR (d i) j)) := funext fun i => by
      change g i * ((d i - r) * polyProd rs (d i)) * powR (d i) j =
        g i * polyProd rs (d i) * (d i * powR (d i) j) - _
      grind only
    rw [eq, mean_sub_right, mean_scale_right, ih (j + 1), ih j]; grind only

private def dedupR : List R → List R
  | [] => []
  | x :: xs => if x ∈ xs then dedupR xs else x :: dedupR xs

private theorem mem_dedupR {l : List R} {x : R} : x ∈ dedupR l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupR]
  | cons y ys ih =>
    dsimp [dedupR]
    by_cases hy : y ∈ ys
    · rw [ite_eq_left hy, ih]
      exact ⟨fun h => List.mem_cons_of_mem _ h,
        fun h => (List.mem_cons.mp h).elim (fun e => e ▸ hy) id⟩
    · rw [ite_eq_right hy]
      simp only [List.mem_cons, ih]

private theorem nodup_dedupR (l : List R) : (dedupR l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    dsimp [dedupR]
    by_cases hy : y ∈ ys
    · rw [ite_eq_left hy]; exact ih
    · rw [ite_eq_right hy]
      exact List.nodup_cons.mpr ⟨fun h => hy (mem_dedupR.mp h), ih⟩

/-- **Degree-level and degree-band invariance (`2935`)**: on a positive-support
`LexSelected β (μ, W)`, any `g` with `mean μ g = 0` and `W g = 0` has zero
total weighted mass on EVERY degree level `d₀` and EVERY degree band `B : R → Prop`. -/
theorem degree_level_price_invariance {n : Nat} {β : R} {μ g : Mass n} {W : Kernel n R}
    (hlex : LexSelected β (μ, W)) (hp : ∀ i, 0 < μ i)
    (hmean : mean μ g = 0) (hker : ∀ i, mean μ (fun k => W i k * g k) = 0) :
    (∀ d₀ : R, mean μ (fun i => if degree μ W i = d₀ then g i else 0) = 0) ∧
    (∀ B : R → Prop, mean μ (fun i => if B (degree μ W i) then g i else 0) = 0) := by
  have hm := degree_moment_orthogonality hlex hp hmean hker
  have single (d₀ : R) : mean μ (fun i => if degree μ W i = d₀ then g i else 0) = 0 := by
    let S := ((List.finRange n).map (degree μ W)).filter (fun r => decide (r ≠ d₀))
    have hpoly := mean_polyProd_zero hm S 0
    have hpt : (fun i => g i * polyProd S (degree μ W i) * powR (degree μ W i) 0) =
        (fun i => polyProd S d₀ * (if degree μ W i = d₀ then g i else 0)) := funext fun i => by
      by_cases heq : degree μ W i = d₀
      · rw [ite_eq_left heq, heq]; change g i * polyProd S d₀ * 1 = _; grind only
      · rw [ite_eq_right heq]
        have hmem : degree μ W i ∈ S :=
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩,
            decide_eq_true heq⟩
        rw [polyProd_eq_zero_of_mem hmem]; grind only
    rw [hpt, mean_scale_right] at hpoly
    have hnz : polyProd S d₀ ≠ 0 := polyProd_ne_zero_of_forall_ne fun r hr =>
      of_decide_eq_true (List.mem_filter.mp hr).2
    have hcan := congrArg (fun z : R => (polyProd S d₀)⁻¹ * z) hpoly
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel hnz, Semiring.one_mul, Semiring.mul_zero] at hcan
    exact hcan
  refine ⟨single, fun B => ?_⟩
  let L := dedupR (((List.finRange n).map (degree μ W)).filter (fun r => decide (B r)))
  have hmemL (i : Fin n) : degree μ W i ∈ L ↔ B (degree μ W i) := by
    rw [mem_dedupR, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hB => ⟨List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, hB⟩⟩
  have hlist : ∀ l : List R, l.Nodup → mean μ (fun i => if degree μ W i ∈ l then g i else 0) = 0 := by
    intro l
    induction l with
    | nil =>
      intro _; simp only [List.not_mem_nil, ite_false]; exact mean_zero_right μ
    | cons r ls ih =>
      intro hnd
      have ⟨hnot, hls⟩ := List.nodup_cons.mp hnd
      have hpt : (fun i => if degree μ W i ∈ r :: ls then g i else 0) =
          (fun i => (if degree μ W i = r then g i else 0) +
            (if degree μ W i ∈ ls then g i else 0)) := funext fun i => by
        by_cases heq : degree μ W i = r
        · have hnot' : degree μ W i ∉ ls := heq ▸ hnot
          have hmem' : degree μ W i ∈ r :: ls := List.mem_cons.mpr (.inl heq)
          rw [ite_eq_left hmem', ite_eq_left heq, ite_eq_right hnot']; grind only
        · by_cases hls' : degree μ W i ∈ ls
          · have hmem' : degree μ W i ∈ r :: ls := List.mem_cons.mpr (.inr hls')
            rw [ite_eq_left hmem', ite_eq_right heq, ite_eq_left hls']; grind only
          · have hmem' : degree μ W i ∉ r :: ls := fun h =>
              (List.mem_cons.mp h).elim heq hls'
            rw [ite_eq_right hmem', ite_eq_right heq, ite_eq_right hls']; grind only
      rw [hpt, mean_add_right, single r, ih hls]; grind only
  have hL := hlist L (nodup_dedupR _)
  rw [show (fun i => if B (degree μ W i) then g i else 0) =
    (fun i => if degree μ W i ∈ L then g i else 0) from
      funext fun i => by by_cases hB : B (degree μ W i)
                         · rw [ite_eq_left hB, ite_eq_left ((hmemL i).mpr hB)]
                         · rw [ite_eq_right hB, ite_eq_right (fun h => hB ((hmemL i).mp h))]]
  exact hL

/-- **Combined Weakly-Safe Carrier Repricing + Degree-Band & Singleton-Level Price Invariance**:
on a positive-support `LexSelected β (μ, W)` at `density = 1/2` and `0 < β < 3/2`,
every weakly-safe carrier `C` admits a fresh stationary `CarrierKKT` price `p'`
with `s' = s`, `W (p' - p) = 0`, identical total price mass on every degree
level and degree band, and exact pointwise agreement `p' u = p u` at every
cell `u` that is unique in its degree level. -/
theorem weakly_safe_carrier_band_invariance {n : Nat} {μ p : Mass n} {W : Kernel n R}
    {β s : R} {C : Mask n} (hlex : LexSelected β (μ, W)) (hp : ∀ i, 0 < μ i)
    (hβ : 0 < β) (below : β < 3 / 2) (half : density μ W = 1 / 2)
    (oldBal : mean μ p = 3 * s) (oldRows : ∀ i, rowCost μ W p i = 1 / 2 - β * s)
    (ws : WeaklySafeCarrier μ W β C) :
    ∃ v : List (R × Triple n),
      CarrierKKT μ (hlex 0).1.1.2 W β C v ∧
      totalMarkedMass v = s ∧
      (∀ i, mean μ (fun k => W i k * (price μ v k - p k)) = 0) ∧
      (∀ d₀ : R, mean μ (fun i => if degree μ W i = d₀ then price μ v i else 0) =
        mean μ (fun i => if degree μ W i = d₀ then p i else 0)) ∧
      (∀ B : R → Prop, mean μ (fun i => if B (degree μ W i) then price μ v i else 0) =
        mean μ (fun i => if B (degree μ W i) then p i else 0)) ∧
      (∀ u : Fin n, (∀ i, degree μ W i = degree μ W u → i = u) → price μ v u = p u) := by
  obtain ⟨v, ck, seq, hmean0, hker0, _⟩ :=
    reprice_on_weakly_safe_carrier (hlex 0) hp hβ below half oldBal oldRows ws
  have hinv := degree_level_price_invariance hlex hp hmean0 hker0
  have hdeg (d₀ : R) : mean μ (fun i => if degree μ W i = d₀ then price μ v i else 0) =
      mean μ (fun i => if degree μ W i = d₀ then p i else 0) := by
    have hsub := hinv.1 d₀
    have hpt : (fun i => if degree μ W i = d₀ then price μ v i - p i else 0) =
        (fun i => (if degree μ W i = d₀ then price μ v i else 0) -
          (if degree μ W i = d₀ then p i else 0)) := funext fun i => by
      by_cases h : degree μ W i = d₀ <;> simp only [h, ite_true, ite_false] <;> grind only
    rw [hpt, mean_sub_right] at hsub; grind only
  have hband (B : R → Prop) : mean μ (fun i => if B (degree μ W i) then price μ v i else 0) =
      mean μ (fun i => if B (degree μ W i) then p i else 0) := by
    have hsub := hinv.2 B
    have hpt : (fun i => if B (degree μ W i) then price μ v i - p i else 0) =
        (fun i => (if B (degree μ W i) then price μ v i else 0) -
          (if B (degree μ W i) then p i else 0)) := funext fun i => by
      by_cases h : B (degree μ W i) <;> simp only [h, ite_true, ite_false] <;> grind only
    rw [hpt, mean_sub_right] at hsub; grind only
  refine ⟨v, ck, seq, hker0, hdeg, hband, fun u huniq => ?_⟩
  have h0 := hinv.1 (degree μ W u)
  have hpt : (fun i => μ i * (if degree μ W i = degree μ W u then price μ v i - p i else 0)) =
      (fun i => if u = i then μ u * (price μ v u - p u) else 0) := funext fun i => by
    by_cases eq : u = i
    · subst i; simp only [ite_true]
    · have hne : degree μ W i ≠ degree μ W u := fun h => eq (huniq i h).symm
      simp only [eq, hne, ite_false, Semiring.mul_zero]
  unfold mean at h0
  rw [hpt, fsum_indicator] at h0
  have hcan := congrArg (fun z : R => (μ u)⁻¹ * z) h0
  rw [← Semiring.mul_assoc, Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt (hp u))),
    Semiring.one_mul, Semiring.mul_zero] at hcan
  grind only

end LexicographicMomentSelection

/-!
================================================================================
SECTION 3: MINIMUM-TWIN REDUCTION & UNCONDITIONAL `unique_bottom_marked` TRIGGER
================================================================================
-/

section MinimumTwinReduction

private theorem minDeg_bridge {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    ExtremalPriceCeilingAndBottomLaws.minDeg hK μ W = minDeg hK μ W :=
  Std.le_antisymm
    (ExtremalPriceCeilingAndBottomLaws.minDeg_le_deg hK μ W (botAnchor hK μ W))
    (argMin_le hK (degree μ W) (ExtremalPriceCeilingAndBottomLaws.botAnchor hK μ W))

private theorem maxDeg_bridge {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    ExtremalPriceCeilingAndBottomLaws.maxDeg hK μ W = maxDeg hK μ W :=
  Std.le_antisymm
    (le_argMax hK (degree μ W) (ExtremalPriceCeilingAndBottomLaws.topAnchor hK μ W))
    (ExtremalPriceCeilingAndBottomLaws.deg_le_maxDeg hK μ W (topAnchor hK μ W))

/-- **Unconditional opposite-edge bound for `β < 3/2`**: on any
`EqualRowCostFaceKKT` with `β < 3/2`, every occupied edge `(j, k)` satisfies
`deg j + deg k ≤ β - minDeg`. Proved in 6 lines from the strictly positive
`(1 - p)`-weighted common-neighbor count `2 * c - (1 - 3s) ≥ (3 - 2β) * s > 0`. -/
theorem occupied_deg_sum_le_beta_sub_minDeg {K : Nat} {μ : Fin K → R} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)} {c : R}
    (h : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β A w c) (hβ : β < 3 / 2)
    {j k : Fin K} (hjk : 0 < W j k) :
    degree μ W j + degree μ W k ≤ β - minDeg h.nonempty μ W := by
  apply Std.not_lt.mp; intro hgt
  let p := price μ w
  have hdisj : ∀ z : Fin K, W j z + W k z ≤ 1 := fun z => by
    by_cases hjz : 0 < W j z
    · by_cases hkz : 0 < W k z
      · have hcap := h.cap (j, k, z) ⟨hjk, hkz, by rw [h.symm]; exact hjz⟩
        have hmz : minDeg h.nonempty μ W ≤ degree μ W z := argMin_le h.nonempty (degree μ W) z
        unfold slots at hcap; grind only
      · have hz : W k z = 0 := Std.le_antisymm (Std.not_lt.mp hkz) (h.box k z).1
        have hb := (h.box j z).2; rw [hz]; grind only
    · have hz : W j z = 0 := Std.le_antisymm (Std.not_lt.mp hjz) (h.box j z).1
      have hb := (h.box k z).2; rw [hz]; grind only
  have hwt : ∀ z : Fin K, (W j z + W k z) * (1 - p z) ≤ 1 - p z := fun z => by
    have h1p : 0 < 1 - p z := by have := ExtremalPriceCeilingAndBottomLaws.price_lt_one h z; grind only
    simpa only [Semiring.one_mul] using
      OrderedRing.mul_le_mul_of_nonneg_right (hdisj z) (Std.le_of_lt h1p)
  have hmean := mean_mono_nn (fun z => Std.le_of_lt (h.pos z)) hwt
  have hlhs : mean μ (fun z => (W j z + W k z) * (1 - p z)) = 2 * c := by
    rw [show (fun z => (W j z + W k z) * (1 - p z)) =
      (fun z => W j z * (1 - p z) + W k z * (1 - p z)) from funext fun _ => by grind only,
      mean_add_right]
    change rowCost μ W p j + rowCost μ W p k = 2 * c
    rw [h.equal_row_cost j, h.equal_row_cost k]; grind only
  have hrhs : mean μ (fun z => 1 - p z) = 1 - 3 * totalMarkedMass w := by
    rw [mean_sub_right, mean_const_eq μ one 1, h.face.balance]
  rw [hlhs, hrhs, ExtremalPriceCeilingAndBottomLaws.equalRowCost_value h] at hmean
  have hdens := h.density_ge
  have hpos := OrderedRing.mul_pos (show 0 < 3 - 2 * β by grind only) h.mass_pos
  grind only

private theorem filter_length_lt_of_mem_false {α : Type} (l : List α) (p : α → Bool)
    {a : α} (ha : a ∈ l) (hf : p a = false) : (l.filter p).length + 1 ≤ l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · rw [hf]; simp only [Bool.false_eq_true, ite_false]; have := List.length_filter_le p xs; omega
    · cases p x <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons] <;>
        have := ih hxs <;> omega

private theorem nodup_filter_r {α : Type} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp h
      simp only [List.filter_cons]
      cases p x
      · simp only [Bool.false_eq_true, ite_false]; exact nodup_filter_r p hxs
      · simp only [ite_true]
        exact List.nodup_cons.mpr ⟨fun hm => hnot (List.mem_filter.mp hm).1, nodup_filter_r p hxs⟩

private theorem nodup_get_inj {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : Fin l.length}, l.get i = l.get j → i = j
  | [], _, i, _, _ => (Nat.not_lt_zero i.1 i.2).elim
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | x :: xs, h, ⟨0, _⟩, ⟨j + 1, hj⟩, eq => by
      have hnd := List.nodup_cons.mp h
      change x = xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ at eq
      exact (hnd.1 (eq ▸ List.get_mem xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩)).elim
  | x :: xs, h, ⟨i + 1, hi⟩, ⟨0, _⟩, eq => by
      have hnd := List.nodup_cons.mp h
      change xs.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ = x at eq
      exact (hnd.1 (eq.symm ▸ List.get_mem xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩)).elim
  | _ :: xs, h, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, eq => by
      have hnd := List.nodup_cons.mp h
      have hij := nodup_get_inj hnd.2 (i := ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
        (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩) eq
      exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hij))

/-- List of all non-minimum-degree cells of `(μ, W)`. -/
def nonMinList {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) : List (Fin K) :=
  (List.finRange K).filter (fun i => decide (degree μ W i ≠ minDeg hK μ W))

/-- Total mass of the minimum-degree class `L = {i | deg i = minDeg}`. -/
def minClassMass {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) : R :=
  mean μ (fun i => if degree μ W i = minDeg hK μ W then (1 : R) else 0)

/-- Number of cells after collapsing the entire minimum-degree class `L` into
one twin cell (`0`), keeping each exterior cell `O` unchanged. -/
abbrev collapsedOrder {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) : Nat :=
  (nonMinList hK μ W).length + 1

/-- Canonical injection from collapsed cells back into `Fin K` (`0 ↦ botAnchor`,
`j + 1 ↦ O_j`). -/
def collapsedEmbed {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    Fin (collapsedOrder hK μ W) → Fin K := fun u =>
  match u with
  | ⟨0, _⟩ => botAnchor hK μ W
  | ⟨j + 1, hj⟩ => (nonMinList hK μ W).get ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- Collapsed cell masses: cell `0` carries `minClassMass`, and exterior cells
keep their original masses. -/
def collapsedMass {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    Mass (collapsedOrder hK μ W) := fun u =>
  match u with
  | ⟨0, _⟩ => minClassMass hK μ W
  | ⟨j + 1, hj⟩ => μ ((nonMinList hK μ W).get ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

/-- Collapsed kernel obtained by averaging `W` over `L × L` and `L × O`, keeping
`W` untouched on `O × O`. -/
def collapsedKernel {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    Kernel (collapsedOrder hK μ W) R := fun u v =>
  let m₀ := minDeg hK μ W
  let ℓ := minClassMass hK μ W
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      (mean μ fun i => if degree μ W i = m₀ then
        mean μ (fun i' => if degree μ W i' = m₀ then W i i' else 0) else 0) / (ℓ * ℓ)
  | ⟨0, _⟩, ⟨k + 1, hk⟩ =>
      let y := (nonMinList hK μ W).get ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (mean μ fun i => if degree μ W i = m₀ then W i y else 0) / ℓ
  | ⟨j + 1, hj⟩, ⟨0, _⟩ =>
      let x := (nonMinList hK μ W).get ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      (mean μ fun i => if degree μ W i = m₀ then W x i else 0) / ℓ
  | ⟨j + 1, hj⟩, ⟨k + 1, hk⟩ =>
      W ((nonMinList hK μ W).get ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
        ((nonMinList hK μ W).get ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

theorem collapsedOrder_le {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    collapsedOrder hK μ W ≤ K := by
  have h := filter_length_lt_of_mem_false (List.finRange K)
    (fun i => decide (degree μ W i ≠ minDeg hK μ W))
    (List.mem_finRange (botAnchor hK μ W))
    (by simp only [decide_eq_false_iff_not, Classical.not_not]; rfl)
  rw [List.length_finRange] at h
  exact h

theorem collapsedOrder_pos {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    0 < collapsedOrder hK μ W :=
  Nat.zero_lt_succ _

private theorem nonMinList_nodup {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    (nonMinList hK μ W).Nodup :=
  nodup_filter_r _ (List.nodup_finRange K)

private theorem nonMinList_get_ne {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R)
    (j : Fin (nonMinList hK μ W).length) :
    degree μ W ((nonMinList hK μ W).get j) ≠ minDeg hK μ W := by
  have hmem : (nonMinList hK μ W).get j ∈ nonMinList hK μ W := List.get_mem ..
  unfold nonMinList at hmem
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem collapsedEmbed_inj {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R) :
    ∀ a b, collapsedEmbed hK μ W a = collapsedEmbed hK μ W b → a = b := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ eq
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      have hne := nonMinList_get_ne hK μ W ⟨b, Nat.lt_of_succ_lt_succ hb⟩
      change botAnchor hK μ W = (nonMinList hK μ W).get ⟨b, Nat.lt_of_succ_lt_succ hb⟩ at eq
      rw [← eq] at hne; exact (hne rfl).elim
  | succ a =>
    cases b with
    | zero =>
      have hne := nonMinList_get_ne hK μ W ⟨a, Nat.lt_of_succ_lt_succ ha⟩
      change (nonMinList hK μ W).get ⟨a, Nat.lt_of_succ_lt_succ ha⟩ = botAnchor hK μ W at eq
      rw [eq] at hne; exact (hne rfl).elim
    | succ b =>
      have hij := nodup_get_inj (nonMinList_nodup hK μ W)
        (i := ⟨a, Nat.lt_of_succ_lt_succ ha⟩) (j := ⟨b, Nat.lt_of_succ_lt_succ hb⟩) eq
      exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hij))

theorem minClassMass_pos {K : Nat} (hK : 0 < K) {μ : Mass K} (hp : ∀ i, 0 < μ i) (W : Kernel K R) :
    0 < minClassMass hK μ W := by
  unfold minClassMass mean
  refine (fsum_pos_iff fun i => ?_).mpr ⟨botAnchor hK μ W, ?_⟩
  · by_cases h : degree μ W i = minDeg hK μ W
    · simp only [h, ite_true, Semiring.mul_one]; exact Std.le_of_lt (hp i)
    · simp only [h, ite_false, Semiring.mul_zero]; exact Std.le_refl _
  · change 0 < μ (botAnchor hK μ W) * (if minDeg hK μ W = minDeg hK μ W then 1 else 0)
    simp only [ite_true, Semiring.mul_one]; exact hp _

private theorem collapsed_sum_nonMin {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R)
    (g : Mass K) :
    fsum (fun j : Fin (nonMinList hK μ W).length =>
        μ ((nonMinList hK μ W).get j) * g ((nonMinList hK μ W).get j)) =
      mean μ (fun i => if degree μ W i ≠ minDeg hK μ W then g i else 0) := by
  have h := fsum_image_eq (e := fun j : Fin (nonMinList hK μ W).length => (nonMinList hK μ W).get j)
    (fun _ _ eq => nodup_get_inj (nonMinList_nodup hK μ W) eq)
    (P := fun i => degree μ W i ≠ minDeg hK μ W)
    (fun i => by
      constructor
      · intro hne
        exact index_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hne⟩)
      · rintro ⟨j, rfl⟩
        exact nonMinList_get_ne hK μ W j)
    (fun i => μ i * g i)
  rw [h]; unfold mean; apply fsum_congr; intro i; dsimp only
  by_cases hne : degree μ W i ≠ minDeg hK μ W
  · rw [ite_eq_left hne, ite_eq_left hne]
  · rw [ite_eq_right hne, ite_eq_right hne]; grind only

private theorem collapsed_mean_const_on_min {K : Nat} (hK : 0 < K) (μ : Mass K) (W : Kernel K R)
    (f : Mass K) (c₀ : R) (hmin : ∀ i, degree μ W i = minDeg hK μ W → f i = c₀)
    (fb : Mass (collapsedOrder hK μ W)) (hf0 : fb 0 = c₀)
    (hfs : ∀ j : Fin (nonMinList hK μ W).length, fb j.succ = f ((nonMinList hK μ W).get j)) :
    mean (collapsedMass hK μ W) fb = mean μ f := by
  unfold mean
  rw [fsum_succ_split]
  have h0 : collapsedMass hK μ W 0 * fb 0 =
      mean μ (fun i => if degree μ W i = minDeg hK μ W then f i else 0) := by
    change minClassMass hK μ W * fb 0 = _
    rw [hf0]
    unfold minClassMass mean
    rw [show (fsum fun i => μ i * if degree μ W i = minDeg hK μ W then (1 : R) else 0) * c₀ =
        c₀ * fsum (fun i => μ i * if degree μ W i = minDeg hK μ W then (1 : R) else 0)
      by grind only, ← fsum_scale]
    apply fsum_congr; intro i
    by_cases h : degree μ W i = minDeg hK μ W
    · simp only [h, ite_true, hmin i h]; grind only
    · simp only [h, ite_false]; grind only
  have hs : fsum (fun j : Fin (nonMinList hK μ W).length =>
      collapsedMass hK μ W j.succ * fb j.succ) =
      mean μ (fun i => if degree μ W i ≠ minDeg hK μ W then f i else 0) := by
    have eq : (fun j : Fin (nonMinList hK μ W).length =>
        collapsedMass hK μ W j.succ * fb j.succ) =
        (fun j => μ ((nonMinList hK μ W).get j) * f ((nonMinList hK μ W).get j)) :=
      funext fun j => by rw [hfs j]; rfl
    rw [eq]; exact collapsed_sum_nonMin hK μ W f
  rw [h0, hs, ← mean_add_right]
  congr 1; funext i
  by_cases h : degree μ W i = minDeg hK μ W
  · simp only [h, ite_true, ne_eq, not_true_eq_false, ite_false]; grind only
  · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]; grind only

/-- Structural invariants of the minimum-class collapse `(μb, Wb)`: positive
normalized masses, symmetry, box `[0, 1]`, exact degree preservation, unique
minimum cell `0 = botAnchor`, exact density and all-order moment preservation. -/
theorem collapsed_basic_properties {K : Nat} (hK : 0 < K) {μ : Mass K} (hp : ∀ i, 0 < μ i)
    (one : fsum μ = 1) {W : Kernel K R} (sym : Symmetric W) (box : Box W) :
    let μb := collapsedMass hK μ W
    let Wb := collapsedKernel hK μ W
    let hK' := collapsedOrder_pos hK μ W
    (∀ u, 0 < μb u) ∧
    fsum μb = 1 ∧
    Symmetric Wb ∧
    Box Wb ∧
    degree μb Wb 0 = minDeg hK μ W ∧
    (∀ j : Fin (nonMinList hK μ W).length,
      degree μb Wb j.succ = degree μ W ((nonMinList hK μ W).get j)) ∧
    minDeg hK' μb Wb = minDeg hK μ W ∧
    botAnchor hK' μb Wb = 0 ∧
    (∀ u, degree μb Wb u = minDeg hK' μb Wb → u = botAnchor hK' μb Wb) ∧
    density μb Wb = density μ W ∧
    (∀ k, degMoment (μb, Wb) k = degMoment (μ, W) k) := by
  let μb := collapsedMass hK μ W
  let Wb := collapsedKernel hK μ W
  let m₀ := minDeg hK μ W
  let ℓ := minClassMass hK μ W
  have hℓ : 0 < ℓ := minClassMass_pos hK hp W
  have hℓ_ne : ℓ ≠ 0 := Ne.symm (Std.ne_of_lt hℓ)
  have hℓ2 : 0 < ℓ * ℓ := OrderedRing.mul_pos hℓ hℓ
  have hℓ2_ne : ℓ * ℓ ≠ 0 := Ne.symm (Std.ne_of_lt hℓ2)
  have hμb_pos : ∀ u, 0 < μb u := by
    rintro ⟨u, hu⟩
    cases u with
    | zero => exact hℓ
    | succ j => exact hp _
  have hμb_one : fsum μb = 1 := by
    rw [← mean_one_right]
    have h := collapsed_mean_const_on_min hK μ W (fun _ => 1) 1 (fun _ _ => rfl)
      (fun _ => 1) rfl (fun _ => rfl)
    rw [h, mean_one_right, one]
  have hWb_sym : Symmetric Wb := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    cases u with
    | zero =>
      cases v with
      | zero => rfl
      | succ k =>
        change (mean μ fun i => if degree μ W i = m₀ then W i _ else 0) / ℓ =
          (mean μ fun i => if degree μ W i = m₀ then W _ i else 0) / ℓ
        congr 1; congr 1; funext i
        by_cases h : degree μ W i = m₀
        · rw [ite_eq_left h, ite_eq_left h]; exact sym _ _
        · rw [ite_eq_right h, ite_eq_right h]
    | succ j =>
      cases v with
      | zero =>
        change (mean μ fun i => if degree μ W i = m₀ then W _ i else 0) / ℓ =
          (mean μ fun i => if degree μ W i = m₀ then W i _ else 0) / ℓ
        congr 1; congr 1; funext i
        by_cases h : degree μ W i = m₀
        · rw [ite_eq_left h, ite_eq_left h]; exact sym _ _
        · rw [ite_eq_right h, ite_eq_right h]
      | succ k => exact sym _ _
  have hWb_box : Box Wb := by
    have div_le_one {a b : R} (hb : 0 < b) (h0 : 0 ≤ a) (hab : a ≤ b) : 0 ≤ a / b ∧ a / b ≤ 1 := by
      have hi := Field.IsOrdered.inv_pos_iff.mpr hb
      rw [Field.div_eq_mul_inv]
      refine ⟨OrderedRing.mul_nonneg h0 (Std.le_of_lt hi), ?_⟩
      have hm := OrderedRing.mul_le_mul_of_nonneg_right hab (Std.le_of_lt hi)
      rwa [Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt hb))] at hm
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    cases u with
    | zero =>
      cases v with
      | zero =>
        refine div_le_one hℓ2 ?_ ?_
        · have := mean_mono_nn (fun i => Std.le_of_lt (hp i)) (f := fun _ => (0 : R))
            (g := fun i => if degree μ W i = m₀ then
              mean μ (fun i' => if degree μ W i' = m₀ then W i i' else 0) else 0)
            (fun i => by
              by_cases h : degree μ W i = m₀
              · rw [ite_eq_left h]
                have hinner := mean_mono_nn (fun k => Std.le_of_lt (hp k)) (f := fun _ => (0 : R))
                  (g := fun k => if degree μ W k = m₀ then W i k else 0) (fun k => by
                    by_cases hk : degree μ W k = m₀
                    · rw [ite_eq_left hk]; exact (box i k).1
                    · rw [ite_eq_right hk]; exact Std.le_refl _)
                rwa [mean_zero_right] at hinner
              · rw [ite_eq_right h]; exact Std.le_refl _)
          rwa [mean_zero_right] at this
        · have h1 : mean μ (fun i => if degree μ W i = m₀ then
              mean μ (fun i' => if degree μ W i' = m₀ then W i i' else 0) else 0) ≤
              mean μ (fun i => if degree μ W i = m₀ then ℓ else 0) :=
            mean_mono_nn (fun i => Std.le_of_lt (hp i)) fun i => by
              by_cases h : degree μ W i = m₀
              · rw [ite_eq_left h, ite_eq_left h]
                exact mean_mono_nn (fun k => Std.le_of_lt (hp k)) fun k => by
                  by_cases hk : degree μ W k = m₀
                  · rw [ite_eq_left hk, ite_eq_left hk]; exact (box i k).2
                  · rw [ite_eq_right hk, ite_eq_right hk]; exact Std.le_refl _
              · rw [ite_eq_right h, ite_eq_right h]; exact Std.le_refl _
          have h2 : mean μ (fun i => if degree μ W i = m₀ then ℓ else 0) = ℓ * ℓ := by
            rw [show (fun i => if degree μ W i = m₀ then ℓ else 0) =
              (fun i => ℓ * (if degree μ W i = m₀ then (1 : R) else 0)) from
                funext fun i => by
                  by_cases h : degree μ W i = m₀
                  · rw [ite_eq_left h, ite_eq_left h]; grind only
                  · rw [ite_eq_right h, ite_eq_right h]; grind only,
              mean_scale_right]
            rfl
          rwa [h2] at h1
      | succ k =>
        refine div_le_one hℓ ?_ ?_
        · have := mean_mono_nn (fun i => Std.le_of_lt (hp i)) (f := fun _ => (0 : R))
            (g := fun i => if degree μ W i = m₀ then W i ((nonMinList hK μ W).get ⟨k, Nat.lt_of_succ_lt_succ hv⟩) else 0)
            (fun i => by by_cases h : degree μ W i = m₀
                         · rw [ite_eq_left h]; exact (box i _).1
                         · rw [ite_eq_right h]; exact Std.le_refl _)
          rwa [mean_zero_right] at this
        · exact mean_mono_nn (fun i => Std.le_of_lt (hp i)) fun i => by
            by_cases h : degree μ W i = m₀
            · rw [ite_eq_left h, ite_eq_left h]; exact (box i _).2
            · rw [ite_eq_right h, ite_eq_right h]; exact Std.le_refl _
    | succ j =>
      cases v with
      | zero =>
        refine div_le_one hℓ ?_ ?_
        · have := mean_mono_nn (fun i => Std.le_of_lt (hp i)) (f := fun _ => (0 : R))
            (g := fun i => if degree μ W i = m₀ then W ((nonMinList hK μ W).get ⟨j, Nat.lt_of_succ_lt_succ hu⟩) i else 0)
            (fun i => by by_cases h : degree μ W i = m₀
                         · rw [ite_eq_left h]; exact (box _ i).1
                         · rw [ite_eq_right h]; exact Std.le_refl _)
          rwa [mean_zero_right] at this
        · exact mean_mono_nn (fun i => Std.le_of_lt (hp i)) fun i => by
            by_cases h : degree μ W i = m₀
            · rw [ite_eq_left h, ite_eq_left h]; exact (box _ i).2
            · rw [ite_eq_right h, ite_eq_right h]; exact Std.le_refl _
      | succ k => exact box _ _
  have hdeg_succ (j : Fin (nonMinList hK μ W).length) :
      degree μb Wb j.succ = degree μ W ((nonMinList hK μ W).get j) := by
    let x := (nonMinList hK μ W).get j
    unfold degree mean
    rw [fsum_succ_split]
    have h0 : μb 0 * Wb j.succ 0 = mean μ (fun i => if degree μ W i = m₀ then W x i else 0) := by
      let s := mean μ fun i => if degree μ W i = m₀ then W x i else 0
      change ℓ * (s / ℓ) = s
      rw [Field.div_eq_mul_inv]
      calc ℓ * (s * ℓ⁻¹) = (ℓ * ℓ⁻¹) * s := by grind only
        _ = s := by rw [Field.mul_inv_cancel hℓ_ne, Semiring.one_mul]
    have hs : fsum (fun k : Fin (nonMinList hK μ W).length => μb k.succ * Wb j.succ k.succ) =
        mean μ (fun i => if degree μ W i ≠ m₀ then W x i else 0) :=
      collapsed_sum_nonMin hK μ W (W x)
    rw [h0, hs, ← mean_add_right]
    congr 1; funext i
    by_cases h : degree μ W i = m₀
    · simp only [h, ite_true, ne_eq, not_true_eq_false, ite_false]; grind only
    · simp only [h, ite_false, ne_eq, not_false_eq_true, ite_true]; grind only
  have hdeg0 : degree μb Wb 0 = m₀ := by
    unfold degree mean
    rw [fsum_succ_split]
    have h0 : μb 0 * Wb 0 0 =
        (mean μ fun i => if degree μ W i = m₀ then
          mean μ (fun i' => if degree μ W i' = m₀ then W i i' else 0) else 0) / ℓ := by
      change ℓ * (_ / (ℓ * ℓ)) = _ / ℓ
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hinv : ℓ * (ℓ * ℓ)⁻¹ = ℓ⁻¹ := by
        have h1 : (ℓ * ℓ) * (ℓ * ℓ)⁻¹ = 1 := Field.mul_inv_cancel hℓ2_ne
        have h2 : ℓ * (ℓ * (ℓ * ℓ)⁻¹) = 1 := by grind only
        have h3 := congrArg (fun z : R => ℓ⁻¹ * z) h2
        rw [← Semiring.mul_assoc, Field.inv_mul_cancel hℓ_ne, Semiring.one_mul, Semiring.mul_one] at h3
        exact h3
      grind only
    have hs : fsum (fun k : Fin (nonMinList hK μ W).length => μb k.succ * Wb 0 k.succ) =
        (mean μ fun i => if degree μ W i = m₀ then
          mean μ (fun i' => if degree μ W i' ≠ m₀ then W i i' else 0) else 0) / ℓ := by
      have h1 : fsum (fun k : Fin (nonMinList hK μ W).length => μb k.succ * Wb 0 k.succ) =
          mean μ (fun i' => if degree μ W i' ≠ m₀ then
            (mean μ fun i => if degree μ W i = m₀ then W i i' else 0) / ℓ else 0) :=
        collapsed_sum_nonMin hK μ W (fun i' => (mean μ fun i => if degree μ W i = m₀ then W i i' else 0) / ℓ)
      rw [h1]
      have h2 : (fun i' => if degree μ W i' ≠ m₀ then
          (mean μ fun i => if degree μ W i = m₀ then W i i' else 0) / ℓ else 0) =
          (fun i' => ℓ⁻¹ * mean μ (fun i =>
            if degree μ W i = m₀ then (if degree μ W i' ≠ m₀ then W i i' else 0) else 0)) :=
        funext fun i' => by
          by_cases hne : degree μ W i' ≠ m₀
          · rw [ite_eq_left hne, Field.div_eq_mul_inv]
            have eq : (fun i => if degree μ W i = m₀ then (if degree μ W i' ≠ m₀ then W i i' else 0) else 0) =
                (fun i => if degree μ W i = m₀ then W i i' else 0) :=
              funext fun i => by rw [ite_eq_left hne]
            rw [eq]; grind only
          · rw [ite_eq_right hne]
            have eq : (fun i => if degree μ W i = m₀ then (if degree μ W i' ≠ m₀ then W i i' else 0) else 0) =
                (fun _ => 0) := funext fun i => by rw [ite_eq_right hne]; split <;> rfl
            rw [eq, mean_zero_right, Semiring.mul_zero]
      rw [h2, mean_scale_right, mean_swap_eq, Field.div_eq_mul_inv]
      have h3 : (fun i => mean μ fun i' =>
            if degree μ W i = m₀ then (if degree μ W i' ≠ m₀ then W i i' else 0) else 0) =
          (fun i => if degree μ W i = m₀ then
            mean μ (fun i' => if degree μ W i' ≠ m₀ then W i i' else 0) else 0) :=
        funext fun i => by
          by_cases h : degree μ W i = m₀
          · rw [ite_eq_left h]; congr 1; funext i'; rw [ite_eq_left h]
          · rw [ite_eq_right h]
            rw [show (fun i' => if degree μ W i = m₀ then (if degree μ W i' ≠ m₀ then W i i' else 0) else 0) =
              fun _ => 0 from funext fun _ => ite_eq_right h]
            exact mean_zero_right μ
      rw [h3]; grind only
    rw [h0, hs]
    have hadd : ∀ a b : R, a / ℓ + b / ℓ = (a + b) / ℓ := fun a b => by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
    rw [hadd, ← mean_add_right]
    have hcomb : (fun i => (if degree μ W i = m₀ then
          mean μ (fun i' => if degree μ W i' = m₀ then W i i' else 0) else 0) +
        (if degree μ W i = m₀ then
          mean μ (fun i' => if degree μ W i' ≠ m₀ then W i i' else 0) else 0)) =
        (fun i => m₀ * (if degree μ W i = m₀ then (1 : R) else 0)) := funext fun i => by
      by_cases h : degree μ W i = m₀
      · simp only [h, ite_true, ← mean_add_right]
        have htot : (fun i' => (if degree μ W i' = m₀ then W i i' else 0) +
            (if degree μ W i' ≠ m₀ then W i i' else 0)) = W i := funext fun i' => by
          by_cases hi' : degree μ W i' = m₀
          · simp only [hi', ite_true, ne_eq, not_true_eq_false, ite_false]; grind only
          · simp only [hi', ite_false, ne_eq, not_false_eq_true, ite_true]; grind only
        rw [htot]; change degree μ W i = m₀ * 1; rw [h]; grind only
      · simp only [h, ite_false]; grind only
    rw [hcomb, mean_scale_right]
    change (m₀ * ℓ) / ℓ = m₀
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel hℓ_ne, Semiring.mul_one]
  let hK' := collapsedOrder_pos hK μ W
  have hdeg_ge (u : Fin (collapsedOrder hK μ W)) : m₀ ≤ degree μb Wb u := by
    cases u with
    | mk v hv =>
      cases v with
      | zero => change m₀ ≤ degree μb Wb 0; rw [hdeg0]; exact Std.le_refl _
      | succ j =>
        change m₀ ≤ degree μb Wb (Fin.succ ⟨j, Nat.lt_of_succ_lt_succ hv⟩)
        rw [hdeg_succ]; exact argMin_le hK (degree μ W) _
  have hmin_eq : minDeg hK' μb Wb = m₀ :=
    Std.le_antisymm (by have := argMin_le hK' (degree μb Wb) 0; rwa [hdeg0] at this)
      (hdeg_ge (botAnchor hK' μb Wb))
  have huniq0 (u : Fin (collapsedOrder hK μ W)) (hu : degree μb Wb u = m₀) : u = 0 := by
    cases u with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ j =>
        have hne := nonMinList_get_ne hK μ W ⟨j, Nat.lt_of_succ_lt_succ hv⟩
        change degree μb Wb (Fin.succ ⟨j, Nat.lt_of_succ_lt_succ hv⟩) = m₀ at hu
        rw [hdeg_succ] at hu; exact (hne hu).elim
  have hbot0 : botAnchor hK' μb Wb = 0 := huniq0 _ hmin_eq
  have hdens : density μb Wb = density μ W :=
    collapsed_mean_const_on_min hK μ W (degree μ W) m₀ (fun _ h => h) (degree μb Wb) hdeg0 hdeg_succ
  have hmom (k : Nat) : degMoment (μb, Wb) k = degMoment (μ, W) k :=
    collapsed_mean_const_on_min hK μ W (fun i => powR (degree μ W i) k) (powR m₀ k)
      (fun i h => by rw [h]) (fun u => powR (degree μb Wb u) k) (by rw [hdeg0])
      (fun j => by rw [hdeg_succ])
  refine ⟨hμb_pos, hμb_one, hWb_sym, hWb_box, hdeg0, hdeg_succ, hmin_eq, hbot0,
    fun u hu => by rw [hbot0]; exact huniq0 u (hu.trans hmin_eq), hdens, hmom⟩

/-- **Feasibility of the minimum-class collapse (general `β < 3/2`)**:
for any `EqualRowCostFaceKKT` with `β < 3/2`, the ONLY extra condition needed
for `Capped μb Wb β` on the collapsed kernel is `2 * minDeg + maxDeg ≤ β` OR
independence of the minimum class `L`. Every Type-1 `(b*, j, k)` triple is
automatically safe via `occupied_deg_sum_le_beta_sub_minDeg`. -/
theorem collapsed_feasible_of_equalRowCost {K : Nat} {μ : Mass K} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)} {c : R}
    (h : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β A w c) (hβ : β < 3 / 2)
    (h2 : 2 * minDeg h.nonempty μ W + maxDeg h.nonempty μ W ≤ β ∨
      ∀ i j, degree μ W i = minDeg h.nonempty μ W → degree μ W j = minDeg h.nonempty μ W →
        W i j = 0) :
    FeasibleSimplexStep (collapsedOrder h.nonempty μ W) β
      (collapsedMass h.nonempty μ W, collapsedKernel h.nonempty μ W) := by
  have bp := collapsed_basic_properties h.nonempty h.pos one h.symm h.box
  let μb := collapsedMass h.nonempty μ W
  let Wb := collapsedKernel h.nonempty μ W
  let m₀ := minDeg h.nonempty μ W
  have hdeg0 : degree μb Wb 0 = m₀ := bp.2.2.2.2.1
  have hdegS := bp.2.2.2.2.2.1
  have h3m : 3 * m₀ ≤ β := by
    have := ExtremalPriceCeilingAndBottomLaws.three_minDeg_le_beta h
    rwa [minDeg_bridge] at this
  have hW00_of_indep :
      (∀ i j, degree μ W i = m₀ → degree μ W j = m₀ → W i j = 0) → Wb 0 0 = 0 := by
    intro hind
    change (mean μ fun i => if degree μ W i = m₀ then
        mean μ (fun i' => if degree μ W i' = m₀ then W i i' else 0) else 0) /
        (minClassMass h.nonempty μ W * minClassMass h.nonempty μ W) = 0
    have hz : (fun i => if degree μ W i = m₀ then
        mean μ (fun i' => if degree μ W i' = m₀ then W i i' else 0) else 0) = fun _ => 0 :=
      funext fun i => by
        by_cases hi : degree μ W i = m₀
        · rw [ite_eq_left hi]
          have hinner : (fun i' => if degree μ W i' = m₀ then W i i' else 0) = fun _ => 0 :=
            funext fun i' => by
              by_cases hi' : degree μ W i' = m₀
              · rw [ite_eq_left hi']; exact hind i i' hi hi'
              · rw [ite_eq_right hi']
          rw [hinner, mean_zero_right]
        · rw [ite_eq_right hi]
    rw [hz, mean_zero_right, Field.div_eq_mul_inv, Semiring.zero_mul]
  have two_bot (x : Fin (nonMinList h.nonempty μ W).length) (h00 : 0 < Wb 0 0) :
      m₀ + m₀ + degree μ W ((nonMinList h.nonempty μ W).get x) ≤ β := by
    rcases h2 with h2mD | hind
    · have hdx : degree μ W ((nonMinList h.nonempty μ W).get x) ≤ maxDeg h.nonempty μ W :=
        le_argMax h.nonempty (degree μ W) ((nonMinList h.nonempty μ W).get x)
      grind only
    · rw [hW00_of_indep hind] at h00; exact (Std.lt_irrefl h00).elim
  have one_bot (x y : Fin (nonMinList h.nonempty μ W).length) (hxy : 0 < Wb x.succ y.succ) :
      m₀ + degree μ W ((nonMinList h.nonempty μ W).get x) +
        degree μ W ((nonMinList h.nonempty μ W).get y) ≤ β := by
    change 0 < W ((nonMinList h.nonempty μ W).get x) ((nonMinList h.nonempty μ W).get y) at hxy
    have hopp := occupied_deg_sum_le_beta_sub_minDeg h hβ hxy
    grind only
  refine ⟨⟨fun u => Std.le_of_lt (bp.1 u), bp.2.1⟩, bp.2.2.1, bp.2.2.2.1, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨z, hz⟩⟩ ⟨huv, hvz, hzu⟩
  unfold slots
  cases u with
  | zero =>
    cases v with
    | zero =>
      cases z with
      | zero =>
        change degree μb Wb 0 + degree μb Wb 0 + degree μb Wb 0 ≤ β
        rw [hdeg0]; grind only
      | succ z =>
        let z' : Fin (nonMinList h.nonempty μ W).length := ⟨z, Nat.lt_of_succ_lt_succ hz⟩
        change degree μb Wb 0 + degree μb Wb 0 + degree μb Wb z'.succ ≤ β
        rw [hdeg0, hdegS]; exact two_bot z' huv
    | succ v =>
      let v' : Fin (nonMinList h.nonempty μ W).length := ⟨v, Nat.lt_of_succ_lt_succ hv⟩
      cases z with
      | zero =>
        change degree μb Wb 0 + degree μb Wb v'.succ + degree μb Wb 0 ≤ β
        rw [hdeg0, hdegS]
        have := two_bot v' hzu; grind only
      | succ z =>
        let z' : Fin (nonMinList h.nonempty μ W).length := ⟨z, Nat.lt_of_succ_lt_succ hz⟩
        change degree μb Wb 0 + degree μb Wb v'.succ + degree μb Wb z'.succ ≤ β
        rw [hdeg0, hdegS, hdegS]; exact one_bot v' z' hvz
  | succ u =>
    let u' : Fin (nonMinList h.nonempty μ W).length := ⟨u, Nat.lt_of_succ_lt_succ hu⟩
    cases v with
    | zero =>
      cases z with
      | zero =>
        change degree μb Wb u'.succ + degree μb Wb 0 + degree μb Wb 0 ≤ β
        rw [hdeg0, hdegS]
        have := two_bot u' hvz; grind only
      | succ z =>
        let z' : Fin (nonMinList h.nonempty μ W).length := ⟨z, Nat.lt_of_succ_lt_succ hz⟩
        change degree μb Wb u'.succ + degree μb Wb 0 + degree μb Wb z'.succ ≤ β
        rw [hdeg0, hdegS, hdegS]
        have := one_bot z' u' hzu; grind only
    | succ v =>
      let v' : Fin (nonMinList h.nonempty μ W).length := ⟨v, Nat.lt_of_succ_lt_succ hv⟩
      cases z with
      | zero =>
        change degree μb Wb u'.succ + degree μb Wb v'.succ + degree μb Wb 0 ≤ β
        rw [hdeg0, hdegS, hdegS]
        have := one_bot u' v' huv; grind only
      | succ z =>
        let z' : Fin (nonMinList h.nonempty μ W).length := ⟨z, Nat.lt_of_succ_lt_succ hz⟩
        change degree μb Wb u'.succ + degree μb Wb v'.succ + degree μb Wb z'.succ ≤ β
        rw [hdegS, hdegS, hdegS]
        exact h.cap ((nonMinList h.nonempty μ W).get u', (nonMinList h.nonempty μ W).get v',
          (nonMinList h.nonempty μ W).get z') ⟨huv, hvz, hzu⟩

/-- **Unconditional Feasibility of the Minimum-Class Collapse for `β ≤ 14641/10000`**
(including all `β < realY0`): `minDeg_lt_midThreshold_at_14641` automatically
discharges `2 * m + D < β`, so ZERO extra hypothesis on `L` is needed. -/
theorem collapsed_feasible_at_14641 {K : Nat} {μ : Mass K} {one : fsum μ = 1}
    {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)} {c : R}
    (h : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β A w c)
    (hβ : β ≤ 14641 / 10000) :
    FeasibleSimplexStep (collapsedOrder h.nonempty μ W) β
      (collapsedMass h.nonempty μ W, collapsedKernel h.nonempty μ W) := by
  have hmid := (ExtremalPriceCeilingAndBottomLaws.minDeg_lt_midThreshold_at_14641 h hβ).2
  rw [minDeg_bridge, maxDeg_bridge] at hmid
  exact collapsed_feasible_of_equalRowCost h (by grind only) (.inl (Std.le_of_lt hmid))

/-- **Minimum-Twin Reduction at `β ≤ 14641/10000`**:
collapsing the minimum-degree class `L` of any positive-support `JointMax`
with `EqualRowCostFaceKKT` and `density = 1/2` yields a positive-support
`JointMax` on `K' ≤ K` cells with a UNIQUE minimum cell, preserving `density`,
every degree moment, and `LexSelected`, producing a fresh `HalfSupport` witness
`wb`, and unconditionally firing `HalfSupportToMarkedInputsBridge.unique_bottom_marked`
(discharging 3 of 4 `MarkedGeometry` inputs). -/
theorem minimum_twin_reduction {K : Nat} {μ : Mass K} {W : Kernel K R} {β B : R}
    {A : Mask K} {w : List (R × Triple K)}
    (best : JointMax β (μ, W)) (hp : ∀ i, 0 < μ i) (half : density μ W = 1 / 2)
    (bp : 0 < B) (small : B < 3 / 2) (bb : β ≤ B) (hβ : β ≤ 14641 / 10000)
    (comp : Compatible μ W β A) (face : FaceKKT μ best.1.1.2 W β A w)
    (hpos : 0 < totalMarkedMass w)
    (rows : ∀ i, rowCost μ W (price μ w) i = 1 / 2 - β * totalMarkedMass w) :
    let hK := pos_of_fsum_one best.1.1.2
    let K' := collapsedOrder hK μ W
    let hK' := collapsedOrder_pos hK μ W
    let μb := collapsedMass hK μ W
    let Wb := collapsedKernel hK μ W
    K' ≤ K ∧ (∀ u, 0 < μb u) ∧ density μb Wb = 1 / 2 ∧
    (∀ k, degMoment (μb, Wb) k = degMoment (μ, W) k) ∧
    (∀ u, degree μb Wb u = minDeg hK' μb Wb → u = botAnchor hK' μb Wb) ∧
    ∃ (best' : JointMax β (μb, Wb)) (wb : List (R × Triple K')),
      (LexSelected β (μ, W) → LexSelected β (μb, Wb)) ∧
      FaceKKT μb best'.1.1.2 Wb β (AdmissibleZero μb Wb β) wb ∧
      (∀ u, rowCost μb Wb (price μb wb) u = 1 / 2 - β * totalMarkedMass wb) ∧
      0 < (1 / 2 - B / 3) / B ∧ (1 / 2 - B / 3) / B ≤ totalMarkedMass wb ∧
      totalMarkedMass wb ≤ 1 / 6 ∧
      HalfSupport β B (μb, Wb) ∧
      (let x' := faceBotProfile hK' μb best'.1.1.2 Wb β wb
       MasterContext x' realY0 → Leaf4 x' → CutRemainder x' →
         ∃ d : MarkedData x', 182 / 125 ≤ x'.β → 495 / 10000 ≤ x'.w → Geometry d) := by
  let hK := pos_of_fsum_one best.1.1.2
  let K' := collapsedOrder hK μ W
  let hK' := collapsedOrder_pos hK μ W
  let μb := collapsedMass hK μ W
  let Wb := collapsedKernel hK μ W
  have eqRow : ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ best.1.1.2 W β A w
      (1 / 2 - β * totalMarkedMass w) :=
    ⟨hK, hp, best.1.2.1, best.1.2.2.1, best.1.2.2.2, Std.le_of_eq half.symm, comp, face, hpos, rows⟩
  have bp' := collapsed_basic_properties hK hp best.1.1.2 best.1.2.1 best.1.2.2.1
  have hfeas' := collapsed_feasible_at_14641 eqRow hβ
  have hdens' : density μb Wb = 1 / 2 := bp'.2.2.2.2.2.2.2.2.2.1.trans half
  have hmom' : ∀ k, degMoment (μb, Wb) k = degMoment (μ, W) k := bp'.2.2.2.2.2.2.2.2.2.2
  have hbest' : JointMax β (μb, Wb) := by
    refine ⟨hfeas', fun T hT => ?_⟩
    let e := collapsedEmbed hK μ W
    have inj := collapsedEmbed_inj hK μ W
    let m0 : Fin K' := ⟨0, hK'⟩
    let proj : Fin K → Fin K' := fun i => if h : ∃ a, e a = i then h.choose else m0
    have proj_e (a : Fin K') : proj (e a) = a := by
      have h : ∃ b, e b = e a := ⟨a, rfl⟩
      dsimp [proj]; rw [dite_eq_left h]; exact inj _ _ h.choose_spec
    let liftT : Step K :=
      (fun i => if h : ∃ a, e a = i then T.1 h.choose else 0,
       fun i j => T.2 (proj i) (proj j))
    have lmean (f : Mass K') : mean liftT.1 (fun i => f (proj i)) = mean T.1 f := by
      have h1 := fsum_image_eq e inj (fun i => ∃ a, e a = i) (fun _ => Iff.rfl)
        (fun i => liftT.1 i * f (proj i))
      have hl : fsum (fun a : Fin K' => liftT.1 (e a) * f (proj (e a))) = mean T.1 f := by
        unfold mean; apply fsum_congr; intro a
        have h : ∃ b, e b = e a := ⟨a, rfl⟩
        dsimp [liftT]; rw [dite_eq_left h, inj _ _ h.choose_spec, proj_e]
      rw [← hl, h1]; unfold mean; apply fsum_congr; intro i
      by_cases h : ∃ a, e a = i
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; dsimp [liftT]; rw [dite_eq_right h]; grind only
    have ldeg (i : Fin K) : degree liftT.1 liftT.2 i = degree T.1 T.2 (proj i) := lmean (T.2 (proj i))
    have ldens : density liftT.1 liftT.2 = density T.1 T.2 := by
      unfold density; rw [funext ldeg]; exact lmean (degree T.1 T.2)
    have lfeas : FeasibleSimplexStep K β liftT := by
      refine ⟨⟨fun i => ?_, ?_⟩, fun i j => hT.2.1 (proj i) (proj j),
        fun i j => hT.2.2.1 (proj i) (proj j), fun t occ => ?_⟩
      · dsimp [liftT]; split
        · exact hT.1.1 _
        · exact Std.le_refl _
      · have h1 := lmean (fun _ => 1); rw [mean_one_right, mean_one_right, hT.1.2] at h1; exact h1
      · have h1 := hT.2.2.2 (proj t.1, proj t.2.1, proj t.2.2) occ
        unfold slots at h1 ⊢; rw [ldeg, ldeg, ldeg]; exact h1
    rw [← ldens, bp'.2.2.2.2.2.2.2.2.2.1]
    exact best.2 liftT lfeas
  obtain ⟨wb, face', rconst'⟩ := joint_kkt hbest' bp'.1
  have rows' (u : Fin K') : rowCost μb Wb (price μb wb) u = 1 / 2 - β * totalMarkedMass wb :=
    (rconst' u).trans (congrArg (· - β * totalMarkedMass wb) hdens')
  have hlow0 : degree μb Wb 0 ≤ β / 3 := by
    have h3 := ExtremalPriceCeilingAndBottomLaws.three_minDeg_le_beta eqRow
    rw [minDeg_bridge] at h3
    rw [bp'.2.2.2.2.1]; grind only
  have hmass_nn : 0 ≤ totalMarkedMass wb := by
    have hbal := face'.balance
    have hnn := mean_mono_nn (fun u => Std.le_of_lt (bp'.1 u)) (f := fun _ => (0 : R))
      (fun u => (face'.prices u).1)
    rw [mean_zero_right, hbal] at hnn; grind only
  have hrow0_le : rowCost μb Wb (price μb wb) 0 ≤ degree μb Wb 0 := by
    unfold rowCost degree
    refine mean_mono_nn (fun u => Std.le_of_lt (bp'.1 u)) fun u => ?_
    have hnn := OrderedRing.mul_nonneg (hbest'.1.2.2.1 0 u).1 (face'.prices u).1
    grind only
  have hBinv : 0 < B⁻¹ := Field.IsOrdered.inv_pos_iff.mpr bp
  have hcharge_pos : 0 < (1 / 2 - B / 3) / B := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos (by grind only) hBinv
  have hcharge_le : (1 / 2 - B / 3) / B ≤ totalMarkedMass wb := by
    have h1 : 1 / 2 - β * totalMarkedMass wb ≤ β / 3 := by rw [← rows' 0]; exact Std.le_trans hrow0_le hlow0
    have h2 : β * totalMarkedMass wb ≤ B * totalMarkedMass wb :=
      OrderedRing.mul_le_mul_of_nonneg_right bb hmass_nn
    have h3 : 1 / 2 - B / 3 ≤ B * totalMarkedMass wb := by grind only
    have h4 := OrderedRing.mul_le_mul_of_nonneg_right h3 (Std.le_of_lt hBinv)
    rw [← Field.div_eq_mul_inv, show B * totalMarkedMass wb * B⁻¹ = (B * B⁻¹) * totalMarkedMass wb
      by grind only, Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt bp)), Semiring.one_mul] at h4
    exact h4
  have hmass_cap : totalMarkedMass wb ≤ 1 / 6 :=
    SupportIndexedMarkLawsAndMoments.faceKKT_mass_le_one_sixth bp'.1 face'
  have hsupp' : HalfSupport β B (μb, Wb) :=
    ⟨K', id, fun _ _ h => h, fun u => ⟨fun _ => ⟨u, rfl⟩, fun _ => bp'.1 u⟩,
      hbest', wb, bp'.1, hdens', ⟨0, hlow0⟩, face', rows', hcharge_pos, hcharge_le, hmass_cap⟩
  refine ⟨collapsedOrder_le hK μ W, bp'.1, hdens', hmom', bp'.2.2.2.2.2.2.2.2.1,
    hbest', wb, fun hlex => lexSelected_of_embed (collapsedEmbed hK μ W) (collapsedEmbed_inj hK μ W)
      hlex hbest'.1 bp'.2.2.2.2.2.2.2.2.2.1 hmom',
    face', rows', hcharge_pos, hcharge_le, hmass_cap, hsupp', fun ctx leaf cut => ?_⟩
  exact unique_bottom_marked hK' bp'.1 hbest'.1.2 face' hdens'
    rows' ctx leaf bp'.2.2.2.2.2.2.2.2.1 cut

/-- **End-to-End Front-Half Synthesis from a Finite Simple Graph**:
from ANY finite simple graph `G` on `n` vertices with `e(G) > n²/4` and
`FiniteCap G B` (`B < realY0`), unconditionally produces a threshold `β ∈ [1, B)`,
a positive-support `K' ≤ n` maximizer `(μb, Wb)` with fresh witness `wb` that
SIMULTANEOUSLY has:
1. `JointMax β (μb, Wb)`, `density = 1/2`, and `HalfSupport β B (μb, Wb)` with
   canonical `FaceKKT` and constant `rowCost = 1/2 - β * sb`;
2. `LexSelected β (μb, Wb)` (lexicographic degree-moment maximality for all `k`);
3. A unique minimum-degree cell `botAnchor`, unconditionally triggering
   `unique_bottom_marked` (3 of 4 `MarkedGeometry` inputs, leaving only `CutRemainder`);
4. For EVERY `WeaklySafeCarrier μb Wb β C`, a fresh stationary `CarrierKKT` price `p'`
   with `s' = sb`, `Wb (p' - pb) = 0`, identical total price mass on every degree
   level and degree band, AND exact pointwise bottom-price equality
   `p' (botAnchor) = pb (botAnchor)`. -/
theorem finite_graph_to_lex_unique_bottom_marked {n : Nat} (hn : 0 < n)
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n) {B : R}
    (he : 4 * FiniteGraphToStepGraphon.edgeCount G > n ^ 2)
    (cap : FiniteGraphToStepGraphon.FiniteCap G B) (bad : B < realY0) :
    ∃ (β : R) (K' : Nat) (hK' : 0 < K') (μb : Mass K') (Wb : Kernel K' R)
      (best' : JointMax β (μb, Wb)) (wb : List (R × Triple K')),
      1 ≤ β ∧ β < B ∧ β < realY0 ∧ K' ≤ n ∧
      (∀ u, 0 < μb u) ∧ density μb Wb = 1 / 2 ∧
      LexSelected β (μb, Wb) ∧
      HalfSupport β B (μb, Wb) ∧
      FaceKKT μb best'.1.1.2 Wb β (AdmissibleZero μb Wb β) wb ∧
      (∀ u, rowCost μb Wb (price μb wb) u = 1 / 2 - β * totalMarkedMass wb) ∧
      (∀ u, degree μb Wb u = minDeg hK' μb Wb → u = botAnchor hK' μb Wb) ∧
      (let x' := faceBotProfile hK' μb best'.1.1.2 Wb β wb
       MasterContext x' realY0 → Leaf4 x' → CutRemainder x' →
         ∃ d : MarkedData x', 182 / 125 ≤ x'.β → 495 / 10000 ≤ x'.w → Geometry d) ∧
      (∀ C : Mask K', WeaklySafeCarrier μb Wb β C →
        ∃ v : List (R × Triple K'),
          CarrierKKT μb best'.1.1.2 Wb β C v ∧
          totalMarkedMass v = totalMarkedMass wb ∧
          (∀ u, mean μb (fun k => Wb u k * (price μb v k - price μb wb k)) = 0) ∧
          (∀ B : R → Prop, mean μb (fun u => if B (degree μb Wb u) then price μb v u else 0) =
            mean μb (fun u => if B (degree μb Wb u) then price μb wb u else 0)) ∧
          price μb v (botAnchor hK' μb Wb) = price μb wb (botAnchor hK' μb Wb)) := by
  obtain ⟨β, hβ1, hβB, hβy0, _, _, _, Y₀, best₀, half₀, _, supp₀⟩ :=
    finite_graph_half_density_maximizer hn G he cap bad
  have hBpos : 0 < B := by grind only
  have hB32 : B < 3 / 2 := Std.lt_trans bad
    (Std.lt_trans ExtremalPriceCeilingAndBottomLaws.realY0_lt_14641_div_10000 (by grind only))
  have hlow₀ : ∃ i, 0 < Y₀.1 i ∧ degree Y₀.1 Y₀.2 i ≤ β / 3 := by
    obtain ⟨m, e, inj, sur, _, _, _, _, ⟨k, hk⟩, _, _, _, _, _⟩ := supp₀
    have hd : degree (fun a => Y₀.1 (e a)) (fun a b => Y₀.2 (e a) (e b)) k = degree Y₀.1 Y₀.2 (e k) := by
      have h1 := fsum_image_eq e inj (fun i => 0 < Y₀.1 i) sur (fun i => Y₀.1 i * Y₀.2 (e k) i)
      unfold degree mean; rw [h1]; apply fsum_congr; intro i
      by_cases hi : 0 < Y₀.1 i
      · rw [ite_eq_left hi]
      · have hz : Y₀.1 i = 0 := Std.le_antisymm (Std.not_lt.mp hi) (best₀.1.1.1 i)
        rw [ite_eq_right hi, hz, Semiring.zero_mul]
    exact ⟨e k, (sur (e k)).mpr ⟨k, rfl⟩, hd ▸ hk⟩
  obtain ⟨Y, hlexY, bestY, halfY, _, suppY⟩ :=
    exists_lex_selected_half_support hn hBpos hB32 (Std.le_of_lt hβB) best₀ half₀ hlow₀
  obtain ⟨m, e, inj, sur, bestM, wM, hpM, halfM, _, faceM, rowsM, posM, loM, _⟩ := suppY
  let μM := fun a => Y.1 (e a)
  let WM := fun a b => Y.2 (e a) (e b)
  have hdegM (a : Fin m) : degree μM WM a = degree Y.1 Y.2 (e a) := by
    have h1 := fsum_image_eq e inj (fun i => 0 < Y.1 i) sur (fun i => Y.1 i * Y.2 (e a) i)
    unfold degree mean; rw [h1]; apply fsum_congr; intro i
    by_cases hi : 0 < Y.1 i
    · rw [ite_eq_left hi]
    · have hz : Y.1 i = 0 := Std.le_antisymm (Std.not_lt.mp hi) (bestY.1.1.1 i)
      rw [ite_eq_right hi, hz, Semiring.zero_mul]
  have hmomM (k : Nat) : degMoment (μM, WM) k = degMoment Y k := by
    have h1 := fsum_image_eq e inj (fun i => 0 < Y.1 i) sur
      (fun i => Y.1 i * powR (degree Y.1 Y.2 i) k)
    unfold degMoment mean
    rw [show (fun a => μM a * powR (degree μM WM a) k) =
      (fun a => Y.1 (e a) * powR (degree Y.1 Y.2 (e a)) k) from funext fun a => by rw [hdegM a], h1]
    apply fsum_congr; intro i
    by_cases hi : 0 < Y.1 i
    · rw [ite_eq_left hi]
    · have hz : Y.1 i = 0 := Std.le_antisymm (Std.not_lt.mp hi) (bestY.1.1.1 i)
      rw [ite_eq_right hi, hz, Semiring.zero_mul]
  have hlexM : LexSelected β (μM, WM) :=
    lexSelected_of_embed e inj hlexY bestM.1 (halfM.trans halfY.symm) hmomM
  have hm_le : m ≤ n := by
    have hnd : ((List.finRange m).map e).Nodup := by
      have haux : ∀ l : List (Fin m), l.Nodup → (l.map e).Nodup := fun l => by
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd
          have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
          exact List.nodup_cons.mpr ⟨fun h => by
            obtain ⟨y, hy, hyx⟩ := List.mem_map.mp h
            exact hnot (inj y x hyx ▸ hy), ih hxs⟩
      exact haux (List.finRange m) (List.nodup_finRange m)
    have hsub : ∀ i ∈ (List.finRange m).map e, i ∈ List.finRange n := fun i _ => List.mem_finRange i
    have hlen : ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro l₂ hnd hs
        have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
        have hx2 : x ∈ l₂ := hs x (by simp)
        have hlt := filter_length_lt_of_mem_false l₂ (fun y => decide (y ≠ x)) hx2 (by simp)
        have hsub' : ∀ y ∈ xs, y ∈ l₂.filter (fun z => decide (z ≠ x)) := fun y hy =>
          List.mem_filter.mpr ⟨hs y (List.mem_cons_of_mem _ hy),
            decide_eq_true (fun eq => hnot (eq ▸ hy))⟩
        have hrec := ih _ hxs hsub'
        simp only [List.length_cons]; omega
    have h := hlen _ _ hnd hsub
    simpa only [List.length_map, List.length_finRange] using h
  have hβ14641 : β ≤ 14641 / 10000 :=
    Std.le_of_lt (Std.lt_trans hβy0 ExtremalPriceCeilingAndBottomLaws.realY0_lt_14641_div_10000)
  have hred := minimum_twin_reduction bestM hpM halfM hBpos hB32 (Std.le_of_lt hβB) hβ14641
    (admissible_compatible μM WM β) faceM (Std.lt_of_lt_of_le posM loM) rowsM
  obtain ⟨hK'm, hμbp, hdens', _, huniq', best', wb, hlex_imp, face', rows', _, _, _, hsupp', hmarked'⟩ := hred
  let hK := pos_of_fsum_one bestM.1.1.2
  let K' := collapsedOrder hK μM WM
  let hK' := collapsedOrder_pos hK μM WM
  let μb := collapsedMass hK μM WM
  let Wb := collapsedKernel hK μM WM
  have hlex' : LexSelected β (μb, Wb) := hlex_imp hlexM
  refine ⟨β, K', hK', μb, Wb, best', wb, hβ1, hβB, hβy0, Nat.le_trans hK'm hm_le,
    hμbp, hdens', hlex', hsupp', face', rows', huniq', hmarked', fun C hC => ?_⟩
  obtain ⟨v, ck, seq, hker, _, hband, hpt⟩ :=
    weakly_safe_carrier_band_invariance hlex' hμbp (by grind only)
      (Std.lt_trans hβy0
        (Std.lt_trans ExtremalPriceCeilingAndBottomLaws.realY0_lt_14641_div_10000 (by grind only)))
      hdens' face'.balance rows' hC
  exact ⟨v, ck, seq, hker, hband, hpt (botAnchor hK' μb Wb) huniq'⟩

end MinimumTwinReduction

end Erdos1033.WeaklySafeCarrierAndMomentSelection
