import Erdos1033.Real1033Compactness
import Erdos1033.ExtremalKKTMarkedMeasure
import Erdos1033.RealRootWitness

/-! Fixed cell masses and entrywise convergence. Attainment holds for the full
triangle-cap family. At a missing edge, a ray can make previously absent
triangles appear; the occupied tight rows alone do not describe all such rays. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.StepGraphonMaximizationToKKT
open Lean.Grind Classical Real1033Compactness FiniteGraphToStarLaws ExtremalKKT

local notation "R" => Real1033
variable {K : Nat}

/-- The occupied triples include repetitions when the corresponding loops are positive. -/
def FeasibleStep (K : Nat) (μ : Fin K → R) (β : R) (W : Kernel K R) : Prop :=
  Symmetric W ∧ Box W ∧ Capped μ W β

def Entrywise (U : Nat → Kernel K R) (W : Kernel K R) : Prop :=
  ∀ i j, Tendsto (fun n => U n i j) (W i j)

def ClosedFamily (F : Kernel K R → Prop) : Prop :=
  ∀ U W, (∀ n, F (U n)) → Entrywise U W → F W

/-- The objective is the ordered edge density, not half that density. -/
def IsMaximizer (μ : Fin K → R) (F : Kernel K R → Prop) (W : Kernel K R) : Prop :=
  F W ∧ ∀ U, F U → density μ U ≤ density μ W

theorem occupied_iff_product {W : Kernel K R} (box : Box W) (t : Triple K) :
    Occupied W t ↔ 0 < W t.1 t.2.1 * W t.2.1 t.2.2 * W t.2.2 t.1 := by
  obtain ⟨i,j,k⟩ := t
  change (0 < W i j ∧ 0 < W j k ∧ 0 < W k i) ↔ 0 < W i j*W j k*W k i
  constructor
  · rintro ⟨a,b,c⟩; exact OrderedRing.mul_pos (OrderedRing.mul_pos a b) c
  · intro p
    have a := (box i j).1; have b := (box j k).1; have c := (box k i).1
    refine ⟨Std.lt_of_le_of_ne a ?_,Std.lt_of_le_of_ne b ?_,Std.lt_of_le_of_ne c ?_⟩
    all_goals intro e; rw [← e] at p; grind only

private def pairs (k : Nat) : List (Pair k) :=
  (List.finRange k).flatMap fun i => (List.finRange k).map (i,·)
private def triples (k : Nat) : List (Triple k) :=
  (List.finRange k).flatMap fun i => (pairs k).map (i,·)

private theorem mem_pairs (p : Pair K) : p ∈ pairs K :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

private theorem mem_triples (t : Triple K) : t ∈ triples K :=
  List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,List.mem_map.mpr ⟨t.2,mem_pairs _,rfl⟩⟩

private theorem subsequence_list {I : Type} (f : Nat → I → R)
    (box : ∀ n i, 0 ≤ f n i ∧ f n i ≤ 1) (l : List I) :
    ∃ φ, StrictlyIncreasing φ ∧ ∀ i ∈ l, ∃ a, Tendsto (fun n => f (φ n) i) a := by
  induction l with
  | nil => exact ⟨id, strictlyIncreasing_id, by simp⟩
  | cons i l ih =>
    obtain ⟨φ,hφ,h⟩ := ih
    obtain ⟨ψ,a,hψ,_,ha⟩ := bolzano_weierstrass_unit (fun n => box (φ n) i)
    refine ⟨fun n => φ (ψ n), strictlyIncreasing_comp hφ hψ, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨a,ha⟩
    · obtain ⟨b,hb⟩ := h j hj
      exact ⟨b,tendsto_subseq hb hψ⟩

/-- One subsequence works for all ordered entries. -/
theorem box_subsequence (U : Nat → Kernel K R) (box : ∀ n, Box (U n)) :
    ∃ φ W, StrictlyIncreasing φ ∧ Box W ∧ Entrywise (fun n => U (φ n)) W := by
  obtain ⟨φ,hφ,h⟩ := subsequence_list (fun n (p : Pair K) => U n p.1 p.2)
    (fun n p => box n p.1 p.2) (pairs K)
  let L (i j : Fin K) := (h (i,j) (mem_pairs _)).choose
  have conv : Entrywise (fun n => U (φ n)) L :=
    fun i j => (h (i,j) (mem_pairs _)).choose_spec
  exact ⟨φ,L,hφ,fun i j => ⟨tendsto_const_le (conv i j) (fun n => (box (φ n) i j).1),
    tendsto_le_const (conv i j) (fun n => (box (φ n) i j).2)⟩,conv⟩

private theorem sum_limit {f : Nat → Fin K → R} {g : Fin K → R}
    (h : ∀ i, Tendsto (fun n => f n i) (g i)) : Tendsto (fun n => fsum (f n)) (fsum g) := by
  unfold fsum
  generalize List.finRange K = l
  induction l with
  | nil => exact tendsto_const 0
  | cons i l ih => exact tendsto_add (h i) ih

private theorem mean_limit (μ : Fin K → R) {f : Nat → Fin K → R} {g : Fin K → R}
    (h : ∀ i, Tendsto (fun n => f n i) (g i)) : Tendsto (fun n => mean μ (f n)) (mean μ g) :=
  sum_limit (fun i => tendsto_const_mul (μ i) (h i))

private theorem degree_limit (μ : Fin K → R) {U : Nat → Kernel K R} {W : Kernel K R}
    (h : Entrywise U W) (i : Fin K) :
    Tendsto (fun n => degree μ (U n) i) (degree μ W i) := mean_limit μ (h i)

theorem density_limit (μ : Fin K → R) {U : Nat → Kernel K R} {W : Kernel K R}
    (h : Entrywise U W) : Tendsto (fun n => density μ (U n)) (density μ W) :=
  mean_limit μ (degree_limit μ h)

private theorem positive_tail {f : Nat → R} {a : R} (h : Tendsto f a) (ha : 0 < a) :
    ∃ N, ∀ n, N ≤ n → 0 < f n := by
  obtain ⟨N,hn⟩ := h a ha
  exact ⟨N, fun n hN => by have := (absR_lt_iff.mp (hn n hN)).1; grind only⟩

/-- A triangle positive in the limit is positive on a common tail. A triangle
which disappears at the limit imposes no condition there. -/
theorem feasible_closed (μ : Fin K → R) (β : R) : ClosedFamily (FeasibleStep K μ β) := by
  intro U W hu h
  refine ⟨fun i j => tendsto_unique (h i j)
    (tendsto_congr (fun n => (hu n).1 j i) (h j i)),
    fun i j => ⟨tendsto_const_le (h i j) (fun n => ((hu n).2.1 i j).1),
                tendsto_le_const (h i j) (fun n => ((hu n).2.1 i j).2)⟩,?_⟩
  rintro ⟨i,j,k⟩ ⟨hij,hjk,hki⟩
  obtain ⟨A,hA⟩ := positive_tail (h i j) hij
  obtain ⟨B,hB⟩ := positive_tail (h j k) hjk
  obtain ⟨C,hC⟩ := positive_tail (h k i) hki
  let φ := fun n : Nat => A+B+C+n
  have inc : StrictlyIncreasing φ := fun _ _ _ => by dsimp [φ]; omega
  have conv := tendsto_add (tendsto_add (degree_limit μ h i) (degree_limit μ h j))
    (degree_limit μ h k)
  exact tendsto_le_const (tendsto_subseq conv inc) (fun n => (hu (φ n)).2.2 (i,j,k)
    ⟨hA _ (by dsimp [φ]; omega),hB _ (by dsimp [φ]; omega),hC _ (by dsimp [φ]; omega)⟩)

private theorem mean_at_most_one (μ : Fin K → R) (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (f : Fin K → R) (h : ∀ i, f i ≤ 1) : mean μ f ≤ 1 := by
  rw [← one]
  exact fsum_mono fun i => by simpa only [Semiring.mul_one] using
    OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i))

private def radius (n : Nat) : R := (((n+1 : Nat) : R))⁻¹

private theorem radius_pos (n : Nat) : 0 < radius n :=
  Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.pos_natCast_of_pos _ (Nat.zero_lt_succ n))

private theorem radius_limit : Tendsto radius 0 := by
  intro ε he
  obtain ⟨N,hN⟩ := archimedean ε⁻¹
  refine ⟨N,fun n hn => ?_⟩
  have lt : (N : R) < ((n+1 : Nat) : R) :=
    Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hn))
  have dn : (0:R) < ((n+1 : Nat) : R) := OrderedRing.pos_natCast_of_pos _ (Nat.zero_lt_succ _)
  have e := Field.inv_mul_cancel (a := ((n+1 : Nat) : R)) (by grind only)
  have can := Field.mul_inv_cancel (show ε ≠ 0 by grind only)
  have gap := OrderedRing.mul_lt_mul_of_pos_left (Std.lt_trans hN lt) he
  apply absR_lt_iff.mpr
  constructor
  · have := radius_pos n; grind only
  · apply Std.not_le.mp; intro bad
    have h := OrderedRing.mul_le_mul_of_nonneg_right bad (Std.le_of_lt dn)
    unfold radius at h; grind only

/-- Optimize on any nonempty entrywise-closed subfamily of the box. -/
theorem closed_family_maximizer (μ : Fin K → R) (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (F : Kernel K R → Prop) (ne : ∃ W, F W) (box : ∀ W, F W → Box W) (closed : ClosedFamily F) :
    ∃ W, IsMaximizer μ F W := by
  let S := fun x : R => ∃ W, F W ∧ density μ W = x
  obtain ⟨W₀,h₀⟩ := ne
  have bounded : ∀ x, S x → x ≤ 1 := by
    rintro _ ⟨W,hw,rfl⟩
    exact mean_at_most_one μ hp one _ (fun i => mean_at_most_one μ hp one _
      (fun j => (box W hw i j).2))
  obtain ⟨s,upper,least⟩ := Real1033.least_upper_bound S ⟨_,W₀,h₀,rfl⟩ ⟨1,bounded⟩
  have near (n : Nat) : ∃ W, F W ∧ s-radius n < density μ W := by
    apply Classical.byContradiction; intro no
    have bound : ∀ x, S x → x ≤ s-radius n := by
      rintro _ ⟨W,hw,rfl⟩
      exact Std.not_lt.mp (fun h => no ⟨W,hw,h⟩)
    have := least _ bound; have := radius_pos n; grind only
  let U := fun n => (near n).choose
  have ok (n) : F (U n) := (near n).choose_spec.1
  obtain ⟨φ,W,hi,_,lim⟩ := box_subsequence U (fun n => box _ (ok n))
  have hw := closed _ W (fun n => ok (φ n)) lim
  have low := tendsto_le (tendsto_sub (tendsto_const s) (tendsto_subseq radius_limit hi))
    (density_limit μ lim) (fun n => Std.le_of_lt (near (φ n)).choose_spec.2)
  have best : s ≤ density μ W := by grind only
  exact ⟨W,hw,fun V hv => Std.le_trans (upper _ ⟨V,hv,rfl⟩) best⟩

/-- Its achieved objective is the least upper bound, not just an upper bound. -/
theorem maximizer_is_supremum {μ : Fin K → R} {F : Kernel K R → Prop} {W : Kernel K R}
    (h : IsMaximizer μ F W) :
    (∀ V, F V → density μ V ≤ density μ W) ∧
      ∀ b, (∀ V, F V → density μ V ≤ b) → density μ W ≤ b :=
  ⟨h.2,fun _ hb => hb W h.1⟩

theorem feasible_maximizer (μ : Fin K → R) (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (β : R) : ∃ W, IsMaximizer μ (FeasibleStep K μ β) W := by
  have zero : FeasibleStep K μ β (fun _ _ => 0) :=
    ⟨fun _ _ => rfl,fun _ _ => ⟨Std.le_refl _,Std.le_of_lt OrderedRing.zero_lt_one⟩,
      fun _ h => (Std.lt_irrefl h.1).elim⟩
  exact closed_family_maximizer μ hp one _ ⟨_,zero⟩ (fun _ h => h.2.1) (feasible_closed μ β)

/-- A closed support face only forbids entries; it does not demand that allowed
entries stay strictly positive. -/
def FeasibleFace (K : Nat) (μ : Fin K → R) (β : R) (Z : Pair K → Prop) (W : Kernel K R) : Prop :=
  FeasibleStep K μ β W ∧ ∀ p, Z p → W p.1 p.2 = 0

theorem face_closed (μ : Fin K → R) (β : R) (Z : Pair K → Prop) :
    ClosedFamily (FeasibleFace K μ β Z) := by
  intro U W f conv
  refine ⟨feasible_closed μ β U W (fun n => (f n).1) conv,fun p z => ?_⟩
  exact tendsto_unique (conv p.1 p.2)
    (tendsto_congr (fun n => ((f n).2 p z).symm) (tendsto_const 0))

theorem face_maximizer (μ : Fin K → R) (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (β : R) (Z : Pair K → Prop) (W₀ : Kernel K R) (hw : FeasibleFace K μ β Z W₀) :
    ∃ W, IsMaximizer μ (FeasibleFace K μ β Z) W :=
  closed_family_maximizer μ hp one _ ⟨W₀,hw⟩ (fun _ h => h.1.2.1) (face_closed μ β Z)

def perturb (W H : Kernel K R) (ε : R) : Kernel K R := fun i j => W i j + ε*H i j

/-- Every sufficiently small positive step has the stated property. -/
def SmallSteps (P : R → Prop) : Prop := ∃ r, 0 < r ∧ ∀ ε, 0 < ε → ε ≤ r → P ε

private theorem small_all {P : R → Prop} (h : ∀ ε, 0 < ε → P ε) : SmallSteps P :=
  ⟨1,OrderedRing.zero_lt_one,fun ε he _ => h ε he⟩

private theorem small_map {P Q : R → Prop} (a : SmallSteps P)
    (f : ∀ ε, 0 < ε → P ε → Q ε) : SmallSteps Q := by
  obtain ⟨r,hr,h⟩ := a; exact ⟨r,hr,fun ε he le => f ε he (h ε he le)⟩

private theorem small_and {P Q : R → Prop} (a : SmallSteps P) (b : SmallSteps Q) :
    SmallSteps (fun ε => P ε ∧ Q ε) := by
  obtain ⟨r,hr,h⟩ := a; obtain ⟨s,hs,g⟩ := b
  rcases Std.le_total (a := r) (b := s) with le | le
  · exact ⟨r,hr,fun ε he t => ⟨h ε he t,g ε he (Std.le_trans t le)⟩⟩
  · exact ⟨s,hs,fun ε he t => ⟨h ε he (Std.le_trans t le),g ε he t⟩⟩

private theorem small_list {I : Type} (l : List I) (P : I → R → Prop) (h : ∀ i, SmallSteps (P i)) :
    SmallSteps (fun ε => ∀ i ∈ l, P i ε) := by
  induction l with
  | nil => exact small_all (by simp)
  | cons i l ih =>
    exact small_map (small_and (h i) ih) (fun _ _ hp j hj =>
      (List.mem_cons.mp hj).elim (fun e => e ▸ hp.1) (hp.2 j))

private theorem small_affine {a b c : R} (ha : a ≤ b) (tight : a = b → c ≤ 0) :
    SmallSteps (fun ε => a+ε*c ≤ b) := by
  by_cases hc : c ≤ 0
  · apply small_all; intro ε he
    have := OrderedRing.mul_le_mul_of_nonneg_left hc (Std.le_of_lt he); grind only
  · have cp : 0 < c := Std.not_le.mp hc
    have gap : 0 < b-a := by
      have ne : a ≠ b := fun eq => hc (tight eq); grind only
    have pos := OrderedRing.mul_pos gap (Field.IsOrdered.inv_pos_iff.mpr cp)
    refine ⟨(b-a)/c,by rwa [Field.div_eq_mul_inv],fun ε _ hε => ?_⟩
    have h := OrderedRing.mul_le_mul_of_nonneg_right hε (Std.le_of_lt cp)
    rw [Field.div_mul_cancel (show c ≠ 0 by grind only)] at h; grind only

private theorem small_positive {a : R} (ha : 0 < a) (c : R) :
    SmallSteps (fun ε => 0 < a+ε*c) := by
  have lt : -a < -(a/2) := by grind only
  have h := small_affine (c := -c) (Std.le_of_lt lt) (fun e => (Std.ne_of_lt lt e).elim)
  exact small_map h (fun _ _ hp => by grind only)

private theorem affine_necessary {a b c : R} (h : SmallSteps (fun ε => a+ε*c ≤ b)) :
    a ≤ b ∧ (a = b → c ≤ 0) := by
  constructor
  · apply Std.not_lt.mp; intro gt
    obtain ⟨r,hr,both⟩ := small_and h (small_positive (show 0 < a-b by grind only) c)
    have := both r hr (Std.le_refl _); grind only
  · rintro rfl
    obtain ⟨r,hr,row⟩ := h
    have := row r hr (Std.le_refl _)
    apply Std.not_lt.mp; intro pos
    have := OrderedRing.mul_pos hr pos; grind only

/-- Finiteness supplies a common strictly positive gap on occupied, non-tight triples,
even when that set is empty. No hypothesis on missing triangles is implicit. -/
theorem finite_slack {μ : Fin K → R} {W : Kernel K R} {β : R} (cap : Capped μ W β) :
    ∃ δ, 0 < δ ∧ ∀ t, Occupied W t → ¬ Tight μ W β t → slots t (degree μ W)+δ ≤ β := by
  let P := fun t ε => Occupied W t → ¬ Tight μ W β t → slots t (degree μ W)+ε ≤ β
  have localGap (t) : SmallSteps (P t) := by
    by_cases occ : Occupied W t
    · by_cases eq : slots t (degree μ W) = β
      · exact small_all (fun _ _ _ n => (n ⟨occ,eq⟩).elim)
      · have gap := small_affine (c := (1:R)) (cap t occ) (fun e => (eq e).elim)
        exact small_map gap (fun _ _ h _ _ => by simpa only [Semiring.mul_one] using h)
    · exact small_all (fun _ _ o => (occ o).elim)
  obtain ⟨δ,hd,h⟩ := small_list (triples K) P localGap
  exact ⟨δ,hd,fun t => h δ hd (Std.le_refl _) t (mem_triples _)⟩

private theorem mean_move (μ f g : Fin K → R) (ε : R) :
    mean μ (fun i => f i+ε*g i) = mean μ f+ε*mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => μ i*f i+ε*(μ i*g i)) (fun _ => by grind only),
    fsum_add,fsum_scale]

private theorem degree_move (μ : Fin K → R) (W H : Kernel K R) (ε : R) (i : Fin K) :
    degree μ (perturb W H ε) i = degree μ W i+ε*degree μ H i := mean_move μ (W i) (H i) ε

private theorem slots_move (μ : Fin K → R) (W H : Kernel K R) (ε : R) (t : Triple K) :
    slots t (degree μ (perturb W H ε)) = slots t (degree μ W)+ε*slots t (degree μ H) := by
  simp only [slots,degree_move]; grind only

theorem density_perturb (μ : Fin K → R) (W H : Kernel K R) (ε : R) :
    density μ (perturb W H ε) = density μ W+ε*density μ H := by
  unfold density; rw [funext (degree_move μ W H ε),mean_move]

/-- A zero entry joins the positive support on a ray exactly when its direction is positive.
For a boxed starting kernel, these are precisely the triangles occupied arbitrarily near zero. -/
def CanAppear (W H : Kernel K R) (t : Triple K) : Prop :=
  let edge := fun i j => 0 < W i j ∨ 0 < H i j
  edge t.1 t.2.1 ∧ edge t.2.1 t.2.2 ∧ edge t.2.2 t.1

private theorem appears_of_step {W H : Kernel K R} {ε : R} (he : 0 < ε) {t : Triple K}
    (h : Occupied (perturb W H ε) t) : CanAppear W H t := by
  have edge (i j) (p : 0 < perturb W H ε i j) : 0 < W i j ∨ 0 < H i j := by
    by_cases pos : 0 < W i j
    · exact Or.inl pos
    · apply Or.inr; apply Std.not_le.mp; intro hn
      have := OrderedRing.mul_le_mul_of_nonneg_left hn (Std.le_of_lt he)
      unfold perturb at p; grind only
  exact ⟨edge _ _ h.1,edge _ _ h.2.1,edge _ _ h.2.2⟩

theorem canAppear_iff {W H : Kernel K R} (box : Box W) (t : Triple K) :
    CanAppear W H t ↔ SmallSteps (fun ε => Occupied (perturb W H ε) t) := by
  constructor
  · intro a
    have edge (i j) (p : 0 < W i j ∨ 0 < H i j) :
        SmallSteps (fun ε => 0 < perturb W H ε i j) := by
      rcases p with hw | hh
      · exact small_positive hw _
      · apply small_all; intro ε he
        have := OrderedRing.mul_pos he hh; have := (box i j).1; unfold perturb; grind only
    exact small_and (edge _ _ a.1) (small_and (edge _ _ a.2.1) (edge _ _ a.2.2))
  · rintro ⟨r,hr,h⟩; exact appears_of_step hr (h r hr (Std.le_refl _))

def RayCaps (μ : Fin K → R) (W H : Kernel K R) (β : R) : Prop :=
  ∀ t, CanAppear W H t → slots t (degree μ W) ≤ β ∧
    (slots t (degree μ W) = β → slots t (degree μ H) ≤ 0)

/-- All sufficiently small positive steps are feasible, using one radius for all
box and cap inequalities. Newly occupied triangles are tested too. -/
theorem feasible_ray {μ : Fin K → R} {β : R} {W H : Kernel K R} (w : FeasibleStep K μ β W)
    (sym : Symmetric H) (lo : ∀ i j, W i j = 0 → 0 ≤ H i j)
    (hi : ∀ i j, W i j = 1 → H i j ≤ 0) (caps : RayCaps μ W H β) :
    SmallSteps (fun ε => FeasibleStep K μ β (perturb W H ε)) := by
  let B := fun (p : Pair K) ε => 0 ≤ perturb W H ε p.1 p.2 ∧ perturb W H ε p.1 p.2 ≤ 1
  have boxes (p : Pair K) : SmallSteps (B p) := by
    obtain ⟨i,j⟩ := p
    have bd := w.2.1 i j
    have low := small_affine (a := -W i j) (b := 0) (c := -H i j)
      (by grind only) (fun e => by have := lo i j (by grind only); grind only)
    have high := small_affine bd.2 (hi i j)
    apply small_map (small_and low high)
    intro ε _ hh
    change 0 ≤ W i j+ε*H i j ∧ W i j+ε*H i j ≤ 1
    exact ⟨by have := hh.1; grind only,hh.2⟩
  let C := fun t ε => Occupied (perturb W H ε) t → slots t (degree μ (perturb W H ε)) ≤ β
  have triangles (t) : SmallSteps (C t) := by
    by_cases a : CanAppear W H t
    · obtain ⟨base,active⟩ := caps t a
      exact small_map (small_affine base active) (fun ε _ h _ => by rwa [slots_move])
    · exact small_all (fun _ he occ => (a (appears_of_step he occ)).elim)
  apply small_map (small_and (small_list (pairs K) B boxes) (small_list (triples K) C triangles))
  intro ε _ h
  exact ⟨fun i j => by unfold perturb; rw [w.1 i j,sym i j],
    fun i j => h.1 (i,j) (mem_pairs _),fun t => h.2 t (mem_triples _)⟩

/-- Exact straight-ray test. In particular a dormant triple may already exceed the
cap before a proposed opening direction is even differentiated. -/
theorem feasible_ray_iff {μ : Fin K → R} {β : R} {W H : Kernel K R} (w : FeasibleStep K μ β W) :
    SmallSteps (fun ε => FeasibleStep K μ β (perturb W H ε)) ↔ Symmetric H ∧
      (∀ i j, W i j = 0 → 0 ≤ H i j) ∧ (∀ i j, W i j = 1 → H i j ≤ 0) ∧ RayCaps μ W H β := by
  constructor
  · intro h
    obtain ⟨r,hr,steps⟩ := h
    have g := steps r hr (Std.le_refl _)
    refine ⟨?_,?_,?_,?_⟩
    · intro i j
      have s := g.1 i j
      have sw := w.1 i j
      unfold perturb at s
      have e : r*H i j = r*H j i := by grind only
      have inv := Field.inv_mul_cancel (a := r) (by grind only)
      calc H i j = (r⁻¹*r)*H i j := by rw [inv,Semiring.one_mul]
           _ = (r⁻¹*r)*H j i := by rw [Semiring.mul_assoc,e,← Semiring.mul_assoc]
           _ = H j i := by rw [inv,Semiring.one_mul]
    · intro i j hz
      have low := (g.2.1 i j).1; unfold perturb at low
      apply Std.not_lt.mp; intro neg
      have := OrderedRing.mul_lt_mul_of_pos_left neg hr; grind only
    · intro i j ho
      have high := (g.2.1 i j).2; unfold perturb at high
      apply Std.not_lt.mp; intro pos
      have := OrderedRing.mul_pos hr pos; grind only
    · intro t a
      apply affine_necessary
      have both := small_and ⟨r,hr,steps⟩ ((canAppear_iff w.2.1 t).mp a)
      exact small_map both (fun ε _ hs => by
        have cap := hs.1.2.2 t hs.2; rwa [slots_move] at cap)
  · rintro ⟨sym,lo,hi,caps⟩; exact feasible_ray w sym lo hi caps

/-- This implication also works for families with other closed restrictions, but
such restrictions must actually be respected by the ray. -/
theorem derivative_of_feasible_steps {μ : Fin K → R} {F : Kernel K R → Prop} {W H : Kernel K R}
    (max : IsMaximizer μ F W) (steps : SmallSteps (fun ε => F (perturb W H ε))) :
    density μ H ≤ 0 := by
  obtain ⟨r,hr,h⟩ := steps
  have bd := max.2 _ (h r hr (Std.le_refl _))
  rw [density_perturb] at bd
  apply Std.not_lt.mp; intro pos
  have := OrderedRing.mul_pos hr pos; grind only

theorem ray_derivative_nonpositive {μ : Fin K → R} {β : R} {W H : Kernel K R}
    (max : IsMaximizer μ (FeasibleStep K μ β) W) (sym : Symmetric H)
    (lo : ∀ i j, W i j = 0 → 0 ≤ H i j) (hi : ∀ i j, W i j = 1 → H i j ≤ 0)
    (caps : RayCaps μ W H β) : density μ H ≤ 0 :=
  derivative_of_feasible_steps max (feasible_ray max.1 sym lo hi caps)

/-- Freezing the zero entries really does reduce the cap test to the old tight triangles.
The same zeros are still zero at every step. -/
theorem frozen_zero_feasible {μ : Fin K → R} {β : R} {W H : Kernel K R}
    (w : FeasibleStep K μ β W) (sym : Symmetric H)
    (freeze : ∀ i j, W i j = 0 → H i j = 0) (hi : ∀ i j, W i j = 1 → H i j ≤ 0)
    (tight : ∀ t, Tight μ W β t → slots t (degree μ H) ≤ 0) :
    SmallSteps (fun ε => FeasibleStep K μ β (perturb W H ε) ∧
      ∀ i j, W i j = 0 → perturb W H ε i j = 0) := by
  have edge (i j) (a : 0 < W i j ∨ 0 < H i j) : 0 < W i j := by
    have := (w.2.1 i j).1
    rcases a with h | h
    · exact h
    · by_cases e : W i j = 0
      · rw [freeze i j e] at h; exact (Std.lt_irrefl h).elim
      · grind only
  have caps : RayCaps μ W H β := by
    intro t a
    have occ : Occupied W t := ⟨edge _ _ a.1,edge _ _ a.2.1,edge _ _ a.2.2⟩
    exact ⟨w.2.2 t occ,fun e => tight t ⟨occ,e⟩⟩
  have ray := feasible_ray w sym (fun i j e => by rw [freeze i j e]; exact Std.le_refl _) hi caps
  exact small_map ray fun _ _ f => ⟨f,fun i j e => by
    unfold perturb; rw [e,freeze i j e]; grind only⟩

theorem frozen_zero_derivative {μ : Fin K → R} {β : R} {W H : Kernel K R}
    (max : IsMaximizer μ (FeasibleStep K μ β) W) (sym : Symmetric H)
    (freeze : ∀ i j, W i j = 0 → H i j = 0) (hi : ∀ i j, W i j = 1 → H i j ≤ 0)
    (tight : ∀ t, Tight μ W β t → slots t (degree μ H) ≤ 0) : density μ H ≤ 0 :=
  derivative_of_feasible_steps max
    (small_map (frozen_zero_feasible max.1 sym freeze hi tight) (fun _ _ h => h.1))

/-- The same directional conclusion holds at a maximizer *only on the face*,
since the proof preserves every forbidden entry. -/
theorem face_derivative {μ : Fin K → R} {β : R} {W H : Kernel K R} {Z : Pair K → Prop}
    (max : IsMaximizer μ (FeasibleFace K μ β Z) W) (sym : Symmetric H)
    (freeze : ∀ i j, W i j = 0 → H i j = 0) (hi : ∀ i j, W i j = 1 → H i j ≤ 0)
    (tight : ∀ t, Tight μ W β t → slots t (degree μ H) ≤ 0) : density μ H ≤ 0 :=
  derivative_of_feasible_steps max (small_map (frozen_zero_feasible max.1.1 sym freeze hi tight)
    (fun _ _ h => ⟨h.1,fun p z => h.2 p.1 p.2 (max.1.2 p z)⟩))

/-- A sufficient, directly checkable condition for the *unmodified* KKT interface. -/
def DormantSlack (μ : Fin K → R) (W : Kernel K R) (β : R) : Prop :=
  ∀ t, ¬ Occupied W t → slots t (degree μ W) < β

theorem stationary_of_dormant_slack {μ : Fin K → R} {β : R} {W : Kernel K R}
    (max : IsMaximizer μ (FeasibleStep K μ β) W) (slack : DormantSlack μ W β) :
    NoImprovingFirstVariation μ W β := by
  rintro ⟨H,sym,lo,hi,tight,pos⟩
  apply (Std.not_lt_of_ge (ray_derivative_nonpositive max sym lo hi ?_)) pos
  intro t _
  by_cases occ : Occupied W t
  · exact ⟨max.1.2.2 t occ,fun e => tight t ⟨occ,e⟩⟩
  · have s := slack t occ
    exact ⟨Std.le_of_lt s,fun e => (Std.ne_of_lt s e).elim⟩

/-- One actual imported marked measure, its complementary prices and all anchor star laws. -/
theorem calibrated_of_dormant_slack {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    {β : R} {W : Kernel K R} (max : IsMaximizer μ (FeasibleStep K μ β) W)
    (slack : DormantSlack μ W β) : ∃ w, Calibrated μ one W β w :=
  calibrated_extraction μ hp one W max.1.1 max.1.2.1 β (stationary_of_dormant_slack max slack)

/-- A second sufficient condition: the fractional entries alone can realize
every prescribed degree variation. It concerns a finite linear map, not optimality. -/
def FreeDegreeLift (μ : Fin K → R) (W : Kernel K R) : Prop :=
  ∀ d : Fin K → R, ∃ G : Kernel K R, Symmetric G ∧
    (∀ i j, W i j = 0 ∨ W i j = 1 → G i j = 0) ∧ degree μ G = d

theorem stationary_of_free_degree_lift {μ : Fin K → R} {β : R} {W : Kernel K R}
    (max : IsMaximizer μ (FeasibleStep K μ β) W) (lift : FreeDegreeLift μ W) :
    NoImprovingFirstVariation μ W β := by
  rintro ⟨H,_,_,_,tight,pos⟩
  obtain ⟨G,sg,fixed,deg⟩ := lift (degree μ H)
  have bd := frozen_zero_derivative max sg (fun i j h => fixed i j (.inl h))
    (fun i j h => by rw [fixed i j (.inr h)]; exact Std.le_refl _)
    (fun t h => by rw [deg]; exact tight t h)
  have eq : density μ G = density μ H := congrArg (mean μ) deg
  exact (Std.not_lt_of_ge (eq ▸ bd)) pos

theorem calibrated_of_free_degree_lift {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    {β : R} {W : Kernel K R} (max : IsMaximizer μ (FeasibleStep K μ β) W)
    (lift : FreeDegreeLift μ W) : ∃ w, Calibrated μ one W β w :=
  calibrated_extraction μ hp one W max.1.1 max.1.2.1 β (stationary_of_free_degree_lift max lift)

/-- In a class where maximizers satisfy one of the two stated qualifications,
the whole existence-to-marks chain follows. Neither qualification is inferred
from ordinary maximality. -/
theorem qualified_maximizer_exists (μ : Fin K → R) (hp : ∀ i, 0 < μ i) (one : fsum μ = 1)
    (β : R) (qual : ∀ W, IsMaximizer μ (FeasibleStep K μ β) W →
      DormantSlack μ W β ∨ FreeDegreeLift μ W) :
    ∃ W w, IsMaximizer μ (FeasibleStep K μ β) W ∧ NoImprovingFirstVariation μ W β ∧
      Calibrated μ one W β w := by
  obtain ⟨W,max⟩ := feasible_maximizer μ hp one β
  have no := (qual W max).elim (stationary_of_dormant_slack max) (stationary_of_free_degree_lift max)
  obtain ⟨w,cal⟩ := calibrated_extraction μ hp one W max.1.1 max.1.2.1 β no
  exact ⟨W,w,max,no,cal⟩

namespace TwoCell

def mass (_ : Fin 2) : R := 1/2
def cross (i j : Fin 2) : R := if i=j then 0 else 1
def diag (i j : Fin 2) : R := if i=j then 1 else 0

theorem probability : (∀ i, 0 < mass i) ∧ fsum mass = 1 := by
  constructor
  · intro _; unfold mass; grind only
  · change (1/2:R)+(1/2+0)=1; grind only

private theorem mean_two (f : Fin 2 → R) : mean mass f = (f 0+f 1)/2 := by
  change (1/2:R)*f 0+((1/2)*f 1+0)=_; grind only

private theorem no_tri (t : Triple 2) : ¬Occupied cross t := by
  rintro ⟨ab,bc,ca⟩
  have ne (i j : Fin 2) (h : 0 < cross i j) : i ≠ j := by
    rintro rfl; change (0:R) < (if i=i then 0 else 1) at h
    simp only [ite_true] at h; exact Std.lt_irrefl h
  obtain ⟨i,j,k⟩ := t
  have := ne i j ab; have := ne j k bc; have := ne k i ca; omega

private theorem cross_feasible (β : R) : FeasibleStep 2 mass β cross := by
  refine ⟨?_,?_,fun t o => (no_tri t o).elim⟩
  · intro i j; by_cases eq : i=j
    · subst j; rfl
    · simp [cross,eq,Ne.symm eq]
  · intro i j; unfold cross; split <;> constructor <;> grind only

private theorem cross_density : density mass cross = (1/2:R) := by
  change (1/2:R)*((1/2)*0+((1/2)*1+0))+((1/2)*((1/2)*1+((1/2)*0+0))+0)=_
  grind only

private theorem degree_bound (U : Kernel 2 R) (ok : FeasibleStep 2 mass (4/3) U) (i : Fin 2) :
    degree mass U i ≤ 1/2 := by
  by_cases loop : 0 < U i i
  · have c := ok.2.2 (i,i,i) ⟨loop,loop,loop⟩
    change degree mass U i+degree mass U i+degree mass U i ≤ 4/3 at c; grind only
  · have hz : U i i = 0 := by have := (ok.2.1 i i).1; grind only
    unfold degree; rw [mean_two]
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl | rfl
    · rw [hz]; have := (ok.2.1 0 1).2; grind only
    · rw [hz]; have := (ok.2.1 1 0).2; grind only

/-- In the interior of the cap range `(1,3/2)` the obstruction rules out even
choosing a different maximizer: at `4/3` this maximizer is unique. -/
theorem unique_maximum : IsMaximizer mass (FeasibleStep 2 mass (4/3)) cross ∧
    ∀ U, IsMaximizer mass (FeasibleStep 2 mass (4/3)) U → U = cross := by
  constructor
  · refine ⟨cross_feasible _,fun U ok => ?_⟩
    rw [cross_density]; unfold density; rw [mean_two]
    have := degree_bound U ok 0; have := degree_bound U ok 1; grind only
  · intro U h
    have best := h.2 cross (cross_feasible _)
    rw [cross_density] at best
    change 1/2 ≤ mean mass (degree mass U) at best
    rw [mean_two] at best
    have h₀ := degree_bound U h.1 0; have h₁ := degree_bound U h.1 1
    have eq (i : Fin 2) : degree mass U i = 1/2 := by
      apply Std.le_antisymm (degree_bound U h.1 i)
      have cases : i=0 ∨ i=1 := by omega
      rcases cases with rfl | rfl <;> grind only
    have zero (i : Fin 2) : U i i = 0 := by
      by_cases pos : 0 < U i i
      · have row := h.1.2.2 (i,i,i) ⟨pos,pos,pos⟩
        change degree mass U i+degree mass U i+degree mass U i ≤ 4/3 at row
        rw [eq] at row; grind only
      · have := (h.1.2.1 i i).1; grind only
    have row₀ := eq 0; have row₁ := eq 1
    unfold degree at row₀ row₁
    rw [mean_two,zero] at row₀ row₁
    funext i j
    have ci : i=0 ∨ i=1 := by omega
    have cj : j=0 ∨ j=1 := by omega
    rcases ci with rfl | rfl <;> rcases cj with rfl | rfl
    · exact zero 0
    · change U 0 1 = 1; grind only
    · change U 1 0 = 1; grind only
    · exact zero 1

/-- Opening only the two loops passes the imported linear test. No positive
step along that direction is actually feasible. -/
theorem spurious_direction :
    ¬ NoImprovingFirstVariation mass cross (4/3) ∧
      ∀ ε : R, 0 < ε → ¬ FeasibleStep 2 mass (4/3) (perturb cross diag ε) := by
  constructor
  · intro no
    apply no
    refine ⟨diag,?_,?_,?_,fun t ht => (no_tri t ht.1).elim,?_⟩
    · intro i j; by_cases e : i=j
      · subst j; rfl
      · simp [diag,e,Ne.symm e]
    · intro i j _; unfold diag; split <;> grind only
    · intro i j h; by_cases e : i=j
      · subst j; simp only [cross,ite_true] at h; grind only
      · simp only [diag,e,ite_false]; exact Std.le_refl _
    · change 0 < (1/2:R)*((1/2)*1+((1/2)*0+0))+((1/2)*((1/2)*0+((1/2)*1+0))+0)
      grind only
  · intro ε he ok
    have loop : 0 < perturb cross diag ε 0 0 := by change 0 < (0:R)+ε*1; grind only
    have cap := ok.2.2 (0,0,0) ⟨loop,loop,loop⟩
    change degree mass (perturb cross diag ε) 0 + degree mass (perturb cross diag ε) 0 +
      degree mass (perturb cross diag ε) 0 ≤ 4/3 at cap
    have d : degree mass (perturb cross diag ε) 0 = (ε+1)/2 := by
      unfold degree; rw [mean_two]; change ((0+ε*1)+(1+ε*0))/2 = _; grind only
    rw [d] at cap; grind only

/-- No maximizer for these positive normalized masses and this positive cap
admits even the imported calibrated output. Empty triangle support forces every price to zero. -/
theorem no_calibrated_maximum :
    ¬ ∃ U, IsMaximizer mass (FeasibleStep 2 mass (4/3)) U ∧
      ∃ w, Calibrated mass probability.2 U (4/3) w := by
  rintro ⟨U,hm,w,cal⟩
  obtain rfl := unique_maximum.2 U hm
  have table : weightAt w = fun _ => 0 :=
    funext (fun t => (cal.1 t).2 (fun ht => no_tri t ht.1))
  have zero := (cal.2.1 0).2
  rw [table] at zero
  simp only [tripleIntegral,Semiring.zero_mul,fsum_const,Semiring.mul_zero] at zero
  have sign := (cal.2.2.2.1 0 0).1 (show cross 0 0 < 1 from OrderedRing.zero_lt_one)
  rw [zero] at sign; grind only

end TwoCell

namespace FourCell

def mass (_ : Fin 4) : R := 1/4
def kernel (i j : Fin 4) : R := if i=j then 0 else if i.val/2=j.val/2 then 1/2 else 3/4

/-- This is exactly the real scalar embedding of the imported four-cell control. -/
theorem rational_control :
    (∀ i, mass i = FiniteBridge.scalar R (Rational.μ4 i)) ∧
      ∀ i j, kernel i j = FiniteBridge.scalar R (Rational.fourKernel i j) := by
  have h := EndToEndBridgeV2.scalar_add (F := R) (1/2) (1/2)
  rw [show (1/2:Rat)+1/2=1 by decide +kernel,EndToEndBridgeV2.scalar_one] at h
  have half : FiniteBridge.scalar R (1/2) = 1/2 := by grind only
  have q := EndToEndBridgeV2.scalar_add (F := R) (1/4) (1/4)
  rw [show (1/4:Rat)+1/4=1/2 by decide +kernel,half] at q
  have quarter : FiniteBridge.scalar R (1/4) = 1/4 := by grind only
  have s := EndToEndBridgeV2.scalar_add (F := R) (3/4) (1/4)
  rw [show (3/4:Rat)+1/4=1 by decide +kernel,EndToEndBridgeV2.scalar_one,quarter] at s
  refine ⟨fun _ => quarter.symm,fun i j => ?_⟩
  by_cases same : i=j
  · simp only [kernel,Rational.fourKernel,same,ite_true,EndToEndBridgeV2.scalar_zero]
  · by_cases mate : i.val/2=j.val/2
    · simpa only [kernel,Rational.fourKernel,same,mate,ite_false,ite_true] using half.symm
    · simp only [kernel,Rational.fourKernel,same,mate,ite_false]; grind only

theorem probability : (∀ i, 0 < mass i) ∧ fsum mass = 1 := by
  constructor
  · intro _; unfold mass; grind only
  · change (1/4:R)+(1/4+(1/4+(1/4+0)))=1; grind only

private theorem mean_four (f : Fin 4 → R) : mean mass f = (f 0+f 1+f 2+f 3)/4 := by
  change (1/4:R)*f 0+((1/4)*f 1+((1/4)*f 2+((1/4)*f 3+0)))=_; grind only

private theorem fractional (i j : Fin 4) (ne : i ≠ j) : 0 < kernel i j ∧ kernel i j < 1 := by
  simp only [kernel,ne,ite_false]; split <;> constructor <;> grind only

private theorem degree_half (i : Fin 4) : degree mass kernel i = 1/2 := by
  unfold degree; rw [mean_four]
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases c with rfl | rfl | rfl | rfl <;> simp +decide [kernel] <;> grind only

private theorem candidate : FeasibleStep 4 mass (3/2) kernel ∧ density mass kernel = 1/2 := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j
    by_cases same : i=j
    · subst j; rfl
    · by_cases mate : i.val/2=j.val/2
      · simp only [kernel,ite_eq_right same,ite_eq_right (Ne.symm same),ite_eq_left mate,ite_eq_left mate.symm]
      · simp only [kernel,ite_eq_right same,ite_eq_right (Ne.symm same),ite_eq_right mate,ite_eq_right (Ne.symm mate)]
  · intro i j
    by_cases same : i=j
    · simp only [kernel,same,ite_true]; constructor <;> grind only
    · exact ⟨Std.le_of_lt (fractional i j same).1,Std.le_of_lt (fractional i j same).2⟩
  · intro t _; simp only [slots,degree_half]; grind only
  · unfold density; rw [mean_four]; simp only [degree_half]; grind only

private def Order (a b c v : Fin 4) : Prop :=
  ∀ f : Fin 4 → R, mean mass f = (f a+f b+f c+f v)/4

/-- Bound arbitrary real competitors, including loops and changed supports.
A vertex above half has all three neighbors. A triangle among distinct vertices
would force the fourth vertex above half, hence all four triangle inequalities. -/
private theorem ceiling (U : Kernel 4 R) (ok : FeasibleStep 4 mass (3/2) U) :
    density mass U ≤ 1/2 := by
  let d := degree mass U
  have row (a b c v) (ord : Order a b c v) : d a = (U a a+U a b+U a c+U a v)/4 := ord (U a)
  have cap (a b c) (ab : 0 < U a b) (bc : 0 < U b c) (ca : 0 < U c a) :
      d a+d b+d c ≤ 3/2 := ok.2.2 (a,b,c) ⟨ab,bc,ca⟩
  have flip {a b} (ab : 0 < U a b) : 0 < U b a := by rw [ok.1 b a]; exact ab
  have spokes (a b c v) (ord : Order a b c v) (high : 1/2 < d a) :
      0 < U a b ∧ 0 < U a c ∧ 0 < U a v ∧ d a ≤ 3/4 := by
    have loop : U a a = 0 := by
      apply Std.le_antisymm _ (ok.2.1 a a).1
      apply Std.not_lt.mp; intro pos
      have := cap a a a pos pos pos; grind only
    have r := row a b c v ord; rw [loop] at r
    have := (ok.2.1 a b).2; have := (ok.2.1 a c).2; have := (ok.2.1 a v).2; grind only
  apply Std.not_lt.mp
  intro highMean
  change 1/2 < mean mass d at highMean
  have triangleFree (a b c v) (ord : Order a b c v) (ab : 0 < U a b) (bc : 0 < U b c)
      (ca : 0 < U c a) : False := by
    have abc := cap a b c ab bc ca
    have avg := ord d
    have high : 1/2 < d v := by grind only
    obtain ⟨va,vb,vc,_⟩ := spokes v a b c (fun f => by rw [ord f]; grind only) high
    have := cap a b v ab (flip vb) va; have := cap b c v bc (flip vc) vb
    have := cap c a v ca (flip va) vc; grind only
  have bounded (a b c v) (ord : Order a b c v) : d a ≤ 1/2 := by
    apply Std.not_lt.mp; intro high
    obtain ⟨ab,ac,av,da⟩ := spokes a b c v ord high
    have missing (i j k) (order : Order a i j k) (ai : 0 < U a i) (aj : 0 < U a j) :
        U i j = 0 := by
      exact Std.le_antisymm (Std.not_lt.mp (fun ij => triangleFree a i j k order ai ij (flip aj)))
        (ok.2.1 i j).1
    have bc := missing b c v ord ab ac
    have bv := missing b v c (fun f => by rw [ord f]; grind only) ab av
    have cv := missing c v b (fun f => by rw [ord f]; grind only) ac av
    have leaf (i j k) (order : Order i a j k) (ai : 0 < U a i)
        (ij : U i j=0) (ik : U i k=0) : 2*d i+d a ≤ 3/2 := by
      by_cases loop : 0 < U i i
      · have := cap i i a loop (flip ai) ai; grind only
      · have r := row i a j k order
        have := (ok.2.1 i a).2; grind only
    have := leaf b c v (fun f => by rw [ord f]; grind only) ab bc bv
    have := leaf c b v (fun f => by rw [ord f]; grind only) ac ((ok.1 c b).trans bc) cv
    have := leaf v b c (fun f => by rw [ord f]; grind only) av ((ok.1 v b).trans bv)
      ((ok.1 v c).trans cv)
    have := ord d; grind only
  have := bounded 0 1 2 3 mean_four
  have := bounded 1 0 2 3 (fun f => by rw [mean_four]; grind only)
  have := bounded 2 0 1 3 (fun f => by rw [mean_four]; grind only)
  have := bounded 3 0 1 2 (fun f => by rw [mean_four]; grind only)
  have := mean_four d; grind only

/-- Identify an explicit representative of the attained maximum. The bound is
for all real kernels, not just for embedded rational competitors. -/
theorem global_maximum : IsMaximizer mass (FeasibleStep 4 mass (3/2)) kernel := by
  obtain ⟨U,hu⟩ := feasible_maximizer mass probability.1 probability.2 (3/2)
  exact ⟨candidate.1,fun V hv => Std.le_trans (hu.2 V hv) (candidate.2 ▸ ceiling U hu.1)⟩

/-- With four equal cells, `Gᵢⱼ=2(dᵢ+dⱼ)−2(∑d)/3` off the diagonal and
`Gᵢᵢ=0` realizes every prescribed degree derivative `d`, using only fractional entries. -/
theorem degree_lift : FreeDegreeLift mass kernel := by
  intro d
  let s := d 0+d 1+d 2+d 3
  let G := fun i j : Fin 4 => if i=j then (0:R) else 2*(d i+d j)-2*s/3
  refine ⟨G,?_,?_,?_⟩
  · intro i j; by_cases eq : i=j
    · subst j; rfl
    · simp only [G,eq,Ne.symm eq,ite_false]; grind only
  · intro i j h; by_cases eq : i=j
    · simp only [G,eq,ite_true]
    · obtain ⟨p,q⟩ := fractional i j eq; grind only
  · funext i; unfold degree; rw [mean_four]
    have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases c with rfl | rfl | rfl | rfl <;> simp +decide [G,s] <;> grind only

/-- Here the missing loop triangle is at the cap: the positive control genuinely
uses the degree lift and does not satisfy the dormant-slack shortcut. -/
theorem not_dormant_slack : ¬DormantSlack mass kernel (3/2) := by
  intro h
  have missing : ¬ Occupied kernel (0,0,0) := fun o => Std.lt_irrefl (show (0:R)<0 from o.1)
  have lt := h (0,0,0) missing
  simp only [slots,degree_half] at lt; grind only

/-- Compactness, global maximality, first variation and the imported calibrated
measure on the same matrix. No marks or stationarity assumptions are supplied. -/
theorem full_chain : IsMaximizer mass (FeasibleStep 4 mass (3/2)) kernel ∧
    density mass kernel=1/2 ∧ NoImprovingFirstVariation mass kernel (3/2) ∧
    ∃ w, Calibrated mass probability.2 kernel (3/2) w ∧
      (∀ i, price mass w i=1/2) ∧ totalMarkedMass w=1/6 := by
  have no := stationary_of_free_degree_lift global_maximum degree_lift
  obtain ⟨w,cal⟩ := calibrated_of_free_degree_lift probability.1 probability.2 global_maximum degree_lift
  have pair (i j : Fin 4) (ne : i ≠ j) := cal.2.2.2.2.1 i j (fractional i j ne).1 (fractional i j ne).2
  have e01 := pair 0 1 (by decide); have e02 := pair 0 2 (by decide)
  have e12 := pair 1 2 (by decide); have e03 := pair 0 3 (by decide)
  have half (i : Fin 4) : price mass w i=1/2 := by
    have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases c with rfl | rfl | rfl | rfl <;> grind only
  refine ⟨global_maximum,candidate.2,no,w,cal,half,?_⟩
  have m := mean_price mass probability.1 w; rw [mean_four] at m
  simp only [half] at m; grind only

end FourCell

set_option pp.fullNames true
set_option format.width 200

end Erdos1033.StepGraphonMaximizationToKKT
