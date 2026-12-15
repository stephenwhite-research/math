import Erdos1033.FiniteStepExactAllNBridge
import Erdos1033.UnconditionalAdmissibleKKT

/-! Joint optimization on a fixed number of cells. Occupation depends on the
three entries, not on the masses. The edge multipliers are normalized for
half the ordered density; this is essential in the mass equations. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.SimplexMassMaximizerRowCost
open Lean.Grind Classical Real1033Compactness FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT

local notation "R" => Real1033
abbrev Mass (n : Nat) := Fin n → Real1033
abbrev Step (n : Nat) := Mass n × Kernel n Real1033
variable {n : Nat}

def Simplex (μ : Mass n) : Prop := (∀ i, 0 ≤ μ i) ∧ fsum μ = 1
def FeasibleSimplexStep (n : Nat) (β : R) (X : Step n) : Prop :=
  Simplex X.1 ∧ FeasibleStep n X.1 β X.2
def JointMax (β : R) (X : Step n) : Prop :=
  FeasibleSimplexStep n β X ∧ ∀ Y, FeasibleSimplexStep n β Y → density Y.1 Y.2 ≤ density X.1 X.2
def JointLimit (X : Nat → Step n) (Y : Step n) : Prop :=
  (∀ i, Tendsto (fun m => (X m).1 i) (Y.1 i)) ∧ Entrywise (fun m => (X m).2) Y.2

private theorem sumLimit {f : Nat → Mass n} {g : Mass n}
    (h : ∀ i, Tendsto (fun m => f m i) (g i)) : Tendsto (fun m => fsum (f m)) (fsum g) := by
  unfold fsum
  generalize List.finRange n = l
  induction l with
  | nil => exact tendsto_const 0
  | cons i l ih => exact tendsto_add (h i) ih

private theorem mulLimit {f g : Nat → R} {a b : R} (hf : Tendsto f a) (hg : Tendsto g b) :
    Tendsto (fun m => f m*g m) (a*b) := by
  have small : Tendsto (fun m => (f m-a)*(g m-b)) 0 := by
    intro ε he
    obtain ⟨N,hN⟩ := hf 1 OrderedRing.zero_lt_one
    obtain ⟨M,hM⟩ := hg ε he
    refine ⟨N+M,fun m hm => ?_⟩
    have h := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt (hN m (by omega)))
      (absR_nonneg (g m-b))
    rw [show (f m-a)*(g m-b)-0=(f m-a)*(g m-b) by grind only,absR_mul]
    rw [Semiring.one_mul] at h
    exact Std.lt_of_le_of_lt h (hM m (by omega))
  have cv := tendsto_add (tendsto_add small (tendsto_const_mul b hf)) (tendsto_const_mul a hg)
  have cv' := tendsto_sub cv (tendsto_const (a*b))
  have eqn : (0+b*a+a*b)-(a*b) = a*b := by grind only
  rw [eqn] at cv'
  exact tendsto_congr (fun _ => by grind only) cv'

private theorem meanLimit {u f : Nat → Mass n} {μ g : Mass n}
    (hu : ∀ i, Tendsto (fun m => u m i) (μ i)) (hf : ∀ i, Tendsto (fun m => f m i) (g i)) :
    Tendsto (fun m => mean (u m) (f m)) (mean μ g) :=
  sumLimit fun i => mulLimit (hu i) (hf i)

theorem degree_limit {X : Nat → Step n} {Y : Step n} (h : JointLimit X Y) (i : Fin n) :
    Tendsto (fun m => degree (X m).1 (X m).2 i) (degree Y.1 Y.2 i) :=
  meanLimit h.1 (h.2 i)

theorem density_limit {X : Nat → Step n} {Y : Step n} (h : JointLimit X Y) :
    Tendsto (fun m => density (X m).1 (X m).2) (density Y.1 Y.2) :=
  meanLimit h.1 (degree_limit h)

theorem feasible_closed {β : R} {X : Nat → Step n} {Y : Step n}
    (ok : ∀ m, FeasibleSimplexStep n β (X m)) (h : JointLimit X Y) : FeasibleSimplexStep n β Y := by
  refine ⟨⟨fun i => tendsto_const_le (h.1 i) (fun m => (ok m).1.1 i),
    tendsto_unique (sumLimit h.1) (tendsto_congr (fun m => (ok m).1.2.symm) (tendsto_const 1))⟩,
    fun i j => tendsto_unique (h.2 i j)
      (tendsto_congr (fun m => (ok m).2.1 j i) (h.2 j i)), fun i j =>
      ⟨tendsto_const_le (h.2 i j) (fun m => ((ok m).2.2.1 i j).1),
       tendsto_le_const (h.2 i j) (fun m => ((ok m).2.2.1 i j).2)⟩,?_⟩
  rintro t occ
  obtain ⟨N,hN⟩ := FiniteStepExactAllNBridge.occupied_tail h.2 t occ
  have conv := tendsto_add (tendsto_add (degree_limit h t.1) (degree_limit h t.2.1))
    (degree_limit h t.2.2)
  have inc : StrictlyIncreasing (fun m => N+m) := fun _ _ ij => Nat.add_lt_add_left ij N
  exact tendsto_le_const (tendsto_subseq conv inc) (fun m => (ok (N+m)).2.2.2 t (hN _ (by omega)))

private theorem coord_le {μ : Mass n} (h : Simplex μ) (i : Fin n) : μ i ≤ 1 := by
  rw [← h.2,← fsum_indicator i (μ i)]
  exact fsum_mono fun j => by by_cases e : i=j <;> simp only [e,ite_true,ite_false]
                              · exact Std.le_refl _
                              · exact h.1 j

theorem feasible_compact {β : R} (X : Nat → Step n) (ok : ∀ m, FeasibleSimplexStep n β (X m)) :
    ∃ φ Y, StrictlyIncreasing φ ∧ FeasibleSimplexStep n β Y ∧ JointLimit (fun m => X (φ m)) Y := by
  obtain ⟨φ,W,inc,_,hw⟩ := box_subsequence (fun m => (X m).2) (fun m => (ok m).2.2.1)
  obtain ⟨ψ,M,inc',_,hm⟩ := box_subsequence (fun m i (_ : Fin n) => (X (φ m)).1 i)
    (fun m i _ => ⟨(ok (φ m)).1.1 i,coord_le (ok (φ m)).1 i⟩)
  let Y : Step n := (fun i => M i i,W)
  have lim : JointLimit (fun m => X (φ (ψ m))) Y :=
    ⟨fun i => hm i i,fun i j => tendsto_subseq (hw i j) inc'⟩
  exact ⟨_,Y,strictlyIncreasing_comp inc inc',feasible_closed (fun m => ok (φ (ψ m))) lim,lim⟩

private theorem mean_const (μ : Mass n) (one : fsum μ=1) (b : R) : mean μ (fun _ => b)=b := by
  unfold mean
  rw [fsum_congr (g := fun i => b*μ i) (fun _ => by grind only),fsum_scale,one,Semiring.mul_one]

private theorem mean_bounds {μ : Mass n} (s : Simplex μ) {f : Mass n}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ mean μ f ∧ mean μ f ≤ 1 := by
  refine ⟨fsum_nonneg (fun i => OrderedRing.mul_nonneg (s.1 i) (hf i).1),?_⟩
  rw [← s.2]
  exact fsum_mono fun i => by simpa only [Semiring.mul_one] using
    OrderedRing.mul_le_mul_of_nonneg_left (hf i).2 (s.1 i)

private theorem density_bounds {X : Step n} {β : R} (h : FeasibleSimplexStep n β X) :
    0 ≤ density X.1 X.2 ∧ density X.1 X.2 ≤ 1 :=
  mean_bounds h.1 fun i => mean_bounds h.1 (h.2.2.1 i)

theorem feasible_nonempty (hn : 0<n) (β : R) : ∃ X, FeasibleSimplexStep n β X := by
  let μ := FiniteGraphToStepGraphon.uniform n
  refine ⟨(μ,fun _ _ => 0),FiniteGraphToStepGraphon.uniform_probability hn,
    fun _ _ => rfl,fun _ _ => ⟨Std.le_refl _,Std.le_of_lt OrderedRing.zero_lt_one⟩,?_⟩
  exact fun _ occ => (Std.lt_irrefl occ.1).elim

/-- The compact image of the objective is a closed subfamily of the one-entry
box, so the existing real extreme-value lemma can maximize it directly. -/
theorem exists_global_maximizer (hn : 0<n) (β : R) : ∃ X : Step n, JointMax β X := by
  let F := fun U : Kernel 1 R => ∃ X : Step n, FeasibleSimplexStep n β X ∧ density X.1 X.2 = U 0 0
  have only (i : Fin 1) : i=0 := by omega
  obtain ⟨X₀,h₀⟩ := feasible_nonempty hn β
  have ne : ∃ U, F U := ⟨fun _ _ => _,X₀,h₀,rfl⟩
  have box : ∀ U, F U → Box U := by
    rintro U ⟨X,h,e⟩ i j; rw [only i,only j,← e]; exact density_bounds h
  have closed : ClosedFamily F := by
    intro U V ok cv
    let X := fun m => (ok m).choose
    obtain ⟨φ,Y,hi,hy,lim⟩ := feasible_compact X (fun m => (ok m).choose_spec.1)
    exact ⟨Y,hy,tendsto_unique (density_limit lim) (tendsto_congr
      (fun m => (ok (φ m)).choose_spec.2.symm) (tendsto_subseq (cv 0 0) hi))⟩
  let μ : Mass 1 := fun _ => 1
  have val (U : Kernel 1 R) : density μ U=U 0 0 := by
    change 1*(1*U 0 0+0)+0=U 0 0; grind only
  obtain ⟨U,hu,hmax⟩ := closed_family_maximizer μ (fun _ => OrderedRing.zero_lt_one)
    (show (1:R)+0=1 by grind only) F ne box closed
  obtain ⟨X,hx,eq⟩ := hu
  refine ⟨X,hx,fun Y hy => ?_⟩
  have le := hmax (fun _ _ => density Y.1 Y.2) ⟨Y,hy,rfl⟩
  rwa [val,val,← eq] at le

theorem finite_graph_to_joint_maximizer (hn : 0<n) (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    {β : R} (he : 4*FiniteGraphToStepGraphon.edgeCount G > n^2)
    (cap : FiniteGraphToStepGraphon.FiniteCap G β) :
    let X : Step n := (FiniteGraphToStepGraphon.uniform n,FiniteGraphToStepGraphon.W G)
    FeasibleSimplexStep n β X ∧ 1/2 < density X.1 X.2 ∧
      ∃ Y : Step n, JointMax β Y ∧ density X.1 X.2 ≤ density Y.1 Y.2 ∧ 1/2 < density Y.1 Y.2 := by
  let X : Step n := (FiniteGraphToStepGraphon.uniform n,FiniteGraphToStepGraphon.W G)
  have hx : FeasibleSimplexStep n β X := ⟨FiniteGraphToStepGraphon.uniform_probability hn,
    (FiniteStepExactAllNBridge.graph_feasible_iff hn G β).mpr cap⟩
  have high := FiniteGraphToStepGraphon.edge_above_half G he
  obtain ⟨Y,hy⟩ := exists_global_maximizer hn β
  exact ⟨hx,high,Y,hy,hy.2 X hx,Std.lt_of_lt_of_le high (hy.2 X hx)⟩

private theorem linR (μ f g : Mass n) (a b : R) :
    mean μ (fun i => a*f i+b*g i) = a*mean μ f+b*mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => a*(μ i*f i)+b*(μ i*g i)) (fun _ => by grind only),
    fsum_add,fsum_scale,fsum_scale]

private theorem linL (u v f : Mass n) (a b : R) :
    mean (fun i => a*u i+b*v i) f = a*mean u f+b*mean v f := by
  unfold mean
  rw [fsum_congr (g := fun i => a*(u i*f i)+b*(v i*f i)) (fun _ => by grind only),
    fsum_add,fsum_scale,fsum_scale]

private theorem swap (u v : Mass n) (W : Kernel n R) (sym : Symmetric W) :
    mean u (degree v W) = mean v (degree u W) := by
  unfold degree mean
  rw [fsum_congr (g := fun i => fsum fun j => u i*(v j*W i j)) (fun i => (fsum_scale ..).symm),
    fsum_swap]
  apply fsum_congr; intro i; rw [← fsum_scale]; apply fsum_congr
  intro j; rw [sym j i]; grind only

def massRay (μ v : Mass n) (t : R) : Mass n := fun i => μ i+t*v i
def degSlope (μ v : Mass n) (W H : Kernel n R) (i : Fin n) : R := degree v W i+degree μ H i
def rhoSlope (μ v : Mass n) (W H : Kernel n R) : R := 2*mean v (degree μ W)+density μ H

private theorem affineR (μ f g : Mass n) (t : R) :
    mean μ (fun i => f i+t*g i) = mean μ f+t*mean μ g := by
  simpa only [Semiring.one_mul] using linR μ f g 1 t

private theorem affineL (μ v f : Mass n) (t : R) :
    mean (massRay μ v t) f = mean μ f+t*mean v f := by
  unfold massRay
  simpa only [Semiring.one_mul] using linL μ v f 1 t

theorem degree_ray (μ v : Mass n) (W H : Kernel n R) (t : R) (i : Fin n) :
    degree (massRay μ v t) (perturb W H t) i =
      degree μ W i+t*(degSlope μ v W H i+t*degree v H i) := by
  unfold degree perturb degSlope
  rw [affineL,affineR,affineR]; unfold degree; grind only

theorem density_ray (μ v : Mass n) (W H : Kernel n R) (sym : Symmetric W) (t : R) :
    density (massRay μ v t) (perturb W H t) =
      density μ W+t*(rhoSlope μ v W H+t*((mean μ (degree v H)+mean v (degSlope μ v W H))+
        t*density v H)) := by
  unfold density
  rw [funext (degree_ray μ v W H t),affineL,affineR,affineR,affineR,affineR]
  have h : mean μ (degSlope μ v W H) = mean v (degree μ W)+density μ H := by
    have eq := linR μ (degree v W) (degree μ H) 1 1
    simp only [Semiring.one_mul] at eq
    rw [← swap μ v W sym]; exact eq
  rw [h]; unfold rhoSlope density; grind only

private theorem quotientLimit {f : R → R} {A B C l : R}
    (law : ∀ t, f t=l+t*(A+t*(B+t*C))) {t : Nat → R}
    (nz : ∀ m, t m ≠ 0) (cv : Tendsto t 0) :
    Tendsto (fun m => (f (t m)-l)/t m) A := by
  have h := tendsto_add (tendsto_const A)
    (mulLimit cv (tendsto_add (tendsto_const B) (mulLimit cv (tendsto_const C))))
  simp only [Semiring.zero_mul,AddCommMonoid.add_zero] at h
  apply tendsto_congr _ h; intro m; rw [law]
  have can := Field.mul_inv_cancel (nz m)
  rw [Field.div_eq_mul_inv]; grind only

theorem directional_derivatives (μ v : Mass n) (W H : Kernel n R) (sym : Symmetric W)
    {t : Nat → R} (nz : ∀ m, t m ≠ 0) (cv : Tendsto t 0) :
    (∀ i, Tendsto (fun m => (degree (massRay μ v (t m)) (perturb W H (t m)) i-degree μ W i)/t m)
      (degSlope μ v W H i)) ∧
    Tendsto (fun m => (density (massRay μ v (t m)) (perturb W H (t m))-density μ W)/t m)
      (rhoSlope μ v W H) := by
  constructor
  · intro i
    apply quotientLimit (f := fun s => degree (massRay μ v s) (perturb W H s) i)
      (C := 0) (B := degree v H i) _ nz cv
    intro s; rw [degree_ray]; grind only
  · exact quotientLimit (f := fun s => density (massRay μ v s) (perturb W H s))
      (density_ray μ v W H sym) nz cv

private theorem scaled_degree (μ : Mass n) (W : Kernel n R) (a : R) (i : Fin n) :
    degree μ (fun j k => a*W j k) i=a*degree μ W i := by
  unfold degree
  simpa only [Semiring.zero_mul,AddCommMonoid.add_zero] using linR μ (W i) (W i) a 0

theorem scale_kernel (μ : Mass n) (W : Kernel n R) (a : R) :
    (∀ i, degree μ (fun j k => a*W j k) i=a*degree μ W i) ∧
      density μ (fun j k => a*W j k)=a*density μ W := by
  refine ⟨scaled_degree μ W a,?_⟩
  unfold density; rw [funext (scaled_degree μ W a)]
  simpa only [Semiring.zero_mul,AddCommMonoid.add_zero] using linR μ (degree μ W) (degree μ W) a 0

theorem scale_masses (μ : Mass n) (W : Kernel n R) (a : R) :
    (∀ i, degree (fun j => a*μ j) W i=a*degree μ W i) ∧
      density (fun j => a*μ j) W = a*a*density μ W := by
  have lin (f : Mass n) : mean (fun i => a*μ i) f = a*mean μ f := by
    simpa only [Semiring.zero_mul,AddCommMonoid.add_zero] using linL μ μ f a 0
  have deg i := lin (W i)
  refine ⟨deg,?_⟩
  unfold density; rw [lin,show degree (fun j => a*μ j) W = fun i => a*degree μ W i from funext deg]
  have h := linR μ (degree μ W) (degree μ W) a 0
  simp only [Semiring.zero_mul,AddCommMonoid.add_zero] at h
  rw [h]; grind only

private def tiny (k : Nat) : R := ((k+1 : Nat) : R)⁻¹
private theorem tiny_pos (k : Nat) : 0 < tiny k :=
  Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.pos_natCast_of_pos _ (Nat.zero_lt_succ k))
private theorem tiny_lim : Tendsto tiny 0 := by
  intro ε he
  obtain ⟨N,hN⟩ := archimedean ε⁻¹
  refine ⟨N,fun k hk => absR_lt_iff.mpr ⟨by have := tiny_pos k; grind only,?_⟩⟩
  have lt : (N:R) < ((k+1:Nat):R) :=
    Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hk))
  have dn : (0:R) < ((k+1:Nat):R) := OrderedRing.pos_natCast_of_pos _ (Nat.zero_lt_succ k)
  have inv := Field.inv_mul_cancel (a := ((k+1:Nat):R)) (Ne.symm (Std.ne_of_lt dn))
  have can := Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt he))
  have gap := OrderedRing.mul_lt_mul_of_pos_left (Std.lt_trans hN lt) he
  apply Std.not_le.mp; intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_right bad (Std.le_of_lt dn)
  unfold tiny at this; grind only

private def Tail (P : Nat → Prop) := ∃ N, ∀ k ≥ N, P k
private theorem tAll {P : Nat → Prop} (h : ∀ k, P k) : Tail P := ⟨0,fun k _ => h k⟩
private theorem tBoth {P Q : Nat → Prop} (a : Tail P) (b : Tail Q) : Tail (fun k => P k ∧ Q k) := by
  obtain ⟨N,h⟩ := a; obtain ⟨M,g⟩ := b
  exact ⟨N+M,fun k hk => ⟨h k (by omega),g k (by omega)⟩⟩
private theorem tMap {P Q : Nat → Prop} (h : Tail P) (f : ∀ k, P k → Q k) : Tail Q := by
  obtain ⟨N,hN⟩ := h; exact ⟨N,fun k hk => f k (hN k hk)⟩
private theorem tFin {m : Nat} {P : Nat → Fin m → Prop} (h : ∀ i, Tail (fun k => P k i)) :
    Tail (fun k => ∀ i, P k i) := by
  have aux (l : List (Fin m)) : Tail (fun k => ∀ i ∈ l, P k i) := by
    induction l with
    | nil => exact tAll (by simp)
    | cons i l ih => exact tMap (tBoth (h i) ih) fun _ hh j hj =>
        (List.mem_cons.mp hj).elim (fun e => e ▸ hh.1) (hh.2 j)
  exact tMap (aux (List.finRange m)) fun _ hh i => hh i (List.mem_finRange _)
private theorem ltTail {u : Nat → R} {a b : R} (cv : Tendsto u a) (lt : a<b) :
    Tail (fun k => u k<b) := by
  obtain ⟨N,hN⟩ := cv (b-a) (by grind only)
  exact ⟨N,fun k hk => by have := (absR_lt_iff.mp (hN k hk)).2; grind only⟩
private theorem posTail {u : Nat → R} {a : R} (cv : Tendsto u a) (p : 0<a) :
    Tail (fun k => 0<u k) := by
  obtain ⟨N,hN⟩ := cv a p
  exact ⟨N,fun k hk => by have := (absR_lt_iff.mp (hN k hk)).1; grind only⟩
private theorem affLim (a b : R) : Tendsto (fun k => a+tiny k*b) a := by
  have h := tendsto_add (tendsto_const a) (mulLimit tiny_lim (tendsto_const b))
  simpa only [Semiring.zero_mul,AddCommMonoid.add_zero] using h

theorem nonpositive_on_feasible_ray {μ v : Mass n} {W H : Kernel n R} {β : R}
    (best : JointMax β (μ,W)) (steps : SmallSteps (fun t =>
      FeasibleSimplexStep n β (massRay μ v t,perturb W H t))) : rhoSlope μ v W H≤0 := by
  obtain ⟨r,hr,h⟩ := steps
  obtain ⟨N,hN⟩ := ltTail tiny_lim hr
  have inc : StrictlyIncreasing (fun k => N+k) := fun _ _ ij => Nat.add_lt_add_left ij N
  have lim := (directional_derivatives μ v W H best.1.2.1
    (fun k => Ne.symm (Std.ne_of_lt (tiny_pos k))) tiny_lim).2
  apply tendsto_le_const (tendsto_subseq lim inc)
  intro k
  let t := tiny (N+k)
  have p := tiny_pos (N+k)
  have le : density (massRay μ v t) (perturb W H t)≤density μ W :=
    best.2 _ (h t p (Std.le_of_lt (hN _ (by omega))))
  have np := OrderedRing.mul_le_mul_of_nonneg_right
    (show density (massRay μ v t) (perturb W H t)-density μ W≤0 by grind only)
    (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr p))
  simpa only [Field.div_eq_mul_inv,Semiring.zero_mul] using np

private theorem faceLower {W H : Kernel n R} {A : Mask n}
    (b : BoxDirection W A H) (i j : Fin n) (z : W i j=0) :
    0 ≤ H i j := by
  by_cases a : A i j
  · exact b.lower i j a
  · rw [b.frozen i j (fun e => e.elim (fun p => by rw [z] at p; exact Std.lt_irrefl p) a)]
    exact Std.le_refl _

private theorem slotsRay (μ v : Mass n) (W H : Kernel n R) (t : R) (q : Triple n) :
    slots q (degree (massRay μ v t) (perturb W H t)) =
    slots q (degree μ W)+t*(slots q (degSlope μ v W H)+t*slots q (degree v H)) := by
  simp only [slots,degree_ray]; grind only

private theorem strict_stationarity {μ v : Mass n} {W H : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (zero : fsum v=0) (fixed : ∀ i, μ i=0 → v i=0)
    (s : Compatible μ W β A) (b : BoxDirection W A H)
    (strict : ∀ t, Tight μ W β t → slots t (degSlope μ v W H)<0) : rhoSlope μ v W H ≤ 0 := by
  let X := fun k : Nat => (massRay μ v (tiny k),perturb W H (tiny k))
  have base := best.1
  have cv : JointLimit X (μ,W) := ⟨fun i => affLim _ _,fun i j => affLim _ _⟩
  have mpos : Tail fun k => ∀ i, 0 ≤ (X k).1 i := by
    apply tFin; intro i
    by_cases p : 0<μ i
    · exact tMap (posTail (cv.1 i) p) fun _ => Std.le_of_lt
    · have h := base.1.1 i
      have z : μ i=0 := by change 0 ≤ μ i at h; grind only
      exact tAll fun k => by change 0 ≤ μ i+tiny k*v i; rw [fixed i z,z]; grind only
  have boxes : Tail fun k => Box (X k).2 := by
    apply tFin; intro i; apply tFin; intro j
    have bd : 0 ≤ W i j ∧ W i j ≤ 1 := base.2.2.1 i j
    apply tBoth
    · by_cases p : 0<W i j
      · exact tMap (posTail (cv.2 i j) p) fun _ => Std.le_of_lt
      · have z : W i j=0 := by grind only
        exact tAll fun k => by
          change 0 ≤ W i j+tiny k*H i j
          have := OrderedRing.mul_nonneg (Std.le_of_lt (tiny_pos k)) (faceLower b i j z); grind only
    · by_cases p : W i j<1
      · exact tMap (ltTail (cv.2 i j) p) fun _ => Std.le_of_lt
      · exact tAll fun k => by
          change W i j+tiny k*H i j ≤ 1
          have := OrderedRing.mul_le_mul_of_nonneg_left (b.upper i j (by grind only))
            (Std.le_of_lt (tiny_pos k)); grind only
  have caps (q : Triple n) : Tail fun k => Occupied (X k).2 q →
      slots q (degree (X k).1 (X k).2) ≤ β := by
    by_cases app : TriangleOn (Allowed W A) q
    · have old := s.slack q app
      by_cases eq : slots q (degree μ W)=β
      · have occ := old.resolve_right (fun lt => (Std.ne_of_lt lt) eq)
        exact tMap (ltTail (affLim (slots q (degSlope μ v W H)) (slots q (degree v H)))
          (strict q ⟨occ,eq⟩)) fun k neg _ => by
            change slots q (degree (massRay μ v _) (perturb W H _)) ≤ β
            rw [slotsRay,eq]
            have := OrderedRing.mul_lt_mul_of_pos_left neg (tiny_pos k); grind only
      · have lt := old.elim (fun o => Std.lt_of_le_of_ne (base.2.2.2 q o) eq) id
        exact tMap (ltTail (tendsto_add (tendsto_add (degree_limit cv q.1)
          (degree_limit cv q.2.1)) (degree_limit cv q.2.2)) lt) fun _ h _ => Std.le_of_lt h
    · exact tAll fun k occ => by
        have edge i j (p : 0 < (X k).2 i j) : Allowed W A i j := by
          apply byContradiction; intro no
          have np : ¬0<W i j := fun z => no (.inl z)
          change 0<W i j+tiny k*H i j at p
          rw [b.frozen i j no] at p; grind only
        exact (app ⟨edge _ _ occ.1,edge _ _ occ.2.1,edge _ _ occ.2.2⟩).elim
  have ct := tFin (fun i => tFin (fun j => tFin (fun k => caps (i,j,k))))
  obtain ⟨N,hN⟩ := tBoth mpos (tBoth boxes ct)
  have feas (k) (hk : N≤k) : FeasibleSimplexStep n β (X k) := by
    obtain ⟨nn,box,cap⟩ := hN k hk
    refine ⟨⟨nn,?_⟩,fun i j => ?_,box,fun ⟨i,j,k'⟩ => cap i j k'⟩
    · change fsum (fun i => μ i+tiny k*v i)=1
      rw [fsum_add,fsum_scale,zero]; have one : fsum μ=1 := base.1.2; grind only
    · change W i j+tiny k*H i j=W j i+tiny k*H j i
      rw [show W i j=W j i from base.2.1 i j,b.symm i j]
  have lim := (directional_derivatives μ v W H best.1.2.1
    (fun k => Ne.symm (Std.ne_of_lt (tiny_pos k))) tiny_lim).2
  have inc : StrictlyIncreasing (fun k => N+k) := fun _ _ ij => Nat.add_lt_add_left ij N
  apply tendsto_le_const (tendsto_subseq lim inc)
  intro k
  have le := best.2 _ (feas (N+k) (by omega))
  change density (massRay μ v _) (perturb W H _) ≤ density μ W at le
  have nonpos := OrderedRing.mul_le_mul_of_nonneg_right (show density (X (N+k)).1 (X (N+k)).2 -
      density μ W ≤ 0 from by change density (massRay μ v _) (perturb W H _)-_ ≤ 0; grind only)
    (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (tiny_pos (N+k))))
  simpa only [Field.div_eq_mul_inv,Semiring.zero_mul] using nonpos

/-- Weak linearized cap inequalities need not give a feasible straight ray.
Subtracting a small multiple of `W` makes every tight cap strict without
destroying a strictly positive objective slope. -/
theorem joint_stationarity {μ v : Mass n} {W H : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) (zero : fsum v=0)
    (s : Compatible μ W β A) (b : BoxDirection W A H)
    (caps : ∀ t, Tight μ W β t → slots t (degSlope μ v W H) ≤ 0) : rhoSlope μ v W H ≤ 0 := by
  apply Std.not_lt.mp; intro improve
  let a := rhoSlope μ v W H/2
  have ha : 0<a := by dsimp [a]; grind only
  let J := perturb H W (-a)
  have newBox : BoxDirection W A J := by
    refine ⟨fun i j => ?_,fun i j e => ?_,fun i j e => ?_,fun i j no => ?_⟩
    · unfold J perturb; rw [b.symm i j,show W i j=W j i from best.1.2.1 i j]
    · unfold J perturb; rw [s.zeros i j e]; have := b.lower i j e; grind only
    · unfold J perturb; rw [e]; have := b.upper i j e; grind only
    · have np : ¬0<W i j := fun p => no (.inl p)
      have nn : 0≤W i j := (best.1.2.2.1 i j).1
      unfold J perturb; rw [b.frozen i j no,show W i j=0 by grind only]; grind only
  have strict (t) (ht : Tight μ W β t) : slots t (degSlope μ v W J)<0 := by
    have posD {i j} (p : 0<W i j) : 0<degree μ W i :=
      (fsum_pos_iff fun k => OrderedRing.mul_nonneg (Std.le_of_lt (hp k)) (best.1.2.2.1 i k).1).mpr
        ⟨j,OrderedRing.mul_pos (hp j) p⟩
    have posβ : 0<β := by
      rw [← ht.2]; unfold slots
      have := posD ht.1.1; have := posD ht.1.2.1; have := posD ht.1.2.2; grind only
    have d i : degree μ J i = degree μ H i+(-a)*degree μ W i := affineR μ (H i) (W i) (-a)
    have eq : slots t (degSlope μ v W J) = slots t (degSlope μ v W H)-a*slots t (degree μ W) := by
      simp only [slots,degSlope,d]; grind only
    rw [eq,ht.2]; have := OrderedRing.mul_pos ha posβ; have := caps t ht; grind only
  have bad := strict_stationarity best zero (fun i e => ((Std.ne_of_lt (hp i)) e.symm).elim) s newBox strict
  have le := (density_bounds best.1).2
  change density μ W≤1 at le
  have loss := OrderedRing.mul_le_mul_of_nonneg_left le (Std.le_of_lt ha)
  have dj : rhoSlope μ v W J = rhoSlope μ v W H-a*density μ W := by
    unfold rhoSlope J; rw [density_perturb]; grind only
  rw [dj] at bad; dsimp only [a] at loss bad; grind only

private def delta (a i : Fin n) : R := if a=i then 1 else 0
private def transfer (a b : Fin n) : Mass n := fun i => delta a i-delta b i
private theorem delta_eval (a : Fin n) (f : Mass n) : mean (delta a) f=f a := fsum_indicator_mul a f
private theorem transfer_eval (a b : Fin n) (f : Mass n) : mean (transfer a b) f=f a-f b := by
  have lin := linL (delta a) (delta b) f 1 (-1)
  rw [delta_eval,delta_eval] at lin
  have eq : transfer a b = (fun i => 1*delta a i+(-1)*delta b i) :=
    funext fun _ => by unfold transfer; grind only
  rw [eq,lin]; grind only
private theorem mean_one (μ : Mass n) : mean μ (fun _ => 1)=fsum μ := by
  unfold mean; simp only [Semiring.mul_one]
private theorem transfer_zero (a b : Fin n) : fsum (transfer a b)=0 := by
  have h := transfer_eval a b (fun _ => 1); rw [mean_one] at h; grind only

private theorem split_cell {X : Step n} {β : R} (best : JointMax β X) (j : Fin n)
    (z : X.1 j=0) : ∃ Y : Step n, JointMax β Y ∧ ∀ i, (0<X.1 i ∨ i=j) → 0<Y.1 i := by
  obtain ⟨a,pa⟩ := (fsum_pos_iff best.1.1.1).mp
    (show 0<fsum X.1 by rw [best.1.1.2]; exact OrderedRing.zero_lt_one)
  have ne : a≠j := fun e => by rw [e,z] at pa; exact Std.lt_irrefl pa
  let p := fun i => if i=j then a else i
  let ν := massRay X.1 (transfer j a) (X.1 a/2)
  let V : Kernel n R := fun i k => X.2 (p i) (p k)
  have pull (f : Mass n) : mean ν (fun i => f (p i))=mean X.1 f := by
    unfold ν; rw [affineL,transfer_eval]
    have old : mean X.1 (fun i => f (p i))=mean X.1 f := by
      apply fsum_congr; intro i; by_cases e : i=j
      · subst i; simp only [z,Semiring.zero_mul]
      · simp only [p,e,ite_false]
    rw [old]; simp only [p,ite_true,ne,ite_false]; grind only
  have dv i : degree ν V i=degree X.1 X.2 (p i) := pull (X.2 (p i))
  have eq : density ν V=density X.1 X.2 := by unfold density; rw [funext dv]; exact pull _
  have bp i : 0 ≤ ν i ∧ ((0<X.1 i ∨ i=j) → 0<ν i) := by
    have nn := best.1.1.1 i
    by_cases ij : i=j
    · subst i; simp only [ν,massRay,transfer,delta,ite_true,ne,ite_false,z]; grind only
    · by_cases ia : i=a
      · subst i; simp only [ν,massRay,transfer,delta,ite_true,Ne.symm ne,ite_false]; grind only
      · simp only [ν,massRay,transfer,delta,Ne.symm ia,Ne.symm ij,ite_false]; grind only
  have one : fsum ν=1 := by
    have h := pull (fun _ => 1); rw [mean_one,mean_one] at h; exact h.trans best.1.1.2
  refine ⟨(ν,V),⟨⟨⟨fun i => (bp i).1,one⟩,fun i k => best.1.2.1 (p i) (p k),
    fun i k => best.1.2.2.1 (p i) (p k),?_⟩,fun T ht => eq ▸ best.2 T ht⟩,fun i => (bp i).2⟩
  rintro ⟨i,k,l⟩ occ
  have h := best.1.2.2.2 (p i,p k,p l) occ
  change degree ν V i+degree ν V k+degree ν V l ≤ β
  rw [dv,dv,dv]; exact h

/-- Replace each empty cell by a clone of a positive one, splitting its mass.
This keeps the same order and the same optimum; positivity is not obtained
by maximizing over an open simplex. -/
theorem positive_representative {X : Step n} {β : R} (best : JointMax β X) :
    ∃ Y : Step n, JointMax β Y ∧ (∀ i, 0<Y.1 i) ∧ density Y.1 Y.2=density X.1 X.2 := by
  have fill (l : List (Fin n)) : ∃ Y : Step n, JointMax β Y ∧ ∀ i ∈ l, 0<Y.1 i := by
    induction l with
    | nil => exact ⟨X,best,by simp⟩
    | cons j l ih =>
      obtain ⟨Y,hy,hs⟩ := ih
      by_cases pos : 0<Y.1 j
      · exact ⟨Y,hy,fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ pos) (hs i)⟩
      · obtain ⟨Z,hz,keep⟩ := split_cell hy j (by have := hy.1.1.1 j; grind only)
        exact ⟨Z,hz,fun i hi => keep i ((List.mem_cons.mp hi).elim Or.inr (fun q => .inl (hs i q)))⟩
  obtain ⟨Y,hy,h⟩ := fill (List.finRange n)
  exact ⟨Y,hy,fun i => h i (List.mem_finRange _),Std.le_antisymm (best.2 _ hy.1) (hy.2 _ best.1)⟩

private theorem index_of_mem {T : Type} {l : List T} {a : T} (h : a ∈ l) :
    ∃ i : Fin l.length, l.get i=a := by
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem h; exact ⟨⟨i,hi⟩,e⟩

private theorem atoms_tab {T : Type} {d : Nat} (y : Mass d) (r : Fin d → T) (f : T → R) :
    atoms ((List.finRange d).map fun i => (y i,r i)) f=fsum (fun i => y i*f (r i)) := by
  unfold fsum; generalize List.finRange d=l
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (fun z => y i*f (r i)+z) ih

private def takeLeft {T U : Type} (l : List (R × (T ⊕ U))) : List (R × T) :=
  l.filterMap fun (a, t) => match t with
    | .inl x => some (a,x)
    | .inr _ => none

private theorem left_atoms {T U : Type} (l : List (R × (T ⊕ U))) (f : T → R) :
    atoms (takeLeft l) f=atoms l (Sum.elim f (fun _ => 0)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨a,t|u⟩ := z
    · exact congrArg (fun q => a*f t+q) ih
    · change atoms (takeLeft l) f=a*0+atoms l (Sum.elim f (fun _ => 0))
      rw [ih,Semiring.mul_zero,AddCommMonoid.zero_add]

private theorem left_support {T U : Type} (l : List (R × (T ⊕ U))) :
    ∀ z ∈ takeLeft l, (z.1,Sum.inl z.2) ∈ l := by
  induction l with
  | nil => simp [takeLeft]
  | cons z l ih =>
    obtain ⟨a,t|u⟩ := z
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ hw)
    · exact fun w hw => List.mem_cons_of_mem _ (ih w hw)

private theorem atoms_le {T : Type} (l : List (R × T)) {f g : T → R}
    (h : ∀ z ∈ l, 0≤z.1 ∧ f z.2 ≤ g z.2) : atoms l f ≤ atoms l g := by
  induction l with
  | nil => exact Std.le_refl _
  | cons z l ih =>
    have a := h z (by simp)
    exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left a.2 a.1)
      (ih fun w hw => h w (by simp [hw]))

/-- Farkas with one-sided generating columns. Its extra `-xᵢ ≤ 0` rows
disappear when projecting the multiplier list onto the actual cap rows. -/
private theorem conicDual {T : Type} {d : Nat} (ts : List T) (B : T → Mass d) (c : Mass d)
    (no : ∀ x : Mass d, (∀ i, 0≤x i) → (∀ t ∈ ts, mean (B t) x ≤ 0) → mean c x ≤ 0) :
    ∃ w : List (R × T), (∀ z ∈ w, 0≤z.1 ∧ z.2∈ts) ∧ ∀ i, c i ≤ atoms w (fun t => B t i) := by
  let l : List (T ⊕ Fin d) := ts.map Sum.inl ++ (List.finRange d).map Sum.inr
  let row : T ⊕ Fin d → Mass d := Sum.elim B (fun i k => -(delta i k))
  let M := fun (i : Fin l.length) => row (l.get i)
  obtain ⟨y,hy,eq⟩ := (farkas M c).mp (by
    rintro ⟨x,hx,pos⟩
    apply (Std.not_lt_of_ge (no x ?_ ?_)) pos
    · intro i
      obtain ⟨k,e⟩ := index_of_mem (l := l) (a := Sum.inr i) (by simp [l])
      have h := hx k; change mean (row (l.get k)) x≤0 at h
      rw [e] at h; change mean (fun j => -(delta i j)) x≤0 at h
      have rule := linL (delta i) (delta i) x (-1) 0
      have ar : (fun j => -(delta i j))=(fun j => (-1:R)*delta i j+0*delta i j) :=
        funext fun _ => by grind only
      rw [ar,rule,delta_eval] at h; grind only
    · intro t ht
      obtain ⟨k,e⟩ := index_of_mem (l := l) (a := Sum.inl t) (by simp [l,ht])
      have h := hx k; change mean (row (l.get k)) x≤0 at h; rw [e] at h; exact h)
  let u := (List.finRange l.length).map fun i => (y i,l.get i)
  have supp (z) (hz : z∈u) : 0≤z.1 ∧ z.2 ∈ l := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; exact ⟨hy i,List.get_mem ..⟩
  refine ⟨takeLeft u,fun z hz => ?_,fun i => ?_⟩
  · have h := supp _ (left_support u z hz)
    exact ⟨h.1,by simpa [l] using h.2⟩
  · rw [left_atoms]
    have le := atoms_le u (f := fun z => row z i) (g := Sum.elim (fun t => B t i) (fun _ => 0))
      (by rintro ⟨a,t|j⟩ hz
          · exact ⟨(supp _ hz).1,Std.le_refl _⟩
          · refine ⟨(supp _ hz).1,?_⟩; change -delta j i ≤ 0
            unfold delta; split <;> grind only)
    rw [atoms_tab] at le
    exact (eq i) ▸ le

private abbrev Dir (n : Nat) := Mass n × Kernel n R
private def dirsPair (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i,·)
private theorem pairs_mem (p : Pair n) : p∈dirsPair n :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

private def spike (i j k l : Fin n) : R := delta i k*delta j l+delta j k*delta i l

private def generators (n : Nat) : List (Dir n) :=
  (dirsPair n).map (fun p => (transfer p.1 p.2,fun _ _ => 0)) ++
  (dirsPair n).map (fun p => (fun _ => 0,spike p.1 p.2)) ++
  (dirsPair n).map (fun p => (fun _ => 0,fun k l => -spike p.1 p.2 k l))

private def blendV {d : Nat} (x : Mass d) (D : Fin d → Dir n) : Mass n :=
  fun i => fsum fun k => x k*(D k).1 i
private def blendH {d : Nat} (x : Mass d) (D : Fin d → Dir n) : Kernel n R :=
  fun i j => fsum fun k => x k*(D k).2 i j

private theorem meanSum {d : Nat} (μ : Mass n) (x : Mass d) (D : Fin d → Mass n) :
    mean μ (fun i => fsum fun k => x k*D k i) = fsum (fun k => x k*mean μ (D k)) := by
  unfold mean
  rw [fsum_congr (g := fun i => fsum fun k => μ i*(x k*D k i)) (fun _ => (fsum_scale ..).symm),
    fsum_swap]
  apply fsum_congr; intro k; rw [← fsum_scale]; apply fsum_congr; intro i; grind only

private theorem blendPay {d : Nat} (x : Mass d) (D : Fin d → Dir n) (f : Mass n) :
    mean (blendV x D) f = fsum fun k => x k*mean (D k).1 f := by
  have flip (a b : Mass n) : mean a b=mean b a := fsum_congr fun _ => by grind only
  rw [flip,show mean f (blendV x D)=_ from meanSum f x (fun k => (D k).1)]
  exact fsum_congr fun k => congrArg (x k*·) (flip _ _)

private theorem blendCap {d : Nat} (μ : Mass n) (W : Kernel n R) (x : Mass d) (D : Fin d → Dir n)
    (q : Triple n) : slots q (degSlope μ (blendV x D) W (blendH x D)) =
    mean (fun k => slots q (degSlope μ (D k).1 W (D k).2)) x := by
  have s (i) : degSlope μ (blendV x D) W (blendH x D) i =
      fsum fun k => x k*degSlope μ (D k).1 W (D k).2 i := by
    unfold degSlope degree
    rw [blendPay,show mean μ (blendH x D i)=fsum (fun k => x k*mean μ ((D k).2 i))
      from meanSum μ x (fun k => (D k).2 i),← fsum_add]
    exact fsum_congr fun _ => by grind only
  simp only [slots,s,← fsum_add]; apply fsum_congr; intro k; grind only

private theorem blendCost {d : Nat} (μ : Mass n) (W : Kernel n R) (x : Mass d) (D : Fin d → Dir n) :
    rhoSlope μ (blendV x D) W (blendH x D)/2=mean (fun k => rhoSlope μ (D k).1 W (D k).2/2) x := by
  have deg i : degree μ (blendH x D) i=fsum fun k => x k*degree μ (D k).2 i :=
    meanSum μ x (fun k => (D k).2 i)
  have dens : density μ (blendH x D)=fsum fun k => x k*density μ (D k).2 := by
    unfold density; rw [funext deg]; exact meanSum .. 
  unfold rhoSlope
  rw [blendPay,dens]
  symm
  rw [show mean (fun k => (2*mean (D k).1 (degree μ W)+density μ (D k).2)/2) x =
      fsum (fun k => x k*mean (D k).1 (degree μ W)+(2:R)⁻¹*(x k*density μ (D k).2)) from
      fsum_congr fun _ => by grind only,fsum_add,fsum_scale]; grind only

private theorem genDual {μ : Mass n} {W : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) (s : Compatible μ W β A) :
    ∃ w : List (R × Triple n), (∀ z ∈ w, 0≤z.1 ∧ Tight μ W β z.2) ∧
      ∀ D ∈ generators n, fsum D.1=0 → BoxDirection W A D.2 →
        rhoSlope μ D.1 W D.2/2 ≤ atoms w (fun t => slots t (degSlope μ D.1 W D.2)) := by
  let l := (generators n).filter (fun D => decide (fsum D.1=0 ∧ BoxDirection W A D.2))
  let ts := ((List.finRange n).flatMap (fun i => (dirsPair n).map (i,·))).filter
    (fun q => decide (Tight μ W β q))
  have mem (q : Triple n) : q∈ts ↔ Tight μ W β q := by
    have h : q∈(List.finRange n).flatMap (fun i => (dirsPair n).map (i,·)) :=
      List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨q.2,pairs_mem _,rfl⟩⟩
    simp only [ts,List.mem_filter,decide_eq_true_eq]; exact ⟨And.right,fun a => ⟨h,a⟩⟩
  let D := fun k : Fin l.length => l.get k
  have ok k : fsum (D k).1=0 ∧ BoxDirection W A (D k).2 := by
    have h : D k∈l := List.get_mem ..; exact of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨w,hs,eq⟩ := conicDual ts (fun q k => slots q (degSlope μ (D k).1 W (D k).2))
    (fun k => rhoSlope μ (D k).1 W (D k).2/2) (by
      intro x nn caps
      have zero : fsum (blendV x D)=0 := by
        rw [← mean_one,blendPay]
        simp only [mean_one,fun k => (ok k).1,Semiring.mul_zero,fsum_const]
      have box : BoxDirection W A (blendH x D) := by
        refine ⟨fun i j => fsum_congr (fun k => congrArg (x k*·) ((ok k).2.symm i j)),
          fun i j a => fsum_nonneg (fun k => OrderedRing.mul_nonneg (nn k) ((ok k).2.lower i j a)),
          fun i j a => ?_,fun i j a => ?_⟩
        · have h := fsum_mono (g := fun _ : Fin l.length => (0:R)) (fun k => by
            simpa only [Semiring.mul_zero] using
              OrderedRing.mul_le_mul_of_nonneg_left ((ok k).2.upper i j a) (nn k))
          unfold blendH; simpa only [fsum_const,Semiring.mul_zero] using h
        · unfold blendH; simp only [fun k => (ok k).2.frozen i j a,Semiring.mul_zero,fsum_const]
      have h := joint_stationarity best hp zero s box (fun q hq => by
        rw [blendCap]; exact caps q ((mem q).mpr hq))
      rw [← blendCost]; grind only)
  refine ⟨w,fun z hz => ⟨(hs z hz).1,(mem _).mp (hs z hz).2⟩,?_⟩
  intro v hv zero box
  obtain ⟨k,hk⟩ := index_of_mem (l := l) (a := v) (by simp [l,hv,zero,box])
  have e : D k=v := hk
  simpa only [e] using eq k

private theorem zeroMean (μ : Mass n) : mean μ (fun _ => 0)=0 := by
  unfold mean; simp only [Semiring.mul_zero,fsum_const]
private theorem zeroLeft (f : Mass n) : mean (fun _ => 0) f=0 := by
  unfold mean; simp only [Semiring.zero_mul,fsum_const,Semiring.mul_zero]

private theorem paidRow (μ p : Mass n) (W : Kernel n R) (i : Fin n) :
    mean μ (fun j => p j*W i j)=degree μ W i-rowCost μ W p i := by
  unfold degree rowCost mean
  rw [← fsum_sub]; exact fsum_congr fun _ => by grind only

private theorem transferResidual {μ : Mass n} {W : Kernel n R} (sym : Symmetric W)
    (p : Mass n) (i j : Fin n) :
    let v := transfer i j
    let H : Kernel n R := fun _ _ => 0
    rhoSlope μ v W H/2 - mean μ (fun k => p k*degSlope μ v W H k) =
      rowCost μ W p i-rowCost μ W p j := by
  dsimp only
  have d0 (k : Fin n) : degree μ (fun _ _ => 0) k=0 := zeroMean μ
  have cost : rhoSlope μ (transfer i j) W (fun _ _ => 0) = 2*(degree μ W i-degree μ W j) := by
    unfold rhoSlope density; rw [transfer_eval,funext d0,zeroMean]; grind only
  have dp k : p k*degSlope μ (transfer i j) W (fun _ _ => 0) k =
      1*(p k*W i k)+(-1)*(p k*W j k) := by
    unfold degSlope; rw [d0,show degree (transfer i j) W k=W k i-W k j from transfer_eval i j (W k),
      sym k i,sym k j]; grind only
  rw [cost,funext dp,linR,paidRow,paidRow]; grind only

private theorem weightedDelta (μ p : Mass n) (i : Fin n) : mean μ (fun k => delta i k*p k)=μ i*p i := by
  unfold mean
  rw [fsum_congr (g := fun k => delta i k*(μ k*p k)) (fun _ => by grind only)]
  exact fsum_indicator_mul i _

private theorem spikePaid (μ p : Mass n) (i j : Fin n) :
    mean μ (fun k => p k*degree μ (spike i j) k) = μ i*μ j*(p i+p j) := by
  have de (k : Fin n) : mean μ (delta k)=μ k := by
    simpa only [Semiring.mul_one] using weightedDelta μ (fun _ => 1) k
  have point k : p k*degree μ (spike i j) k =
      μ j*(delta i k*p k)+μ i*(delta j k*p k) := by
    unfold degree spike; rw [linR,de,de]; grind only
  rw [funext point,linR,weightedDelta,weightedDelta]; grind only

private theorem spikeResidual (μ p : Mass n) (W : Kernel n R) (i j : Fin n) (a : R) :
    let H := fun k l => a*spike i j k l
    rhoSlope μ (fun _ => 0) W H/2 - mean μ (fun k => p k*degSlope μ (fun _ => 0) W H k) =
      a*(μ i*μ j)*(1-p i-p j) := by
  dsimp only
  have d0 (k : Fin n) : degree (fun _ => 0) W k=0 := zeroLeft _
  have den := spikePaid μ (fun _ => 1) i j
  simp only [Semiring.one_mul] at den
  have cost := (scale_kernel μ (spike i j) a).2
  change density μ (spike i j)=_ at den
  have point k : p k*degSlope μ (fun _ => 0) W (fun k l => a*spike i j k l) k =
      a*(p k*degree μ (spike i j) k)+0*(p k*degree μ (spike i j) k) := by
    unfold degSlope; rw [d0,scaled_degree]; grind only
  unfold rhoSlope; rw [zeroLeft,cost,den,funext point,linR,spikePaid]; grind only

private theorem spikeBox {μ : Mass n} {W : Kernel n R} {A : Mask n} {β : R}
    (sym : Symmetric W) (s : Compatible μ W β A) (i j : Fin n) (a : R)
    (allow : Allowed W A i j) (lo : W i j=0 → 0≤a) (hi : W i j=1 → a≤0) :
    BoxDirection W A (fun k l => a*spike i j k l) := by
  let hit := fun k l => (k=i ∧ l=j) ∨ (k=j ∧ l=i)
  have off k l (h : ¬hit k l) : spike i j k l=0 := by
    unfold hit at h; unfold spike delta; split <;> split <;> split <;> split <;> grind only
  have nn (k l) : 0≤spike i j k l := by
    have d (v u : Fin n) : 0≤delta v u := by unfold delta; split <;> grind only
    have := OrderedRing.mul_nonneg (d i k) (d j l)
    have := OrderedRing.mul_nonneg (d j k) (d i l); unfold spike; grind only
  have w k l (h : hit k l) : W k l=W i j := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact sym _ _
  refine ⟨fun k l => by unfold spike; grind only,fun k l e => ?_,fun k l e => ?_,fun k l e => ?_⟩
  · by_cases h : hit k l
    · exact OrderedRing.mul_nonneg (lo ((w _ _ h).symm.trans (s.zeros _ _ e))) (nn _ _)
    · rw [off _ _ h,Semiring.mul_zero]; exact Std.le_refl _
  · by_cases h : hit k l
    · simpa only [Semiring.zero_mul] using OrderedRing.mul_le_mul_of_nonneg_right
        (hi ((w _ _ h).symm.trans e)) (nn _ _)
    · rw [off _ _ h,Semiring.mul_zero]; exact Std.le_refl _
  · rw [off,Semiring.mul_zero]; rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact e allow
    · exact e (allow.elim (fun p => .inl (sym _ _ ▸ p)) (fun m => .inr (s.symm _ _ m)))

private theorem rawMarks {μ : Mass n} {W : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) (s : Compatible μ W β A) :
    ∃ w : List (R × Triple n), (∀ z ∈ w, 0≤z.1 ∧ Tight μ W β z.2) ∧
      PairSigns W A (price μ w) ∧ ∀ i j, rowCost μ W (price μ w) i=rowCost μ W (price μ w) j := by
  obtain ⟨w,hs,eq⟩ := genDual best hp s
  let p := price μ w
  have residual (v : Mass n) (H : Kernel n R) (mem : (v,H)∈generators n) (z : fsum v=0)
      (b : BoxDirection W A H) :
      rhoSlope μ v W H/2-mean μ (fun k => p k*degSlope μ v W H k) ≤ 0 := by
    have h := eq (v,H) mem z b
    change rhoSlope μ v W H/2 ≤ atoms w _ at h
    rw [← marginal_test μ hp] at h; unfold p; grind only
  have edge (i j : Fin n) (a : R) (sign : a=1 ∨ a= -1) (allow : Allowed W A i j)
      (lo : W i j=0 → 0≤a) (hi : W i j=1 → a≤0) : a*(μ i*μ j)*(1-p i-p j) ≤ 0 := by
    rw [← spikeResidual μ p W i j a]
    apply residual _ _ _ (by rw [fsum_const,Semiring.mul_zero]) (spikeBox best.1.2.1 s i j a allow lo hi)
    rcases sign with rfl | rfl
    · simp only [Semiring.one_mul,generators,List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨(i,j),pairs_mem _,rfl⟩))
    · have eqn : (fun k l => (-1:R)*spike i j k l)=(fun k l => -spike i j k l) :=
        funext fun _ => funext fun _ => by grind only
      rw [eqn]; exact List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),pairs_mem _,rfl⟩)
  have transferLe (i j : Fin n) : rowCost μ W p i ≤ rowCost μ W p j := by
    have h := residual (transfer i j) (fun _ _ => 0)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(i,j),pairs_mem _,rfl⟩)))
      (transfer_zero i j) ⟨fun _ _ => rfl,fun _ _ _ => Std.le_refl _,fun _ _ _ => Std.le_refl _,
        fun _ _ _ => rfl⟩
    rw [transferResidual best.1.2.1 p] at h; grind only
  refine ⟨w,hs,⟨?_,?_⟩,fun i j => Std.le_antisymm (transferLe i j) (transferLe j i)⟩
  · intro i j pos; change p i+p j ≤ 1
    have h := edge i j (-1) (.inr rfl) (.inl pos)
      (fun z => ((Std.ne_of_lt pos) z.symm).elim) (fun _ => by grind only)
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_pos (OrderedRing.mul_pos (hp i) (hp j)) (show 0<p i+p j-1 by grind only)
    grind only
  · intro i j av nf; change 1 ≤ p i+p j
    have h := edge i j 1 (.inl rfl) av (fun _ => by grind only) (fun e => ((Std.ne_of_lt nf) e).elim)
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_pos (OrderedRing.mul_pos (hp i) (hp j)) (show 0<1-p i-p j by grind only)
    grind only

private theorem cyclicSupport {μ : Mass n} {W : Kernel n R} {β : R} (w : List (R × Triple n))
    (hs : ∀ z ∈ w, 0≤z.1 ∧ Tight μ W β z.2) : ∀ z ∈ cyclic w, 0≤z.1 ∧ Tight μ W β z.2 := by
  have rot (t) (h : Tight μ W β t) : Tight μ W β (rotate t) := by
    refine ⟨⟨h.1.2.1,h.1.2.2,h.1.1⟩,?_⟩; have e := h.2; unfold slots rotate at *; grind only
  induction w with
  | nil => simp [cyclic]
  | cons z w ih =>
    obtain ⟨b,t⟩ := z
    have h := hs (b,t) (by simp)
    have nn : 0≤b/3 := by have hb : 0≤b := h.1; grind only
    intro v hv; simp only [cyclic,List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · exact ⟨nn,h.2⟩
    · exact ⟨nn,rot _ h.2⟩
    · exact ⟨nn,rot _ (rot _ h.2)⟩
    · exact ih (fun z hz => hs z (by simp [hz])) _ hv

/-- Every compatible face has one and the same cyclic measure for its edge
signs, masked star laws, mass balance, and **all** its mass equations. -/
theorem joint_kkt_on_face {μ : Mass n} {W : Kernel n R} {β : R} {A : Mask n}
    (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) (s : Compatible μ W β A) :
    ∃ w, FaceKKT μ best.1.1.2 W β A w ∧
      ∀ i, rowCost μ W (price μ w) i=density μ W-β*totalMarkedMass w := by
  obtain ⟨u,su,pu,rows⟩ := rawMarks best hp s
  let w := cyclic u
  have sw := cyclicSupport u su
  have pp : price μ w=price μ u := funext (cyclic_price μ u)
  have sg : PairSigns W A (price μ w) := pp ▸ pu
  have bal := mean_price μ hp w
  refine ⟨w,⟨sw,table_support μ W β w sw,cyclic_weight u,fun i =>
      ⟨price_nonnegative μ hp w (fun z hz => (sw z hz).1) i,cyclic_first_price μ u i⟩,
      sg,(table_test w _).symm,bal,paid_degree μ hp W β w (fun z hz => (sw z hz).2),?_⟩,?_⟩
  · intro i
    have inputs : FaceStarInputs μ best.1.1.2 W A w i :=
      ⟨marginal_test μ hp w,best.1.2.2.1 i,sg.occupied i,sg.nonfull i,bal⟩
    exact ⟨inputs,face_star_filling inputs⟩
  · intro i
    have avg := average_row_cost μ hp W best.1.2.1 β w (fun z hz => (sw z hz).2)
    have eq : rowCost μ W (price μ w)=(fun _ => rowCost μ W (price μ w) i) := by
      rw [pp]; exact funext fun j => rows j i
    rwa [eq,mean_const μ best.1.1.2] at avg

theorem joint_kkt {μ : Mass n} {W : Kernel n R} {β : R}
    (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i) :
    ∃ w, FaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w ∧
      ∀ i, rowCost μ W (price μ w) i=density μ W-β*totalMarkedMass w :=
  joint_kkt_on_face best hp (admissible_compatible μ W β)

theorem attained_joint_kkt (hn : 0<n) (β : R) :
    ∃ (Y : Step n) (best : JointMax β Y) (w : List (R × Triple n)), (∀ i, 0<Y.1 i) ∧
      FaceKKT Y.1 best.1.1.2 Y.2 β (AdmissibleZero Y.1 Y.2 β) w ∧
      ∀ i, rowCost Y.1 Y.2 (price Y.1 w) i=density Y.1 Y.2-β*totalMarkedMass w := by
  obtain ⟨X,hx⟩ := exists_global_maximizer hn β
  obtain ⟨Y,hy,hp,_⟩ := positive_representative hx
  obtain ⟨w,kw,rows⟩ := joint_kkt (μ := Y.1) (W := Y.2) hy hp
  exact ⟨Y,hy,w,hp,kw,rows⟩

theorem finite_graph_to_joint_kkt (hn : 0<n) (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    {β : R} (he : 4*FiniteGraphToStepGraphon.edgeCount G>n^2) (cap : FiniteGraphToStepGraphon.FiniteCap G β) :
    ∃ (Y : Step n) (best : JointMax β Y) (w : List (R × Triple n)), (∀ i, 0<Y.1 i) ∧
      density (FiniteGraphToStepGraphon.uniform n) (FiniteGraphToStepGraphon.W G)≤density Y.1 Y.2 ∧
      1/2<density Y.1 Y.2 ∧ FaceKKT Y.1 best.1.1.2 Y.2 β (AdmissibleZero Y.1 Y.2 β) w ∧
      ∀ i, rowCost Y.1 Y.2 (price Y.1 w) i=density Y.1 Y.2-β*totalMarkedMass w := by
  obtain ⟨seed,high,_⟩ := finite_graph_to_joint_maximizer hn G he cap
  obtain ⟨Y,best,w,hp,kw,r⟩ := attained_joint_kkt hn β
  have le := best.2 _ seed
  exact ⟨Y,best,w,hp,le,Std.lt_of_lt_of_le high le,kw,r⟩

private theorem sumList (f : Mass n) :
    fsum f=(List.finRange n).foldr (fun i r => f i+r) 0 := by
  unfold fsum; generalize List.finRange n=l
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (fun r => f i+r) ih

private theorem sumIndex {I : Type} (l : List I) (f : I → R) :
    fsum (fun k : Fin l.length => f (l.get k))=l.foldr (fun i r => f i+r) 0 := by
  have ids : (List.finRange l.length).map l.get=l := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂; simp
  rw [sumList,← List.foldr_map (f := l.get) (g := fun i r => f i+r),ids]

private def support (μ : Mass n) := (List.finRange n).filter (fun i => decide (0<μ i))

private theorem memSupport (μ : Mass n) (i : Fin n) : i∈support μ ↔ 0<μ i := by
  simp [support]

private theorem restrictSum (μ f : Mass n) (z : ∀ i, ¬0<μ i → f i=0) :
    fsum f = fsum (fun k : Fin (support μ).length => f ((support μ).get k)) := by
  rw [sumList,sumIndex]; unfold support; generalize List.finRange n=l
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : 0<μ i
    · simp only [List.filter_cons,decide_eq_true h,ite_true,List.foldr_cons,ih]
    · simp [h,z i h,ih,AddCommMonoid.zero_add]

/-- For an arbitrary boundary maximizer, the induced graph on its *original*
positive cells is itself joint-global. A competitor there extends to `n` cells
by assigning zero mass outside the support and copying rows from a support cell. -/
theorem restrict_maximizer {μ : Mass n} {W : Kernel n R} {β : R} (best : JointMax β (μ,W)) :
    ∃ (m : Nat) (e : Fin m → Fin n), (∀ a b, e a=e b → a=b) ∧
      (∀ i, 0<μ i ↔ ∃ k, e k=i) ∧ (∀ k, 0<μ (e k)) ∧
      JointMax β (fun k => μ (e k),fun k l => W (e k) (e l)) ∧
      density (fun k => μ (e k)) (fun k l => W (e k) (e l))=density μ W := by
  let l := support μ
  let e := l.get
  have em (i) : e i ∈ l := List.get_mem ..
  have nd : l.Nodup := (List.filter_sublist ..).nodup (List.nodup_finRange n)
  have inj (i j) (h : e i=e j) : i=j := by
    have neq (a b : Fin l.length) (lt : a.val<b.val) : e a≠e b :=
      (List.pairwise_iff_getElem.mp nd) a.val b.val a.isLt b.isLt lt
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact (neq i j lt h).elim
    · exact eq
    · exact (neq j i gt h.symm).elim
  have sur (i) : 0<μ i ↔ ∃ k, e k=i :=
    ⟨fun p => index_of_mem ((memSupport μ i).mpr p),fun ⟨k,eq⟩ => eq ▸ (memSupport μ _).mp (em k)⟩
  obtain ⟨a,ha⟩ := (fsum_pos_iff best.1.1.1).mp
    (show 0<fsum μ by rw [show fsum μ=1 from best.1.1.2]; exact OrderedRing.zero_lt_one)
  let root := ((sur a).mp ha).choose
  let p := fun i => if h : i∈l then (index_of_mem h).choose else root
  have pe (i) : p (e i)=i := by
    unfold p; rw [dite_eq_left (em i)]; exact inj _ _ (index_of_mem (em i)).choose_spec
  let ν := fun k => μ (e k)
  let V := fun i j => W (e i) (e j)
  have hp k : 0<ν k := (memSupport μ _).mp (em k)
  have rm (f : Mass n) : mean μ f=mean ν (fun k => f (e k)) :=
    restrictSum μ _ (fun i h => by have nn : 0≤μ i := best.1.1.1 i
                                   rw [show μ i=0 by grind only,Semiring.zero_mul])
  have dv k : degree ν V k=degree μ W (e k) := (rm (W (e k))).symm
  have rho : density ν V=density μ W := by unfold density; rw [funext dv]; exact (rm _).symm
  refine ⟨l.length,e,inj,sur,hp,⟨⟨⟨fun k => Std.le_of_lt (hp k),?_⟩,
    fun i j => best.1.2.1 (e i) (e j),fun i j => best.1.2.2.1 (e i) (e j),?_⟩,?_⟩,rho⟩
  · have h := rm (fun _ => 1); rw [mean_one,mean_one] at h; exact h.symm.trans best.1.1.2
  · rintro ⟨i,j,k⟩ o; change degree ν V i+degree ν V j+degree ν V k ≤ β
    rw [dv,dv,dv]; exact best.1.2.2.2 (e i,e j,e k) o
  · intro Y hy
    let m : Mass n := fun i => if i∈l then Y.1 (p i) else 0
    let U : Kernel n R := fun i j => Y.2 (p i) (p j)
    have push (f : Mass l.length) : mean m (fun i => f (p i))=mean Y.1 f := by
      unfold mean
      rw [restrictSum μ _ (fun i h => by
        have miss : i∉l := fun hit => h ((memSupport μ _).mp hit)
        simp only [m,miss,ite_false,Semiring.zero_mul])]
      exact fsum_congr fun k => by simp only [m,show (support μ).get k=e k from rfl,em k,ite_true,pe]
    have du i : degree m U i=degree Y.1 Y.2 (p i) := push (Y.2 (p i))
    have ext : FeasibleSimplexStep n β (m,U) := by
      refine ⟨⟨fun i => ?_,?_⟩,fun i j => hy.2.1 _ _,fun i j => hy.2.2.1 _ _,?_⟩
      · change 0 ≤ m i; unfold m; split
        · exact hy.1.1 _
        · exact Std.le_refl _
      · have o := push (fun _ => 1); rw [mean_one,mean_one] at o; exact o.trans hy.1.2
      · rintro ⟨i,j,k⟩ occ; change degree m U i+degree m U j+degree m U k ≤ β
        rw [du,du,du]; exact hy.2.2.2 (p i,p j,p k) occ
    have den : density m U=density Y.1 Y.2 := by unfold density; rw [funext du]; exact push _
    change density Y.1 Y.2 ≤ density ν V
    rw [rho,← den]; exact best.2 _ ext

theorem kkt_on_positive_support {μ : Mass n} {W : Kernel n R} {β : R} (best : JointMax β (μ,W)) :
    ∃ (m : Nat) (e : Fin m → Fin n), (∀ a b, e a=e b → a=b) ∧ (∀ i, 0<μ i ↔ ∃ k, e k=i) ∧
      let ν := fun k => μ (e k)
      let V := fun k l => W (e k) (e l)
      ∃ (h : JointMax β (ν,V)) (w : List (R × Triple m)), (∀ k, 0<ν k) ∧
        FaceKKT ν h.1.1.2 V β (AdmissibleZero ν V β) w ∧
        ∀ k, rowCost ν V (price ν w) k=density μ W-β*totalMarkedMass w := by
  obtain ⟨m,e,inj,sur,hp,h,rho⟩ := restrict_maximizer best
  obtain ⟨w,kw,r⟩ := joint_kkt h hp
  exact ⟨m,e,inj,sur,h,w,hp,kw,fun k => (r k).trans (congrArg (· - β*totalMarkedMass w) rho)⟩

private theorem splitSum (f : Mass (n+1)) : fsum f=f 0+fsum (fun i => f i.succ) := by
  rw [sumList,sumList,List.finRange_succ,List.foldr_cons,List.foldr_map]

/-- Add an actual isolated cell of mass `1-a` (index zero). -/
theorem add_isolate {μ : Mass n} {W : Kernel n R} {β : R} (hx : FeasibleSimplexStep n β (μ,W))
    {a : R} (lo : 0≤a) (hi : a≤1) :
    let ν : Mass (n+1) := Fin.cases (1-a) (fun i => a*μ i)
    let V : Kernel (n+1) R := Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (W i))
    FeasibleSimplexStep (n+1) (a*β) (ν,V) ∧ degree ν V 0=0 ∧
      (∀ i, degree ν V i.succ=a*degree μ W i) ∧ density ν V=a*a*density μ W := by
  dsimp only
  let ν : Mass (n+1) := Fin.cases (1-a) (fun i => a*μ i)
  let V : Kernel (n+1) R := Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (W i))
  have d0 : degree ν V 0=0 := zeroMean ν
  have de (i : Fin n) : degree ν V i.succ=a*degree μ W i := by
    unfold degree mean; rw [splitSum]
    change (1-a)*0+fsum (fun j => a*μ j*W i j)=_
    rw [fsum_congr (g := fun j => a*(μ j*W i j)) (fun _ => by grind only),fsum_scale]; grind only
  change FeasibleSimplexStep (n+1) (a*β) (ν,V) ∧ _
  refine ⟨⟨⟨Fin.cases (by change 0≤1-a; grind only)
    (fun i => OrderedRing.mul_nonneg lo (hx.1.1 i)),?_⟩,?_,?_,?_⟩,d0,de,?_⟩
  · change fsum ν=1; rw [splitSum]; change 1-a+fsum (fun i => a*μ i)=1
    rw [fsum_scale,show fsum μ=1 from hx.1.2]; grind only
  · intro i j
    refine Fin.cases (Fin.cases rfl (fun _ => rfl) j) (fun k => ?_) i
    exact Fin.cases rfl (fun l => hx.2.1 k l) j
  · intro i j
    have z : (0:R)≤0 ∧ (0:R)≤1 := ⟨Std.le_refl _,Std.le_of_lt OrderedRing.zero_lt_one⟩
    exact Fin.cases z (fun k => Fin.cases z (fun l => hx.2.2.1 k l) j) i
  · rintro ⟨i,j,k⟩
    refine Fin.cases (fun o => (Std.lt_irrefl o.1).elim) (fun u => ?_) i
    refine Fin.cases (fun o => (Std.lt_irrefl o.2.1).elim) (fun v => ?_) j
    refine Fin.cases (fun o => (Std.lt_irrefl o.2.2).elim) (fun t o => ?_) k
    have h := OrderedRing.mul_le_mul_of_nonneg_left (hx.2.2.2 (u,v,t) o) lo
    change a* (degree μ W u+degree μ W v+degree μ W t) ≤ a*β at h
    change degree ν V u.succ+degree ν V v.succ+degree ν V t.succ≤_; rw [de,de,de]; grind only
  · unfold density mean; rw [splitSum]
    change (1-a)*degree ν V 0+fsum (fun j => a*μ j*degree ν V j.succ)=_
    rw [d0,fsum_congr (g := fun j => (a*a)*(μ j*degree μ W j)) (fun j => by rw [de]; grind only),
      fsum_scale]; grind only

theorem scale_feasible {μ : Mass n} {W : Kernel n R} {β a : R} (f : FeasibleSimplexStep n β (μ,W))
    (lo : 0≤a) (hi : a≤1) :
    let V := fun i j => a*W i j
    FeasibleSimplexStep n (a*β) (μ,V) ∧ FeasibleSimplexStep n β (μ,V) := by
  let V := fun i j => a*W i j
  have sym : Symmetric V := fun i j => congrArg (a*·) (f.2.1 i j)
  have bd : Box V := fun i j =>
    ⟨OrderedRing.mul_nonneg lo (f.2.2.1 i j).1,Std.le_trans
      (by simpa only [Semiring.mul_one] using
        OrderedRing.mul_le_mul_of_nonneg_left (f.2.2.1 i j).2 lo) hi⟩
  have occ (t) (h : Occupied V t) : Occupied W t := by
    have edge i j (p : 0<V i j) : 0<W i j := by
      apply Std.not_le.mp; intro bad
      have u := OrderedRing.mul_le_mul_of_nonneg_left bad lo; unfold V at p; grind only
    exact ⟨edge _ _ h.1,edge _ _ h.2.1,edge _ _ h.2.2⟩
  have scale (t) : slots t (degree μ V)=a*slots t (degree μ W) := by
    simp only [slots,V,scaled_degree]; grind only
  refine ⟨⟨f.1,sym,bd,fun t h => ?_⟩,⟨f.1,sym,bd,fun t h => ?_⟩⟩
  · rw [scale]; exact OrderedRing.mul_le_mul_of_nonneg_left (f.2.2.2 t (occ t h)) lo
  · rw [scale]
    have nn (i) : 0≤degree μ W i := (mean_bounds f.1 (f.2.2.1 i)).1
    have q : 0≤slots t (degree μ W) := by
      unfold slots; have := nn t.1; have := nn t.2.1; have := nn t.2.2; grind only
    have le := OrderedRing.mul_le_mul_of_nonneg_right hi q
    rw [Semiring.one_mul] at le
    exact Std.le_trans le (f.2.2.2 t (occ t h))

theorem scale_to_half_not_max {μ : Mass n} {W : Kernel n R} {β : R} (f : FeasibleSimplexStep n β (μ,W))
    (high : 1/2<density μ W) :
    let a := (1/2)/density μ W
    let V := fun i j => a*W i j
    0<a ∧ a<1 ∧ FeasibleSimplexStep n β (μ,V) ∧ density μ V=1/2 ∧ ¬JointMax β (μ,V) := by
  let a := (1/2)/density μ W
  have pos : 0<density μ W := by grind only
  have ap : 0<a := by
    unfold a; rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr pos)
  have eq : a*density μ W=1/2 := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt pos))
  have lt : a<1 := by
    apply Std.not_le.mp; intro le
    have := OrderedRing.mul_le_mul_of_nonneg_right le (Std.le_of_lt pos); grind only
  have scaled := ((scale_kernel μ W a).2).trans eq
  refine ⟨ap,lt,(scale_feasible f (Std.le_of_lt ap) (Std.le_of_lt lt)).2,scaled,fun h => ?_⟩
  exact (Std.not_lt_of_ge (Std.le_trans (h.2 _ f) (Std.le_of_eq scaled))) high

theorem common_cost_half_iff {μ : Mass n} {W : Kernel n R} {w : List (R × Triple n)} {β : R}
    (i : Fin n) (eq : rowCost μ W (price μ w) i=density μ W-β*totalMarkedMass w) :
    rowCost μ W (price μ w) i=1/2-β*totalMarkedMass w ↔ density μ W=1/2 := by rw [eq]; grind only

namespace FourCellCheck
open StepGraphonMaximizationToKKT.FourCell
set_option maxHeartbeats 850000

def competitorMass (i : Fin 4) : R := if i.val<2 then 5/24 else 7/24
def competitorKernel (i j : Fin 4) : R :=
  if i.val<2 then (if j.val<2 then 0 else 1) else if j.val<2 then 1 else 1/14
local notation "mass'" => competitorMass
local notation "W'" => competitorKernel
private def deg' (i : Fin 4) : R := if i.val<2 then 7/12 else 11/24

private theorem row' (f : Mass 4) : mean mass' f=(5*f 0+5*f 1+7*f 2+7*f 3)/24 := by
  change (5/24:R)*f 0+(5/24*f 1+(7/24*f 2+(7/24*f 3+0)))=_
  grind only
private theorem de' i : degree mass' W' i=deg' i := by
  unfold degree; rw [row']; by_cases p : i.val<2 <;> simp +decide [competitorKernel,deg',p] <;> grind only

private theorem pos' (i) : 0<mass' i := by unfold competitorMass; split <;> grind only
private theorem cap' : Capped mass' W' (3/2) := by
  rintro ⟨i,j,k⟩ o
  change 0<W' i j ∧ 0<W' j k ∧ 0<W' k i at o
  change degree mass' W' i+degree mass' W' j+degree mass' W' k ≤ 3/2
  rw [de',de',de']
  by_cases a : i.val<2 <;> by_cases b : j.val<2 <;> by_cases c : k.val<2 <;>
    simp only [competitorKernel,deg',a,b,c,ite_true,ite_false] at o ⊢ <;> grind only
private theorem feas' : FeasibleSimplexStep 4 (3/2) (mass',W') := by
  refine ⟨⟨fun i => Std.le_of_lt (pos' i),?_⟩,fun i j => ?_,fun i j => ?_,cap'⟩
  · change (5/24:R)+(5/24+(7/24+(7/24+0)))=1; grind only
  · change W' i j=W' j i; by_cases a : i.val<2 <;> by_cases b : j.val<2 <;> simp [competitorKernel,a,b]
  · change 0≤W' i j ∧ W' i j≤1
    by_cases a : i.val<2 <;> by_cases b : j.val<2 <;> simp [competitorKernel,a,b] <;> grind only
private theorem den' : density mass' W'=49/96 := by
  unfold density; rw [funext de',row']; simp +decide [deg']; grind only

/-- A positive-mass `4 × 4` competitor, not just a limiting construction. -/
theorem better_competitor : (∀ i, 0<mass' i) ∧ FeasibleSimplexStep 4 (3/2) (mass',W') ∧
    density mass' W'=49/96 ∧ ¬JointMax (3/2) (mass,kernel) := by
  refine ⟨pos',feas',den',fun best => ?_⟩
  have le := best.2 (competitorMass,competitorKernel) feas'
  change density mass' W' ≤ density mass kernel at le
  rw [den',FourControl.control.2.1] at le; grind only

theorem stationary_rows : ∃ w, FaceKKT mass probability.2 kernel (3/2)
    (AdmissibleZero mass kernel (3/2)) w ∧ (∀ i, price mass w i=1/2) ∧ totalMarkedMass w=1/6 ∧
    (∀ i, rowCost mass kernel (price mass w) i=1/4) ∧
      ∀ i, rowCost mass kernel (price mass w) i=density mass kernel-(3/2)*totalMarkedMass w := by
  obtain ⟨_,den,w,kkt,pr,mw,_⟩ := FourControl.control
  have de (i : Fin 4) : degree mass kernel i=1/2 := by
    change (1/4:R)*kernel i 0+(1/4*kernel i 1+(1/4*kernel i 2+(1/4*kernel i 3+0)))=1/2
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl | rfl | rfl | rfl <;>
      simp +decide [kernel] <;> grind only
  have row i : rowCost mass kernel (price mass w) i=1/4 := by
    have f : (fun j => kernel i j*(1-price mass w j))=
        (fun j => (1/2:R)*kernel i j+0*kernel i j) := funext fun j => by rw [pr]; grind only
    unfold rowCost; rw [f,linR]; change 1/2*degree mass kernel i+0*degree mass kernel i=1/4
    rw [de]; grind only
  exact ⟨w,kkt,pr,mw,row,fun i => by rw [row,den,mw]; grind only⟩

/-- Failure of global optimality does not invalidate this first-order control:
even mixed mass/edge directions with nonpositive tight-cap slopes cannot
increase density to first order at the displayed FourCell. -/
theorem joint_first_order (v : Mass 4) (H : Kernel 4 R) (z : fsum v=0)
    (caps : ∀ q, Tight mass kernel (3/2) q → slots q (degSlope mass v kernel H) ≤ 0) :
    rhoSlope mass v kernel H≤0 := by
  obtain ⟨w,k,pr,_,rows,_⟩ := stationary_rows
  have dz (i) : degree mass kernel i=1/2 := by
    have paid := paidRow mass (price mass w) kernel i
    have lin := linR mass (kernel i) (kernel i) (1/2) 0
    simp only [Semiring.zero_mul,AddCommMonoid.add_zero] at lin
    rw [funext pr,lin] at paid
    change 1/2*degree mass kernel i=degree mass kernel i-rowCost mass kernel (fun _ => 1/2) i at paid
    have r := rows i; rw [funext pr] at r; rw [r] at paid; grind only
  have mv : mean v (degree mass kernel)=0 := by
    rw [funext dz]; unfold mean
    rw [fsum_congr (g := fun i => (1/2:R)*v i) (fun _ => by grind only),fsum_scale,z]; grind only
  have zeroAtoms (l : List (R × Triple 4)) : atoms l (fun _ => 0)=0 := by
    induction l with
    | nil => rfl
    | cons h t ih => change h.1*0+atoms t (fun _ => 0)=0; rw [ih]; grind only
  have le := atoms_le w (f := fun q => slots q (degSlope mass v kernel H)) (g := fun _ => 0)
    (fun z hz => ⟨(k.support z hz).1,caps _ (k.support z hz).2⟩)
  rw [zeroAtoms,← marginal_test mass probability.1,funext pr] at le
  have form : (fun i => 1/2*degSlope mass v kernel H i) =
      (fun i => (1/2:R)*degree v kernel i+(1/2:R)*degree mass H i) :=
    funext fun _ => by unfold degSlope; grind only
  rw [form,linR,swap mass v kernel FourCell.global_maximum.1.1,mv] at le
  change 1/2*0+1/2*density mass H≤0 at le
  unfold rhoSlope; rw [mv]; grind only

end FourCellCheck

namespace K3Check
set_option maxHeartbeats 950000

private theorem sum3 (f : Mass 3) : fsum f=f 0+f 1+f 2 := by
  change f 0+(f 1+(f 2+0))=_; grind only

private theorem third {a c : Fin 3} (ne : a≠c) :
    ∃ b, ∀ f : Mass 3, fsum f=f a+f b+f c := by
  have cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases a with rfl | rfl | rfl <;> rcases cases c with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact ⟨2,fun f => by rw [sum3]; grind only⟩
  · exact ⟨1,sum3⟩
  · exact ⟨2,fun f => by rw [sum3]; grind only⟩
  · exact (ne rfl).elim
  · exact ⟨0,fun f => by rw [sum3]; grind only⟩
  · exact ⟨1,fun f => by rw [sum3]; grind only⟩
  · exact ⟨0,fun f => by rw [sum3]; grind only⟩
  · exact (ne rfl).elim

private theorem missingBound {μ : Mass n} {W : Kernel n R} {β : R} (f : FeasibleSimplexStep n β (μ,W))
    (i j : Fin n) (z : W i j=0) : degree μ W i ≤ 1-μ j := by
  have bound (k) : 0≤W i k+delta j k ∧ W i k+delta j k≤1 := by
    by_cases h : j=k
    · subst k; rw [z]; simp only [delta,ite_true]; grind only
    · simp only [delta,h,ite_false,AddCommMonoid.add_zero]; exact f.2.2.1 i k
  have le := (mean_bounds f.1 bound).2
  have lin := linR μ (W i) (delta j) 1 1
  simp only [Semiring.one_mul] at lin
  have eval : mean μ (delta j)=μ j := by
    simpa only [Semiring.mul_one] using weightedDelta μ (fun _ => 1) j
  rw [lin,eval] at le; change mean μ (W i) ≤ 1-μ j; grind only

private theorem highAndLow {a b c A B C : R} (ab : 0≤a) (bp : 0≤b) (sum : a+b+c=1)
    (ac : a≤c) (atop : a≤1/3) (bl : B≤2/3) (cl : C≤2/3) (tri : A+B+C≤2) (rep : A+2*C≤2) :
    a*A+b*B+c*C≤2/3 := by
  by_cases le : a≤b
  · have := OrderedRing.mul_nonneg ab (show 0≤2-A-B-C by grind only)
    have := OrderedRing.mul_nonneg (show 0≤b-a by grind only) (show 0≤2/3-B by grind only)
    have := OrderedRing.mul_nonneg (show 0≤c-a by grind only) (show 0≤2/3-C by grind only)
    grind only
  · have := OrderedRing.mul_nonneg bp (show 0≤2-A-B-C by grind only)
    have := OrderedRing.mul_nonneg (show 0≤a-b by grind only) (show 0≤2-A-2*C by grind only)
    have := OrderedRing.mul_nonneg (show 0≤c-2*a+b by grind only) (show 0≤2/3-C by grind only)
    grind only

/-- Every three-cell competitor, including loops, uneven masses and empty cells.
If all degrees obey `dᵢ ≤ 1-μᵢ`, use the sum of three squares. Otherwise a
large looped cell and a high-degree loopless cell give the decisive caps. -/
theorem ceiling {μ : Mass 3} {W : Kernel 3 R} (f : FeasibleSimplexStep 3 2 (μ,W)) :
    density μ W≤2/3 := by
  let d := degree μ W
  have box (i j) : 0≤W i j ∧ W i j≤1 := f.2.2.1 i j
  have ms (i) : 0≤μ i := f.1.1 i
  have loop (i) (p : 0<W i i) : d i≤2/3 := by
    have h := f.2.2.2 (i,i,i) ⟨p,p,p⟩; change d i+d i+d i≤2 at h; grind only
  have rev {i j} (p : 0<W i j) : 0<W j i := (show W i j=W j i from f.2.1 i j) ▸ p
  have cap (i j k) (p : 0<W i j) (q : 0<W j k) (r : 0<W k i) : d i+d j+d k≤2 :=
    f.2.2.2 (i,j,k) ⟨p,q,r⟩
  have zloop {i} (high : 2/3<d i) : W i i=0 :=
    Std.le_antisymm (Std.not_lt.mp (fun h => (Std.not_lt_of_ge (loop _ h)) high)) (box _ _).1
  by_cases all : ∀ i, d i≤1-μ i
  · have le := fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (all i) (ms i)
    rw [sum3] at le
    have norm := (sum3 μ).symm.trans f.1.2
    have s₀ : 0≤(μ 0-1/3)^2 := OrderedRing.sq_nonneg
    have s₁ : 0≤(μ 1-1/3)^2 := OrderedRing.sq_nonneg
    have s₂ : 0≤(μ 2-1/3)^2 := OrderedRing.sq_nonneg
    change fsum (fun i => μ i*d i) ≤ 2/3
    rw [sum3]; rw [sum3] at le; grind only
  obtain ⟨c,ex⟩ := Classical.not_forall.mp all
  have cp : 0<W c c := by
    apply Std.not_le.mp; intro no
    exact ex (missingBound f c c (Std.le_antisymm no (box c c).1))
  have cl := loop _ cp
  have big : 1/3<μ c := by grind only
  by_cases low : ∀ i, d i≤2/3
  · have h := fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (low i) (ms i)
    change density μ W ≤ mean μ (fun _ => 2/3) at h
    rwa [mean_const μ f.1.2] at h
  obtain ⟨a,ah⟩ := Classical.not_forall.mp low
  have high := Std.not_le.mp ah
  have za := zloop high
  have small : μ a<1/3 := by have b : d a≤1-μ a := missingBound f a a za; grind only
  obtain ⟨b,ord⟩ := third (show a≠c from fun e => ah (e ▸ cl))
  have one : μ a+μ b+μ c=1 := (ord μ).symm.trans f.1.2
  have row i : d i=μ a*W i a+μ b*W i b+μ c*W i c := ord _
  change mean μ d≤2/3
  rw [show mean μ d=μ a*d a+μ b*d b+μ c*d c from ord _]
  by_cases huge : 2/3≤μ c
  · have each i : d i≤2-2*d c := by
      by_cases p : 0<W i c
      · have := cap i c c p cp (rev p); grind only
      · have z := Std.le_antisymm (Std.not_lt.mp p) (box i c).1
        have h : d i≤1-μ c := missingBound f i c z; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left (each a) (ms a)
    have := OrderedRing.mul_le_mul_of_nonneg_left (each b) (ms b)
    have := OrderedRing.mul_nonneg (show 0≤3*μ c-2 by grind only) (show 0≤2/3-d c by grind only)
    have aux : (μ a+μ b+μ c)*d c=d c := by rw [one,Semiring.one_mul]
    grind only
  have ar := row a; rw [za,Semiring.mul_zero,AddCommMonoid.zero_add] at ar
  have ab : 0<W a b := by
    apply Std.not_le.mp; intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left h (ms b)
    have := OrderedRing.mul_le_mul_of_nonneg_left (box a c).2 (ms c); grind only
  have ac : 0<W a c := by
    apply Std.not_le.mp; intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left h (ms c)
    have := OrderedRing.mul_le_mul_of_nonneg_left (box a b).2 (ms b)
    have := ms a; grind only
  have rep : d a+2*d c≤2 := by have := cap a c c ac cp (rev ac); grind only
  by_cases bc : 0<W b c
  · have tri := cap a b c ab bc (rev ac)
    by_cases bl : d b≤2/3
    · exact highAndLow (ms a) (ms b) one (by grind only) (Std.le_of_lt small) bl cl tri rep
    · have h : d b≤1-μ b := missingBound f b b (zloop (Std.not_le.mp bl))
      have := OrderedRing.mul_nonneg (show 0≤1/3-μ a by grind only) (show 0≤d a-2/3 by grind only)
      have := OrderedRing.mul_nonneg (show 0≤1/3-μ b by grind only) (show 0≤d b-2/3 by grind only)
      have := OrderedRing.mul_nonneg (show 0≤μ c-1/3 by grind only) (show 0≤2/3-d c by grind only)
      grind only
  · have bl : d b≤1-d a/2 := by
      by_cases bp : 0<W b b
      · have := cap a b b ab bp (rev ab); grind only
      · have br := row b
        rw [show W b b=0 from Std.le_antisymm (Std.not_lt.mp bp) (box b b).1,
          show W b c=0 from Std.le_antisymm (Std.not_lt.mp bc) (box b c).1] at br
        have := OrderedRing.mul_le_mul_of_nonneg_left (box b a).2 (ms a)
        have bound : d a≤1 := (mean_bounds f.1 (box a)).2; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left bl (ms b)
    have := OrderedRing.mul_le_mul_of_nonneg_left (show d c≤1-d a/2 by grind only) (ms c)
    have := OrderedRing.mul_nonneg (show 0≤1-3*μ a by grind only) (show 0≤d a-2/3 by grind only)
    have aux : (μ a+μ b+μ c)*d a=d a := by rw [one,Semiring.one_mul]
    grind only

theorem global_and_rows :
    let μ := FiniteGraphToStepGraphon.uniform 3
    let W := FiniteGraphToStepGraphon.W (FiniteGraphToStepGraphon.complete 3)
    ∃ (best : JointMax 2 (μ,W)) (w : List (R × Triple 3)),
      density μ W=2/3 ∧ FaceKKT μ best.1.1.2 W 2 (AdmissibleZero μ W 2) w ∧
      ∀ i, rowCost μ W (price μ w) i=2/3-2*totalMarkedMass w := by
  obtain ⟨_,feas,den,_⟩ := FiniteStepExactAllNBridge.K3_sanity
  let μ := FiniteGraphToStepGraphon.uniform 3
  let W := FiniteGraphToStepGraphon.W (FiniteGraphToStepGraphon.complete 3)
  have val : density μ W=2/3 := den
  have best : JointMax 2 (μ,W) :=
    ⟨⟨FiniteGraphToStepGraphon.uniform_probability (by decide),feas⟩,
      fun Y hy => val ▸ ceiling hy⟩
  obtain ⟨w,kw,r⟩ := joint_kkt best (FiniteStepExactAllNBridge.uniform_pos (by decide))
  exact ⟨best,w,val,kw,fun i => (r i).trans (congrArg (· - 2*totalMarkedMass w) val)⟩

/-- Independent exact normalization control for the loopless, full `K₃`. -/
theorem rational_prices_rows :
    let μ := Rational.μ3
    let W := Rational.triangle 1
    let w := Rational.threeMarks
    density μ W=2/3 ∧ totalMarkedMass w=1/6 ∧ ∀ i, degree μ W i=2/3 ∧
      price μ w i=1/2 ∧ rowCost μ W (price μ w) i=1/3 ∧
      rowCost μ W (price μ w) i=density μ W-2*totalMarkedMass w := by decide +kernel

end K3Check

set_option pp.fullNames true

end Erdos1033.SimplexMassMaximizerRowCost
