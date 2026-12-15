import Erdos1033.SimplexMassMaximizerRowCost
import Erdos1033.SupportIndexedMarkLawsAndMoments

/-! At the transition to density above one half we keep a low-degree vertex
of positive limiting mass, not the assertion that a disappearing edge is
occupied. This lets us take new multipliers on the actual limiting face. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.HalfDensityMaximizerBridge
open Lean.Grind Classical Real1033Compactness FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT SimplexMassMaximizerRowCost

local notation "R" => Real1033
variable {n : Nat}

def maxDensity (hn : 0 < n) (β : R) : R :=
  let X := (exists_global_maximizer hn β).choose
  density X.1 X.2

theorem joint_value (hn : 0 < n) {β : R} {X : Step n} (h : JointMax β X) :
    density X.1 X.2 = maxDensity hn β := by
  have z := (exists_global_maximizer hn β).choose_spec
  exact Std.le_antisymm (z.2 X h.1) (h.2 _ z.1)

theorem feasible_le_value (hn : 0 < n) {β : R} {X : Step n} (h : FeasibleSimplexStep n β X) :
    density X.1 X.2 ≤ maxDensity hn β := (exists_global_maximizer hn β).choose_spec.2 X h

private theorem enlarge {a b : R} {X : Step n} (ab : a ≤ b) (h : FeasibleSimplexStep n a X) :
    FeasibleSimplexStep n b X :=
  ⟨h.1,h.2.1,h.2.2.1,fun t o => Std.le_trans (h.2.2.2 t o) ab⟩

theorem maxDensity_mono (hn : 0 < n) {a b : R} (ab : a ≤ b) :
    maxDensity hn a ≤ maxDensity hn b :=
  feasible_le_value hn (enlarge ab (exists_global_maximizer hn a).choose_spec.1)

theorem maxDensity_scaling (hn : 0 < n) (β : R) {a : R} (lo : 0 ≤ a) (hi : a ≤ 1) :
    a * maxDensity hn β ≤ maxDensity hn (a*β) := by
  let X := (exists_global_maximizer hn β).choose
  have f : FeasibleSimplexStep n β (X.1,X.2) := (exists_global_maximizer hn β).choose_spec.1
  calc
    a * maxDensity hn β = density X.1 (fun i j => a*X.2 i j) := (scale_kernel X.1 X.2 a).2.symm
    _ ≤ _ := feasible_le_value hn (scale_feasible f lo hi).1

theorem maxDensity_ratio (hn : 0 < n) {a b : R} (ha : 0 ≤ a) (hb : 0 < b) (ab : a ≤ b) :
    (a/b)*maxDensity hn b ≤ maxDensity hn a := by
  have nz := Ne.symm (Std.ne_of_lt hb)
  have eqn : a/b*b=a := Field.div_mul_cancel nz
  have lo : 0 ≤ a/b := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg ha (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hb))
  have hi : a/b ≤ 1 := by
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad hb; grind only
  simpa only [eqn] using maxDensity_scaling hn b lo hi

private theorem row_le {μ : Mass n} {W : Kernel n R} {p : Mass n} (nn : ∀ i, 0 ≤ μ i)
    (box : Box W) (pnn : ∀ i, 0 ≤ p i) (i : Fin n) : rowCost μ W p i ≤ degree μ W i :=
  fsum_mono fun j => OrderedRing.mul_le_mul_of_nonneg_left (by
    have h := OrderedRing.mul_le_mul_of_nonneg_left (show 1-p j ≤ 1 by have := pnn j; grind only)
      (box i j).1
    simpa only [Semiring.mul_one] using h) (nn j)

private theorem low_slot {d : Mass n} {β : R} (t : Triple n) (cap : slots t d ≤ β)
    {P : Fin n → Prop} (x : P t.1) (y : P t.2.1) (z : P t.2.2) :
    ∃ i, P i ∧ d i ≤ β/3 := by
  by_cases a : d t.1 ≤ β/3
  · exact ⟨_,x,a⟩
  by_cases b : d t.2.1 ≤ β/3
  · exact ⟨_,y,b⟩
  exact ⟨_,z,by unfold slots at cap; grind only⟩

private theorem high_row_bound {μ : Mass n} {W : Kernel n R} {β : R} {A : Mask n}
    {w : List (R × Triple n)} (hp : ∀ i, 0 < μ i) (f : FeasibleSimplexStep n β (μ,W))
    (c : FaceKKT μ f.1.2 W β A w)
    (rows : ∀ i, rowCost μ W (price μ w) i = density μ W - β*totalMarkedMass w)
    (high : 1/2 < density μ W) :
    0 ≤ β ∧ density μ W - β*totalMarkedMass w ≤ β/3 := by
  obtain ⟨t,occ⟩ := occupied_above_half hp f.1.2 f.2.1 f.2.2.1 high
  have cap := f.2.2.2 t occ
  obtain ⟨i,_,low⟩ := low_slot t cap (P := fun _ => True) trivial trivial trivial
  have nn : 0 ≤ degree μ W i := fsum_nonneg fun j =>
    OrderedRing.mul_nonneg (f.1.1 j) (f.2.2.1 i j).1
  have rc := row_le f.1.1 f.2.2.1 (fun j => (c.prices j).1) i
  rw [rows i] at rc
  exact ⟨by grind only,Std.le_trans rc low⟩

theorem one_lt_cap_of_high (hn : 0 < n) {β : R} (high : 1/2 < maxDensity hn β) : 1 < β := by
  obtain ⟨Y,best,w,hp,c,rows⟩ := attained_joint_kkt hn β
  rw [← joint_value hn best] at high
  obtain ⟨nn,low⟩ := high_row_bound hp best.1 c rows high
  have h := OrderedRing.mul_le_mul_of_nonneg_left
    (SupportIndexedMarkLawsAndMoments.faceKKT_mass_le_one_sixth hp c) nn
  grind only

/-- In particular, zero-mass ghost triangles at cap zero cannot raise the objective. -/
theorem mantel_at_small_cap (hn : 0 < n) {β : R} (hβ : β ≤ 1) {X : Step n}
    (h : FeasibleSimplexStep n β X) : density X.1 X.2 ≤ 1/2 := by
  apply Std.not_lt.mp; intro high
  exact (Std.not_lt_of_ge hβ) (one_lt_cap_of_high hn (Std.lt_of_lt_of_le high (feasible_le_value hn h)))

private theorem incShift (N : Nat) : StrictlyIncreasing (fun k => N+k) :=
  fun _ _ h => Nat.add_lt_add_left h N

private theorem slots_limit {X : Nat → Step n} {Y : Step n} (c : JointLimit X Y) (t : Triple n) :
    Tendsto (fun k => slots t (degree (X k).1 (X k).2)) (slots t (degree Y.1 Y.2)) :=
  tendsto_add (tendsto_add (degree_limit c t.1) (degree_limit c t.2.1)) (degree_limit c t.2.2)

theorem capped_limit {X : Nat → Step n} {Y : Step n} {b : Nat → R} {β : R}
    (h : JointLimit X Y) (cv : Tendsto b β) (cap : ∀ k, Capped (X k).1 (X k).2 (b k)) :
    Capped Y.1 Y.2 β := by
  intro t o
  obtain ⟨N,tail⟩ := FiniteStepExactAllNBridge.occupied_tail h.2 t o
  exact tendsto_le (tendsto_subseq (slots_limit h t) (incShift N)) (tendsto_subseq cv (incShift N))
    (fun k => cap (N+k) t (tail _ (by omega)))

/-- A right-approaching sequence of optimizers has a joint-optimal cluster point
even when positive masses, positive edges, or both disappear. -/
theorem maximizing_cluster {b : Nat → R} {β B : R} {X : Nat → Step n}
    (opt : ∀ k, JointMax (b k) (X k)) (lo : ∀ k, β ≤ b k) (hi : ∀ k, b k ≤ B)
    (cv : Tendsto b β) :
    ∃ φ Y, StrictlyIncreasing φ ∧ JointMax β Y ∧ JointLimit (fun k => X (φ k)) Y := by
  obtain ⟨φ,Y,inc,f,lim⟩ := feasible_compact X (fun k => enlarge (hi k) (opt k).1)
  have atβ := capped_limit lim (tendsto_subseq cv inc) (fun k => (opt (φ k)).1.2.2.2)
  exact ⟨φ,Y,inc,⟨⟨f.1,f.2.1,f.2.2.1,atβ⟩,fun Z hz =>
    tendsto_const_le (SimplexMassMaximizerRowCost.density_limit lim)
      (fun k => (opt (φ k)).2 Z (enlarge (lo _) hz))⟩,lim⟩

theorem maxDensity_right_continuous (hn : 0 < n) {b : Nat → R} {β : R} (cv : Tendsto b β)
    (down : ∀ i j, i ≤ j → b j ≤ b i) (above : ∀ k, β ≤ b k) :
    Tendsto (fun k => maxDensity hn (b k)) (maxDensity hn β) := by
  let X := fun k => (exists_global_maximizer hn (b k)).choose
  have opt (k) : JointMax (b k) (X k) := (exists_global_maximizer hn (b k)).choose_spec
  obtain ⟨φ,Y,_,optY,lim⟩ := maximizing_cluster opt above (fun k => down 0 k (Nat.zero_le k)) cv
  have v := SimplexMassMaximizerRowCost.density_limit lim
  rw [joint_value hn optY] at v
  intro ε he
  obtain ⟨N,hN⟩ := v ε he
  refine ⟨φ N,fun k hk => absR_lt_iff.mpr ⟨?_,?_⟩⟩
  · have := maxDensity_mono hn (above k); grind only
  · have t := (absR_lt_iff.mp (hN N (Nat.le_refl _))).2
    change density (X (φ N)).1 (X (φ N)).2 - maxDensity hn β < ε at t
    rw [joint_value hn (opt _)] at t
    have := maxDensity_mono hn (down _ _ hk); grind only

private theorem lower_high (hn : 0 < n) {b : R} (high : 1/2 < maxDensity hn b) :
    ∃ a, a < b ∧ 1/2 < maxDensity hn a := by
  let r := maxDensity hn b
  have hr : 1/2 < r := high
  have rp : 0 < r := by grind only
  let u := (1/2:R)/r
  have ur : u*r=1/2 := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt rp))
  have up : 0 < u := by
    unfold u; rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr rp)
  have ult : u < 1 := by
    apply Std.not_le.mp; intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt rp); grind only
  let v := (1+u)/2
  have vl : 0 ≤ v := by dsimp [v]; grind only
  have vh : v < 1 := by dsimp [v]; grind only
  have uv : u < v := by dsimp [v]; grind only
  have bp : 0 < b := by have := one_lt_cap_of_high hn high; grind only
  have lt := OrderedRing.mul_lt_mul_of_pos_right vh bp
  have gain := OrderedRing.mul_lt_mul_of_pos_right uv rp
  have bound : v*r ≤ maxDensity hn (v*b) := maxDensity_scaling hn b vl (Std.le_of_lt vh)
  exact ⟨v*b,by grind only,by grind only⟩

private theorem threshold_cut (hn : 0 < n) {B : R} (high : 1/2 < maxDensity hn B) :
    ∃ β, 1 ≤ β ∧ β < B ∧ maxDensity hn β ≤ 1/2 ∧ ∀ b, β < b → 1/2 < maxDensity hn b := by
  obtain ⟨β,lb,glb⟩ := greatest_lower_bound (fun b => 1/2 < maxDensity hn b) ⟨B,high⟩
    ⟨1,fun _ h => Std.le_of_lt (one_lt_cap_of_high hn h)⟩
  obtain ⟨a,lt,ha⟩ := lower_high hn high
  refine ⟨β,glb 1 (fun _ h => Std.le_of_lt (one_lt_cap_of_high hn h)),
    Std.lt_of_le_of_lt (lb a ha) lt,?_,?_⟩
  · apply Std.not_lt.mp; intro bad
    obtain ⟨x,hx,h⟩ := lower_high hn bad
    exact (Std.not_lt_of_ge (lb x h)) hx
  · intro b hb
    apply byContradiction; intro no
    have lower (x : R) (hx : 1/2 < maxDensity hn x) : b ≤ x := by
      apply Std.not_lt.mp; intro lt
      exact no (Std.lt_of_lt_of_le hx (maxDensity_mono hn (Std.le_of_lt lt)))
    exact (Std.not_lt_of_ge (glb b lower)) hb

/-- Index zero here is index one in `β + (B-β)/(k+1)`, `k ≥ 1`. -/
def approach (β B : R) (k : Nat) : R := β+(B-β)/((k+2 : Nat) : R)

private theorem denom (k : Nat) : (1:R) < ((k+2 : Nat) : R) :=
  Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr (show 1 < k+2 by omega))

theorem approach_between {β B : R} (lt : β < B) (k : Nat) :
    β < approach β B k ∧ approach β B k < B := by
  let D : R := ((k+2 : Nat) : R)
  have d1 : 1 < D := denom k
  have dp : 0 < D := by grind only
  have qp : 0 < (B-β)/D := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr dp)
  have can : (B-β)/D*D=B-β := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt dp))
  have h := OrderedRing.mul_lt_mul_of_pos_left d1 qp
  change β < β+(B-β)/D ∧ β+(B-β)/D < B
  grind only

theorem approach_limit {β B : R} (lt : β < B) : Tendsto (approach β B) β := by
  intro ε he
  obtain ⟨N,hN⟩ := archimedean ((B-β)/ε)
  refine ⟨N,fun k hk => absR_lt_iff.mpr ⟨?_,?_⟩⟩
  · have := (approach_between lt k).1; grind only
  · let D : R := ((k+2 : Nat) : R)
    have nd : (N:R) < D := Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr (by omega))
    have dp : 0 < D := by have h : 1 < D := denom k; grind only
    have ecan : (B-β)/ε*ε=B-β := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt he))
    have dcan : (B-β)/D*D=B-β := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt dp))
    have gap := OrderedRing.mul_lt_mul_of_pos_right (Std.lt_trans hN nd) he
    change β+(B-β)/D-β < ε
    apply Std.not_le.mp; intro bad
    have := OrderedRing.mul_le_mul_of_nonneg_right bad (Std.le_of_lt dp); grind only

private theorem mass_nn {μ : Mass n} {one : fsum μ=1} {W : Kernel n R} {β : R} {A : Mask n}
    {w : List (R × Triple n)} (nn : ∀ i, 0 ≤ μ i) (c : FaceKKT μ one W β A w) :
    0 ≤ totalMarkedMass w := by
  have h : 0 ≤ mean μ (price μ w) := fsum_nonneg fun i => OrderedRing.mul_nonneg (nn i) (c.prices i).1
  rw [c.balance] at h; grind only

private theorem charge {β B s : R} (bp : 0 < B) (small : B < 3/2) (bb : β ≤ B) (nn : 0 ≤ s)
    (row : 1/2-β*s ≤ β/3) : 0 < (1/2-B/3)/B ∧ (1/2-B/3)/B ≤ s := by
  constructor
  · rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr bp)
  · have h := OrderedRing.mul_le_mul_of_nonneg_right bb nn
    have can : (1/2-B/3)/B*B=1/2-B/3 := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt bp))
    apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad bp; grind only

theorem uniform_charge {μ : Mass n} {W : Kernel n R} {β B : R} {A : Mask n}
    {w : List (R × Triple n)} (hp : ∀ i, 0 < μ i) (f : FeasibleSimplexStep n β (μ,W))
    (c : FaceKKT μ f.1.2 W β A w)
    (rows : ∀ i, rowCost μ W (price μ w) i = density μ W - β*totalMarkedMass w)
    (high : 1/2 < density μ W) (bb : β ≤ B) (small : B < 3/2) :
    0 < (1/2-B/3)/B ∧ (1/2-B/3)/B ≤ totalMarkedMass w ∧ totalMarkedMass w ≤ 1/6 := by
  obtain ⟨nn,low⟩ := high_row_bound hp f c rows high
  have sm := SupportIndexedMarkLawsAndMoments.faceKKT_mass_le_one_sixth hp c
  have bp : 0 < B := by
    have := OrderedRing.mul_le_mul_of_nonneg_left sm nn; grind only
  have h := charge bp small bb (mass_nn f.1.1 c) (by grind only)
  exact ⟨h.1,h.2,sm⟩

private theorem sum_lim {f : Nat → Mass n} {g : Mass n}
    (h : ∀ i, Tendsto (fun k => f k i) (g i)) : Tendsto (fun k => fsum (f k)) (fsum g) := by
  unfold fsum; generalize List.finRange n = l
  induction l with
  | nil => exact tendsto_const 0
  | cons i l ih => exact tendsto_add (h i) ih

private theorem product_lim {f g : Nat → R} {a b : R} (hf : Tendsto f a) (hg : Tendsto g b) :
    Tendsto (fun k => f k*g k) (a*b) := by
  let X : Nat → Step 1 := fun k => (fun _ => f k,fun _ _ => g k)
  let Y : Step 1 := (fun _ => a,fun _ _ => b)
  have h : JointLimit X Y := ⟨fun _ => hf,fun _ _ => hg⟩
  have d := degree_limit h (0 : Fin 1)
  change Tendsto (fun k => f k*g k+0) (a*b+0) at d
  simpa only [AddCommMonoid.add_zero] using d

theorem maxDensity_left_continuous (hn : 0 < n) {b : Nat → R} {β : R} (pos : 0 < β)
    (cv : Tendsto b β) (lo : ∀ k, 0 ≤ b k) (hi : ∀ k, b k ≤ β) :
    Tendsto (fun k => maxDensity hn (b k)) (maxDensity hn β) := by
  have self : β/β=1 := by rw [Field.div_eq_mul_inv,Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt pos))]
  have lim := product_lim (tendsto_div_const β cv) (tendsto_const (maxDensity hn β))
  rw [self,Semiring.one_mul] at lim
  intro ε he
  obtain ⟨N,hN⟩ := lim ε he
  refine ⟨N,fun k hk => absR_lt_iff.mpr ?_⟩
  have t := (absR_lt_iff.mp (hN k hk)).1
  have lb := maxDensity_ratio hn (lo k) pos (hi k)
  have ub := maxDensity_mono hn (hi k)
  grind only

private theorem coord_sum {f : Mass n} (nn : ∀ i, 0 ≤ f i) (i : Fin n) : f i ≤ fsum f := by
  calc
    f i = fsum (fun j => if i=j then f i else 0) := (fsum_indicator i (f i)).symm
    _ ≤ _ := fsum_mono fun j => by
      by_cases h : i=j
      · subst j; simp only [ite_true]; exact Std.le_refl _
      · simpa only [h,ite_false] using nn j

theorem price_le_one {μ : Mass n} {one : fsum μ=1} {W : Kernel n R} {β : R} {A : Mask n}
    {w : List (R × Triple n)} (c : FaceKKT μ one W β A w) (i : Fin n) : price μ w i ≤ 1 := by
  by_cases e : ∃ j, 0 < W i j
  · obtain ⟨j,h⟩ := e
    have := c.signs.occupied i j h; have := (c.prices j).1; grind only
  · have z (j k : Fin n) : weightAt w (i,j,k)=0 :=
      (c.table _).2 fun t => e ⟨j,t.1.1⟩
    rw [(c.prices i).2]
    simpa only [z,fsum_const,Semiring.mul_zero] using
      (Std.le_of_lt OrderedRing.zero_lt_one : (0:R) ≤ 1)

private theorem marginal_product {μ : Mass n} {one : fsum μ=1} {W : Kernel n R} {β : R}
    {A : Mask n} {w : List (R × Triple n)} (hp : ∀ i, 0 < μ i) (c : FaceKKT μ one W β A w)
    (i : Fin n) : μ i*price μ w i = 3*(fsum fun j => fsum fun k => weightAt w (i,j,k)) := by
  rw [(c.prices i).2]
  have h : (3:R)/μ i*μ i=3 := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt (hp i)))
  rw [show μ i * (3 / μ i * (fsum fun j => fsum fun k => weightAt w (i,j,k))) =
    (3 / μ i * μ i) * (fsum fun j => fsum fun k => weightAt w (i,j,k)) by grind only,h]

private theorem atom_le_total {μ : Mass n} {one : fsum μ=1} {W : Kernel n R} {β : R} {A : Mask n}
    {w : List (R × Triple n)} (c : FaceKKT μ one W β A w) (t : Triple n) :
    weightAt w t ≤ totalMarkedMass w := by
  obtain ⟨i,j,k⟩ := t
  rw [c.total]; simp only [tripleIntegral,Semiring.mul_one]
  exact Std.le_trans (coord_sum (fun l => (c.table (i,j,l)).1) k)
    (Std.le_trans (coord_sum (fun l => fsum_nonneg fun u => (c.table (i,l,u)).1) j)
      (coord_sum (fun l => fsum_nonneg fun u => fsum_nonneg fun v => (c.table (l,u,v)).1) i))

private theorem select_coords {I : Type} (f : Nat → I → R) (bounds : ∀ k i, 0 ≤ f k i ∧ f k i ≤ 1)
    (l : List I) : ∃ φ, StrictlyIncreasing φ ∧ ∀ i ∈ l, ∃ a, Tendsto (fun k => f (φ k) i) a := by
  induction l with
  | nil => exact ⟨id,strictlyIncreasing_id,by simp⟩
  | cons i l ih =>
    obtain ⟨φ,inc,h⟩ := ih
    obtain ⟨ψ,a,inc',_,cv⟩ := bolzano_weierstrass_unit (fun k => bounds (φ k) i)
    refine ⟨_,strictlyIncreasing_comp inc inc',?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨a,cv⟩
    · obtain ⟨b,hb⟩ := h j hj
      exact ⟨b,tendsto_subseq hb inc'⟩

/-- Simultaneous compactness for primal entries, the entire aggregate ordered
mark table, and the bounded prices. No convergence of variable-length lists is needed. -/
theorem marked_cluster {b : Nat → R} {β B : R} {X : Nat → Step n}
    {w : Nat → List (R × Triple n)} {A : Nat → Mask n}
    (opt : ∀ k, JointMax (b k) (X k)) (hp : ∀ k i, 0 < (X k).1 i)
    (face : ∀ k, FaceKKT (X k).1 (opt k).1.1.2 (X k).2 (b k) (A k) (w k))
    (lo : ∀ k, β ≤ b k) (hi : ∀ k, b k ≤ B) (cv : Tendsto b β) :
    ∃ (φ : Nat → Nat) (Y : Step n) (v : Triple n → R) (p : Mass n),
      StrictlyIncreasing φ ∧ JointMax β Y ∧ JointLimit (fun k => X (φ k)) Y ∧
      (∀ t, Tendsto (fun k => weightAt (w (φ k)) t) (v t)) ∧
      (∀ i, Tendsto (fun k => price (X (φ k)).1 (w (φ k)) i) (p i)) := by
  obtain ⟨φ,Y,inc,optY,lim⟩ := maximizing_cluster opt lo hi cv
  let f := fun k t => weightAt (w (φ k)) t
  have bd k t : 0 ≤ f k t ∧ f k t ≤ 1 := by
    have le := atom_le_total (face (φ k)) t
    have sm := SupportIndexedMarkLawsAndMoments.faceKKT_mass_le_one_sixth (hp (φ k)) (face (φ k))
    exact ⟨((face (φ k)).table t).1,by dsimp only [f]; grind only⟩
  let l := SupportIndexedMarkLawsAndMoments.allTriples n
  have mem (t : Triple n) : t ∈ l := by
    obtain ⟨i,j,k⟩ := t
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩⟩
  obtain ⟨ψ,inc',tlim⟩ := select_coords f bd l
  let U := fun k (i _ : Fin n) => price (X (φ (ψ k))).1 (w (φ (ψ k))) i
  obtain ⟨χ,P,inc'',_,plim⟩ := box_subsequence U
    (fun k i _ => ⟨((face _).prices i).1,price_le_one (face _) i⟩)
  have skip := strictlyIncreasing_comp inc' inc''
  exact ⟨fun k => φ (ψ (χ k)),Y,fun t => (tlim t (mem t)).choose,fun i => P i i,
    strictlyIncreasing_comp inc skip,optY,
    ⟨fun i => tendsto_subseq (lim.1 i) skip,fun i j => tendsto_subseq (lim.2 i j) skip⟩,
    fun t => tendsto_subseq (tlim t (mem t)).choose_spec inc'',fun i => plim i i⟩

private theorem total_lim {b : Nat → R} {X : Nat → Step n} {w : Nat → List (R × Triple n)}
    {A : Nat → Mask n} {one : ∀ k, fsum (X k).1=1} {v : Triple n → R}
    (c : ∀ k, FaceKKT (X k).1 (one k) (X k).2 (b k) (A k) (w k))
    (hv : ∀ t, Tendsto (fun k => weightAt (w k) t) (v t)) :
    Tendsto (fun k => totalMarkedMass (w k)) (tripleIntegral v (fun _ => 1)) := by
  apply tendsto_congr (fun k => (c k).total.symm)
  simp only [tripleIntegral,Semiring.mul_one]
  exact sum_lim fun i => sum_lim fun j => sum_lim fun l => hv (i,j,l)

private theorem pos_tail {f : Nat → R} {r : R} (h : Tendsto f r) (pos : 0 < r) :
    ∃ N, ∀ k ≥ N, 0 < f k := by
  obtain ⟨N,hN⟩ := h r pos
  exact ⟨N,fun k hk => by have := (absR_lt_iff.mp (hN k hk)).1; grind only⟩

private theorem lt_tail {f : Nat → R} {r u : R} (h : Tendsto f r) (lt : r < u) :
    ∃ N, ∀ k ≥ N, f k < u := by
  obtain ⟨N,hN⟩ := h (u-r) (by grind only)
  exact ⟨N,fun k hk => by have := (absR_lt_iff.mp (hN k hk)).2; grind only⟩

/-- Exactly the face-independent limit laws. In particular strict cheapness
and nonfullness force eventual blocking, not blocking on a newly computed mask. -/
theorem raw_limit_laws {b : Nat → R} {β : R} {X : Nat → Step n} {Y : Step n}
    {w : Nat → List (R × Triple n)} {A : Nat → Mask n} {one : ∀ k, fsum (X k).1=1}
    {v : Triple n → R} {p : Mass n} (hp : ∀ k i, 0 < (X k).1 i)
    (c : ∀ k, FaceKKT (X k).1 (one k) (X k).2 (b k) (A k) (w k))
    (rows : ∀ k i, rowCost (X k).1 (X k).2 (price (X k).1 (w k)) i =
      density (X k).1 (X k).2 - b k*totalMarkedMass (w k))
    (lim : JointLimit X Y) (cv : Tendsto b β)
    (hv : ∀ t, Tendsto (fun k => weightAt (w k) t) (v t))
    (pp : ∀ i, Tendsto (fun k => price (X k).1 (w k) i) (p i)) :
    let s := tripleIntegral v (fun _ => 1)
    (∀ t, 0 ≤ v t ∧ v t ≤ 1/6 ∧ v (rotate t) = v t) ∧
    (∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ Y.1 i*p i=3*(fsum fun j => fsum fun k => v (i,j,k))) ∧
    (∀ t, 0 < v t → slots t (degree Y.1 Y.2) = β) ∧
    mean Y.1 p=3*s ∧ mean Y.1 (fun i => p i*degree Y.1 Y.2 i)=β*s ∧
    (∀ i, rowCost Y.1 Y.2 p i=density Y.1 Y.2-β*s) ∧
    (∀ i j, 0 < Y.2 i j → p i+p j ≤ 1) ∧
    (∀ i j, Y.2 i j < 1 → p i+p j < 1 →
      ∃ N, ∀ k ≥ N, ¬Allowed (X k).2 (A k) i j) := by
  dsimp only
  have mass := total_lim c hv
  have eq_lim {u v' : Nat → R} {a b' : R} (u' : Tendsto u a) (v'' : Tendsto v' b')
      (e : ∀ k, u k=v' k) : a=b' := tendsto_unique u' (tendsto_congr (fun k => (e k).symm) v'')
  refine ⟨fun t => ⟨tendsto_const_le (hv t) (fun k => ((c k).table t).1),?_,?_⟩,
    fun i => ⟨tendsto_const_le (pp i) (fun k => ((c k).prices i).1),
      tendsto_le_const (pp i) (fun k => price_le_one (c k) i),?_⟩,?_,?_,?_,?_,?_,?_⟩
  · exact tendsto_le_const (hv t) fun k => Std.le_trans (atom_le_total (c k) t)
      (SupportIndexedMarkLawsAndMoments.faceKKT_mass_le_one_sixth (hp k) (c k))
  · exact eq_lim (hv (rotate t)) (hv t) fun k => (c k).rotation t
  · exact eq_lim (product_lim (lim.1 i) (pp i))
      (tendsto_const_mul 3 (sum_lim fun j => sum_lim fun l => hv (i,j,l)))
      (fun k => marginal_product (hp k) (c k) i)
  · intro t h
    obtain ⟨N,tail⟩ := pos_tail (hv t) h
    apply eq_lim (tendsto_subseq (slots_limit lim t) (incShift N)) (tendsto_subseq cv (incShift N))
    intro k
    have ht : Tight (X (N+k)).1 (X (N+k)).2 (b (N+k)) t := by
      apply byContradiction; intro no
      have z := ((c (N+k)).table t).2 no
      have pos := tail (N+k) (by omega)
      exact (Std.ne_of_lt pos) z.symm
    exact ht.2
  · exact eq_lim (sum_lim fun i => product_lim (lim.1 i) (pp i)) (tendsto_const_mul 3 mass)
      (fun k => (c k).balance)
  · exact eq_lim (sum_lim fun i => product_lim (lim.1 i) (product_lim (pp i) (degree_limit lim i)))
      (product_lim cv mass) (fun k => (c k).paid)
  · intro i
    exact eq_lim (sum_lim fun j => product_lim (lim.1 j)
      (product_lim (lim.2 i j) (tendsto_sub (tendsto_const 1) (pp j))))
      (tendsto_sub (SimplexMassMaximizerRowCost.density_limit lim) (product_lim cv mass)) (fun k => rows k i)
  · intro i j h
    obtain ⟨N,tail⟩ := pos_tail (lim.2 i j) h
    exact tendsto_le_const (tendsto_subseq (tendsto_add (pp i) (pp j)) (incShift N))
      (fun k => (c (N+k)).signs.occupied i j (tail _ (by omega)))
  · intro i j nf cheap
    obtain ⟨N,hn⟩ := lt_tail (lim.2 i j) nf
    obtain ⟨M,hm⟩ := lt_tail (tendsto_add (pp i) (pp j)) cheap
    exact ⟨N+M,fun k hk av => (Std.not_lt_of_ge ((c k).signs.nonfull i j av (hn k (by omega))))
      (hm k (by omega))⟩

private theorem supported_low {Y : Step n} {β : R} {p : Mass n} {v : Triple n → R}
    (mass : 0 < tripleIntegral v (fun _ => 1)) (nn : ∀ t, 0 ≤ v t)
    (rot : ∀ t, v (rotate t)=v t) (mu : ∀ i, 0 ≤ Y.1 i)
    (marg : ∀ i, Y.1 i*p i = 3*(fsum fun j => fsum fun k => v (i,j,k)))
    (active : ∀ t, 0 < v t → slots t (degree Y.1 Y.2)=β) :
    ∃ i, 0 < Y.1 i ∧ degree Y.1 Y.2 i ≤ β/3 := by
  simp only [tripleIntegral,Semiring.mul_one] at mass
  obtain ⟨i,hi⟩ := (fsum_pos_iff fun a => fsum_nonneg fun b => fsum_nonneg fun d => nn (a,b,d)).mp mass
  obtain ⟨j,hj⟩ := (fsum_pos_iff fun b => fsum_nonneg fun d => nn (i,b,d)).mp hi
  obtain ⟨k,hk⟩ := (fsum_pos_iff fun d => nn (i,j,d)).mp hj
  have firstPos (a b d : Fin n) (h : 0 < v (a,b,d)) : 0 < Y.1 a := by
    have ub := Std.le_trans (coord_sum (fun l => nn (a,b,l)) d)
      (coord_sum (fun l => fsum_nonneg fun u => nn (a,l,u)) b)
    apply Std.lt_of_le_of_ne (mu a); intro z
    have hm := marg a
    rw [← z,Semiring.zero_mul] at hm; grind only
  have rot₁ : v (j,k,i)=v (i,j,k) := rot (i,j,k)
  have rot₂ : v (k,i,j)=v (j,k,i) := rot (j,k,i)
  exact low_slot (i,j,k) (Std.le_of_eq (active _ hk)) (P := fun a => 0 < Y.1 a)
    (firstPos _ _ _ hk) (firstPos j k i (by rwa [rot₁])) (firstPos k i j (by rwa [rot₂,rot₁]))

/-- Data for the actual approaching maximizers. The raw table `v` and the
fresh finite list on the restricted limit are deliberately different witnesses. -/
def MarkedApproach (β B : R) (Y : Step n) : Prop :=
  ∃ (X : Nat → Step n) (w : Nat → List (R × Triple n)) (φ : Nat → Nat)
      (v : Triple n → R) (p : Mass n) (opt : ∀ k, JointMax (approach β B k) (X k)),
    (∀ k i, 0 < (X k).1 i) ∧
    (∀ k, FaceKKT (X k).1 (opt k).1.1.2 (X k).2 (approach β B k)
      (AdmissibleZero (X k).1 (X k).2 (approach β B k)) (w k)) ∧
    (∀ k i, rowCost (X k).1 (X k).2 (price (X k).1 (w k)) i =
      density (X k).1 (X k).2 - approach β B k*totalMarkedMass (w k)) ∧
    (∀ k, 1/2 < density (X k).1 (X k).2) ∧ StrictlyIncreasing φ ∧ JointLimit (fun k => X (φ k)) Y ∧
    (∀ t, Tendsto (fun k => weightAt (w (φ k)) t) (v t)) ∧
    (∀ i, Tendsto (fun k => price (X (φ k)).1 (w (φ k)) i) (p i)) ∧
    0 < (1/2-B/3)/B ∧ (1/2-B/3)/B ≤ tripleIntegral v (fun _ => 1) ∧
    tripleIntegral v (fun _ => 1) ≤ 1/6

theorem half_density_primal (hn : 0 < n) {B : R} (highB : 1/2 < maxDensity hn B)
    (small : B < 3/2) :
    ∃ β, 1 ≤ β ∧ β < B ∧ maxDensity hn β=1/2 ∧ (∀ b, β < b → 1/2 < maxDensity hn b) ∧
      ∃ Y : Step n, JointMax β Y ∧ density Y.1 Y.2=1/2 ∧ MarkedApproach β B Y ∧
        ∃ i, 0 < Y.1 i ∧ degree Y.1 Y.2 i ≤ β/3 := by
  obtain ⟨β,pos,lt,ub,above⟩ := threshold_cut hn highB
  let b := approach β B
  have between (k) : β < b k ∧ b k < B := approach_between lt k
  let D := fun k => attained_joint_kkt hn (b k)
  let X := fun k => (D k).choose
  let opt (k) : JointMax (b k) (X k) := (D k).choose_spec.choose
  let w := fun k => (D k).choose_spec.choose_spec.choose
  let A := fun k => AdmissibleZero (X k).1 (X k).2 (b k)
  have hp (k) : ∀ i, 0 < (X k).1 i := (D k).choose_spec.choose_spec.choose_spec.1
  have c (k) : FaceKKT (X k).1 (opt k).1.1.2 (X k).2 (b k) (A k) (w k) :=
    (D k).choose_spec.choose_spec.choose_spec.2.1
  have rows (k i) : rowCost (X k).1 (X k).2 (price (X k).1 (w k)) i =
      density (X k).1 (X k).2-b k*totalMarkedMass (w k) := (D k).choose_spec.choose_spec.choose_spec.2.2 i
  have high (k) : 1/2 < density (X k).1 (X k).2 := by
    rw [joint_value hn (opt k)]; exact above _ (between k).1
  have charges (k) := uniform_charge (hp k) (opt k).1 (c k) (rows k) (high k)
    (Std.le_of_lt (between k).2) small
  obtain ⟨φ,Y,v,p,inc,best,lim,hv,hp'⟩ := marked_cluster opt hp c
    (fun k => Std.le_of_lt (between k).1) (fun k => Std.le_of_lt (between k).2) (approach_limit lt)
  have val := joint_value hn best
  have lb := tendsto_const_le (SimplexMassMaximizerRowCost.density_limit lim) (fun k => Std.le_of_lt (high (φ k)))
  have half : density Y.1 Y.2=1/2 := Std.le_antisymm (Std.le_trans (Std.le_of_eq val) ub) lb
  have mass := total_lim (X := fun k => X (φ k)) (c := fun k => c (φ k)) hv
  have slow := tendsto_const_le mass (fun k => (charges (φ k)).2.1)
  have sup := tendsto_le_const mass (fun k => (charges (φ k)).2.2)
  have laws := raw_limit_laws (fun k => hp (φ k)) (fun k => c (φ k)) (fun k => rows (φ k)) lim
    (tendsto_subseq (approach_limit lt) inc) hv hp'
  have sPos := Std.lt_of_lt_of_le (charges 0).1 slow
  have low := supported_low (Y := Y) (p := p) sPos (fun t => (laws.1 t).1)
    (fun t => (laws.1 t).2.2) best.1.1.1 (fun i => (laws.2.1 i).2.2) laws.2.2.1
  exact ⟨β,pos,lt,val.symm.trans half,above,Y,best,half,
    ⟨X,w,φ,v,p,opt,hp,c,rows,high,inc,lim,hv,hp',(charges 0).1,slow,sup⟩,low⟩

theorem threshold_interval (hn : 0 < n) {β : R} (eqn : maxDensity hn β=1/2)
    (above : ∀ b, β < b → 1/2 < maxDensity hn b) (b : R) :
    maxDensity hn b ≤ 1/2 ↔ b ≤ β := by
  constructor
  · intro le
    apply Std.not_lt.mp; intro lt; exact (Std.not_lt_of_ge le) (above b lt)
  · intro le; exact Std.le_trans (maxDensity_mono hn le) (Std.le_of_eq eqn)

private theorem restrict_mean {m : Nat} {μ : Mass n} (nn : ∀ i, 0 ≤ μ i) (e : Fin m → Fin n)
    (inj : ∀ a b, e a=e b → a=b) (sur : ∀ i, 0 < μ i ↔ ∃ k, e k=i) (f : Mass n) :
    mean (fun k => μ (e k)) (fun k => f (e k))=mean μ f := by
  let F := fun i => μ i*f i
  have slice (i : Fin n) : (fsum fun k => if e k=i then F (e k) else 0)=F i := by
    by_cases h : 0 < μ i
    · obtain ⟨q,rfl⟩ := (sur i).mp h
      calc
        _ = fsum (fun k => if q=k then F (e q) else 0) := by
          apply fsum_congr; intro k
          by_cases eqn : q=k
          · subst k; simp only [ite_true]
          · have neq : e k≠e q := fun x => eqn (inj _ _ x).symm
            simp only [eqn,neq,ite_false]
        _ = _ := fsum_indicator q _
    · have off (k) : e k≠i := fun x => h ((sur i).2 ⟨k,x⟩)
      have z : μ i=0 := by have := nn i; grind only
      simp only [off,ite_false,fsum_const,Semiring.mul_zero,F,z,Semiring.zero_mul]
  calc
    _ = fsum (fun k => fsum fun i => if e k=i then F (e k) else 0) :=
      fsum_congr fun k => (fsum_indicator (e k) (F (e k))).symm
    _ = fsum (fun i => fsum fun k => if e k=i then F (e k) else 0) := fsum_swap _
    _ = _ := fsum_congr slice

/-- Actual support, original entries, and a single new multiplier list for
all the listed equations and the entire canonical jointly admissible face. -/
def HalfSupport (β B : R) (Y : Step n) : Prop :=
  ∃ (m : Nat) (e : Fin m → Fin n), (∀ a b, e a=e b → a=b) ∧
    (∀ i, 0 < Y.1 i ↔ ∃ k, e k=i) ∧
    let μ := fun k => Y.1 (e k)
    let W := fun k l => Y.2 (e k) (e l)
    ∃ (best : JointMax β (μ,W)) (w : List (R × Triple m)),
      (∀ k, 0 < μ k) ∧ density μ W=1/2 ∧ (∃ k, degree μ W k ≤ β/3) ∧
      FaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w ∧
      (∀ k, rowCost μ W (price μ w) k=1/2-β*totalMarkedMass w) ∧
      0 < (1/2-B/3)/B ∧ (1/2-B/3)/B ≤ totalMarkedMass w ∧ totalMarkedMass w ≤ 1/6

theorem refresh_on_support {β B : R} {Y : Step n} (bp : 0 < B) (small : B < 3/2) (bb : β ≤ B)
    (best : JointMax β Y) (half : density Y.1 Y.2=1/2)
    (low : ∃ i, 0 < Y.1 i ∧ degree Y.1 Y.2 i ≤ β/3) : HalfSupport β B Y := by
  obtain ⟨m,e,inj,sur,hp,h,rho⟩ := restrict_maximizer (μ := Y.1) (W := Y.2) best
  let μ := fun k => Y.1 (e k)
  let W := fun k l => Y.2 (e k) (e l)
  obtain ⟨i,hi,low⟩ := low
  obtain ⟨k,ek⟩ := (sur i).mp hi
  have dk : degree μ W k = degree Y.1 Y.2 (e k) := restrict_mean best.1.1.1 e inj sur (Y.2 (e k))
  have low' : degree μ W k ≤ β/3 := by rw [dk,ek]; exact low
  obtain ⟨w,c,r⟩ := joint_kkt h hp
  have density' : density μ W=1/2 := rho.trans half
  have rows (j) : rowCost μ W (price μ w) j=1/2-β*totalMarkedMass w :=
    (r j).trans (congrArg (· - β*totalMarkedMass w) density')
  have paid := row_le h.1.1.1 h.1.2.2.1 (fun j => (c.prices j).1) k
  change rowCost μ W (price μ w) k ≤ degree μ W k at paid
  rw [rows k] at paid
  have ch := charge bp small bb (mass_nn h.1.1.1 c) (Std.le_trans paid low')
  exact ⟨m,e,inj,sur,h,w,hp,density',⟨k,low'⟩,c,rows,ch.1,ch.2,
    SupportIndexedMarkLawsAndMoments.faceKKT_mass_le_one_sixth hp c⟩

/-- The finite-graph front end. No edge or opening is presumed to persist
from the approximating faces. In particular the lower zero sign belongs to
the freshly extracted witness on the actual positive support. -/
theorem finite_graph_half_density_maximizer (hn : 0 < n) (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n)
    {B : R} (he : 4*FiniteGraphToStepGraphon.edgeCount G > n^2)
    (cap : FiniteGraphToStepGraphon.FiniteCap G B) (bad : B < EndToEndBridgeV3.realY0) :
    ∃ β, 1 ≤ β ∧ β < B ∧ β < EndToEndBridgeV3.realY0 ∧ maxDensity hn β=1/2 ∧
      (∀ b, maxDensity hn b ≤ 1/2 ↔ b ≤ β) ∧ (∀ b, β < b → 1/2 < maxDensity hn b) ∧
      ∃ Y : Step n, JointMax β Y ∧ density Y.1 Y.2=1/2 ∧ MarkedApproach β B Y ∧ HalfSupport β B Y := by
  obtain ⟨seed,high,_⟩ := finite_graph_to_joint_maximizer hn G he cap
  have highB := Std.lt_of_lt_of_le high (feasible_le_value hn seed)
  have bound := Real1033.decimal_enclosure.2
  change EndToEndBridgeV3.realY0 < 1463877226962/1000000000000 at bound
  have small : B < 3/2 := by grind only
  obtain ⟨β,pos,lt,value,above,Y,best,half,path,low⟩ := half_density_primal hn highB small
  exact ⟨β,pos,lt,Std.lt_trans lt bad,value,threshold_interval hn value above,above,
    Y,best,half,path,refresh_on_support (by grind only) small (Std.le_of_lt lt) best half low⟩


end Erdos1033.HalfDensityMaximizerBridge
