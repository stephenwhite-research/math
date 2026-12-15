import Erdos1033.StepGraphonMaximizationToKKT

/-! Fixed-mass KKT on compatible sets of openings. An unordered pair can be
safe alone but incompatible with a second safe pair. Consequently the exact
support test is a test of a set, not the union of all safe singletons. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.UnconditionalAdmissibleKKT
open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT StepGraphonMaximizationToKKT

local notation "R" => Real1033
variable {K : Nat}
abbrev Mask (K : Nat) := Fin K → Fin K → Prop
def Mirrored (A : Mask K) : Prop := ∀ i j, A i j → A j i
def Allowed (W : Kernel K R) (A : Mask K) (i j : Fin K) := 0 < W i j ∨ A i j
def TriangleOn (B : Mask K) (t : Triple K) := B t.1 t.2.1 ∧ B t.2.1 t.2.2 ∧ B t.2.2 t.1
def JointSlack (μ : Fin K → R) (W : Kernel K R) (β : R) (A : Mask K) : Prop :=
  ∀ t, TriangleOn (Allowed W A) t → Occupied W t ∨ slots t (degree μ W) < β

structure Compatible (μ : Fin K → R) (W : Kernel K R) (β : R) (A : Mask K) : Prop where
  symm : Mirrored A
  zeros : ∀ i j, A i j → W i j = 0
  slack : JointSlack μ W β A

structure BoxDirection (W : Kernel K R) (A : Mask K) (H : Kernel K R) : Prop where
  symm : Symmetric H
  lower : ∀ i j, A i j → 0 ≤ H i j
  upper : ∀ i j, W i j = 1 → H i j ≤ 0
  frozen : ∀ i j, ¬ Allowed W A i j → H i j = 0

/-- Necessity tests a single direction opening all selected pairs at once. -/
theorem joint_iff_all_directions {μ : Fin K → R} {W : Kernel K R} {β : R} {A : Mask K}
    (sym : Mirrored A) (zero : ∀ i j, A i j → W i j = 0) :
    JointSlack μ W β A ↔ ∀ H, BoxDirection W A H → ∀ t, CanAppear W H t →
      Occupied W t ∨ slots t (degree μ W) < β := by
  constructor
  · intro h H bd t ht
    have edge (i j) (e : 0 < W i j ∨ 0 < H i j) : Allowed W A i j := by
      rcases e with p | p
      · exact .inl p
      · exact byContradiction fun n => by rw [bd.frozen i j n] at p; exact Std.lt_irrefl p
    exact h t ⟨edge _ _ ht.1,edge _ _ ht.2.1,edge _ _ ht.2.2⟩
  · intro h
    let H : Kernel K R := fun i j => if A i j then 1 else 0
    have bd : BoxDirection W A H := by
      refine ⟨fun i j => ?_,fun i j a => ?_,fun i j one => ?_,fun i j no => ?_⟩
      · simp only [H,show A i j ↔ A j i from ⟨sym i j,sym j i⟩]
      · simp only [H,a,ite_true]; grind only
      · have na : ¬A i j := fun a => by have := zero i j a; grind only
        simp only [H,na,ite_false]; exact Std.le_refl _
      · simp only [H,show ¬A i j from fun a => no (.inr a),ite_false]
    have edge i j (e : Allowed W A i j) : 0 < W i j ∨ 0 < H i j := by
      rcases e with p | a
      · exact .inl p
      · exact .inr (by simp only [H,a,ite_true]; exact OrderedRing.zero_lt_one)
    exact fun t ht => h H bd t ⟨edge _ _ ht.1,edge _ _ ht.2.1,edge _ _ ht.2.2⟩

theorem compatible_ray {μ : Fin K → R} {W H : Kernel K R} {β : R} {A : Mask K}
    (f : FeasibleStep K μ β W) (s : Compatible μ W β A) (b : BoxDirection W A H)
    (tight : ∀ t, Tight μ W β t → slots t (degree μ H) ≤ 0) :
    SmallSteps (fun ε => FeasibleStep K μ β (perturb W H ε)) := by
  refine feasible_ray f b.symm ?_ b.upper ?_
  · intro i j z
    by_cases a : A i j
    · exact b.lower i j a
    · rw [b.frozen i j (fun e => e.elim (fun p => by rw [z] at p; exact Std.lt_irrefl p) a)]
      exact Std.le_refl _
  · intro t h
    rcases (joint_iff_all_directions s.symm s.zeros).mp s.slack H b t h with occ | slack
    · exact ⟨f.2.2 t occ,fun e => tight t ⟨occ,e⟩⟩
    · exact ⟨Std.le_of_lt slack,fun e => (Std.ne_of_lt slack e).elim⟩

theorem compatible_derivative {μ : Fin K → R} {W H : Kernel K R} {β : R} {A : Mask K}
    (best : IsMaximizer μ (FeasibleStep K μ β) W) (s : Compatible μ W β A)
    (b : BoxDirection W A H) (tight : ∀ t, Tight μ W β t → slots t (degree μ H) ≤ 0) :
    density μ H ≤ 0 := derivative_of_feasible_steps best (compatible_ray best.1 s b tight)

def insertPair (A : Mask K) (a b : Fin K) : Mask K := fun i j =>
  A i j ∨ (i=a ∧ j=b) ∨ (i=b ∧ j=a)

/-- Check links *after* adjoining an unordered pair. This includes the loop,
both repeated-endpoint tests and links supplied by other allowed zeros. -/
def LocalZero (μ : Fin K → R) (W : Kernel K R) (β : R) (A : Mask K) (a b : Fin K) : Prop :=
  W a b = 0 ∧ ∀ k, Allowed W (insertPair A a b) a k → Allowed W (insertPair A a b) b k →
    slots (a,b,k) (degree μ W) < β

private theorem insert_symm {A : Mask K} (h : Mirrored A) (a b : Fin K) :
    Mirrored (insertPair A a b) := by
  rintro i j (hij | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact .inl (h i j hij)
  · exact .inr (.inr ⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)

private theorem allowed_symm {W : Kernel K R} {A : Mask K} (w : Symmetric W) (a : Mirrored A) :
    Mirrored (Allowed W A) := fun i j e =>
  e.elim (fun h => .inl (w i j ▸ h)) (fun h => .inr (a i j h))

theorem insert_compatible_iff {μ : Fin K → R} {W : Kernel K R} {β : R} {A : Mask K}
    (sw : Symmetric W) (s : Compatible μ W β A) (a b : Fin K) :
    Compatible μ W β (insertPair A a b) ↔ LocalZero μ W β A a b := by
  let B := Allowed W (insertPair A a b)
  have flip : Mirrored B := allowed_symm sw (insert_symm s.symm a b)
  have ab : insertPair A a b a b := .inr (.inl ⟨rfl,rfl⟩)
  constructor
  · intro h
    have z := h.zeros a b ab
    refine ⟨z,fun k ak bk => ?_⟩
    rcases h.slack (a,b,k) ⟨.inr ab,bk,flip _ _ ak⟩ with occ | lt
    · have p := occ.1; change 0 < W a b at p; rw [z] at p; exact (Std.lt_irrefl p).elim
    · exact lt
  · rintro ⟨z,link⟩
    refine ⟨insert_symm s.symm a b,?_,?_⟩
    · rintro i j (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact s.zeros _ _ h
      · exact z
      · exact (sw _ _).trans z
    · have touched (i j k : Fin K) (ij : B i j) (jk : B j k) (ki : B k i) :
          Allowed W A i j ∨ slots (i,j,k) (degree μ W) < β := by
        rcases ij with pos | old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact .inl (.inl pos)
        · exact .inl (.inr old)
        · exact .inr (link k (flip _ _ ki) jk)
        · have h := link k jk (flip _ _ ki)
          exact .inr (by unfold slots at *; grind only)
      rintro ⟨i,j,k⟩ ⟨ij,jk,ki⟩
      rcases touched i j k ij jk ki with h | h
      · rcases touched j k i jk ki ij with h' | h'
        · rcases touched k i j ki ij jk with h'' | h''
          · exact s.slack _ ⟨h,h',h''⟩
          · right; unfold slots at *; grind only
        · right; unfold slots at *; grind only
      · exact .inr h

private def pairs (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i,·)

private theorem mem_pairs (p : Pair K) : p ∈ pairs K :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

private theorem empty_compatible (μ : Fin K → R) (W : Kernel K R) (β : R) :
    Compatible μ W β (fun _ _ => False) :=
  ⟨fun _ _ => False.elim,fun _ _ => False.elim,fun _ h =>
    .inl ⟨h.1.elim id False.elim,h.2.1.elim id False.elim,h.2.2.elim id False.elim⟩⟩

private theorem compatible_sub {μ : Fin K → R} {W : Kernel K R} {β : R} {A B : Mask K}
    (s : Compatible μ W β B) (sym : Mirrored A) (sub : ∀ i j, A i j → B i j) :
    Compatible μ W β A := by
  have edge i j (e : Allowed W A i j) : Allowed W B i j := e.imp id (sub i j)
  exact ⟨sym,fun i j a => s.zeros i j (sub i j a),fun _ h =>
    s.slack _ ⟨edge _ _ h.1,edge _ _ h.2.1,edge _ _ h.2.2⟩⟩

private def extend (μ : Fin K → R) (W : Kernel K R) (β : R) :
    List (Pair K) → Mask K → Mask K
  | [], A => A
  | p::l, A => if Compatible μ W β (insertPair A p.1 p.2)
    then extend μ W β l (insertPair A p.1 p.2) else extend μ W β l A

private theorem extend_spec (μ : Fin K → R) (W : Kernel K R) (β : R) (l : List (Pair K))
    (A : Mask K) (s : Compatible μ W β A) : let B := extend μ W β l A
    Compatible μ W β B ∧ (∀ i j, A i j → B i j) ∧
      ∀ p ∈ l, Compatible μ W β (insertPair B p.1 p.2) → B p.1 p.2 := by
  induction l generalizing A with
  | nil => exact ⟨s,fun _ _ => id,by simp⟩
  | cons p l ih =>
    by_cases add : Compatible μ W β (insertPair A p.1 p.2)
    · simp only [extend,add,ite_true]
      obtain ⟨h,inc,max⟩ := ih _ add
      refine ⟨h,fun i j a => inc i j (.inl a),fun q hq add' => ?_⟩
      rcases List.mem_cons.mp hq with rfl | ql
      · exact inc _ _ (.inr (.inl ⟨rfl,rfl⟩))
      · exact max q ql add'
    · simp only [extend,add,ite_false]
      obtain ⟨h,inc,max⟩ := ih A s
      refine ⟨h,inc,fun q hq add' => ?_⟩
      rcases List.mem_cons.mp hq with rfl | ql
      · exact (add (compatible_sub add' (insert_symm s.symm _ _) (fun i j e => e.imp (inc i j) id))).elim
      · exact max q ql add'

/-- Lexicographic greedy selection fixes a maximal jointly admissible zero
set without an arbitrary maximal-set choice. Other orders may select other
faces; the extraction works on every compatible face. -/
def AdmissibleZero (μ : Fin K → R) (W : Kernel K R) (β : R) : Mask K :=
  extend μ W β (pairs K) (fun _ _ => False)

theorem admissible_compatible (μ : Fin K → R) (W : Kernel K R) (β : R) :
    Compatible μ W β (AdmissibleZero μ W β) := (extend_spec μ W β (pairs K) _ (empty_compatible μ W β)).1

theorem admissible_iff_local {μ : Fin K → R} {W : Kernel K R} {β : R}
    (sw : Symmetric W) (i j : Fin K) :
    AdmissibleZero μ W β i j ↔ LocalZero μ W β (AdmissibleZero μ W β) i j := by
  have s := admissible_compatible μ W β
  rw [← insert_compatible_iff sw s]
  constructor
  · intro a
    apply compatible_sub s (insert_symm s.symm i j)
    rintro u v (old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact old
    · exact a
    · exact s.symm _ _ a
  · exact (extend_spec μ W β (pairs K) _ (empty_compatible μ W β)).2.2 (i,j) (mem_pairs _)

def SingleZero (μ : Fin K → R) (W : Kernel K R) (β : R) (i j : Fin K) : Prop :=
  LocalZero μ W β (fun _ _ => False) i j

theorem single_iff {μ : Fin K → R} {W : Kernel K R} {β : R} {i j : Fin K} :
    SingleZero μ W β i j ↔ W i j = 0 ∧
      (∀ k, 0 < W i k → 0 < W j k → slots (i,j,k) (degree μ W) < β) ∧
      (i=j → 3*degree μ W i < β) ∧
      (i≠j → 0 < W i i → 2*degree μ W i+degree μ W j < β) ∧
      (i≠j → 0 < W j j → degree μ W i+2*degree μ W j < β) := by
  constructor
  · rintro ⟨z,l⟩
    refine ⟨z,fun k ik jk => l k (.inl ik) (.inl jk),?_,?_,?_⟩
    · rintro rfl
      have a : Allowed W (insertPair (fun _ _ => False) i i) i i := .inr (.inr (.inl ⟨rfl,rfl⟩))
      have := l i a a; unfold slots at this; grind only
    · intro _ loop
      have := l i (.inl loop) (.inr (.inr (.inr ⟨rfl,rfl⟩))); unfold slots at this; grind only
    · intro _ loop
      have := l j (.inr (.inr (.inl ⟨rfl,rfl⟩))) (.inl loop); unfold slots at this; grind only
  · rintro ⟨z,c,d,li,lj⟩
    refine ⟨z,fun k ik jk => ?_⟩
    by_cases ki : k=i
    · subst k
      by_cases eq : i=j
      · subst j; have := d rfl; unfold slots; grind only
      · have loop : 0 < W i i := by simpa [Allowed,insertPair,eq,Ne.symm eq] using ik
        have := li eq loop; unfold slots; grind only
    · by_cases kj : k=j
      · subst k
        have loop : 0 < W j j := by simpa [Allowed,insertPair,ki,Ne.symm ki] using jk
        have := lj (Ne.symm ki) loop; unfold slots; grind only
      · exact c k (by simpa [Allowed,insertPair,ki,kj] using ik)
          (by simpa [Allowed,insertPair,ki,kj] using jk)

theorem admissible_single {μ : Fin K → R} {W : Kernel K R} {β : R} (sw : Symmetric W)
    {i j : Fin K} (a : AdmissibleZero μ W β i j) : SingleZero μ W β i j := by
  obtain ⟨z,link⟩ := (admissible_iff_local sw i j).mp a
  have inc k l (e : Allowed W (insertPair (fun _ _ => False) i j) k l) :
      Allowed W (insertPair (AdmissibleZero μ W β) i j) k l :=
    e.imp id (fun e => e.imp False.elim id)
  exact ⟨z,fun k ik jk => link k (inc _ _ ik) (inc _ _ jk)⟩

private theorem mean_add (μ f g : Fin K → R) :
    mean μ (fun i => f i+g i) = mean μ f+mean μ g := by
  unfold mean
  rw [fsum_congr (g := fun i => μ i*f i+μ i*g i) (fun _ => by grind only),fsum_add]

private theorem mean_scale (μ : Fin K → R) (a : R) (f : Fin K → R) :
    mean μ (fun i => a*f i) = a*mean μ f := by
  unfold mean; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem mean_const (μ : Fin K → R) (one : fsum μ = 1) (c : R) :
    mean μ (fun _ => c) = c := by
  unfold mean
  rw [fsum_congr (g := fun i => c*μ i) (fun _ => by grind only),fsum_scale,one,Semiring.mul_one]

private theorem mean_fsum {n : Nat} (μ : Fin K → R) (f : Fin K → Fin n → R) :
    mean μ (fun i => fsum (f i)) = fsum (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (μ i) (f i)).symm),fsum_swap]

private def delta (a i : Fin K) : R := if a=i then 1 else 0

private def spike (e : Pair K) (i j : Fin K) : R :=
  delta e.1 i * delta e.2 j + delta e.2 i * delta e.1 j

private theorem weighted_delta (μ p : Fin K → R) (a : Fin K) :
    mean μ (fun i => p i*delta a i) = μ a*p a := by
  unfold mean
  rw [fsum_congr (g := fun i => if a=i then μ a*p a else 0) (fun i => by
    by_cases h : a=i <;> simp [delta,h] <;> grind only),fsum_indicator]

private theorem mean_delta (μ : Fin K → R) (a : Fin K) : mean μ (delta a) = μ a := by
  simpa only [Semiring.one_mul,Semiring.mul_one] using weighted_delta μ (fun _ => 1) a

private theorem deg_spike (μ : Fin K → R) (e : Pair K) (i : Fin K) :
    degree μ (spike e) i = delta e.1 i*μ e.2 + delta e.2 i*μ e.1 := by
  unfold degree spike; rw [mean_add,mean_scale,mean_scale,mean_delta,mean_delta]

private theorem spike_paid (μ p : Fin K → R) (e : Pair K) :
    mean μ (fun i => p i*degree μ (spike e) i) = μ e.1*μ e.2*(p e.1+p e.2) := by
  rw [show (fun i => p i*degree μ (spike e) i) =
    (fun i => μ e.2*(p i*delta e.1 i)+μ e.1*(p i*delta e.2 i)) from
      funext (fun i => by rw [deg_spike]; grind only),
    mean_add,mean_scale,mean_scale,weighted_delta,weighted_delta]; grind only

private theorem spike_nonneg (e : Pair K) (i j : Fin K) : 0 ≤ spike e i j := by
  have d (k l : Fin K) : 0 ≤ delta k l := by unfold delta; split <;> grind only
  have h := OrderedRing.mul_nonneg (d e.1 i) (d e.2 j)
  have g := OrderedRing.mul_nonneg (d e.2 i) (d e.1 j)
  unfold spike; grind only

private theorem spike_off {e : Pair K} {i j : Fin K}
    (h : ¬((i=e.1 ∧ j=e.2) ∨ (i=e.2 ∧ j=e.1))) : spike e i j = 0 := by
  unfold spike delta; split <;> split <;> split <;> split <;> grind only

private inductive Row (k : Nat)
  | low (i j : Fin k)
  | high (i j : Fin k)
  | cap (t : Triple k)

private def active (μ : Fin K → R) (W : Kernel K R) (β : R) (A : Mask K) : Row K → Prop
  | .low i j => W i j = 0
  | .high i j => W i j = 1 ∨ ¬ Allowed W A i j
  | .cap t => Tight μ W β t

private def rowVal (μ : Fin K → R) (H : Kernel K R) : Row K → R
  | .low i j => -H i j
  | .high i j => H i j
  | .cap t => slots t (degree μ H)

private def rows (k : Nat) : List (Row k) :=
  (pairs k).map (fun p => .low p.1 p.2) ++ (pairs k).map (fun p => .high p.1 p.2) ++
  (List.finRange k).flatMap (fun i => (pairs k).map fun p => .cap (i,p))

private theorem mem_rows (r : Row K) : r ∈ rows K := by
  cases r with
  | low i j => exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(i,j),mem_pairs _,rfl⟩))
  | high i j => exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(i,j),mem_pairs _,rfl⟩))
  | cap t => exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨t.1,List.mem_finRange _,List.mem_map.mpr ⟨t.2,mem_pairs _,rfl⟩⟩)

private def blend {n : Nat} (D : Fin n → Kernel K R) (x : Fin n → R) : Kernel K R :=
  fun i j => fsum fun k => x k*D k i j

private theorem deg_blend {n : Nat} (μ : Fin K → R) (D : Fin n → Kernel K R) (x : Fin n → R)
    (i : Fin K) : degree μ (blend D x) i = fsum fun k => x k*degree μ (D k) i := by
  unfold degree blend; rw [mean_fsum]; exact fsum_congr fun k => mean_scale μ (x k) _

private theorem density_blend {n : Nat} (μ : Fin K → R) (D : Fin n → Kernel K R) (x : Fin n → R) :
    density μ (blend D x) = fsum fun k => x k*density μ (D k) := by
  unfold density; rw [funext (deg_blend μ D x),mean_fsum]
  exact fsum_congr fun k => mean_scale μ (x k) _

private theorem row_blend {n : Nat} (μ : Fin K → R) (D : Fin n → Kernel K R) (x : Fin n → R)
    (r : Row K) : rowVal μ (blend D x) r = fsum fun k => rowVal μ (D k) r*x k := by
  cases r with
  | low i j =>
    change -(fsum fun k => x k*D k i j) = fsum fun k => -D k i j*x k
    rw [fsum_congr (f := fun k => -D k i j*x k) (g := fun k => (-1)*(x k*D k i j))
      (fun _ => by grind only),fsum_scale]; grind only
  | high i j => exact fsum_congr fun _ => by dsimp [rowVal]; grind only
  | cap t =>
    simp only [rowVal,slots,deg_blend,← fsum_add]
    exact fsum_congr fun _ => by grind only

private theorem atoms_map {n : Nat} {J : Type} (y : Fin n → R) (r : Fin n → J) (f : J → R) :
    atoms ((List.finRange n).map fun i => (y i,r i)) f = fsum (fun i => y i*f (r i)) := by
  unfold fsum
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (fun v => y i*f (r i)+v) ih

private theorem list_index {I : Type} {z : I} {l : List I} (h : z ∈ l) :
    ∃ k : Fin l.length, l.get k = z := by
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
  exact ⟨⟨i,hi⟩,e⟩

/-- Two opposite box rows implement a frozen zero. Farkas is applied to the
finite matrix of actual row evaluations on symmetric coordinate spikes. -/
private theorem row_dual {μ : Fin K → R} {W : Kernel K R} {β : R} {A : Mask K}
    (best : IsMaximizer μ (FeasibleStep K μ β) W) (s : Compatible μ W β A) :
    ∃ u : List (R × Row K), (∀ z ∈ u, 0 ≤ z.1 ∧ active μ W β A z.2) ∧
      ∀ e, atoms u (rowVal μ (spike e)) = density μ (spike e)/2 := by
  let l := (rows K).filter (fun r => decide (active μ W β A r))
  let d := pairs K
  let D := fun k : Fin d.length => spike (d.get k)
  let M := fun (i : Fin l.length) (k : Fin d.length) => rowVal μ (D k) (l.get i)
  let c := fun k : Fin d.length => density μ (D k)/2
  have mem r : r ∈ l ↔ active μ W β A r := by simp [l,mem_rows]
  obtain ⟨y,hy,eq⟩ := (farkas M c).mp (by
    rintro ⟨x,h,pos⟩
    let H := blend D x
    have hr (r) (a : active μ W β A r) : rowVal μ H r ≤ 0 := by
      obtain ⟨i,ei⟩ := list_index ((mem r).mpr a)
      rw [← ei,row_blend]; exact h i
    have low i j (z : W i j = 0) : 0 ≤ H i j := by
      have h := hr (.low i j) z; change -H i j ≤ 0 at h; grind only
    have nonpos := compatible_derivative best s (H := H) (by
      refine ⟨fun i j => ?_,fun i j a => low i j (s.zeros i j a),
        fun i j o => hr (.high i j) (.inl o),fun i j no => ?_⟩
      · apply fsum_congr; intro k; dsimp [D, spike]; grind only
      · have lb := (best.1.2.1 i j).1
        have np : ¬0 < W i j := fun p => no (.inl p)
        exact Std.le_antisymm (hr (.high i j) (.inr no)) (low i j (by grind only)))
        (fun t ht => hr (.cap t) ht)
    have cost : fsum (fun k => c k*x k) = (2:R)⁻¹*density μ H := by
      rw [density_blend,← fsum_scale]; exact fsum_congr fun _ => by dsimp [c]; grind only
    rw [cost] at pos; grind only)
  refine ⟨(List.finRange l.length).map (fun i => (y i,l.get i)),?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨hy i,(mem _).mp (List.get_mem ..)⟩
  · intro e; obtain ⟨k,hk⟩ := list_index (mem_pairs e)
    rw [atoms_map,← hk]; exact eq k

private def marks (u : List (R × Row K)) : List (R × Triple K) :=
  u.filterMap fun z => match z.2 with
    | .cap t => some (z.1,t)
    | _ => none

private def capOnly (f : Triple K → R) : Row K → R
  | .cap t => f t
  | _ => 0

private theorem marks_test (u : List (R × Row K)) (f : Triple K → R) :
    atoms (marks u) f = atoms u (capOnly f) := by
  induction u with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨b,r⟩ := z
    cases r <;> simp only [marks,List.filterMap_cons,atoms,List.foldr_cons,capOnly] at ih ⊢ <;>
      grind only

private theorem atoms_mono {I : Type} (u : List (R × I)) {f g : I → R}
    (h : ∀ z ∈ u, 0 ≤ z.1 ∧ f z.2 ≤ g z.2) : atoms u f ≤ atoms u g := by
  induction u with
  | nil => exact Std.le_refl _
  | cons z zs ih =>
    have a := h z (by simp)
    exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left a.2 a.1)
      (ih (fun v hv => h v (by simp [hv])))

structure PairSigns (W : Kernel K R) (A : Mask K) (p : Fin K → R) : Prop where
  occupied : ∀ i j, 0 < W i j → p i+p j ≤ 1
  nonfull : ∀ i j, Allowed W A i j → W i j < 1 → 1 ≤ p i+p j

theorem PairSigns.fractional {W : Kernel K R} {A : Mask K} {p : Fin K → R}
    (h : PairSigns W A p) {i j : Fin K} (lo : 0 < W i j) (hi : W i j < 1) :
    p i+p j = 1 := Std.le_antisymm (h.occupied i j lo) (h.nonfull i j (.inl lo) hi)

theorem PairSigns.full {W : Kernel K R} {A : Mask K} {p : Fin K → R}
    (h : PairSigns W A p) {i j : Fin K} (one : W i j = 1) : p i+p j ≤ 1 :=
  h.occupied i j (by rw [one]; exact OrderedRing.zero_lt_one)

theorem PairSigns.zero {μ : Fin K → R} {W : Kernel K R} {β : R} {A : Mask K} {p : Fin K → R}
    (h : PairSigns W A p) (s : Compatible μ W β A) {i j : Fin K} (a : A i j) : 1 ≤ p i+p j :=
  h.nonfull i j (.inr a) (by rw [s.zeros i j a]; exact OrderedRing.zero_lt_one)

theorem compatible_marks {μ : Fin K → R} (hp : ∀ i, 0 < μ i) {W : Kernel K R}
    {β : R} {A : Mask K} (best : IsMaximizer μ (FeasibleStep K μ β) W)
    (s : Compatible μ W β A) : ∃ w : List (R × Triple K),
      (∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) ∧ PairSigns W A (price μ w) := by
  obtain ⟨u,hu,eq⟩ := row_dual best s
  refine ⟨marks u,?_,?_⟩
  · intro z hz
    obtain ⟨⟨b,r⟩,hr,he⟩ := List.mem_filterMap.mp hz
    have h := hu (b,r) hr
    cases r <;> simp only [Option.some.injEq,reduceCtorEq] at he
    subst z; exact h
  · have eval (i j : Fin K) : atoms u (rowVal μ (spike (i,j))) = μ i*μ j := by
      have v := spike_paid μ (fun _ => 1) (i,j)
      simp only [Semiring.one_mul] at v
      change density μ (spike (i,j)) = _ at v
      rw [eq,v]; grind only
    let pay := fun e t => slots t (degree μ (spike e))
    have value (i j : Fin K) : atoms u (capOnly (pay (i,j))) =
        μ i*μ j*(price μ (marks u) i+price μ (marks u) j) := by
      rw [← marks_test,← marginal_test μ hp]; exact spike_paid μ _ (i,j)
    have flip := allowed_symm best.1.1 s.symm
    constructor
    · intro i j pos
      have le := atoms_mono u (f := capOnly (pay (i,j))) (g := rowVal μ (spike (i,j))) (by
        rintro ⟨b,r⟩ hz; have h := hu (b,r) hz; refine ⟨h.1,?_⟩
        cases r with
        | low k l =>
          have z : W k l = 0 := h.2
          change 0 ≤ -spike (i,j) k l
          rw [spike_off (by
            rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
            · rw [z] at pos; exact Std.lt_irrefl pos
            · rw [best.1.1 _ _,z] at pos; exact Std.lt_irrefl pos)]
          grind only
        | high k l => exact spike_nonneg _ _ _
        | cap _ => exact Std.le_refl _)
      rw [eval,value] at le
      apply Std.not_lt.mp; intro bad
      have := OrderedRing.mul_lt_mul_of_pos_left bad (OrderedRing.mul_pos (hp i) (hp j))
      grind only
    · intro i j avail hi
      have le := atoms_mono u (f := rowVal μ (spike (i,j))) (g := capOnly (pay (i,j))) (by
        rintro ⟨b,r⟩ hz; have h := hu (b,r) hz; refine ⟨h.1,?_⟩
        cases r with
        | low k l => have nn := spike_nonneg (i,j) k l; change -spike (i,j) k l ≤ 0; grind only
        | high k l =>
          have act : W k l = 1 ∨ ¬ Allowed W A k l := h.2
          change spike (i,j) k l ≤ 0
          rw [spike_off (by
            rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
            · exact act.elim (Std.ne_of_lt hi) (fun no => no avail)
            · exact act.elim (fun one => (Std.ne_of_lt hi) ((best.1.1 _ _).trans one))
                (fun no => no (flip _ _ avail)))]
          exact Std.le_refl _
        | cap _ => exact Std.le_refl _)
      rw [eval,value] at le
      apply Std.not_lt.mp; intro bad
      have := OrderedRing.mul_lt_mul_of_pos_left bad (OrderedRing.mul_pos (hp i) (hp j))
      grind only

def rotate (t : Triple K) : Triple K := (t.2.1,t.2.2,t.1)

/-- Splitting each atom into its three cyclic orders keeps its three-slot
marginal, even for triples with repeated vertices. -/
def cyclic : List (R × Triple K) → List (R × Triple K)
  | [] => []
  | (b,t)::w => (b/3,t)::(b/3,rotate t)::(b/3,rotate (rotate t))::cyclic w

private theorem cyclic_test (w : List (R × Triple K)) (f : Triple K → R) :
    atoms (cyclic w) f = atoms w (fun t => (f t+f (rotate t)+f (rotate (rotate t)))/3) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨b,t⟩ := z
    change b/3*f t+(b/3*f (rotate t)+(b/3*f (rotate (rotate t))+atoms (cyclic w) f)) = _
    rw [ih]
    change _ = b*((f t+f (rotate t)+f (rotate (rotate t)))/3)+
      atoms w (fun v => (f v+f (rotate v)+f (rotate (rotate v)))/3)
    grind only

theorem cyclic_weight (w : List (R × Triple K)) (t : Triple K) :
    weightAt (cyclic w) (rotate t) = weightAt (cyclic w) t := by
  have three (u : Triple K) : rotate (rotate (rotate u)) = u := rfl
  have rotEq (u v : Triple K) : rotate u=v ↔ u=rotate (rotate v) :=
    ⟨fun h => (three u).symm.trans (congrArg (fun x => rotate (rotate x)) h),
      fun h => (congrArg rotate h).trans (three v)⟩
  unfold weightAt; rw [cyclic_test,cyclic_test]; apply congrArg (atoms w)
  funext u; simp only [rotEq,three]; grind only

private theorem cyclic_slots (w : List (R × Triple K)) (f : Fin K → R) :
    atoms (cyclic w) (fun t => slots t f) = atoms w (fun t => slots t f) := by
  rw [cyclic_test]; apply congrArg (atoms w)
  funext t; unfold slots rotate; grind only

theorem cyclic_price (μ : Fin K → R) (w : List (R × Triple K)) (i : Fin K) :
    price μ (cyclic w) i = price μ w i := by unfold price marginal; rw [cyclic_slots]

private theorem tight_rotate {μ : Fin K → R} {W : Kernel K R} {β : R} {t : Triple K}
    (h : Tight μ W β t) : Tight μ W β (rotate t) := by
  refine ⟨⟨h.1.2.1,h.1.2.2,h.1.1⟩,?_⟩
  have e := h.2; unfold slots rotate at *; grind only

private theorem cyclic_support {μ : Fin K → R} {W : Kernel K R} {β : R}
    (w : List (R × Triple K)) (s : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) :
    ∀ z ∈ cyclic w, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
  induction w with
  | nil => simp [cyclic]
  | cons z w ih =>
    obtain ⟨b,t⟩ := z
    have h := s (b,t) (by simp)
    have nn : 0 ≤ b/3 := by have hb : 0 ≤ b := h.1; grind only
    intro v hv; simp only [cyclic,List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · exact ⟨nn,h.2⟩
    · exact ⟨nn,tight_rotate h.2⟩
    · exact ⟨nn,tight_rotate (tight_rotate h.2)⟩
    · exact ih (fun z hz => s z (by simp [hz])) _ hv

private theorem first_row (w : List (R × Triple K)) (a : Fin K) :
    (fsum fun j => fsum fun k => weightAt w (a,j,k)) = atoms w (fun t => delta a t.1) := by
  rw [← table_test]; unfold tripleIntegral
  symm
  rw [fsum_congr (g := fun i => if a=i then fsum (fun j => fsum fun k => weightAt w (a,j,k))
    else 0) (fun i => ?_),fsum_indicator]
  by_cases e : a=i
  · subst i; simp only [delta,ite_true,Semiring.mul_one]
  · simp only [delta,e,ite_false,Semiring.mul_zero,fsum_const]

private theorem scale_atoms {I : Type} (w : List (R × I)) (a : R) (f : I → R) :
    atoms w (fun i => a*f i) = a*atoms w f := by
  induction w with
  | nil => change 0 = a*0; grind only
  | cons z w ih =>
    change z.1*(a*f z.2)+atoms w (fun i => a*f i) = a*(z.1*f z.2+atoms w f)
    rw [ih]; grind only

theorem cyclic_first_price (μ : Fin K → R) (w : List (R × Triple K)) (i : Fin K) :
    price μ (cyclic w) i = (3/μ i)*(fsum fun j => fsum fun k => weightAt (cyclic w) (i,j,k)) := by
  rw [cyclic_price,first_row,cyclic_test]
  have eq : (fun t : Triple K => (delta i t.1+delta i (rotate t).1+
      delta i (rotate (rotate t)).1)/3) = (fun t => (3:R)⁻¹*slots t (delta i)) :=
    funext fun _ => by unfold rotate slots; grind only
  rw [eq,scale_atoms]
  change (atoms w (fun t => slots t (delta i)))/μ i = _
  simp only [Field.div_eq_mul_inv]; grind only

def blockedLow (W : Kernel K R) (A : Mask K) (p : Fin K → R) (a i : Fin K) : R :=
  if Allowed W A a i then 0 else MasterGlue.posPart (1-p a-p i)

structure FaceStarInputs (μ : Fin K → R) (one : fsum μ=1) (W : Kernel K R)
    (A : Mask K) (w : List (R × Triple K)) (a : Fin K) : Prop where
  windows : (anchorStar μ one W w a).oldWindowPrice (price μ w)
  box : ∀ i, 0 ≤ W a i ∧ W a i ≤ 1
  occupied : ∀ i, 0 < W a i → price μ w a+price μ w i ≤ 1
  nonfull : ∀ i, Allowed W A a i → W a i < 1 → 1 ≤ price μ w a+price μ w i
  total : mean μ (price μ w) = 3*totalMarkedMass w

/-- Original windows, original row cost, and original probability mean. The
missing cheap spokes contribute exactly `blockedLow` to the unmasked integrals. -/
structure FaceStarLaws (μ : Fin K → R) (one : fsum μ=1) (W : Kernel K R)
    (A : Mask K) (w : List (R × Triple K)) (a : Fin K) : Prop where
  windows : (anchorStar μ one W w a).oldWindowPrice (price μ w)
  filling : ∀ i, (Allowed W A a i → price μ w i < 1-price μ w a → W a i=1) ∧
    (1-price μ w a < price μ w i → W a i=0)
  gamma : rowCost μ W (price μ w) a-price μ w a*degree μ W a+
    mean μ (blockedLow W A (price μ w) a) =
    mean μ (fun i => MasterGlue.posPart (1-price μ w a-price μ w i))
  excess : mean μ (fun i => MasterGlue.posPart (price μ w i-(1-price μ w a))) =
    rowCost μ W (price μ w) a-price μ w a*degree μ W a+3*totalMarkedMass w-(1-price μ w a)+
    mean μ (blockedLow W A (price μ w) a)

theorem face_star_filling {μ : Fin K → R} {one : fsum μ=1} {W : Kernel K R} {A : Mask K}
    {w : List (R × Triple K)} {a : Fin K} (h : FaceStarInputs μ one W A w a) :
    FaceStarLaws μ one W A w a := by
  let p := price μ w
  let q := p a
  let gap := blockedLow W A p a
  let low := fun i => MasterGlue.posPart (1-q-p i)
  have point i : (Allowed W A a i → p i < 1-q → W a i=1) ∧
      (1-q < p i → W a i=0) ∧ W a i*(1-q-p i)+gap i=low i := by
    by_cases e : Allowed W A a i
    · have hp := MasterGlue.s2_star_pointwise (p i) q (W a i) (h.box i) (h.occupied i)
        (h.nonfull i e)
      refine ⟨fun _ => hp.1,hp.2.1,?_⟩
      simp only [gap,blockedLow,e,ite_true,AddCommMonoid.add_zero]; exact hp.2.2
    · have z : W a i = 0 := Std.le_antisymm (Std.not_lt.mp (fun pos => e (.inl pos))) (h.box i).1
      exact ⟨fun yes => (e yes).elim,fun _ => z,by
        simp only [gap,blockedLow,e,ite_false,z,Semiring.zero_mul,AddCommMonoid.zero_add]; rfl⟩
  have gamma : mean μ low = rowCost μ W p a-q*degree μ W a+mean μ gap := by
    rw [show low = (fun i => (W a i*(1-p i)+(-q)*W a i)+gap i) from funext (fun i => by
      rw [← (point i).2.2]; grind only),mean_add,mean_add,mean_scale]
    unfold rowCost degree; grind only
  refine ⟨h.windows,fun i => ⟨(point i).1,(point i).2.1⟩,gamma.symm,?_⟩
  have balance i : MasterGlue.posPart (p i-(1-q)) = (low i+p i)+(q-1) := by
    unfold low MasterGlue.posPart
    split <;> split <;> grind only
  change mean μ (fun i => MasterGlue.posPart (p i-(1-q))) = _
  rw [funext balance,mean_add,mean_add,mean_const μ one,gamma]
  have ht : mean μ p = 3*totalMarkedMass w := h.total
  rw [ht]; dsimp only [p,q,gap]; grind only

/-- Exactly when the original, unmasked star laws can be recovered at this
anchor, without changing its price, degree, row cost, or total mark. -/
theorem imported_star_iff {μ : Fin K → R} {one : fsum μ=1} {W : Kernel K R} {A : Mask K}
    {w : List (R × Triple K)} {a : Fin K} (h : FaceStarInputs μ one W A w a) :
    MasterGlue.StarLaws (anchorStar μ one W w a) (degree μ W a)
      (rowCost μ W (price μ w) a) (totalMarkedMass w) ↔
      ∀ i, ¬Allowed W A a i → 1 ≤ price μ w a+price μ w i := by
  constructor
  · intro stars i blocked
    apply Std.not_lt.mp; intro cheap
    have fill := (stars.filling i trivial).1
    change (price μ w i < 1-price μ w a → W a i=1) at fill
    have full := fill (by grind only)
    exact blocked (.inl (by rw [full]; exact OrderedRing.zero_lt_one))
  · intro blocked
    apply MasterGlue.s2_star_filling
    refine ⟨h.windows,fun i _ => ⟨h.box i,h.occupied i,fun nf => ?_⟩,trivial,trivial,trivial,
      rfl,rfl,h.total⟩
    exact (Classical.em (Allowed W A a i)).elim (fun yes => h.nonfull i yes nf) (blocked i)

structure FaceKKT (μ : Fin K → R) (one : fsum μ=1) (W : Kernel K R) (β : R)
    (A : Mask K) (w : List (R × Triple K)) : Prop where
  support : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2
  table : ∀ t, 0 ≤ weightAt w t ∧ (¬ Tight μ W β t → weightAt w t=0)
  rotation : ∀ t, weightAt w (rotate t) = weightAt w t
  prices : ∀ i, 0 ≤ price μ w i ∧ price μ w i =
    (3/μ i)*(fsum fun j => fsum fun k => weightAt w (i,j,k))
  signs : PairSigns W A (price μ w)
  total : totalMarkedMass w = tripleIntegral (weightAt w) (fun _ => 1)
  balance : mean μ (price μ w) = 3*totalMarkedMass w
  paid : mean μ (fun i => price μ w i*degree μ W i) = β*totalMarkedMass w
  anchors : ∀ a, FaceStarInputs μ one W A w a ∧ FaceStarLaws μ one W A w a

private theorem assemble {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ=1)
    {W : Kernel K R} {β : R} {A : Mask K} (box : Box W) {w : List (R × Triple K)}
    (supp : ∀ z ∈ w, 0 ≤ z.1 ∧ Tight μ W β z.2) (signs : PairSigns W A (price μ w)) :
    FaceKKT μ one W β A (cyclic w) := by
  let v := cyclic w
  have hv := cyclic_support w supp
  have sg : PairSigns W A (price μ v) := by rw [show price μ v = price μ w from funext (cyclic_price μ w)]; exact signs
  have total := mean_price μ hp v
  refine ⟨hv,table_support μ W β v hv,cyclic_weight w,fun i =>
    ⟨price_nonnegative μ hp v (fun z hz => (hv z hz).1) i,cyclic_first_price μ w i⟩,
    sg,(table_test v (fun _ => 1)).symm,total,paid_degree μ hp W β v (fun z hz => (hv z hz).2),?_⟩
  intro a
  have inputs : FaceStarInputs μ one W A v a := ⟨marginal_test μ hp v,box a,sg.occupied a,
    sg.nonfull a,total⟩
  exact ⟨inputs,face_star_filling inputs⟩

/-- Every global maximizer, every jointly admissible set, one measure for all
its pairs and anchors. There is no qualification on the maximizer. -/
theorem kkt_on_every_compatible_face {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ=1)
    {W : Kernel K R} {β : R} (best : IsMaximizer μ (FeasibleStep K μ β) W)
    {A : Mask K} (s : Compatible μ W β A) : ∃ w, FaceKKT μ one W β A w := by
  obtain ⟨w,hs,signs⟩ := compatible_marks hp best s
  exact ⟨cyclic w,assemble hp one best.1.2.1 hs signs⟩

theorem unconditional_admissible_kkt {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ=1)
    {W : Kernel K R} {β : R} (best : IsMaximizer μ (FeasibleStep K μ β) W) :
    ∃ w, FaceKKT μ one W β (AdmissibleZero μ W β) w :=
  kkt_on_every_compatible_face hp one best (admissible_compatible μ W β)

theorem attained_admissible_kkt (μ : Fin K → R) (hp : ∀ i, 0 < μ i) (one : fsum μ=1)
    (β : R) : ∃ W w, IsMaximizer μ (FeasibleStep K μ β) W ∧
      FaceKKT μ one W β (AdmissibleZero μ W β) w := by
  obtain ⟨W,best⟩ := feasible_maximizer μ hp one β
  obtain ⟨w,c⟩ := unconditional_admissible_kkt hp one best
  exact ⟨W,w,best,c⟩

theorem FaceKKT.mass_identity {μ : Fin K → R} {one : fsum μ=1} {W : Kernel K R} {β : R}
    {A : Mask K} {w : List (R × Triple K)} (c : FaceKKT μ one W β A w) :
    (fsum fun i => μ i*price μ w i) = 3*(fsum fun i => fsum fun j => fsum fun k => weightAt w (i,j,k)) := by
  have h := c.balance; rw [c.total] at h
  simpa only [mean,tripleIntegral,Semiring.mul_one] using h

theorem single_pair_kkt {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ=1)
    {W : Kernel K R} {β : R} (best : IsMaximizer μ (FeasibleStep K μ β) W)
    {i j : Fin K} (localZero : SingleZero μ W β i j) :
    ∃ w, FaceKKT μ one W β (insertPair (fun _ _ => False) i j) w ∧
      1 ≤ price μ w i+price μ w j := by
  have s := (insert_compatible_iff best.1.1 (empty_compatible μ W β) i j).mpr localZero
  obtain ⟨w,c⟩ := kkt_on_every_compatible_face hp one best s
  exact ⟨w,c,c.signs.zero s (.inr (.inl ⟨rfl,rfl⟩))⟩

theorem compatible_ray_iff {μ : Fin K → R} {W H : Kernel K R} {β : R} {A : Mask K}
    (f : FeasibleStep K μ β W) (s : Compatible μ W β A) (b : BoxDirection W A H) :
    SmallSteps (fun ε => FeasibleStep K μ β (perturb W H ε)) ↔
      ∀ t, Tight μ W β t → slots t (degree μ H) ≤ 0 := by
  refine ⟨fun h t ht => ?_,compatible_ray f s b⟩
  have caps := ((feasible_ray_iff f).mp h).2.2.2
  exact (caps t ⟨.inl ht.1.1,.inl ht.1.2.1,.inl ht.1.2.2⟩).2 ht.2

theorem positive_mass_of_allowed_nonfull {μ : Fin K → R} (hp : ∀ i, 0 < μ i)
    {one : fsum μ=1} {W : Kernel K R} {β : R} {A : Mask K} {w : List (R × Triple K)}
    (c : FaceKKT μ one W β A w) {i j : Fin K} (allowed : Allowed W A i j) (nf : W i j < 1) :
    0 < totalMarkedMass w := by
  have lower := c.signs.nonfull i j allowed nf
  have vertex : ∃ k, 0 < price μ w k := by
    by_cases h : 0 < price μ w i
    · exact ⟨i,h⟩
    · exact ⟨j,by grind only⟩
  obtain ⟨k,hk⟩ := vertex
  have pos : 0 < mean μ (price μ w) := (fsum_pos_iff
    (fun i => OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (c.prices i).1)).mpr
      ⟨k,OrderedRing.mul_pos (hp k) hk⟩
  rw [c.balance] at pos; grind only

private theorem lower_mass {μ : Fin K → R} (hp : ∀ i, 0 < μ i) :
    ∃ r : R, 0 < r ∧ ∀ i, r ≤ μ i := by
  have aux (l : List (Fin K)) : ∃ r : R, 0 < r ∧ ∀ i ∈ l, r ≤ μ i := by
    induction l with
    | nil => exact ⟨1,OrderedRing.zero_lt_one,by simp⟩
    | cons i l ih =>
      obtain ⟨r,hr,h⟩ := ih
      rcases Std.le_total (a := r) (b := μ i) with le | le
      · exact ⟨r,hr,fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ le) (h j)⟩
      · exact ⟨μ i,hp i,fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ Std.le_refl _)
          (fun hm => Std.le_trans le (h j hm))⟩
  obtain ⟨r,hr,h⟩ := aux (List.finRange K)
  exact ⟨r,hr,fun i => h i (List.mem_finRange _)⟩

/-- Exact positive-mass criterion. In the purely saturated case put a small
atom on one tight triangle; its prices are at most a half on every vertex. -/
theorem positive_mass_iff_tight {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ=1)
    {W : Kernel K R} {β : R} (best : IsMaximizer μ (FeasibleStep K μ β) W) {A : Mask K}
    (s : Compatible μ W β A) :
    (∃ w, FaceKKT μ one W β A w ∧ 0 < totalMarkedMass w) ↔ ∃ t, Tight μ W β t := by
  constructor
  · rintro ⟨w,c,pos⟩
    cases w with
    | nil => exact (Std.lt_irrefl (show (0:R)<0 from pos)).elim
    | cons z zs => exact ⟨z.2,(c.support z (by simp)).2⟩
  · rintro ⟨t,ht⟩
    obtain ⟨w,c⟩ := kkt_on_every_compatible_face hp one best s
    by_cases movable : ∃ i j, Allowed W A i j ∧ W i j < 1
    · obtain ⟨i,j,a,nf⟩ := movable
      exact ⟨w,c,positive_mass_of_allowed_nonfull hp c a nf⟩
    · obtain ⟨r,hr,small⟩ := lower_mass hp
      let v : List (R × Triple K) := [(r/6,t)]
      have supp : ∀ z ∈ v, 0 ≤ z.1 ∧ Tight μ W β z.2 := by
        intro z hz; obtain rfl := List.mem_singleton.mp hz
        exact ⟨by change 0 ≤ r/6; grind only,ht⟩
      have upper i : price μ v i ≤ 1/2 := by
        have d (k : Fin K) : delta i k ≤ 1 := by unfold delta; split <;> grind only
        have bound : slots t (delta i) ≤ 3 := by
          have := d t.1; have := d t.2.1; have := d t.2.2; unfold slots; grind only
        have h := OrderedRing.mul_le_mul_of_nonneg_left bound (show 0 ≤ r/6 by grind only)
        have prod := Field.div_mul_cancel (x := marginal v i) (y := μ i) (by have := hp i; grind only)
        have eq : marginal v i = (r/6)*slots t (delta i) := by
          change r/6*slots t (delta i)+0=_; grind only
        change price μ v i*μ i = marginal v i at prod
        rw [eq] at prod; apply Std.not_lt.mp; intro bad
        have := OrderedRing.mul_lt_mul_of_pos_right bad (hp i); have := small i; grind only
      have sg : PairSigns W A (price μ v) :=
        ⟨fun i j _ => by have := upper i; have := upper j; grind only,
          fun i j a nf => (movable ⟨i,j,a,nf⟩).elim⟩
      refine ⟨cyclic v,assemble hp one best.1.2.1 supp sg,?_⟩
      change 0 < (r/6/3)*1+((r/6/3)*1+((r/6/3)*1+0)); grind only

private theorem mean_mono {μ f g : Fin K → R} (hp : ∀ i, 0 < μ i) (h : ∀ i, f i ≤ g i) :
    mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (hp i))

private theorem swap_mean (μ : Fin K → R) (f : Fin K → Fin K → R) :
    mean μ (fun i => mean μ (f i)) = mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (μ i) (fun j => μ j*f i j)).symm),fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

/-- Weighted, fractional Mantel. No equal-cell or rational approximation, cap,
or optimality is needed; a positive loop counts as an occupied triple. -/
theorem occupied_above_half {μ : Fin K → R} (hp : ∀ i, 0 < μ i) (one : fsum μ=1)
    {W : Kernel K R} (sw : Symmetric W) (box : Box W) (high : 1/2 < density μ W) :
    ∃ t, Occupied W t := by
  apply byContradiction; intro no
  let d := degree μ W
  have edge i j (e : 0 < W i j) : d i+d j ≤ 1 := by
    have point k : W i k+W j k ≤ 1 := by
      have noBoth (ik : 0 < W i k) (jk : 0 < W j k) : False :=
        no ⟨(i,j,k),e,jk,sw i k ▸ ik⟩
      have := box i k; have := box j k; grind only
    have h := mean_mono hp point
    rw [mean_add,mean_const μ one] at h; exact h
  have point i j : W i j*(d i+d j) ≤ W i j := by
    by_cases pos : 0 < W i j
    · simpa only [Semiring.mul_one] using
        OrderedRing.mul_le_mul_of_nonneg_left (edge i j pos) (Std.le_of_lt pos)
    · have lo := (box i j).1; have z : W i j=0 := by grind only
      rw [z,Semiring.zero_mul]; exact Std.le_refl _
  have h := mean_mono hp (fun i => mean_mono hp (point i))
  have splitRow i : mean μ (fun j => W i j*(d i+d j)) =
      d i*d i+mean μ (fun j => d j*W i j) := by
    rw [show (fun j => W i j*(d i+d j)) = (fun j => d i*W i j+d j*W i j)
      from funext (fun _ => by grind only),mean_add,mean_scale]; rfl
  rw [funext splitRow,mean_add,swap_mean μ (fun i j => d j*W i j)] at h
  have symRow j : mean μ (fun i => d j*W i j) = d j*d j := by
    rw [show (fun i => d j*W i j) = (fun i => d j*W j i) from funext (fun i => by rw [sw i j]),
      mean_scale]; rfl
  rw [funext symRow] at h
  change mean μ (fun i => d i*d i)+mean μ (fun i => d i*d i) ≤ mean μ d at h
  have sq : 0 ≤ mean μ (fun i => (d i-(1/2))^2) := fsum_nonneg fun i =>
    OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) OrderedRing.sq_nonneg
  rw [show (fun i => (d i-1/2)^2) = (fun i => (d i*d i+(-1)*d i)+(1/4))
    from funext (fun _ => by grind only),mean_add,mean_add,mean_scale,mean_const μ one] at sq
  change 1/2 < mean μ d at high; grind only

namespace TwoControl
open StepGraphonMaximizationToKKT.TwoCell

private theorem half (i : Fin 2) : degree mass cross i = 1/2 := by
  have c : i=0 ∨ i=1 := by omega
  rcases c with rfl | rfl
  · change (1/2:R)*0+((1/2)*1+0)=1/2; grind only
  · change (1/2:R)*1+((1/2)*0+0)=1/2; grind only

theorem none_admissible (i j : Fin 2) : ¬AdmissibleZero mass cross (4/3) i j := by
  intro a
  have h := single_iff.mp (admissible_single unique_maximum.1.1.1 a)
  by_cases e : i=j
  · have lt := h.2.2.1 e; rw [half] at lt; grind only
  · have z := h.1; simp only [cross,e,ite_false] at z; grind only

theorem control : IsMaximizer mass (FeasibleStep 2 mass (4/3)) cross ∧
    density mass cross = 1/2 ∧ FaceKKT mass probability.2 cross (4/3)
      (AdmissibleZero mass cross (4/3)) [] ∧ totalMarkedMass (n := 2) (F := R) [] = 0 ∧
    (∀ i, price mass [] i=0) ∧ price mass [] 0+price mass [] 1 ≤ 1 := by
  have zero i : price mass [] i=0 := by
    change (0:R)/mass i=0; rw [Field.div_eq_mul_inv,Semiring.zero_mul]
  refine ⟨unique_maximum.1,?_,?_,rfl,zero,by rw [zero,zero]; grind only⟩
  · unfold density; rw [funext half,mean_const mass probability.2]
  · apply assemble (w := []) probability.1 probability.2 unique_maximum.1.1.2.1 (by simp)
    refine ⟨fun i j _ => by rw [zero,zero]; grind only,fun i j e nf => ?_⟩
    rcases e with pos | a
    · unfold cross at pos nf; split at pos <;> grind only
    · exact (none_admissible i j a).elim

/-- The imported unmasked filling conclusion contradicts the actual zero loop. -/
theorem not_imported_star (a : Fin 2) : ¬ MasterGlue.StarLaws (anchorStar mass probability.2 cross [] a)
    (degree mass cross a) (rowCost mass cross (price mass []) a) (totalMarkedMass (n := 2) []) := by
  intro h
  have fill := (h.filling a trivial).1
  change (price mass [] a < 1-price mass [] a → cross a a=1) at fill
  rw [control.2.2.2.2.1 a] at fill
  have bad := fill (by grind only)
  simp only [cross,ite_true] at bad; grind only

end TwoControl

namespace FourControl
open StepGraphonMaximizationToKKT.FourCell

private theorem half_degree (i : Fin 4) : degree mass kernel i=1/2 := by
  have row (f : Fin 4 → R) : mean mass f=(f 0+f 1+f 2+f 3)/4 := by
    change (1/4:R)*f 0+((1/4)*f 1+((1/4)*f 2+((1/4)*f 3+0)))=_; grind only
  unfold degree; rw [row]
  have ci : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases ci with rfl | rfl | rfl | rfl <;> simp +decide [kernel] <;> grind only

theorem none_admissible (i j : Fin 4) : ¬AdmissibleZero mass kernel (3/2) i j := by
  intro a
  have h := single_iff.mp (admissible_single global_maximum.1.1 a)
  by_cases e : i=j
  · have lt := h.2.2.1 e; rw [half_degree] at lt; grind only
  · have z := h.1; simp only [kernel,e,ite_false] at z; split at z <;> grind only

/-- The new extraction itself supplies the marks; only the already verified
global maximum is needed from the four-cell control. -/
theorem control : IsMaximizer mass (FeasibleStep 4 mass (3/2)) kernel ∧ density mass kernel=1/2 ∧
    ∃ w, FaceKKT mass probability.2 kernel (3/2) (AdmissibleZero mass kernel (3/2)) w ∧
      (∀ i, price mass w i=1/2) ∧ totalMarkedMass w=1/6 ∧
      ∀ a, MasterGlue.StarLaws (anchorStar mass probability.2 kernel w a)
        (degree mass kernel a) (rowCost mass kernel (price mass w) a) (totalMarkedMass w) := by
  obtain ⟨w,c⟩ := unconditional_admissible_kkt probability.1 probability.2 global_maximum
  have edge (i j : Fin 4) (ne : i≠j) : price mass w i+price mass w j=1 := by
    have frac : 0 < kernel i j ∧ kernel i j < 1 := by
      simp only [kernel,ne,ite_false]; split <;> constructor <;> grind only
    exact c.signs.fractional frac.1 frac.2
  have e01 := edge 0 1 (by decide); have e02 := edge 0 2 (by decide)
  have e12 := edge 1 2 (by decide); have e03 := edge 0 3 (by decide)
  have half (i : Fin 4) : price mass w i=1/2 := by
    have ci : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases ci with rfl | rfl | rfl | rfl <;> grind only
  refine ⟨global_maximum,?_,w,c,half,?_,?_⟩
  · unfold density; rw [funext half_degree,mean_const mass probability.2]
  · have e := c.balance; rw [funext half,mean_const mass probability.2] at e; grind only
  · intro a; apply MasterGlue.s2_star_filling
    apply anchored_inputs mass probability.1 probability.2 kernel global_maximum.1.2.1
    intro i j; rw [half,half]; constructor <;> intro _ <;> grind only

end FourControl

namespace Conflict

/-- The sole old edge is 01. Two separately harmless openings to isolated
vertex 2 close a triangle whose old degree sum already exceeds the cap. -/
def mass (_ : Fin 3) : R := 1/3
def W (i j : Fin 3) : R := if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 1 else 0

private theorem positive (i j : Fin 3) : 0 < W i j ↔ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
  unfold W; split <;> grind only

private theorem unequal (i j : Fin 3) (e : i=2 ∨ j=2 ∨ i=j) : W i j=0 := by
  unfold W; split <;> grind only [Fin.ext_iff] <;> omega

private theorem single (i j : Fin 3) (e : i≠j) (touch : i=2 ∨ j=2) : SingleZero mass W (1/2) i j := by
  apply single_iff.mpr
  refine ⟨unequal i j (touch.imp id Or.inl),fun k ik jk => ?_,fun eq => (e eq).elim,
    fun _ loop => ?_,fun _ loop => ?_⟩
  · rcases touch with rfl | rfl
    · rw [unequal 2 k (.inl rfl)] at ik; exact (Std.lt_irrefl ik).elim
    · rw [unequal 2 k (.inl rfl)] at jk; exact (Std.lt_irrefl jk).elim
  · rw [unequal i i (.inr (.inr rfl))] at loop; exact (Std.lt_irrefl loop).elim
  · rw [unequal j j (.inr (.inr rfl))] at loop; exact (Std.lt_irrefl loop).elim

theorem two_openings_conflict : (∀ i, 0 < mass i) ∧ fsum mass=1 ∧ FeasibleStep 3 mass (1/2) W ∧
    SingleZero mass W (1/2) 1 2 ∧ SingleZero mass W (1/2) 2 0 ∧
    ¬ JointSlack mass W (1/2) (SingleZero mass W (1/2)) := by
  have a := single 1 2 (by decide) (.inr rfl)
  have b := single 2 0 (by decide) (.inl rfl)
  have no (i j k : Fin 3) : ¬Occupied W (i,j,k) := by
    rintro ⟨u,v,z⟩
    have h := (positive i j).mp u; have g := (positive j k).mp v; have f := (positive k i).mp z
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  refine ⟨fun _ => by unfold mass; grind only,?_,⟨?_,?_,fun ⟨i,j,k⟩ occ => (no i j k occ).elim⟩,
    a,b,fun s => ?_⟩
  · change (1/3:R)+(1/3+(1/3+0))=1; grind only
  · intro i j; unfold W; split <;> split <;> grind only
  · intro i j; unfold W; split <;> constructor <;> grind only
  · have ex := s (0,1,2) ⟨.inl ((positive 0 1).mpr (.inl ⟨rfl,rfl⟩)),.inr a,.inr b⟩
    have lt := ex.resolve_left (no 0 1 2)
    have sum : slots (0,1,2) (degree mass W) = 2/3 := by
      change ((1/3:R)*0+(1/3*1+(1/3*0+0)))+(1/3*1+(1/3*0+(1/3*0+0)))+
        (1/3*0+(1/3*0+(1/3*0+0)))=2/3; grind only
    rw [sum] at lt; grind only

end Conflict

namespace TightConflict

def mass (i : Fin 4) : R := if i=3 then 3/4 else 1/12
private def hub (i j : Fin 4) := (i=3 ∧ j≠3) ∨ (j=3 ∧ i≠3)
def opens (i j : Fin 4) := (i.val<2 ∧ j=2) ∨ (j.val<2 ∧ i=2)
def W (i j : Fin 4) : R := if i.val+j.val=1 then 1 else if hub i j then 2/3 else 0
def H (i j : Fin 4) : R := if i.val+j.val=1 then -1 else if opens i j then 1 else 0
private def d (i : Fin 4) : R := if i.val<2 then 7/12 else if i=2 then 1/2 else 1/6
private def slope (i : Fin 4) : R := if i=2 then 1/6 else 0

private theorem vals (i : Fin 4) : degree mass W i=d i ∧ degree mass H i=slope i := by
  have row (f : Fin 4 → R) : mean mass f=(f 0+f 1+f 2)/12+3*f 3/4 := by
    change (1/12:R)*f 0+((1/12)*f 1+((1/12)*f 2+((3/4)*f 3+0)))=_; grind only
  unfold degree; rw [row,row]
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases c with rfl | rfl | rfl | rfl <;> simp +decide [W,H,hub,opens,d,slope] <;> grind only

private theorem positive (i j : Fin 4) : 0 < W i j ↔ i.val+j.val=1 ∨ hub i j := by
  unfold W; split <;> first | (split <;> grind only) | grind only

private theorem old (t : Triple 4) (o : Occupied W t) :
    slots t (degree mass W)=4/3 ∧ slots t (degree mass H)=0 := by
  obtain ⟨i,j,k⟩ := t
  have a := (positive i j).mp o.1
  have b := (positive j k).mp o.2.1
  have c := (positive k i).mp o.2.2
  have perm : ∀ i j k : Fin 4, (i.val+j.val=1 ∨ hub i j) → (j.val+k.val=1 ∨ hub j k) →
      (k.val+i.val=1 ∨ hub k i) → (i=0 ∧ j=1 ∧ k=3) ∨ (i=0 ∧ j=3 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=3) ∨ (i=1 ∧ j=3 ∧ k=0) ∨ (i=3 ∧ j=0 ∧ k=1) ∨
      (i=3 ∧ j=1 ∧ k=0) := by unfold hub; decide +kernel
  have cases := perm i j k a b c
  rw [funext (fun u => (vals u).1),funext (fun u => (vals u).2)]
  rcases cases with h | h | h | h | h | h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;>
    simp +decide [slots,d,slope] <;> grind only

private theorem all_single (i j : Fin 4) (e : opens i j) : SingleZero mass W (4/3) i j := by
  have diff : i≠j := by unfold opens at e; omega
  have base : i.val+j.val≠1 := by unfold opens at e; omega
  have nh : ¬hub i j := by unfold hub opens at *; omega
  have loop (u : Fin 4) : W u u=0 := by
    simp [W,hub,show u.val+u.val≠1 by omega]
  refine single_iff.mpr ⟨by simp [W,base,nh],fun k ik jk => ?_,fun eq => (diff eq).elim,
    fun _ pos => by rw [loop] at pos; exact (Std.lt_irrefl pos).elim,
    fun _ pos => by rw [loop] at pos; exact (Std.lt_irrefl pos).elim⟩
  have u := (positive i k).mp ik; have v := (positive j k).mp jk
  unfold opens at e; unfold hub at u v
  have hk : k=3 := by omega
  have cs : (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by omega
  subst k; rw [funext (fun x => (vals x).1)]
  rcases cs with h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> simp +decide [slots,d] <;> grind only

/-- At the same cap as the two-cell control, the singleton-ray union admits
an improving direction even when a nonempty set of old tight constraints is
tested. This is a feasible-base-point example, not a purported maximizer. -/
theorem spurious_combination : (∀ i, 0 < mass i) ∧ fsum mass=1 ∧ FeasibleStep 4 mass (4/3) W ∧
    Tight mass W (4/3) (0,1,3) ∧ (∀ i j, opens i j → SingleZero mass W (4/3) i j) ∧
    BoxDirection W (SingleZero mass W (4/3)) H ∧
    (∀ t, Tight mass W (4/3) t → slots t (degree mass H)=0) ∧
    density mass H=1/72 ∧ CanAppear W H (0,1,2) ∧ slots (0,1,2) (degree mass W)=5/3 ∧
    ¬ SmallSteps (fun ε => FeasibleStep 4 mass (4/3) (perturb W H ε)) := by
  have f : FeasibleStep 4 mass (4/3) W := by
    refine ⟨fun i j => ?_,fun i j => ?_,fun t occ => Std.le_of_eq (old t occ).1⟩
    · have h : hub i j ↔ hub j i := Or.comm
      simp only [W,Nat.add_comm i.val j.val,h]
    · unfold W; split <;> first | (split <;> constructor <;> grind only) | (constructor <;> grind only)
  have occ : Occupied W (0,1,3) := by unfold Occupied; simp +decide [W,hub]; grind only
  have app : CanAppear W H (0,1,2) := by unfold CanAppear; simp +decide [W,H,hub,opens]; grind only
  have over : slots (0,1,2) (degree mass W)=5/3 := by
    rw [funext (fun x => (vals x).1)]; simp +decide [slots,d]; grind only
  refine ⟨fun i => by unfold mass; split <;> grind only,?_,f,⟨occ,(old _ occ).1⟩,all_single,
    ⟨?_,?_,?_,?_⟩,fun t ht => (old t ht.1).2,?_,app,over,?_⟩
  · change (1/12:R)+(1/12+(1/12+(3/4+0)))=1; grind only
  · intro i j
    have h : opens i j ↔ opens j i := Or.comm
    simp only [H,Nat.add_comm i.val j.val,h]
  · intro i j e
    have z := e.1
    by_cases b : i.val+j.val=1
    · simp only [W,b,ite_true] at z; grind only
    · simp only [H,b,ite_false]; split <;> grind only
  · intro i j full
    by_cases b : i.val+j.val=1
    · simp only [H,b,ite_true]; grind only
    · simp only [W,b,ite_false] at full; split at full <;> grind only
  · intro i j n
    have nb : ¬i.val+j.val=1 := fun b => n (.inl ((positive i j).mpr (.inl b)))
    have ne : ¬opens i j := fun op => n (.inr (all_single i j op))
    simp only [H,nb,ne,ite_false]
  · unfold density; rw [funext (fun x => (vals x).2)]
    change (1/12:R)*0+(1/12*0+(1/12*(1/6)+(3/4*0+0)))=1/72; grind only
  · intro steps
    have le := (((feasible_ray_iff f).mp steps).2.2.2 (0,1,2) app).1
    rw [over] at le; grind only

end TightConflict

namespace MassControl

/-- Density above half alone does not force any tight mark, even at a global
maximum. The one-cell full kernel has slack when the cap is four. -/
theorem slack_full : let μ := fun _ : Fin 1 => (1:R)
    let W := fun _ _ : Fin 1 => (1:R)
    (∀ i, 0 < μ i) ∧ fsum μ=1 ∧ IsMaximizer μ (FeasibleStep 1 μ 4) W ∧ 1/2 < density μ W ∧
    ∀ w : List (R × Triple 1), (∀ z ∈ w, Tight μ W 4 z.2) → totalMarkedMass w=0 := by
  dsimp only
  let μ := fun _ : Fin 1 => (1:R)
  let W := fun _ _ : Fin 1 => (1:R)
  have one : fsum μ=1 := by change (1:R)+0=1; grind only
  have d (i : Fin 1) : degree μ W i=1 := mean_const μ one 1
  have den : density μ W=1 := by unfold density; rw [funext d,mean_const μ one]
  have e (t : Triple 1) : slots t (degree μ W)=3 := by simp only [slots,d]; grind only
  refine ⟨fun _ => OrderedRing.zero_lt_one,one,⟨⟨fun _ _ => rfl,fun _ _ => ⟨by grind only,Std.le_refl _⟩,
    fun t _ => by have := e t; grind only⟩,?_⟩,by change 1/2 < density μ W; rw [den]; grind only,?_⟩
  · intro U u; change density μ U ≤ density μ W; rw [den]
    have de (i : Fin 1) : degree μ U i ≤ 1 := by
      have := mean_mono (μ := μ) (fun _ => OrderedRing.zero_lt_one) (fun j => (u.2.1 i j).2)
      rwa [mean_const μ one] at this
    have h := mean_mono (μ := μ) (fun _ => OrderedRing.zero_lt_one) de
    rwa [mean_const μ one] at h
  · intro w supp
    cases w with
    | nil => rfl
    | cons z zs =>
      have bad : slots z.2 (degree μ W) = 4 := (supp z (by simp)).2
      rw [e] at bad; grind only

end MassControl

set_option pp.fullNames true
set_option format.width 240

end Erdos1033.UnconditionalAdmissibleKKT
