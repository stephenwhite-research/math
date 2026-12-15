import Std

/-!
Finite graphs, exact equal-cell thinning, and a rounded butterfly at the
algebraic (not decimal-rounded) coefficient. Only the continuous lower
bound is an input. All sums use whole-graph degrees.
-/

set_option autoImplicit false
set_option Elab.async false
namespace Erdos1033.FiniteBridge
open Lean.Grind

private def ns {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + ns xs f

private theorem list_ns {α : Type} (xs : List α) (f : α → Nat) : ns xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ns,List.map_cons,List.sum_cons,ih]

private def rs {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | x :: xs, f => f x + rs xs f

private theorem castSum {α : Type} (xs : List α) (f : α → Nat) :
    (ns xs f : Rat) = rs xs (fun x => (f x : Rat)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ns, rs, Rat.natCast_add, ih]

private theorem rcongr {α : Type} (xs : List α) {f g : α → Rat}
    (h : ∀ x ∈ xs, f x = g x) : rs xs f = rs xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [rs, rs, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem rmono {α : Type} (xs : List α) {f g : α → Rat}
    (h : ∀ x ∈ xs, f x ≤ g x) : rs xs f ≤ rs xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    exact OrderedAdd.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem rconst {α : Type} (xs : List α) (k : Rat) :
    rs xs (fun _ => k) = xs.length*k := by
  induction xs with
  | nil => simp [rs]
  | cons x xs ih => simp only [rs, ih, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]; grind

private theorem nonnegSum {α : Type} (xs : List α) {f : α → Rat} (h : ∀ i, 0 ≤ f i) :
    0 ≤ rs xs f := by
  have a := rmono xs (f := fun _ => 0) (fun i _ => h i)
  simpa only [rconst,Rat.mul_zero] using a

private theorem posSum {α : Type} (xs : List α) {f : α → Rat} (h : ∀ i, 0 ≤ f i) :
    0 < rs xs f ↔ ∃ i ∈ xs, 0 < f i := by
  induction xs with
  | nil => simp [rs]
  | cons a xs ih =>
    have tail := nonnegSum xs h
    have head := h a
    simp only [rs,List.mem_cons]
    constructor
    · intro s
      by_cases good : 0 < f a
      · exact ⟨a,.inl rfl,good⟩
      · obtain ⟨i,hi,fi⟩ := ih.mp (by grind only)
        exact ⟨i,.inr hi,fi⟩
    · rintro ⟨i,rfl|mem,p⟩
      · grind only
      · have := ih.mpr ⟨i,mem,p⟩; grind only

private theorem radd {α : Type} (xs : List α) (f g : α → Rat) :
    rs xs (fun x => f x + g x) = rs xs f + rs xs g := by
  induction xs with
  | nil => simp only [rs]; grind only
  | cons x xs ih => simp only [rs, ih]; grind only

private theorem rscale {α : Type} (xs : List α) (k : Rat) (f : α → Rat) :
    rs xs (fun x => k*f x) = k*rs xs f := by
  induction xs with
  | nil => simp [rs]
  | cons x xs ih => simp only [rs, ih, Rat.mul_add]

private theorem rswap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    rs xs (fun x => rs ys (f x)) = rs ys (fun y => rs xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [rs, rconst]
  | cons x xs ih => simp only [rs, ih, radd]

private def bit (b : Bool) : Nat := if b then 1 else 0

/-- An arbitrary symmetric, loop-free Boolean adjacency matrix on `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

private def pairs {α : Type} (A : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => ns xs (fun y => bit (A x y)) + pairs A xs

private theorem hand {α : Type} (A : α → α → Bool) (sym : ∀ x y, A x y = A y x)
    (loop : ∀ x, A x x = false) (xs : List α) :
    rs xs (fun x => rs xs (fun y => (bit (A x y) : Rat))) = 2*(pairs A xs : Rat) := by
  induction xs with
  | nil => simp only [rs, pairs]; grind only
  | cons x xs ih =>
    simp only [rs, radd, loop, pairs, Rat.natCast_add, castSum]
    rw [rcongr xs (f := fun y => (bit (A y x) : Rat)) (g := fun y => (bit (A x y) : Rat))
      (fun y _ => by rw [sym y x]), ih]
    change 0 + _ + _ = _
    grind only

namespace SimpleGraph
variable {n : Nat} (G : SimpleGraph n)

def degree (i : Fin n) := ns (List.finRange n) (fun j => bit (G.adj i j))
def edgeCount := pairs G.adj (List.finRange n)
def degreeSum := ns (List.finRange n) G.degree
def Triangle (i j k : Fin n) := G.adj i j = true ∧ G.adj j k = true ∧ G.adj k i = true
def score (i j k : Fin n) := G.degree i + G.degree j + G.degree k

theorem degree_eq_sum (i : Fin n) :
    G.degree i = ((List.finRange n).map fun j => if G.adj i j then (1 : Nat) else 0).sum :=
  list_ns ..

theorem degreeSum_eq_sum : G.degreeSum = ((List.finRange n).map G.degree).sum := list_ns ..

private def mx {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => max (f x) (mx xs f)

private theorem mxle {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    mx xs f ≤ k ↔ ∀ x ∈ xs, f x ≤ k := by
  induction xs with
  | nil => simp [mx]
  | cons x xs ih => simp only [mx, Nat.max_le, ih, List.forall_mem_cons]

def maxTriangleDegreeSum := mx (List.finRange n) fun i => mx (List.finRange n) fun j =>
  mx (List.finRange n) fun k => if G.adj i j && G.adj j k && G.adj k i then G.score i j k else 0

theorem max_le_iff (b : Nat) : G.maxTriangleDegreeSum ≤ b ↔
    ∀ i j k, G.Triangle i j k → G.score i j k ≤ b := by
  simp only [maxTriangleDegreeSum, mxle, List.mem_finRange, true_implies, Bool.and_eq_true,
    Triangle]
  constructor
  · intro h i j k ⟨ij,jk,ki⟩
    simpa [ij,jk,ki] using h i j k
  · intro h i j k
    split
    · exact h i j k (by grind only)
    · omega

private theorem atMost {i j k : Fin n} (t : G.Triangle i j k) : G.score i j k ≤ G.maxTriangleDegreeSum :=
  (G.max_le_iff _).1 (Nat.le_refl _) i j k t

private def A (i j : Fin n) : Rat := (bit (G.adj i j) : Rat)
private def d (i : Fin n) : Rat := (G.degree i : Rat)

private theorem row (i : Fin n) : rs (List.finRange n) (G.A i) = G.d i := (castSum ..).symm

private theorem handshake : rs (List.finRange n) G.d = 2*(G.edgeCount : Rat) := by
  unfold edgeCount
  rw [← hand G.adj G.symm G.loopless (List.finRange n)]
  exact rcongr _ fun i _ => (G.row i).symm

theorem degree_sum : G.degreeSum = 2*G.edgeCount := by
  apply Rat.natCast_inj.mp
  unfold degreeSum
  rw [castSum,Rat.natCast_mul]; exact G.handshake

theorem above_iff : n^2/4 < G.edgeCount ↔ n*n < 4*G.edgeCount := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4), Nat.pow_two, Nat.mul_comm G.edgeCount]

/-- Mantel's strict threshold includes odd orders. The square is centered at `n/2`. -/
theorem mantel (he : n^2/4 < G.edgeCount) : ∃ i j k, G.Triangle i j k := by
  apply Classical.byContradiction
  intro no
  let l := List.finRange n
  have size : l.length = n := List.length_finRange
  have sym (x y) : G.A x y = G.A y x := by unfold A; rw [G.symm x y]
  have disjoint (i j : Fin n) (ij : G.adj i j = true) : G.d i + G.d j ≤ n := by
    rw [← G.row, ← G.row, ← radd]
    have h := rmono l (f := fun w => G.A i w + G.A j w) (g := fun _ => 1)
      (fun k _ => by
        have nt := fun (a : G.adj i k = true) (b : G.adj j k = true) =>
          no ⟨i,j,k,ij,b,(G.symm k i).trans a⟩
        cases a : G.adj i k <;> cases b : G.adj j k <;> simp_all [A, bit] <;> grind only)
    simpa only [rconst, size, Rat.mul_one] using h
  have bound (i j : Fin n) : G.d i*G.A i j + G.d j*G.A i j ≤ (n : Rat)*G.A i j := by
    cases h : G.adj i j with
    | false => simp [A, bit, h]; grind only
    | true => simpa [A, bit, h] using disjoint i j h
  let sq := rs l (fun i => G.d i*G.d i)
  have same : rs l (fun i => rs l (fun j => G.d j * G.A i j)) = sq := by
    rw [rswap]
    apply rcongr; intro j _
    rw [rscale, rcongr l (g := G.A j) (fun i _ => sym i j), G.row]
  have h := rmono l (fun i _ => rmono l (fun j _ => bound i j))
  have localRow (i) : rs l (G.A i) = G.d i := G.row i
  simp only [radd, rscale, localRow, same] at h
  have nonneg := rmono l (f := fun _ => 0)
    (g := fun i => 4*(G.d i*G.d i) + (-4*(n : Rat))*G.d i + (n : Rat)*n)
    (fun i _ => by have : 0 ≤ (2*G.d i-(n : Rat))^2 := OrderedRing.sq_nonneg; grind only)
  simp only [radd, rconst, rscale, size, Rat.mul_zero] at nonneg
  have hs : rs l G.d = 2*(G.edgeCount : Rat) := G.handshake
  have strict := Rat.natCast_lt_natCast.mpr (G.above_iff.mp he)
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at strict
  have np : 0 < (n : Rat) := by
    apply Rat.natCast_pos.mpr
    cases n with
    | zero => change 0 < 0 at he; contradiction
    | succ => omega
  have hh := OrderedRing.mul_lt_mul_of_pos_left strict np
  dsimp [sq] at h
  rw [hs] at h nonneg
  grind +distrib only

theorem maximum_attained (he : n^2/4 < G.edgeCount) :
    ∃ i j k, G.Triangle i j k ∧ G.score i j k = G.maxTriangleDegreeSum := by
  obtain ⟨i,j,k,t⟩ := G.mantel he
  by_cases z : G.maxTriangleDegreeSum = 0
  · exact ⟨i,j,k,t,by have := G.atMost t; omega⟩
  apply Classical.byContradiction; intro bad
  have h := (G.max_le_iff (G.maxTriangleDegreeSum-1)).2 (by
    intro a b c ht
    have := G.atMost ht
    have ne : G.score a b c ≠ G.maxTriangleDegreeSum := fun hh => bad ⟨a,b,c,ht,hh⟩
    omega)
  omega

/-- Passing from degree per other vertex to degree per cell costs at most
`2/n` for `n ≥ 2`. The equal-cell construction below needs no such loss. -/
theorem diagonal_slack (hn : 2 ≤ n) (i : Fin n) :
    let d := (G.degree i : Rat)
    0 ≤ d/((n : Rat)-1)-d/n ∧ d/((n : Rat)-1)-d/n ≤ 2/n := by
  let d := (G.degree i : Rat)
  let N := (n : Rat)
  have big : 2 ≤ N := Rat.natCast_le_natCast.mpr hn
  have np : 0 < N := by grind only
  have pm : 0 < N-1 := by grind only
  have both := OrderedRing.mul_pos np pm
  have dm := Rat.div_mul_cancel (a := d) (show N-1 ≠ 0 by grind only)
  have dn := Rat.div_mul_cancel (a := d) (show N ≠ 0 by grind only)
  have two := Rat.div_mul_cancel (a := 2) (show N ≠ 0 by grind only)
  have d0 : 0 ≤ d := Rat.natCast_nonneg
  have dmax : d ≤ N := by
    change G.d i ≤ _
    rw [← G.row]
    have h := rmono (List.finRange n) (g := fun _ => 1) (fun j _ => (show G.A i j ≤ 1 by
      cases e : G.adj i j <;> simp [A,bit,e] <;> grind only))
    simpa only [rconst,List.length_finRange,Rat.mul_one] using h
  change 0 ≤ d/(N-1)-d/N ∧ d/(N-1)-d/N ≤ 2/N
  have gap : (d/(N-1)-d/N)*(N*(N-1)) = d := by
    calc
      _ = (d/(N-1)*(N-1))*N-(d/N*N)*(N-1) := by grind only
      _ = d := by rw [dm,dn]; grind only
  have hi : (2/N)*(N*(N-1)) = 2*(N-1) := by rw [← Rat.mul_assoc,two]
  constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right both).mp
  · rw [Rat.zero_mul,gap]; exact d0
  · rw [gap,hi]; grind only

private def edgeList (A : Fin n → Fin n → Bool) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | x :: xs => (xs.filter (A x)).map (fun y => (x,y)) ++ edgeList A xs

private theorem listSize (A : Fin n → Fin n → Bool) (xs : List (Fin n)) :
    (edgeList A xs).length = pairs A xs := by
  have step (x : Fin n) (l : List (Fin n)) : (l.filter (A x)).length = ns l (fun y => bit (A x y)) := by
    induction l with
    | nil => rfl
    | cons y l ih => cases h : A x y <;> simp [h,ns,bit,ih,Nat.add_comm]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [edgeList,pairs,List.length_append,List.length_map,step,ih]

private theorem ordered (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [List.getElem_finRange]; exact lt

private theorem memList (A : Fin n → Fin n → Bool) {xs : List (Fin n)}
    (ord : xs.Pairwise (· < ·)) (i j : Fin n) :
    (i,j) ∈ edgeList A xs ↔ i ∈ xs ∧ j ∈ xs ∧ i < j ∧ A i j = true := by
  induction xs with
  | nil => simp [edgeList]
  | cons x xs ih =>
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp ord
    have head : (i,j) ∈ (xs.filter (A x)).map (fun y => (x,y)) ↔ x=i ∧ j∈xs ∧ A i j=true := by
      simp only [List.mem_map,List.mem_filter,Prod.mk.injEq]; grind only
    rw [edgeList,List.mem_append,head,ih tail]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨rfl,jm,aj⟩|⟨im,jm,ij,aj⟩)
      · exact ⟨.inl rfl,.inr jm,less _ jm,aj⟩
      · exact ⟨.inr im,.inr jm,ij,aj⟩
    · rintro ⟨im,jm,ij,aj⟩
      rcases im with rfl|im
      · exact .inl ⟨rfl,jm.resolve_left (Fin.ne_of_lt ij).symm,aj⟩
      · rcases jm with rfl|jm
        · have := less _ im; omega
        · exact .inr ⟨im,jm,ij,aj⟩

private theorem uniqueList (A : Fin n → Fin n → Bool) {xs : List (Fin n)}
    (ord : xs.Pairwise (· < ·)) : (edgeList A xs).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp ord
    apply List.nodup_append.mpr
    refine ⟨?_,ih tail,?_⟩
    · exact (tail.filter (A x)).map (fun y => (x,y))
        (fun a b lt eq => Fin.ne_of_lt lt (congrArg Prod.snd eq))
    · intro a ha b hb eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      subst b
      have mem := ((memList A tail x y).mp hb).1
      exact Fin.lt_irrefl x (less x mem)

private def kept (m : Nat) := (edgeList G.adj (List.finRange n)).take m

private theorem keptSpec {m : Nat} {i j : Fin n} (h : (i,j)∈G.kept m) :
    i < j ∧ G.adj i j = true :=
  ((memList G.adj (ordered n) i j).mp (List.mem_of_mem_take h)).2.2

/-- Keep the first `m` unordered edges in increasing endpoint order. -/
def takeEdges (m : Nat) : SimpleGraph n where
  adj i j := (G.kept m).contains (i,j) || (G.kept m).contains (j,i)
  symm _ _ := Bool.or_comm ..
  loopless i := by
    have z : (G.kept m).contains (i,i) = false := Bool.eq_false_iff.mpr (fun h =>
      Fin.lt_irrefl i (G.keptSpec (List.contains_iff_mem.mp h)).1)
    rw [z]; rfl

theorem takeEdges_count (m : Nat) : (G.takeEdges m).edgeCount = min m G.edgeCount := by
  let H := G.takeEdges m
  let es := edgeList H.adj (List.finRange n)
  have eq (x : Fin n × Fin n) : x∈es ↔ x∈G.kept m := by
    obtain ⟨i,j⟩ := x
    change (i,j) ∈ edgeList H.adj (List.finRange n) ↔ _
    rw [memList H.adj (ordered n)]
    simp only [List.mem_finRange,true_and]
    change i<j ∧ ((G.kept m).contains (i,j) || (G.kept m).contains (j,i)) = true ↔ _
    simp only [Bool.or_eq_true,List.contains_iff_mem]
    constructor
    · rintro ⟨ij,h|h⟩
      · exact h
      · have := (G.keptSpec h).1; omega
    · exact fun h => ⟨(G.keptSpec h).1,.inl h⟩
  have kn : (G.kept m).Nodup := (List.take_sublist m _).nodup (uniqueList G.adj (ordered n))
  have l := (uniqueList H.adj (ordered n)).length_le_of_subset (fun x h => (eq x).mp h)
  have r := kn.length_le_of_subset (fun x h => (eq x).mpr h)
  have len : es.length = (G.kept m).length := Nat.le_antisymm l r
  change pairs H.adj (List.finRange n) = min m (pairs G.adj (List.finRange n))
  simpa only [es,kept,List.length_take,listSize] using len

theorem takeEdges_max_le (m : Nat) : (G.takeEdges m).maxTriangleDegreeSum ≤ G.maxTriangleDegreeSum := by
  let H := G.takeEdges m
  have sub (i j : Fin n) (h : H.adj i j = true) : G.adj i j = true := by
    change ((G.kept m).contains (i,j) || (G.kept m).contains (j,i)) = true at h
    simp only [Bool.or_eq_true,List.contains_iff_mem] at h
    rcases h with h|h
    · exact (G.keptSpec h).2
    · exact (G.symm i j).trans (G.keptSpec h).2
  have deg (i) : H.degree i ≤ G.degree i := by
    apply Rat.natCast_le_natCast.mp
    change H.d i ≤ G.d i
    rw [← H.row,← G.row]
    apply rmono; intro j _
    have h := sub i j
    cases a : H.adj i j <;> cases b : G.adj i j <;> simp_all [A,bit] <;> grind only
  apply (H.max_le_iff _).2
  intro i j k t
  have old := G.atMost (show G.Triangle i j k from ⟨sub _ _ t.1,sub _ _ t.2.1,sub _ _ t.2.2⟩)
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (deg _) (deg _)) (deg _)) old

end SimpleGraph

/-- The minimization problem, stated without assigning a value at inadmissible orders. -/
def IsExtremalValue (n h : Nat) : Prop :=
  (∃ G : SimpleGraph n, n^2/4 < G.edgeCount ∧ G.maxTriangleDegreeSum = h) ∧
  ∀ G : SimpleGraph n, n^2/4 < G.edgeCount → h ≤ G.maxTriangleDegreeSum

private theorem least {p : Nat → Prop} (k : Nat) (hk : p k) :
    ∃ m, p m ∧ ∀ j, p j → m ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases sm : ∃ j, j < k ∧ p j
    · obtain ⟨j,jk,hj⟩ := sm; exact ih j jk hj
    · exact ⟨k,hk,fun j hj => Nat.le_of_not_gt (fun jk => sm ⟨j,jk,hj⟩)⟩

open Classical in
/-- The minimum over all admissible graphs; the default for an empty class is zero. -/
noncomputable def extremalValue (n : Nat) : Nat :=
  if h : ∃ m, IsExtremalValue n m then choose h else 0

theorem extremalValue_spec {n : Nat} (G : SimpleGraph n) (he : n^2/4 < G.edgeCount) :
    IsExtremalValue n (extremalValue n) := by
  let p := fun k => ∃ H : SimpleGraph n, n^2/4 < H.edgeCount ∧ H.maxTriangleDegreeSum = k
  obtain ⟨m,hm,low⟩ := least (p := p) G.maxTriangleDegreeSum ⟨G,he,rfl⟩
  have e : ∃ m, IsExtremalValue n m := ⟨m,hm,fun H hH => low _ ⟨H,hH,rfl⟩⟩
  unfold extremalValue
  rw [dite_eq_left e]
  exact Classical.choose_spec e

private def clique (n : Nat) : SimpleGraph n where
  adj i j := decide (i ≠ j)
  symm i j := by
    by_cases h : i=j
    · subst j; rfl
    · simp [h,Ne.symm (show i ≠ j from h)]
  loopless _ := by simp

theorem extremalValue_exists {n : Nat} (hn : 3 ≤ n) : IsExtremalValue n (extremalValue n) := by
  let G := clique n
  apply extremalValue_spec G; apply G.above_iff.mpr
  have edges (l : List (Fin n)) (uniq : l.Nodup) :
      2*pairs G.adj l+l.length = l.length*l.length := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨fresh,dist⟩ := List.nodup_cons.mp uniq
      have allOne : ns xs (fun y => bit (G.adj x y)) = xs.length := by
        apply Rat.natCast_inj.mp
        rw [castSum,rcongr xs (g := fun _ => 1) (fun y hy => by
          have ne : x ≠ y := by rintro rfl; exact fresh hy
          simp [G,clique,ne,bit]),rconst,Rat.mul_one]
      have h := ih dist
      simp only [pairs,allOne,List.length_cons]; grind only
  have h := edges _ (List.nodup_finRange n)
  simp only [List.length_finRange] at h
  change 2*G.edgeCount+n=n*n at h
  have strict := Nat.mul_lt_mul_of_pos_right (show 2<n by omega) (show 0<n by omega)
  omega

/-- A rational equal-cell step graphon. Entries on a diagonal *cell* are allowed. -/
structure StepKernel (n : Nat) where
  W : Fin n → Fin n → Rat
  symm : ∀ i j, W i j = W j i
  box : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1

namespace StepKernel
variable {n : Nat} (K : StepKernel n)
def degree (i : Fin n) := rs (List.finRange n) (K.W i) / n
def mean := rs (List.finRange n) K.degree / n
def triangleMassAt (i j k : Fin n) := K.W i j * K.W j k * K.W k i
def triangleDensity := (rs (List.finRange n) fun i => rs (List.finRange n) fun j =>
  rs (List.finRange n) (K.triangleMassAt i j)) / (n : Rat)^3

/-- Integration of the step function on the cube, including repeated cell
indices. Each ordered cell triple has volume `1/n³`. -/
theorem triangle_density_pos_iff (hn : 0 < n) :
    0 < K.triangleDensity ↔ ∃ i j k, 0 < K.triangleMassAt i j k := by
  let l := List.finRange n
  have p := Rat.natCast_pos.mpr hn
  have den : 0 < (n : Rat)^3 := by
    have h := OrderedRing.mul_pos (OrderedRing.mul_pos p p) p; grind only
  have nn (i j k) : 0 ≤ K.triangleMassAt i j k :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (K.box i j).1 (K.box j k).1) (K.box k i).1
  have vpos {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) :
      0 < rs l f ↔ ∃ i, 0 < f i := by
    simpa only [l,List.mem_finRange,true_and] using posSum l h
  change 0 < (rs l fun i => rs l fun j => rs l (K.triangleMassAt i j)) / _ ↔ _
  rw [Rat.lt_div_iff den,Rat.zero_mul,vpos (fun i => nonnegSum l (fun j => nonnegSum l (nn i j)))]
  exact exists_congr fun i => (vpos (fun j => nonnegSum l (nn i j))).trans (exists_congr fun j => vpos (nn i j))

section Realization
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
attribute [local instance] Semiring.natCast

abbrev UnitPoint (F : Type) [Field F] [LE F] [LT F] := {x : F // 0 ≤ x ∧ x < 1}
def InCell (i : Fin n) (x : F) := (i.val : F) ≤ (n : F)*x ∧ (n : F)*x < (i.val : F)+1

theorem cells_partition (hn : 0 < n) (x : UnitPoint F) :
    ∃ i : Fin n, InCell i x.val ∧ ∀ j : Fin n, InCell j x.val → j=i := by
  have np := OrderedRing.pos_natCast_of_pos (R := F) n hn
  have cover (m : Nat) (u : F) (lo : 0 ≤ u) (hi : u < m) :
      ∃ i : Fin m, (i.val : F) ≤ u ∧ u < (i.val : F)+1 := by
    induction m with
    | zero => simp only [Semiring.natCast_zero] at hi; grind only
    | succ m ih =>
      by_cases h : u < (m : F)
      · obtain ⟨i,il,iu⟩ := ih h; exact ⟨i.castSucc,il,iu⟩
      · exact ⟨Fin.last m,by change (m : F) ≤ u; grind only,
          by change u < (m : F)+1; simpa only [Semiring.natCast_succ] using hi⟩
  have hi := OrderedRing.mul_lt_mul_of_pos_left x.property.2 np
  obtain ⟨i,il,iu⟩ := cover n ((n : F)*x.val) (OrderedRing.mul_nonneg (Std.le_of_lt np) x.property.1) (by grind only)
  refine ⟨i,⟨il,iu⟩,?_⟩
  intro j ⟨jl,ju⟩
  have sep {a b : Nat} (h : a < b) : (a : F)+1 ≤ (b : F) := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
    rw [eq,Semiring.natCast_add,Semiring.natCast_succ]
    have : 0 ≤ (k : F) := OrderedRing.natCast_nonneg
    grind only
  apply Fin.ext
  rcases Nat.lt_trichotomy j.val i.val with lt|eq|gt
  · have := sep lt; grind only
  · exact eq
  · have := sep gt; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem cell_width (i : Fin n) :
    ((i.val : F)+1)/(n : F)-(i.val : F)/(n : F) = 1/(n : F) := by
  simp only [Field.div_eq_mul_inv]; grind only

/-- The literal step function on the half-open unit square, also when the
coordinate field is real. Only its heights, not its coordinates, are rational. -/
noncomputable def realize (hn : 0 < n) (x y : UnitPoint F) : Rat :=
  K.W (Classical.choose (cells_partition hn x)) (Classical.choose (cells_partition hn y))

theorem realize_on_cells (hn : 0 < n) {i j : Fin n} {x y : UnitPoint F}
    (hx : InCell i x.val) (hy : InCell j y.val) : K.realize hn x y = K.W i j := by
  unfold realize
  rw [← (Classical.choose_spec (cells_partition hn x)).2 i hx,
    ← (Classical.choose_spec (cells_partition hn y)).2 j hy]

end Realization
end StepKernel

/-- Every occupied triple has positive volume `1/n³`; a positive product
on one such triple is precisely positive triangle mass for a step kernel. -/
structure NormalizedCandidate where
  n : Nat
  pos : 0 < n
  K : StepKernel n
  normalized : K.mean = 1/2
  positiveTriangleMass : 0 < K.triangleDensity
  β : Rat
  cap : ∀ i j k, 0 < K.triangleMassAt i j k → K.degree i + K.degree j + K.degree k ≤ β

namespace SimpleGraph
variable {n : Nat} (G : SimpleGraph n)

def thinning := ((n : Rat)*n) / (4*(G.edgeCount : Rat))

private theorem scale_data (he : n^2/4 < G.edgeCount) :
    0 < (n : Rat) ∧ 0 < G.thinning ∧ G.thinning < 1 ∧
    G.thinning*(4*(G.edgeCount : Rat)) = (n : Rat)*n := by
  obtain ⟨i,_,_,_⟩ := G.mantel he
  have np := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have ep := Rat.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) he)
  have dp : 0 < 4*(G.edgeCount : Rat) := by grind only
  have h := Rat.natCast_lt_natCast.mpr (G.above_iff.mp he)
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at h
  exact ⟨np,(Rat.lt_div_iff dp).mpr (by have := OrderedRing.mul_pos np np; grind only),
    (Rat.div_lt_iff dp).mpr (by grind only),Rat.div_mul_cancel (by grind only)⟩

def equalCellKernel (he : n^2/4 < G.edgeCount) : StepKernel n where
  W i j := G.thinning * G.A i j
  symm i j := by unfold A; rw [G.symm i j]
  box i j := by
    have h := G.scale_data he
    cases a : G.adj i j <;> simp [A, bit, a] <;> grind only

theorem thinned_diagonal (he : n^2/4 < G.edgeCount) (i : Fin n) :
    (G.equalCellKernel he).W i i = 0 := by simp [equalCellKernel,A,bit,G.loopless]

theorem thinned_degree (he : n^2/4 < G.edgeCount) (i : Fin n) :
    (G.equalCellKernel he).degree i = (G.thinning/(n : Rat))*G.degree i := by
  simp only [StepKernel.degree, equalCellKernel, rscale, G.row, d, Rat.div_def]
  grind only

theorem thinned_mean (he : n^2/4 < G.edgeCount) : (G.equalCellKernel he).mean = 1/2 := by
  obtain ⟨np,_,_,id⟩ := G.scale_data he
  have ni := Rat.mul_inv_cancel (n : Rat) (by grind only)
  change rs _ (fun i => (G.equalCellKernel he).degree i) / n = _
  simp only [G.thinned_degree, rscale]
  change G.thinning / n * rs (List.finRange n) G.d / n = _
  rw [G.handshake, Rat.div_def, Rat.div_def]
  grind only

theorem thinned_support (he : n^2/4 < G.edgeCount) (i j k : Fin n) :
    0 < (G.equalCellKernel he).triangleMassAt i j k ↔ G.Triangle i j k := by
  have hp := (G.scale_data he).2.1
  have h3 := OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) hp
  cases a : G.adj i j <;> cases b : G.adj j k <;> cases c : G.adj k i <;>
    simp [StepKernel.triangleMassAt, equalCellKernel, A, bit, Triangle, a, b, c, h3]

def normalized (he : n^2/4 < G.edgeCount) : NormalizedCandidate where
  n := n
  pos := Rat.natCast_pos.mp (G.scale_data he).1
  K := G.equalCellKernel he
  normalized := G.thinned_mean he
  positiveTriangleMass := by
    apply ((G.equalCellKernel he).triangle_density_pos_iff (Rat.natCast_pos.mp (G.scale_data he).1)).mpr
    obtain ⟨i,j,k,h⟩ := G.mantel he
    exact ⟨i,j,k,(G.thinned_support he i j k).2 h⟩
  β := (G.thinning/n)*G.maxTriangleDegreeSum
  cap i j k h := by
    have t := (G.thinned_support he i j k).1 h
    have b := Rat.natCast_le_natCast.mpr (G.atMost t)
    simp only [score, Rat.natCast_add] at b
    have data := G.scale_data he
    have nn : 0 ≤ G.thinning/n := by
      apply Rat.le_of_lt; apply (Rat.lt_div_iff data.1).mpr; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left b nn
    simp only [G.thinned_degree]
    grind only

theorem normalized_cap (he : n^2/4 < G.edgeCount) :
    (G.normalized he).β = (n : Rat)*G.maxTriangleDegreeSum/(4*(G.edgeCount : Rat)) := by
  have np := (G.scale_data he).1
  have ni := Rat.mul_inv_cancel (n : Rat) (by grind only)
  change G.thinning / n * _ = _
  simp only [thinning, Rat.div_def]
  grind only

private theorem cap_le (he : n^2/4 < G.edgeCount) :
    (G.normalized he).β ≤ (G.maxTriangleDegreeSum : Rat)/n := by
  obtain ⟨np,_,up,_⟩ := G.scale_data he
  have mi : 0 ≤ (G.maxTriangleDegreeSum : Rat)/n := by
    by_cases h : G.maxTriangleDegreeSum = 0
    · simp [h, Rat.div_def]
    · apply Rat.le_of_lt; apply (Rat.lt_div_iff np).mpr
      have := Rat.natCast_pos.mpr (show 0 < G.maxTriangleDegreeSum by omega); grind only
  have := OrderedRing.mul_le_mul_of_nonneg_right (Rat.le_of_lt up) mi
  change G.thinning/n*_ ≤ _
  simp only [Rat.div_def] at *; grind only
end SimpleGraph

structure Bracket where
  lo : Rat
  hi : Rat

def rootStart : Bracket :=
  ⟨14638772269613257139275579560532124000406/10^40,
   14638772269613257139275579560532124000407/10^40⟩

private def horner : List Rat → Rat → Rat
  | [], _ => 0
  | c :: cs, x => c+x*horner cs x

private def septic : List Rat := [-215708,617212,-697963,379016,-86712,-832,1744,384]
def P (x : Rat) := horner septic x

theorem root_polynomial (x : Rat) : P x =
    ((((((384*x+1744)*x-832)*x-86712)*x+379016)*x-697963)*x+617212)*x-215708 := by
  simp only [P,septic,horner]; grind only

/-- The same sign bisection and initial rational endpoints as `Erdos1033.y0Name`. -/
def rootBox : Nat → Bracket
  | 0 => rootStart
  | j+1 =>
    let b := rootBox j
    let m := (b.lo+b.hi)/2
    if P m < 0 then ⟨m,b.hi⟩ else ⟨b.lo,m⟩

private theorem boxData (j : Nat) :
    rootStart.lo ≤ (rootBox j).lo ∧ (rootBox j).hi ≤ rootStart.hi ∧
    (rootBox j).lo < (rootBox j).hi ∧ P (rootBox j).lo ≤ 0 ∧ 0 ≤ P (rootBox j).hi := by
  induction j with
  | zero => decide +kernel
  | succ j ih => simp only [rootBox]; split <;> dsimp <;> grind only

theorem root_signs (j : Nat) : (rootBox j).lo < (rootBox j).hi ∧
    P (rootBox j).lo ≤ 0 ∧ 0 ≤ P (rootBox j).hi := (boxData j).2.2

private theorem nest {i j : Nat} (h : i ≤ j) :
    (rootBox i).lo ≤ (rootBox j).lo ∧ (rootBox j).hi ≤ (rootBox i).hi := by
  induction j with
  | zero =>
    have z : i=0 := by omega
    subst i; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; exact ⟨Rat.le_refl,Rat.le_refl⟩
    obtain ⟨a,b⟩ := ih (by omega)
    have c := (boxData j).2.2.1
    simp only [rootBox]; split <;> dsimp <;> grind only

private theorem mesh (j : Nat) :
    ((j : Rat)+1)*((rootBox j).hi-(rootBox j).lo) ≤ 1/10^40 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have pos := (boxData (j+1)).2.2.1
    have h : 2*((rootBox (j+1)).hi-(rootBox (j+1)).lo) = (rootBox j).hi-(rootBox j).lo := by
      simp only [rootBox]; split <;> dsimp <;> grind only
    rw [← h] at ih
    have := OrderedRing.mul_nonneg (Rat.natCast_nonneg (a := j))
      (show 0 ≤ (rootBox (j+1)).hi-(rootBox (j+1)).lo by grind only)
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind +distrib only

theorem root_precision {ε : Rat} (ep : 0 < ε) :
    ∃ j, (rootBox j).hi-(rootBox j).lo < ε := by
  let j := (1/ε).floor.toNat+1
  have b : 1/ε < (j : Rat) := by
    have h := Rat.lt_floor_add_one (1/ε)
    rw [Rat.intCast_add] at h
    have hi : (1/ε).floor ≤ ((1/ε).floor.toNat : Int) := by omega
    have hc := Rat.intCast_le_intCast.mpr hi
    simp only [Rat.intCast_natCast] at hc
    dsimp [j]; rw [Rat.natCast_add]; grind only
  have strict := (Rat.div_lt_iff ep).mp b
  refine ⟨j,?_⟩
  apply Classical.byContradiction; intro neg
  have lower := OrderedRing.mul_le_mul_of_nonneg_left (show ε ≤ (rootBox j).hi-(rootBox j).lo by grind only)
    (Rat.natCast_nonneg (a := j))
  have nonneg := (boxData j).2.2.1
  have tiny : (1/10^40 : Rat) < 1 := by decide +kernel
  have h := mesh j; grind +distrib only

private theorem crossBox (i j : Nat) : (rootBox i).lo ≤ (rootBox j).hi :=
  Rat.le_trans (nest (i := i) (j := max i j) (by omega)).1
    (Rat.le_trans (Rat.le_of_lt (boxData (max i j)).2.2.1) (nest (i := j) (j := max i j) (by omega)).2)

def BelowY0 (b : Rat) : Prop := ∃ j, b < (rootBox j).lo

/-- `¬∃ candidate, β < y₀` restricted to rational step graphons. No
finite-graph counterexample or transfer proposition appears in this input. -/
def ContinuousNormalizedContradiction : Prop := ¬ ∃ a : NormalizedCandidate, BelowY0 a.β

/-- Each component on the right has the `¬ ∃ a, β a < target` conclusion
of `MasterGlue.erdos1033_from_leaves`. There is no rational surrogate for y₀. -/
theorem continuous_iff_no_subtarget : ContinuousNormalizedContradiction ↔
    ∀ j, ¬ ∃ a : NormalizedCandidate, a.β < (rootBox j).lo := by
  constructor
  · intro h j ⟨a,lt⟩; exact h ⟨a,j,lt⟩
  · intro h ⟨a,j,lt⟩; exact h j ⟨a,lt⟩

/-- Use the master theorem on selected profiles. Selection only needs to
produce a profile with no larger cap; it need not preserve the step kernel. -/
theorem continuous_of_master_cuts {C : Type} (score : C → Rat)
    (select : ∀ a : NormalizedCandidate, ∃ c : C, score c ≤ a.β)
    (no : ∀ j, ¬ ∃ c : C, score c < (rootBox j).lo) : ContinuousNormalizedContradiction := by
  apply continuous_iff_no_subtarget.mpr
  rintro j ⟨a,lt⟩
  obtain ⟨c,le⟩ := select a
  exact no j ⟨c,Std.lt_of_le_of_lt le lt⟩

section Scalar
attribute [local instance] Ring.intCast Semiring.natCast

/-- Canonical rational height in the scalar field of the continuous theorem. -/
def scalar (F : Type) [Field F] (r : Rat) : F := (r.num : F)/(r.den : F)

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem scalar_lt {r s : Rat} (h : r < s) : scalar F r < scalar F s := by
  have lt := (Rat.lt_iff r s).mp h
  have num := OrderedRing.pos_intCast_of_pos (R := F) (s.num*(r.den : Int)-r.num*(s.den : Int)) (by omega)
  simp only [Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast] at num
  have rp := OrderedRing.pos_natCast_of_pos (R := F) _ r.den_pos
  have sp := OrderedRing.pos_natCast_of_pos (R := F) _ s.den_pos
  have cancel (t : Rat) (pos : 0 < (t.den : F)) : scalar F t * (t.den : F) = (t.num : F) :=
    Field.div_mul_cancel (by grind only)
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos rp sp)).mp
  rw [← Semiring.mul_assoc,cancel r rp,
    show (r.den : F)*(s.den : F) = (s.den : F)*(r.den : F) by grind only,← Semiring.mul_assoc,cancel s sp]
  grind only

/-- A single master contradiction over its own ordered field, at the exact
root. Neither profiles nor their scores have to be rational. -/
theorem continuous_of_master {C : Type} (score : C → F) (y₀ : F)
    (rootLower : ∀ j, scalar F (rootBox j).lo ≤ y₀)
    (select : ∀ a : NormalizedCandidate, ∃ c : C, score c ≤ scalar F a.β)
    (no : ¬ ∃ c : C, score c < y₀) : ContinuousNormalizedContradiction := by
  rintro ⟨a,j,lt⟩
  obtain ⟨c,h⟩ := select a
  exact no ⟨c,Std.lt_of_le_of_lt h (Std.lt_of_lt_of_le (scalar_lt lt) (rootLower j))⟩

end Scalar

theorem finite_lower_bound (no : ContinuousNormalizedContradiction) {n : Nat}
    (G : SimpleGraph n) (he : n^2/4 < G.edgeCount) (j : Nat) :
    (rootBox j).lo ≤ (n : Rat)*G.maxTriangleDegreeSum/(4*(G.edgeCount : Rat)) := by
  rw [← G.normalized_cap he]
  apply Classical.byContradiction; intro h
  exact no ⟨G.normalized he,j,by grind only⟩

/-- A single actual triangle works at every precision. The exact thinning
leaves no diagonal or limiting error, so `N₀ = 3` is enough for every ε. -/
theorem erdos_1033_asymptotic_lower_bound (no : ContinuousNormalizedContradiction) :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, ∀ G : SimpleGraph n, n^2/4 < G.edgeCount →
      ∃ i j k, G.Triangle i j k ∧ ∀ t, (rootBox t).lo - ε ≤ (G.score i j k : Rat)/n := by
  intro ε ep
  refine ⟨3,?_⟩
  intro n _ G he
  obtain ⟨i,j,k,tri,hm⟩ := G.maximum_attained he
  refine ⟨i,j,k,tri,?_⟩
  intro t
  rw [hm]
  have h := finite_lower_bound no G he t
  rw [← G.normalized_cap he] at h
  have := G.cap_le he
  grind only

namespace Butterfly

private def B (b : Bracket) (x : Rat) := b.lo ≤ x ∧ x ≤ b.hi
private def pt (x : Rat) : Bracket := ⟨x,x⟩
private def plus (a b : Bracket) : Bracket := ⟨a.lo+b.lo,a.hi+b.hi⟩
private def boxMul (b : Bracket) : Bracket :=
  ⟨min (rootStart.lo*b.lo) (rootStart.hi*b.lo),max (rootStart.lo*b.hi) (rootStart.hi*b.hi)⟩

private theorem addBox {a b : Bracket} {x y : Rat} (h : B a x) (g : B b y) :
    B (plus a b) (x+y) :=
  ⟨OrderedAdd.add_le_add h.1 g.1, OrderedAdd.add_le_add h.2 g.2⟩

private theorem multBox {b : Bracket} {x y : Rat} (hx : B rootStart x) (hy : B b y) :
    B (boxMul b) (x*y) := by
  obtain ⟨xl,xu⟩ := hx
  obtain ⟨yl,yu⟩ := hy
  have lp : 0 ≤ rootStart.lo := by decide +kernel
  have xp : 0 ≤ x := by grind only
  have low := OrderedRing.mul_le_mul_of_nonneg_left yl xp
  have high := OrderedRing.mul_le_mul_of_nonneg_left yu xp
  constructor
  · by_cases s : 0 ≤ b.lo
    · exact Rat.le_trans (Std.min_le_left ..) (Rat.le_trans (OrderedRing.mul_le_mul_of_nonneg_right xl s) low)
    · exact Rat.le_trans (Std.min_le_right ..) (Rat.le_trans (OrderedRing.mul_le_mul_of_nonpos_right xu (by grind only)) low)
  · by_cases s : 0 ≤ b.hi
    · exact Rat.le_trans high (Rat.le_trans (OrderedRing.mul_le_mul_of_nonneg_right xu s) Std.right_le_max)
    · exact Rat.le_trans high (Rat.le_trans (OrderedRing.mul_le_mul_of_nonpos_right xl (by grind only)) Std.left_le_max)

private def range : List Rat → Bracket
  | [] => pt 0
  | c::cs => plus (pt c) (boxMul (range cs))

private theorem rangeOk (cs : List Rat) {x : Rat} (hx : B rootStart x) :
    B (range cs) (horner cs x) := by
  induction cs with
  | nil => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons c cs ih => exact addBox (a := pt c) ⟨Rat.le_refl,Rat.le_refl⟩ (multBox hx ih)

private def dd : List Rat → Rat → Rat → Rat
  | [],_,_ => 0
  | _::cs,x,y => horner cs y+x*dd cs x y

private def ddRange : List Rat → Bracket
  | [] => pt 0
  | _::cs => plus (range cs) (boxMul (ddRange cs))

private theorem difference (cs : List Rat) (x y : Rat) :
    horner cs x-horner cs y = (x-y)*dd cs x y := by
  induction cs with
  | nil => simp only [dd,horner]; grind only
  | cons c cs ih => simp only [dd,horner]; grind only

private theorem ddOk (cs : List Rat) {x y : Rat} (hx : B rootStart x) (hy : B rootStart y) :
    B (ddRange cs) (dd cs x y) := by
  induction cs with
  | nil => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons c cs ih => exact addBox (rangeOk cs hy) (multBox hx ih)

theorem root_strict_mono {x y : Rat} (lx : rootStart.lo ≤ x) (xy : x < y) (yu : y ≤ rootStart.hi) :
    P x < P y := by
  have pos : 0 < (ddRange septic).lo := by decide +kernel
  have low := (ddOk septic (x := y) (y := x) ⟨by grind only,yu⟩ ⟨lx,by grind only⟩).1
  have diff : P y-P x = (y-x)*dd septic y x := difference ..
  have := OrderedRing.mul_pos (show 0 < y-x by grind only) (Std.lt_of_lt_of_le pos low)
  grind only

private structure Poly where
  num : List Int
  den : Rat

private def Poly.cs (s : Poly) := s.num.map (fun (k : Int) => (k : Rat)/s.den)
private def Poly.val (s : Poly) (x : Rat) := horner s.cs x

-- Power-basis representatives in Q[X]/P, constant coefficient first.
private def a : Poly := ⟨[-897349590805442,1956896865361493,-1571681009591138,507005830542492,-15638942312808,-14107111631584,-2346981455616],55047544008⟩
private def b : Poly := ⟨[4458689932680160,-9715519823264215,7797786289461778,-2513653858193094,77210613819240,69880469571800,11632710266688],13761886002⟩
private def c : Poly := ⟨[5674107933267706,-12366050029642465,9926615232154162,-3200420337147828,98402828740776,88990872737600,14811924071424],55047544008⟩
private def w : Poly := ⟨[-942144292734954,2052968019055743,-1647753307517089,531167914140738,-16316930904372,-14766901641384,-2458157653440],4587295334⟩
private def p : Poly := ⟨[-10045596996857,21889180735232,-17568348779667,5663197988568,-173944326092,-157437176576,-26208097536],13258079⟩
private def q : Poly := ⟨[1419436221141472,-3094376977149013,2484565442995480,-801260261974440,24675930124800,22287217086128,3708731040384],636387792⟩
private def qe : Poly := ⟨[-17760016574451216178694615687609230242103,65299350703412032896802844871905472638105,-101961252614870387935139579459019949152451,85925125609673524897447171492855138158661,-40034103591039485104906133555360502647788,8531697035566510140194245649359637591340,212226018879098873713028233221282351952,-280328692146958053638897923909460927248,-44525846803508509259908158086404242112,12271191446140509271855876364886410560,2392470774033855895061926179867393024,177451918363448392185988251046465536],40175056587539736605520133056⟩
private def qabc : Poly := ⟨[55613552585401630654708,-83241652074793655422903,40473331838018001378236,-3741479168376930474778,-1589403369270082802816,-212683874906080103808],182456171803510158⟩
private def qade : Poly := ⟨[6728139485446100004177149,-10076448650896603939500513,4901218724304984679042322,-453640407899150333083084,-192577009853684351724824,-25763099721327698336832],1459649374428081264⟩

private def energy (a b c d p q : Rat) := a*(b+2*d)+b*c+p*a*c+q*d*d
private def abcScore (a b c d p : Rat) := (b+p*c+2*d)+(a+c)+(b+p*a)
private def adeScore (a b c d p q : Rat) := (b+p*c+2*d)+2*(a+q*d)

private theorem identities (x : Rat) :
    a.val x + b.val x + c.val x + 2*w.val x = 1 ∧
    energy (a.val x) (b.val x) (c.val x) (w.val x) (p.val x) (q.val x)-1/4 = P x*qe.val x ∧
    abcScore (a.val x) (b.val x) (c.val x) (w.val x) (p.val x)-x = P x*qabc.val x ∧
    adeScore (a.val x) (b.val x) (c.val x) (w.val x) (p.val x) (q.val x)-x = P x*qade.val x := by
  simp only [a,b,c,w,p,q,qe,qabc,qade, Poly.val,Poly.cs,List.map_cons,List.map_nil,
    horner, P,septic,energy,abcScore,adeScore]
  exact ⟨by grind only, by grind only, by grind only, by grind only⟩

private def fits (f : Poly) (l h : Rat) : Bool :=
  decide (l ≤ (range f.cs).lo ∧ (range f.cs).hi ≤ h)

private theorem fit {f : Poly} {l h x : Rat} (hc : fits f l h = true) (hx : B rootStart x) :
    l ≤ f.val x ∧ f.val x ≤ h := by
  obtain ⟨a,b⟩ := _root_.of_decide_eq_true hc
  have r := rangeOk f.cs hx
  exact ⟨Rat.le_trans a r.1,Rat.le_trans r.2 b⟩

private theorem residual (n : Nat) {f : Poly} (hc : fits f (-(10^25)) (10^25) = true) :
    let t := (rootBox n).lo;
    -1 ≤ (n : Rat)*(P t*f.val t) ∧ (n : Rat)*(P t*f.val t) ≤ 1 := by
  let t := (rootBox n).lo
  let u := (rootBox n).hi
  obtain ⟨tl,uh,tu,pl,pu⟩ := boxData n
  have ht : B rootStart t := ⟨tl,by dsimp [t]; grind only⟩
  have hu : B rootStart u := ⟨by dsimp [u]; grind only,uh⟩
  have dcap : (ddRange septic).hi ≤ 10^10 := by decide +kernel
  have bd := (ddOk septic hu ht).2
  have eq : P u-P t=(u-t)*dd septic u t := difference ..
  have wid : 0 ≤ u-t := by dsimp [u,t]; grind only
  have wt := OrderedRing.mul_nonneg (Rat.natCast_nonneg (a := n)) wid
  have meshN : (n : Rat)*(u-t) ≤ 1/10^40 := by have := mesh n; dsimp [u,t]; grind +distrib only
  have dh := OrderedRing.mul_le_mul_of_nonneg_left (Rat.le_trans bd dcap) wt
  have ep := OrderedRing.mul_nonneg (Rat.natCast_nonneg (a := n)) pu
  have en := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Rat.natCast_nonneg (a := n)) pl
  change 0 ≤ (n : Rat)*P u at ep
  change (n : Rat)*P t ≤ 0 at en
  have scaled : (n : Rat)*P u-n*P t = (n : Rat)*(u-t)*dd septic u t := by
    calc
      _ = (n : Rat)*(P u-P t) := by grind only
      _ = _ := by rw [eq]; grind only
  have bound := Rat.le_trans dh (OrderedRing.mul_le_mul_of_nonneg_right meshN
    (show (0 : Rat) ≤ 10^10 by decide +kernel))
  rw [← scaled,show (1/(10^40 : Rat))*10^10 = 1/10^30 by decide +kernel] at bound
  have low : -(1/10^30) ≤ (n : Rat)*P t := by grind only
  obtain ⟨fl,fh⟩ := fit hc ht
  have left := OrderedRing.mul_le_mul_of_nonpos_left fh en
  have right := OrderedRing.mul_le_mul_of_nonpos_left fl en
  have scaledLow := OrderedRing.mul_le_mul_of_nonneg_right low (show (0 : Rat) ≤ 10^25 by decide +kernel)
  have cheap : (-1/(10^30 : Rat))*10^25 ≥ -1 := by decide +kernel
  change -1 ≤ (n : Rat)*(P t*f.val t) ∧ (n : Rat)*(P t*f.val t) ≤ 1
  constructor <;> grind +distrib only

private structure Model where
  A : Rat
  B : Rat
  C : Rat
  D : Rat
  P : Rat
  Q : Rat

private def model (n : Nat) : Model :=
  let t := (rootBox n).lo
  ⟨a.val t,b.val t,c.val t,w.val t,p.val t,q.val t⟩

private structure Good (n : Nat) (z : Model) : Prop where
  total : z.A+z.B+z.C+2*z.D = 1
  ha : 2/5 ≤ z.A ∧ z.A ≤ 1
  hb : 0 ≤ z.B ∧ z.B ≤ 1
  hc : 7/100 ≤ z.C ∧ z.C ≤ 1
  hd : 0 ≤ z.D ∧ z.D ≤ 1
  hp : 0 ≤ z.P ∧ z.P ≤ 1/2
  hq : 0 ≤ z.Q ∧ z.Q ≤ 1
  edge : -1 ≤ (n : Rat)*(energy z.A z.B z.C z.D z.P z.Q-1/4)
  abc : (n : Rat)*(abcScore z.A z.B z.C z.D z.P-(rootBox n).lo) ≤ 1
  ade : (n : Rat)*(adeScore z.A z.B z.C z.D z.P z.Q-(rootBox n).lo) ≤ 1

private theorem good (n : Nat) : Good n (model n) := by
  let t := (rootBox n).lo
  obtain ⟨tl,uh,tu,_,_⟩ := boxData n
  have ht : B rootStart t := ⟨tl,by dsimp [t]; grind only⟩
  obtain ⟨total,e,abc,ade⟩ := identities t
  refine ⟨total,fit (by decide +kernel : fits a (2/5) 1 = true) ht,
    fit (by decide +kernel : fits b 0 1 = true) ht,
    fit (by decide +kernel : fits c (7/100) 1 = true) ht,
    fit (by decide +kernel : fits w 0 1 = true) ht,
    fit (by decide +kernel : fits p 0 (1/2) = true) ht,
    fit (by decide +kernel : fits q 0 1 = true) ht,?_,?_,?_⟩
  · exact e ▸ (residual n (f := qe) (by decide +kernel)).1
  · exact abc ▸ (residual n (f := qabc) (by decide +kernel)).2
  · exact ade ▸ (residual n (f := qade) (by decide +kernel)).2

structure Parts where
  A : Nat
  B : Nat
  C : Nat
  D : Nat
  E : Nat

private def floorN (r : Rat) := r.floor.toNat

private theorem floorBounds {r : Rat} (hr : 0 ≤ r) :
    (floorN r : Rat) ≤ r ∧ r < (floorN r : Rat)+1 := by
  have si : ((floorN r : Nat) : Int) = r.floor :=
    Int.toNat_of_nonneg (Rat.le_floor_iff.mpr (by simpa only [Rat.intCast_zero] using hr))
  have h := Rat.lt_floor_add_one r
  rw [Rat.intCast_add] at h
  have rr : (floorN r : Rat) = (r.floor : Rat) := by rw [← si,Rat.intCast_natCast]
  rw [rr]; exact ⟨Rat.floor_le _,h⟩

/-- Floor the first four ideal sizes and give the last wing the remainder.
The profile is evaluated at bisection depth `n`, never at fixed precision. -/
def parts (n : Nat) : Parts :=
  let z := model n
  let A := floorN (n*z.A)
  let B := floorN (n*z.B)
  let C := floorN (n*z.C)
  let D := floorN (n*z.D)
  ⟨A,B,C,D,n-(A+B+C+D)⟩

private structure Rounding (n : Nat) (s : Parts) (z : Model) : Prop where
  sum : s.A+s.B+s.C+s.D+s.E = n
  a : (n : Rat)*z.A-1 ≤ s.A ∧ (s.A : Rat) ≤ n*z.A+4
  b : (n : Rat)*z.B-1 ≤ s.B ∧ (s.B : Rat) ≤ n*z.B+4
  c : (n : Rat)*z.C-1 ≤ s.C ∧ (s.C : Rat) ≤ n*z.C+4
  d : (n : Rat)*z.D-1 ≤ s.D ∧ (s.D : Rat) ≤ n*z.D+4
  e : (n : Rat)*z.D-1 ≤ s.E ∧ (s.E : Rat) ≤ n*z.D+4

private theorem rounding (n : Nat) : Rounding n (parts n) (model n) := by
  let z := model n
  let s := parts n
  have g : Good n z := good n
  have np := Rat.natCast_nonneg (a := n)
  have posA : 0 ≤ z.A := by have := g.ha; grind only
  have posC : 0 ≤ z.C := by have := g.hc; grind only
  have hA := floorBounds (OrderedRing.mul_nonneg np posA)
  have hB := floorBounds (OrderedRing.mul_nonneg np g.hb.1)
  have hC := floorBounds (OrderedRing.mul_nonneg np posC)
  have hD := floorBounds (OrderedRing.mul_nonneg np g.hd.1)
  change (s.A : Rat) ≤ n*z.A ∧ _ < (s.A : Rat)+1 at hA
  change (s.B : Rat) ≤ n*z.B ∧ _ < (s.B : Rat)+1 at hB
  change (s.C : Rat) ≤ n*z.C ∧ _ < (s.C : Rat)+1 at hC
  change (s.D : Rat) ≤ n*z.D ∧ _ < (s.D : Rat)+1 at hD
  have sumR := congrArg (fun x : Rat => (n : Rat)*x) g.total
  have nd := OrderedRing.mul_nonneg np g.hd.1
  have cap : s.A+s.B+s.C+s.D ≤ n := Rat.natCast_le_natCast.mp (by
    simp only [Rat.natCast_add]; grind +distrib only)
  have eq : s.A+s.B+s.C+s.D+s.E = n := by
    change s.A+s.B+s.C+s.D+(n-(s.A+s.B+s.C+s.D)) = n; omega
  have er := congrArg (fun k : Nat => (k : Rat)) eq
  simp only [Rat.natCast_add] at er
  change Rounding n s z
  exact ⟨eq,by grind only,by grind only,by grind only,by grind only,by grind +distrib only⟩

private theorem rappend {α : Type} (l m : List α) (f : α → Rat) :
    rs (l++m) f = rs l f + rs m f := by
  induction l with
  | nil => simp only [List.nil_append, rs]; grind only
  | cons x l ih => simp only [List.cons_append, rs, ih]; grind only

private theorem rmap {α β : Type} (l : List α) (v : α → β) (f : β → Rat) :
    rs (l.map v) f = rs l (fun x => f (v x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, rs, ih]

private def idx {α : Type} {n : Nat} (l : List α) (h : l.length=n) (i : Fin n) : α :=
  l[i.val]'(h ▸ i.isLt)

private theorem indexed {α : Type} {n : Nat} (l : List α) (h : l.length=n) (f : α → Rat) :
    rs (List.finRange n) (fun i => f (idx l h i)) = rs l f := by
  subst n
  rw [← rmap]
  have eq : (List.finRange l.length).map (idx l rfl) = l := by
    rw [List.finRange,List.map_ofFn]; exact List.ofFn_getElem
  rw [eq]

/- The same mechanical word is read across every row and column of a
fractional block. Every interval of length k contains `r*k ± 1` ones. -/
private def word (r : Rat) (i : Nat) : Bool :=
  decide ((r*(i : Rat)).floor < (r*((i : Rat)+1)).floor)

private theorem fmono {x y : Rat} (h : x ≤ y) : x.floor ≤ y.floor :=
  Rat.le_floor_iff.mpr (Rat.le_trans (Rat.floor_le x) h)

private theorem jump {r : Rat} (hr : 0 ≤ r ∧ r ≤ 1) (i : Nat) :
    (bit (word r i) : Rat) = (((r*((i : Rat)+1)).floor : Int) : Rat) -
      (((r*(i : Rat)).floor : Int) : Rat) := by
  let x := r*(i : Rat)
  let y := r*((i : Rat)+1)
  have l : x.floor ≤ y.floor := fmono (by dsimp [x,y]; grind only)
  have h : y.floor ≤ x.floor+1 := by
    rw [← Rat.floor_add_one]; apply fmono; dsimp [x,y]; grind only
  change (bit (decide (x.floor < y.floor)) : Rat) = _
  change (bit (decide (x.floor < y.floor)) : Rat) = (y.floor : Rat)-(x.floor : Rat)
  by_cases e : x.floor < y.floor
  · have eq : y.floor = x.floor+1 := by omega
    simp only [bit,eq,Rat.intCast_add]; grind only
  · have eq : y.floor = x.floor := by omega
    simp only [bit,eq]; grind only

private theorem wordSum {r : Rat} (hr : 0 ≤ r ∧ r ≤ 1) (i k : Nat) :
    rs (List.range k) (fun j => (bit (word r (i+j)) : Rat)) =
      ((r*((i : Rat)+k)).floor : Rat)-((r*(i : Rat)).floor : Rat) := by
  induction k with
  | zero => simp only [List.range_zero,rs,Rat.natCast_ofNat]; grind only
  | succ k ih =>
    rw [List.range_succ,rappend,ih]
    simp only [rs,jump hr,Rat.natCast_add,Rat.natCast_ofNat]
    have eq : (i : Rat)+(k+1) = ((i : Rat)+k)+1 := by grind only
    rw [eq]; grind only

private theorem wordBounds {r : Rat} (hr : 0 ≤ r ∧ r ≤ 1) (i k : Nat) :
    let m := rs (List.range k) (fun j => (bit (word r (i+j)) : Rat))
    r*k-1 ≤ m ∧ m ≤ r*k+1 := by
  dsimp only
  rw [wordSum hr]
  have bound (x : Rat) : (x.floor : Rat) ≤ x ∧ x < (x.floor : Rat)+1 := by
    refine ⟨Rat.floor_le _,?_⟩
    simpa only [Rat.intCast_add,Rat.intCast_one] using Rat.lt_floor_add_one x
  have h := bound (r*((i : Rat)+k))
  have b := bound (r*(i : Rat))
  constructor <;> grind only

inductive Tag where | A | B | C | D | E
deriving DecidableEq

def Parts.size (s : Parts) : Tag → Nat
  | .A => s.A | .B => s.B | .C => s.C | .D => s.D | .E => s.E

private def massPoly : Tag → Poly
  | .A => a | .B => b | .C => c | .D | .E => w

/-- Power-basis part masses evaluated at the lower endpoint of the given root bracket. -/
def ratio (precision : Nat) (i : Tag) := (massPoly i).val (rootBox precision).lo

/-- A statement about all *later* precisions, not only the sample at which
the floors were taken. Thus increasing precision cannot introduce `O(n)` drift. -/
theorem parts_round_ratios (n k : Nat) (nk : n ≤ k) (i : Tag) :
    (n : Rat)*ratio k i-2 ≤ (parts n).size i ∧ ((parts n).size i : Rat) ≤ n*ratio k i+5 := by
  let x := (rootBox k).lo
  let y := (rootBox n).lo
  let f := massPoly i
  let T : Rat := 10^20
  have ranges (m : Nat) : B rootStart (rootBox m).lo := by
    obtain ⟨l,h,d,_,_⟩ := boxData m
    exact ⟨l,by grind only⟩
  have cert : -T ≤ (ddRange f.cs).lo ∧ (ddRange f.cs).hi ≤ T := by
    cases i <;> decide +kernel
  have ddB := ddOk f.cs (ranges k) (ranges n)
  have lo : -T ≤ dd f.cs x y := Rat.le_trans cert.1 ddB.1
  have hi : dd f.cs x y ≤ T := Rat.le_trans ddB.2 cert.2
  have ord := nest nk
  have px : 0 ≤ x-y := by dsimp [x,y]; grind only
  have bx : x-y ≤ (rootBox n).hi-y := by have := crossBox k n; dsimp [x]; grind only
  have np := Rat.natCast_nonneg (a := n)
  have hw := OrderedRing.mul_le_mul_of_nonneg_left bx np
  have small : (n : Rat)*(x-y) ≤ 1/10^40 := by
    have := mesh n; have := (boxData n).2.2.1; dsimp [y] at hw; grind +distrib only
  have nn := OrderedRing.mul_nonneg np px
  have u := OrderedRing.mul_le_mul_of_nonneg_left hi nn
  have l := OrderedRing.mul_le_mul_of_nonneg_left lo nn
  have bt := OrderedRing.mul_le_mul_of_nonneg_right small (show 0 ≤ T by decide +kernel)
  have num : (1/10^40 : Rat)*T ≤ 1 := by decide +kernel
  have diff : (n : Rat)*(ratio k i-ratio n i) = (n : Rat)*(x-y)*dd f.cs x y := by
    change (n : Rat)*(horner f.cs x-horner f.cs y) = _
    rw [difference,Rat.mul_assoc]
  have drift : -1 ≤ (n : Rat)*(ratio k i-ratio n i) ∧ (n : Rat)*(ratio k i-ratio n i) ≤ 1 := by
    rw [diff]; constructor <;> grind only
  have orig : (n : Rat)*ratio n i-1 ≤ (parts n).size i ∧ ((parts n).size i : Rat) ≤ n*ratio n i+4 := by
    cases i with
    | A => exact (rounding n).a
    | B => exact (rounding n).b
    | C => exact (rounding n).c
    | D => exact (rounding n).d
    | E => exact (rounding n).e
  constructor <;> grind +distrib only

private inductive Block where | none | full | cross | wing

private def block : Tag → Tag → Block
  | .A,.B | .B,.A | .A,.D | .D,.A | .A,.E | .E,.A | .B,.C | .C,.B => .full
  | .A,.C | .C,.A => .cross
  | .D,.E | .E,.D => .wing
  | _,_ => .none

private def weight (p q : Rat) (i j : Tag) :=
  match block i j with
  | .none => 0 | .full => 1 | .cross => p | .wing => q

private theorem unitWeight {p q : Rat} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (i j : Tag) :
    0 ≤ weight p q i j ∧ weight p q i j ≤ 1 := by
  unfold weight; cases block i j <;> grind only

private abbrev Key := Tag × Nat
private def points (t : Tag) (k : Nat) : List Key := (List.range k).map (fun i => (t,i))
private def vertices (s : Parts) :=
  points .A s.A ++ points .B s.B ++ points .C s.C ++ points .D s.D ++ points .E s.E

private theorem length_vertices (n : Nat) : (vertices (parts n)).length = n := by
  simpa only [vertices,points,List.length_append,List.length_map,List.length_range] using (rounding n).sum

private def adj (p q : Rat) (i j : Key) := word (weight p q i.1 j.1) (i.2+j.2)
private def addWeight (n : Nat) : Rat := 1000/n

/-- The four complete blocks and two balanced fractional blocks, on `Fin n`.
Only the AC density is raised, by `1000/n`, to clear the strict threshold. -/
def graph (n : Nat) : SimpleGraph n where
  adj i j := adj ((model n).P+addWeight n) (model n).Q
    (idx _ (length_vertices n) i) (idx _ (length_vertices n) j)
  symm i j := by
    have h (x y : Key) (p q : Rat) : adj p q x y = adj p q y x := by
      unfold adj
      rw [Nat.add_comm x.2 y.2]
      have e : block x.1 y.1 = block y.1 x.1 := by cases x.1 <;> cases y.1 <;> rfl
      simp only [weight,e]
    exact h ..
  loopless i := by
    have h (x : Key) (p q : Rat) : adj p q x x = false := by
      have e : block x.1 x.1 = .none := by cases x.1 <;> rfl
      simp [adj,weight,e,word,Rat.zero_mul]
    exact h ..

private def rawRow (a b c d e p q : Rat) (i : Tag) :=
  weight p q i .A*a + weight p q i .B*b + weight p q i .C*c +
    weight p q i .D*d + weight p q i .E*e

private def rowN (s : Parts) (p q : Rat) := rawRow s.A s.B s.C s.D s.E p q
private def rowZ (z : Model) := rawRow z.A z.B z.C z.D z.D z.P z.Q

private theorem degreeWithin {n : Nat} (v : Fin n)
    (hs : 0 ≤ (model n).P+addWeight n ∧ (model n).P+addWeight n ≤ 1) :
    let z := model n
    let r := rowN (parts n) (z.P+addWeight n) z.Q (idx _ (length_vertices n) v).1
    r-5 ≤ ((graph n).degree v : Rat) ∧ ((graph n).degree v : Rat) ≤ r+5 := by
  let x := idx _ (length_vertices n) v
  let s := parts n
  let p := (model n).P+addWeight n
  let q := (model n).Q
  let f := fun y : Key => (bit (adj p q x y) : Rat)
  have vals : ((graph n).degree v : Rat) = rs (vertices s) f := by
    unfold SimpleGraph.degree
    rw [castSum]
    exact indexed _ (length_vertices n) f
  have b (j : Tag) (k : Nat) : weight p q x.1 j*k-1 ≤ rs (points j k) f ∧
      rs (points j k) f ≤ weight p q x.1 j*k+1 := by
    simp only [points,rmap]
    exact wordBounds (unitWeight hs (good n).hq x.1 j) x.2 k
  have a1 := b .A s.A; have a2 := b .B s.B; have a3 := b .C s.C
  have a4 := b .D s.D; have a5 := b .E s.E
  simp only [vertices,rappend] at vals
  change rowN s p q x.1-5 ≤ _ ∧ _ ≤ rowN s p q x.1+5
  unfold rowN rawRow; constructor <;> grind only

private def dot (a b c d e : Rat) (f : Tag → Rat) :=
  f .A*a + f .B*b + f .C*c + f .D*d + f .E*e
private def dotN (s : Parts) := dot s.A s.B s.C s.D s.E
private def dotZ (z : Model) := dot z.A z.B z.C z.D z.D

private theorem dotRound {n : Nat} {s : Parts} {z : Model} (r : Rounding n s z)
    {f : Tag → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    (n : Rat)*dotZ z f - 5 ≤ dotN s f ∧ dotN s f ≤ n*dotZ z f + 20 := by
  have one {u v x : Rat} (h : u-1 ≤ v ∧ v ≤ u+4) (hx : 0 ≤ x ∧ x ≤ 1) :
      x*u-1 ≤ x*v ∧ x*v ≤ x*u+4 := by
    have l := OrderedRing.mul_le_mul_of_nonneg_left h.1 hx.1
    have h := OrderedRing.mul_le_mul_of_nonneg_left h.2 hx.1
    constructor <;> grind +distrib only
  have a := one r.a (hf .A); have b := one r.b (hf .B); have c := one r.c (hf .C)
  have d := one r.d (hf .D); have e := one r.e (hf .E)
  unfold dotN dotZ dot; constructor <;> grind +distrib only

private theorem sumParts (s : Parts) (f : Tag → Rat) :
    rs (vertices s) (fun x => f x.1) = dotN s f := by
  simp only [vertices,rappend,points,rmap,rconst,List.length_range,dotN,dot]
  grind only

private theorem rowUnit {n : Nat} {z : Model} (g : Good n z) (i : Tag) :
    0 ≤ rowZ z i ∧ rowZ z i ≤ 1 := by
  have part (j : Tag) (a : Rat) (nonneg : 0 ≤ a) : 0 ≤ weight z.P z.Q i j*a ∧
      weight z.P z.Q i j*a ≤ a := by
    have h := unitWeight (q := z.Q) (p := z.P) ⟨g.hp.1,by have := g.hp.2; grind only⟩ g.hq i j
    exact ⟨OrderedRing.mul_nonneg h.1 nonneg,by
      have := OrderedRing.mul_le_mul_of_nonneg_right h.2 nonneg; grind only⟩
  have a := part .A z.A (by have := g.ha.1; grind only)
  have b := part .B z.B g.hb.1
  have c := part .C z.C (by have := g.hc.1; grind only)
  have d := part .D z.D g.hd.1; have e := part .E z.D g.hd.1
  have total := g.total
  unfold rowZ rawRow; constructor <;> grind only

private theorem energySum (z : Model) : dotZ z (rowZ z) = 2*energy z.A z.B z.C z.D z.P z.Q := by
  simp only [dotZ,dot,rowZ,rawRow,weight,block,energy]; grind only

private def oppositeSize (s : Parts) : Tag → Nat
  | .A => s.C | .C => s.A | _ => 0

private theorem shift (s : Parts) (p q h : Rat) (i : Tag) :
    rowN s (p+h) q i = rowN s p q i+h*oppositeSize s i := by
  cases i <;> simp only [oppositeSize,rowN,rawRow,weight,block] <;> grind only

private def bonus : Tag → Rat | .A => 60 | _ => 0

private theorem sizes {n : Nat} (hn : 2000 ≤ n) :
    0 ≤ addWeight n ∧ addWeight n ≤ 1/2 ∧ addWeight n*n = 1000 ∧
    (n : Rat) ≤ 3*(parts n).A ∧ 6/100*(n : Rat) ≤ (parts n).C := by
  have big : (2000 : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  have np : 0 < (n : Rat) := by grind only
  have ha := (rounding n).a.1; have hc := (rounding n).c.1
  have ap := OrderedRing.mul_le_mul_of_nonneg_left (good n).ha.1 (Rat.le_of_lt np)
  have cp := OrderedRing.mul_le_mul_of_nonneg_left (good n).hc.1 (Rat.le_of_lt np)
  have cancel : addWeight n*n = 1000 := Rat.div_mul_cancel (by grind only)
  have pp : 0 < addWeight n := (Rat.lt_div_iff np).mpr (by grind only)
  have upper : addWeight n ≤ 1/2 := by
    apply Classical.byContradiction; intro neg
    have h := OrderedRing.mul_lt_mul_of_pos_right (show 1/2 < addWeight n by grind only) np
    grind only
  exact ⟨Rat.le_of_lt pp,upper,cancel,by grind +distrib only,by grind +distrib only⟩

private theorem bonusBounds {n : Nat} (hn : 2000 ≤ n) (i : Tag) :
    bonus i ≤ addWeight n*oppositeSize (parts n) i ∧
    addWeight n*oppositeSize (parts n) i ≤ 1000 := by
  obtain ⟨pos,_,id,_,cc⟩ := sizes hn
  have h := (rounding n).sum
  have su : oppositeSize (parts n) i ≤ n := by cases i <;> simp only [oppositeSize] <;> omega
  constructor
  case right =>
    rw [← id]
    exact OrderedRing.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr su) pos
  cases i with
  | A =>
    have := OrderedRing.mul_le_mul_of_nonneg_left cc pos
    change 60 ≤ addWeight n*(parts n).C
    grind +distrib only
  | B | C | D | E => exact OrderedRing.mul_nonneg pos Rat.natCast_nonneg

private theorem degreeCompare {n : Nat} (hn : 2000 ≤ n) (v : Fin n) :
    let i := (idx _ (length_vertices n) v).1
    let r := (n : Rat)*rowZ (model n) i
    r+bonus i-10 ≤ ((graph n).degree v : Rat) ∧ ((graph n).degree v : Rat) ≤ r+1025 := by
  let z := model n
  let s := parts n
  let i := (idx _ (length_vertices n) v).1
  have g : Good n z := good n
  obtain ⟨ap,ac,_⟩ := sizes hn
  have degree := degreeWithin v (by have := g.hp; change 0 ≤ z.P+addWeight n ∧ z.P+addWeight n ≤ 1; grind only)
  have b := bonusBounds hn i
  have r := dotRound (rounding n) (unitWeight (p := z.P) (q := z.Q)
    ⟨g.hp.1,by have := g.hp.2; grind only⟩ g.hq i)
  change (n : Rat)*rowZ z i-5 ≤ rowN s z.P z.Q i ∧ rowN s z.P z.Q i ≤ n*rowZ z i+20 at r
  change rowN s (z.P+addWeight n) z.Q i-5 ≤ _ ∧ _ ≤ rowN s (z.P+addWeight n) z.Q i+5 at degree
  rw [shift] at degree
  change (n : Rat)*rowZ z i+bonus i-10 ≤ _ ∧ _ ≤ (n : Rat)*rowZ z i+1025
  constructor <;> grind only

/-- Every order beyond the explicit cutoff is strictly above Mantel,
not merely asymptotic to edge density one quarter from below. -/
theorem above_threshold {n : Nat} (hn : 2000 ≤ n) : n^2/4 < (graph n).edgeCount := by
  let s := parts n
  let z := model n
  let vals := fun i : Tag => (n : Rat)*rowZ z i+bonus i-10
  have lower := rmono (List.finRange n) (f := fun i => vals (idx _ (length_vertices n) i).1)
    (g := (graph n).d) (fun i _ => (degreeCompare hn i).1)
  rw [(graph n).handshake,indexed _ (length_vertices n) (fun x : Key => vals x.1),sumParts] at lower
  have sm : (s.A : Rat)+s.B+s.C+s.D+s.E = n := by
    simpa only [Rat.natCast_add] using congrArg (fun k : Nat => (k : Rat)) (rounding n).sum
  have expansion : dotN s vals = (n : Rat)*dotN s (rowZ z) +60*s.A-10*n := by
    simp only [dotN,dot,vals,bonus]; grind only
  change dotN s vals ≤ 2*((graph n).edgeCount : Rat) at lower
  rw [expansion] at lower
  have expected := (dotRound (rounding n) (rowUnit (good n))).1
  rw [energySum] at expected
  have np := Rat.natCast_nonneg (a := n)
  have he := OrderedRing.mul_le_mul_of_nonneg_left (good n).edge np
  have hs := OrderedRing.mul_le_mul_of_nonneg_left expected np
  have ha := (sizes hn).2.2.2.1
  have big : (2000 : Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  apply (graph n).above_iff.mpr
  apply Rat.natCast_lt_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_ofNat]
  change (n : Rat)*(-1) ≤ n*(n*(energy z.A z.B z.C z.D z.P z.Q-1/4)) at he
  change (n : Rat)*(n*(2*energy z.A z.B z.C z.D z.P z.Q)-5) ≤ n*dotN s (rowZ z) at hs
  change (n : Rat) ≤ 3*s.A at ha
  grind +distrib only

private theorem support {p q : Rat} {x y : Key} (h : adj p q x y = true) :
    block x.1 y.1 ≠ .none := by
  intro e; simp [adj,weight,e,word] at h

private theorem shapes (z : Model) (i j k : Tag) (a : block i j ≠ .none)
    (b : block j k ≠ .none) (c : block k i ≠ .none) :
    rowZ z i+rowZ z j+rowZ z k = abcScore z.A z.B z.C z.D z.P ∨
    rowZ z i+rowZ z j+rowZ z k = adeScore z.A z.B z.C z.D z.P z.Q := by
  cases i <;> cases j <;> cases k <;> simp only [block] at a b c <;>
    first | contradiction | (simp only [rowZ,rawRow,weight,block,abcScore,adeScore]; grind only)

theorem triangle_upper {n : Nat} (hn : 2000 ≤ n) {i j k : Fin n}
    (tri : (graph n).Triangle i j k) :
    ((graph n).score i j k : Rat) ≤ (rootBox n).lo*n+3076 := by
  let z := model n
  let tag := fun i : Fin n => (idx _ (length_vertices n) i).1
  obtain ⟨ij,jk,ki⟩ := tri
  have h := shapes z (tag i) (tag j) (tag k) (support ij) (support jk) (support ki)
  have bounds (v : Fin n) : ((graph n).degree v : Rat) ≤ (n : Rat)*rowZ z (tag v)+1025 :=
    (degreeCompare hn v).2
  have u := bounds i; have v := bounds j; have w := bounds k
  have sc : (n : Rat)*(rowZ z (tag i)+rowZ z (tag j)+rowZ z (tag k) - (rootBox n).lo) ≤ 1 := by
    rcases h with h|h
    · rw [h]; exact (good n).abc
    · rw [h]; exact (good n).ade
  simp only [SimpleGraph.score,Rat.natCast_add]; grind +distrib only

theorem maximum_upper {n : Nat} (hn : 2000 ≤ n) (j : Nat) :
    ((graph n).maxTriangleDegreeSum : Rat) ≤ (rootBox j).hi*n+3076 := by
  obtain ⟨i,k,l,tri,eq⟩ := (graph n).maximum_attained (above_threshold hn)
  rw [← eq]
  have hi := triangle_upper hn tri
  have := OrderedRing.mul_le_mul_of_nonneg_right (crossBox n j) (Rat.natCast_nonneg (a := n))
  grind only

end Butterfly

/-- The same explicit graph works at *all* precisions of the algebraic
root. `C = 3076, N₀ = 2000` favor a short discrepancy proof over optimizing
the additive constant. No hypothesis about the continuous minimum is used. -/
theorem sharp_upper_bound (n : Nat) (hn : 2000 ≤ n) :
    ∃ G : SimpleGraph n, n^2/4 < G.edgeCount ∧
      ∀ j, (G.maxTriangleDegreeSum : Rat) ≤ (rootBox j).hi*n+3076 :=
  ⟨Butterfly.graph n,Butterfly.above_threshold hn,Butterfly.maximum_upper hn⟩

/-- A spanning subgraph of the explicit butterfly reaches exactly the first
admissible integer edge count, with the same bound at the true coefficient. -/
theorem sharp_upper_bound_exact (n : Nat) (hn : 2000 ≤ n) :
    let G := (Butterfly.graph n).takeEdges (n^2/4+1)
    G.edgeCount = n^2/4+1 ∧ ∀ j, (G.maxTriangleDegreeSum : Rat) ≤ (rootBox j).hi*n+3076 := by
  let H := Butterfly.graph n
  let m := n^2/4+1
  have he : n^2/4 < H.edgeCount := Butterfly.above_threshold hn
  have count : (H.takeEdges m).edgeCount = m := (H.takeEdges_count m).trans (Nat.min_eq_left he)
  refine ⟨count,?_⟩
  have mono := Rat.natCast_le_natCast.mpr (H.takeEdges_max_le m)
  exact fun j => Rat.le_trans mono (Butterfly.maximum_upper hn j)

theorem extremal_upper_bound {n : Nat} (hn : 2000 ≤ n) (j : Nat) :
    (extremalValue n : Rat) ≤ (rootBox j).hi*n+3076 := by
  obtain ⟨G,he,cap⟩ := sharp_upper_bound n hn
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr ((extremalValue_spec G he).2 G he)) (cap j)

/-- In the order of the named real this is `y₀ n ≤ h(n) ≤ y₀ n + 3076`. -/
theorem extremal_sandwich (no : ContinuousNormalizedContradiction) {n : Nat}
    (hn : 2000 ≤ n) (j : Nat) :
    (rootBox j).lo*n ≤ (extremalValue n : Rat) ∧ (extremalValue n : Rat) ≤ (rootBox j).hi*n+3076 := by
  obtain ⟨⟨G,he,eq⟩,_⟩ := extremalValue_exists (n := n) (by omega)
  have low := finite_lower_bound no G he j
  rw [← G.normalized_cap he] at low
  have h := OrderedRing.mul_le_mul_of_nonneg_right (Rat.le_trans low (G.cap_le he))
    (Rat.natCast_nonneg (a := n))
  rw [Rat.div_mul_cancel (show (n : Rat) ≠ 0 by have := (G.scale_data he).1; grind only),eq] at h
  exact ⟨h,extremal_upper_bound hn j⟩


end Erdos1033.FiniteBridge
