import Std

/-!
Finite, unweighted simple graphs. Each edge and triangle is counted once, in
increasing vertex order. All counts and unnormalized moments are natural
numbers. A rational cap need not be integral.
-/

set_option autoImplicit false

namespace Erdos1033.FiniteGraphMoments

private def listSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + listSum l f

/-- Sum over every vertex exactly once, including the empty sum for `n = 0`. -/
def vsum {n : Nat} (f : Fin n → Nat) : Nat := listSum (List.finRange n) f

private theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun a => f a + g a) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [listSum, ih]; omega

private theorem listSum_mul {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    listSum l (fun a => f a * k) = listSum l f * k := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih => simp only [listSum, ih, Nat.add_mul]

private theorem listSum_const {α : Type} (l : List α) (k : Nat) :
    listSum l (fun _ => k) = l.length * k := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih => simp [listSum, ih, Nat.succ_mul, Nat.add_comm]

private theorem listSum_mono {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ a, f a ≤ g a) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a) ih

private theorem listSum_swap {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    listSum l (fun a => listSum m (f a)) = listSum m (fun b => listSum l (fun a => f a b)) := by
  induction l with
  | nil => simp [listSum, listSum_const]
  | cons a l ih => simp only [listSum, listSum_add, ih]

private theorem listSum_pos {α : Type} (l : List α) (f : α → Nat) :
    0 < listSum l f ↔ ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    simp only [listSum, Nat.add_pos_iff_pos_or_pos, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨b, hb, h⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨b, Or.inr hb, h⟩
    · rintro ⟨b, rfl | hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, hb, h⟩

variable {n : Nat}

private theorem vadd (f g : Fin n → Nat) :
    vsum (fun u => f u + g u) = vsum f + vsum g := listSum_add ..

private theorem vmul (f : Fin n → Nat) (k : Nat) :
    vsum (fun u => f u * k) = vsum f * k := listSum_mul ..

private theorem vmulLeft (k : Nat) (f : Fin n → Nat) :
    vsum (fun u => k * f u) = k * vsum f := by simpa only [Nat.mul_comm k] using vmul f k

private theorem vconst (k : Nat) : vsum (n := n) (fun _ => k) = n * k := by
  simp only [vsum, listSum_const, List.length_finRange]

private theorem vmono {f g : Fin n → Nat} (h : ∀ u, f u ≤ g u) :
    vsum f ≤ vsum g := listSum_mono _ h

private theorem vpos (f : Fin n → Nat) : 0 < vsum f ↔ ∃ u, 0 < f u := by
  simp only [vsum, listSum_pos, List.mem_finRange, true_and]

private def sum2 (f : Fin n → Fin n → Nat) : Nat := vsum fun u => vsum (f u)

private def sum3 (f : Fin n → Fin n → Fin n → Nat) : Nat := vsum fun u => vsum fun v => vsum (f u v)

private theorem s2add (f g : Fin n → Fin n → Nat) :
    sum2 (fun u v => f u v + g u v) = sum2 f + sum2 g := by simp only [sum2, vadd]

private theorem s2mul (f : Fin n → Fin n → Nat) (k : Nat) :
    sum2 (fun u v => f u v * k) = sum2 f * k := by simp only [sum2, vmul]

private theorem s2swap (f : Fin n → Fin n → Nat) :
    sum2 (fun u v => f v u) = sum2 f := listSum_swap ..

private theorem s2mono {f g : Fin n → Fin n → Nat} (h : ∀ u v, f u v ≤ g u v) :
    sum2 f ≤ sum2 g := vmono fun u => vmono (h u)

private theorem s3add (f g : Fin n → Fin n → Fin n → Nat) :
    sum3 (fun u v w => f u v w + g u v w) = sum3 f + sum3 g := by simp only [sum3, vadd]

private theorem s3mul (f : Fin n → Fin n → Fin n → Nat) (k : Nat) :
    sum3 (fun u v w => f u v w * k) = sum3 f * k := by simp only [sum3, vmul]

private theorem s3swapLast (f : Fin n → Fin n → Fin n → Nat) :
    sum3 (fun u v w => f u w v) = sum3 f := by
  exact congrArg vsum (funext fun u => s2swap (f u))

private theorem s3rotate (f : Fin n → Fin n → Fin n → Nat) :
    sum3 (fun u v w => f w u v) = sum3 f := by
  calc
    _ = sum3 (fun u v w => f v u w) := s3swapLast (fun u v w => f v u w)
    _ = _ := s2swap (fun u v => vsum (f u v))

private theorem s2prod (f g : Fin n → Nat) :
    sum2 (fun u v => f u * g v) = vsum f * vsum g := by simp only [sum2, vmulLeft, vmul]

private theorem twoMulLeSquares (a b : Nat) : 2 * (a*b) ≤ a^2 + b^2 := by
  rcases Nat.le_total a b with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h <;> grind

/-- Sum `2ab ≤ a²+b²` over all ordered vertex pairs. No division by `n`. -/
theorem finite_cauchy (f : Fin n → Nat) : (vsum f)^2 ≤ n * vsum (fun u => (f u)^2) := by
  have h := s2mono fun u v => twoMulLeSquares (f u) (f v)
  have hl : sum2 (fun u v => 2 * (f u * f v)) = 2 * (vsum f)^2 := by
    simp only [Nat.two_mul, s2add, s2prod, Nat.pow_two]
  have hr : sum2 (fun u v => (f u)^2 + (f v)^2) = 2 * (n * vsum (fun u => (f u)^2)) := by
    rw [s2add (fun u _ => (f u)^2) (fun _ v => (f v)^2)]
    simp only [sum2, vconst, vmulLeft, Nat.two_mul]
  rw [hl, hr] at h
  omega

private def listMax {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => max (f a) (listMax l f)

private def vmax (f : Fin n → Nat) : Nat := listMax (List.finRange n) f

private theorem listMax_le {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    listMax l f ≤ k ↔ ∀ a ∈ l, f a ≤ k := by
  induction l with
  | nil => simp [listMax]
  | cons a l ih => simp only [listMax, Nat.max_le, ih, List.forall_mem_cons]

private theorem vmax_le (f : Fin n → Nat) (k : Nat) :
    vmax f ≤ k ↔ ∀ u, f u ≤ k := by simp only [vmax, listMax_le, List.mem_finRange, true_implies]

private def ratListSum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + ratListSum l f

private def rsum (f : Fin n → Rat) : Rat := ratListSum (List.finRange n) f

private theorem ratListSum_mono {α : Type} (l : List α) {f g : α → Rat}
    (h : ∀ a, f a ≤ g a) : ratListSum l f ≤ ratListSum l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih => exact Lean.Grind.OrderedAdd.add_le_add (h a) ih

private theorem rmono {f g : Fin n → Rat} (h : ∀ u, f u ≤ g u) : rsum f ≤ rsum g :=
  ratListSum_mono _ h

private theorem ratListSum_mul {α : Type} (l : List α) (k : Rat) (f : α → Rat) :
    ratListSum l (fun a => k * f a) = k * ratListSum l f := by
  induction l with
  | nil => simp [ratListSum]
  | cons a l ih => simp only [ratListSum, ih, Rat.mul_add]

private theorem rmul (k : Rat) (f : Fin n → Rat) : rsum (fun u => k * f u) = k * rsum f :=
  ratListSum_mul ..

private theorem ratListSum_cast {α : Type} (l : List α) (f : α → Nat) :
    ratListSum l (fun a => (f a : Rat)) = (listSum l f : Rat) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [ratListSum, listSum, ih, Rat.natCast_add]

private theorem rcast (f : Fin n → Nat) : rsum (fun u => (f u : Rat)) = (vsum f : Rat) :=
  ratListSum_cast ..

structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

namespace FinGraph

variable (G : FinGraph n)

private def bit (b : Bool) : Nat := if b then 1 else 0

private def entry (u v : Fin n) : Nat := bit (G.adj u v)

private def upEdge (u v : Fin n) : Nat := if u < v then G.entry u v else 0

def deg (u : Fin n) : Nat := vsum (G.entry u)

def codeg (u v : Fin n) : Nat := vsum fun w => G.entry u w * G.entry v w

/-- Number of vertices adjacent to neither endpoint. -/
def comiss (u v : Fin n) : Nat := vsum fun w => bit (!(G.adj u w || G.adj v w))

/-- Weights are evaluated on the increasing representative of an unordered edge. -/
def edgeSum (f : Fin n → Fin n → Nat) : Nat := sum2 fun u v => G.upEdge u v * f u v

def edgeCount : Nat := G.edgeSum fun _ _ => 1

abbrev Triangle (u v w : Fin n) : Prop :=
  G.adj u v = true ∧ G.adj u w = true ∧ G.adj v w = true

private def upTri (u v w : Fin n) : Nat := if u < v ∧ v < w ∧ G.Triangle u v w then 1 else 0

/-- Weights are evaluated on the increasing representative of an unordered triangle. -/
def triSum (f : Fin n → Fin n → Fin n → Nat) : Nat :=
  sum3 fun u v w => G.upTri u v w * f u v w

def triCount : Nat := G.triSum fun _ _ _ => 1

private theorem entry_split (u v : Fin n) :
    G.entry u v = G.upEdge u v + G.upEdge v u := by
  by_cases h : u = v
  · subst v; simp [entry, upEdge, bit, G.loopless]
  · by_cases huv : u < v
    · have hnot : ¬ v < u := by omega
      simp [upEdge, huv, hnot]
    · have hvu : v < u := by omega
      simp [upEdge, huv, hvu, entry, G.symm u v]

private theorem edge_add (f g : Fin n → Fin n → Nat) :
    G.edgeSum (fun u v => f u v + g u v) = G.edgeSum f + G.edgeSum g := by
  simp only [edgeSum, Nat.mul_add, s2add]

private theorem edge_const (k : Nat) : G.edgeSum (fun _ _ => k) = G.edgeCount * k := by
  simp only [edgeSum, edgeCount, Nat.mul_one, s2mul]

private theorem tri_add (f g : Fin n → Fin n → Fin n → Nat) :
    G.triSum (fun u v w => f u v w + g u v w) = G.triSum f + G.triSum g := by
  simp only [triSum, Nat.mul_add, s3add]

private theorem tri_const (k : Nat) : G.triSum (fun _ _ _ => k) = G.triCount * k := by
  simp only [triSum, triCount, Nat.mul_one, s3mul]

/-- Mark either endpoint of each edge with an arbitrary vertex weight. -/
theorem edge_endpoint_sum (f : Fin n → Nat) :
    vsum (fun u => G.deg u * f u) = G.edgeSum (fun u v => f u + f v) := by
  calc
    _ = sum2 (fun u v => G.entry u v * f u) := by simp only [sum2, deg, vmul]
    _ = sum2 (fun u v => G.upEdge u v * f u) + sum2 (fun u v => G.upEdge v u * f u) := by
      conv => lhs; arg 1; intro u v; rw [G.entry_split u v, Nat.add_mul]
      exact s2add ..
    _ = sum2 (fun u v => G.upEdge u v * f u) + sum2 (fun u v => G.upEdge u v * f v) := by
      rw [s2swap (fun u v => G.upEdge u v * f v)]
    _ = _ := by simp only [edgeSum, Nat.mul_add, s2add]

theorem handshake : vsum G.deg = 2 * G.edgeCount := by
  have h := G.edge_endpoint_sum (fun _ => 1)
  simpa only [Nat.mul_one, G.edge_const, Nat.mul_comm 2] using h

private theorem tri_piece (u v w : Fin n) :
    G.upEdge u v * (G.entry u w * G.entry v w) =
      G.upTri u v w + G.upTri u w v + G.upTri w u v := by
  have h₂ : G.Triangle u w v ↔ G.Triangle u v w := by
    simp only [Triangle, G.symm w v]; grind only
  have h₃ : G.Triangle w u v ↔ G.Triangle u v w := by
    simp only [Triangle, G.symm w u, G.symm w v]; grind only
  simp only [upTri, h₂, h₃]
  by_cases ht : G.Triangle u v w
  · have huw : u ≠ w := by rintro rfl; simpa [G.loopless] using ht.2.1
    have hvw : v ≠ w := by rintro rfl; simpa [G.loopless] using ht.2.2
    simp [Triangle, upEdge, entry, bit, ht.1, ht.2.1, ht.2.2]
    split <;> split <;> split <;> split <;> omega
  · simp only [ht, and_false, ite_false, Nat.add_zero]
    by_cases huv : u < v
    · cases h₁ : G.adj u v <;> cases h₂' : G.adj u w <;> cases h₃' : G.adj v w <;>
        simp [Triangle, upEdge, entry, bit, huv, h₁, h₂', h₃'] at ht ⊢
    · simp [upEdge, huv]

/-- Mark each edge by `f`. Each triangle contributes its three edge marks. -/
theorem edge_triangle_incidence (f : Fin n → Fin n → Nat) :
    G.edgeSum (fun u v => G.codeg u v * f u v) = G.triSum (fun u v w => f u v + f u w + f v w) := by
  calc
    _ = sum3 (fun u v w => G.upEdge u v * (G.entry u w * G.entry v w) * f u v) := by
      simp only [edgeSum, sum2, sum3, codeg, vmul, vmulLeft]
      simp only [Nat.mul_assoc]
    _ = sum3 (fun u v w => G.upTri u v w * f u v) + sum3 (fun u v w => G.upTri u w v * f u v) +
        sum3 (fun u v w => G.upTri w u v * f u v) := by
      simp only [G.tri_piece, Nat.add_mul, s3add]
    _ = _ := by
      rw [s3swapLast (fun u v w => G.upTri u v w * f u w), s3rotate (fun u v w => G.upTri u v w * f v w)]
      simp only [triSum, Nat.mul_add, s3add]

theorem edge_codegree_sum : G.edgeSum G.codeg = 3 * G.triCount := by
  simpa only [Nat.mul_one, G.tri_const, Nat.mul_comm 3] using G.edge_triangle_incidence (fun _ _ => 1)

/-- In contrast to `triCount`, all six labelings of each triangle are included. -/
def orderedTriangleCount : Nat :=
  vsum fun u => vsum fun v => vsum fun w => if G.Triangle u v w then 1 else 0

theorem ordered_triangle_count : G.orderedTriangleCount = 6 * G.triCount := by
  have h (u v w : Fin n) : (if G.Triangle u v w then 1 else 0 : Nat) =
      G.entry u v * (G.entry u w * G.entry v w) := by
    by_cases h₁ : G.adj u v = true <;> by_cases h₂ : G.adj u w = true <;> by_cases h₃ : G.adj v w = true <;>
      simp [Triangle, entry, bit, h₁, h₂, h₃]
  have flip (u v : Fin n) : G.codeg v u = G.codeg u v := congrArg vsum (funext fun _ => Nat.mul_comm ..)
  calc
    _ = sum2 (fun u v => G.entry u v * G.codeg u v) := by
      simp only [orderedTriangleCount, h, sum2, codeg, vmulLeft]
    _ = G.edgeSum G.codeg + sum2 (fun u v => G.upEdge v u * G.codeg u v) := by
      conv => lhs; arg 1; intro u v; rw [G.entry_split u v, Nat.add_mul]
      exact s2add ..
    _ = G.edgeSum G.codeg + G.edgeSum G.codeg := by
      rw [s2swap (fun u v => G.upEdge u v * G.codeg v u)]
      exact congrArg (G.edgeSum G.codeg + ·) (congrArg sum2 (funext fun u => funext fun v =>
        congrArg (G.upEdge u v * ·) (flip u v)))
    _ = _ := by rw [G.edge_codegree_sum]; omega

theorem degree_codegree_balance (u v : Fin n) :
    G.deg u + G.deg v + G.comiss u v = n + G.codeg u v := by
  have h (w : Fin n) : G.entry u w + G.entry v w + bit (!(G.adj u w || G.adj v w)) =
      1 + G.entry u w * G.entry v w := by
    cases hu : G.adj u w <;> cases hv : G.adj v w <;> simp [entry, bit, hu, hv]
  simpa only [vadd, vconst, Nat.mul_one, deg, comiss, codeg] using congrArg vsum (funext h)

theorem edge_degree_sum : G.edgeSum (fun u v => G.deg u + G.deg v) = vsum (fun v => (G.deg v)^2) := by
  simpa only [Nat.pow_two] using (G.edge_endpoint_sum G.deg).symm

/-- Keeping the pairs with a common nonneighbor makes the moment bound exact. -/
theorem second_moment_balance :
    vsum (fun v => (G.deg v)^2) + G.edgeSum G.comiss = n * G.edgeCount + 3 * G.triCount := by
  calc
    _ = G.edgeSum (fun u v => G.deg u + G.deg v + G.comiss u v) := by
      rw [G.edge_add (fun u v => G.deg u + G.deg v) G.comiss, G.edge_degree_sum]
    _ = G.edgeSum (fun u v => n + G.codeg u v) :=
      congrArg G.edgeSum (funext fun u => funext (G.degree_codegree_balance u))
    _ = _ := by rw [G.edge_add (fun _ _ => n) G.codeg, G.edge_const, G.edge_codegree_sum, Nat.mul_comm n]

theorem degree_cauchy_schwarz : (vsum G.deg)^2 ≤ n * vsum (fun v => (G.deg v)^2) :=
  finite_cauchy G.deg

theorem degree_sum_square : (vsum G.deg)^2 = 4 * G.edgeCount^2 := by rw [G.handshake]; grind

/-- Denominator-free Goodman/Moon–Moser bound, with unordered triangles. -/
theorem moon_moser : 4 * G.edgeCount^2 ≤ n^2 * G.edgeCount + 3 * n * G.triCount := by
  have h := G.second_moment_balance
  have hs : vsum (fun v => (G.deg v)^2) ≤ n * G.edgeCount + 3 * G.triCount := by omega
  calc
    _ = (vsum G.deg)^2 := G.degree_sum_square.symm
    _ ≤ n * vsum (fun v => (G.deg v)^2) := G.degree_cauchy_schwarz
    _ ≤ n * (n * G.edgeCount + 3 * G.triCount) := Nat.mul_le_mul_left n hs
    _ = _ := by grind

/-- Natural division here is the floor: the strict hypothesis includes the first edge over the threshold. -/
theorem mantel (he : n^2 / 4 < G.edgeCount) : 0 < G.triCount := by
  by_cases h : 0 < G.triCount
  · exact h
  · have h₀ := Nat.eq_zero_of_not_pos h
    have bound := G.moon_moser
    rw [h₀, Nat.mul_zero, Nat.add_zero] at bound
    have strict := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp he
    have ep : 0 < G.edgeCount := Nat.lt_of_le_of_lt (Nat.zero_le _) he
    have bad := Nat.mul_lt_mul_of_pos_right strict ep
    have norm : G.edgeCount * 4 * G.edgeCount = 4 * G.edgeCount^2 := by grind
    rw [norm] at bad; omega

private theorem indicator_pos (p : Prop) [Decidable p] : 0 < (if p then 1 else 0 : Nat) ↔ p := by
  by_cases h : p <;> simp [h]

theorem triCount_pos_iff :
    0 < G.triCount ↔ ∃ u v w, u < v ∧ v < w ∧ G.Triangle u v w := by
  simp only [triCount, triSum, sum3, Nat.mul_one, vpos, upTri, indicator_pos]

theorem mantel_witness (he : n^2 / 4 < G.edgeCount) : ∃ u v w, u < v ∧ v < w ∧ G.Triangle u v w :=
  G.triCount_pos_iff.mp (G.mantel he)

def triDegSum (u v w : Fin n) : Nat := G.deg u + G.deg v + G.deg w

/-- Codegree-weighted endpoint scores equal twice the sum of the triangle scores. -/
theorem edge_weighted_triangle_degrees :
    G.edgeSum (fun u v => G.codeg u v * (G.deg u + G.deg v)) = 2 * G.triSum G.triDegSum := by
  have h (u v w : Fin n) : (G.deg u + G.deg v) + (G.deg u + G.deg w) + (G.deg v + G.deg w) =
      G.triDegSum u v w + G.triDegSum u v w := by unfold triDegSum; omega
  rw [G.edge_triangle_incidence (fun u v => G.deg u + G.deg v), Nat.two_mul, ← G.tri_add]
  exact congrArg G.triSum (funext fun u => funext fun v => funext (h u v))

/-- All orderings give the same score; the maximum is zero when there is no triangle. -/
def maxTriDegSum : Nat :=
  vmax fun u => vmax fun v => vmax fun w => if G.Triangle u v w then G.triDegSum u v w else 0

theorem maxTriDegSum_le_iff (k : Nat) :
    G.maxTriDegSum ≤ k ↔ ∀ u v w, G.Triangle u v w → G.triDegSum u v w ≤ k := by
  simp only [maxTriDegSum, vmax_le]
  constructor
  · intro h u v w ht; simpa only [ite_eq_left ht] using h u v w
  · intro h u v w; split
    · exact h u v w ‹_›
    · exact Nat.zero_le _

theorem triangle_score_le_max {u v w : Fin n} (ht : G.Triangle u v w) :
    G.triDegSum u v w ≤ G.maxTriDegSum := (G.maxTriDegSum_le_iff _).1 (Nat.le_refl _) u v w ht

theorem maxTriDegSum_attained (h : 0 < G.triCount) :
    ∃ u v w, G.Triangle u v w ∧ G.triDegSum u v w = G.maxTriDegSum := by
  obtain ⟨u, v, w, _, _, ht⟩ := G.triCount_pos_iff.mp h
  by_cases hm : G.maxTriDegSum = 0
  · have hs := G.triangle_score_le_max ht
    exact ⟨u, v, w, ht, by omega⟩
  · apply Classical.byContradiction; intro hn
    have h' := (G.maxTriDegSum_le_iff (G.maxTriDegSum-1)).2 (by
      intro a b c ht'
      have hs := G.triangle_score_le_max ht'
      have ne : G.triDegSum a b c ≠ G.maxTriDegSum := fun he => hn ⟨a, b, c, ht', he⟩
      omega)
    omega

theorem triangle_cap {B : Rat} (hB : (G.maxTriDegSum : Rat) ≤ B) {u v w : Fin n}
    (ht : G.Triangle u v w) : (G.triDegSum u v w : Rat) ≤ B :=
  Rat.le_trans (Rat.natCast_le_natCast.mpr (G.triangle_score_le_max ht)) hB

/-- A rational sum over the same increasing representatives as `triSum`. -/
def ratTriSum (f : Fin n → Fin n → Fin n → Rat) : Rat :=
  rsum fun u => rsum fun v => rsum fun w => (G.upTri u v w : Rat) * f u v w

theorem ratTriSum_natCast (f : Fin n → Fin n → Fin n → Nat) :
    G.ratTriSum (fun u v w => (f u v w : Rat)) = (G.triSum f : Rat) := by
  simp only [ratTriSum, triSum, sum3, ← Rat.natCast_mul, rcast]

private theorem ratTriSum_scale (k : Rat) (f : Fin n → Fin n → Fin n → Rat) :
    G.ratTriSum (fun u v w => k * f u v w) = k * G.ratTriSum f := by
  unfold ratTriSum
  conv =>
    lhs; arg 1; intro u; arg 1; intro v; arg 1; intro w
    rw [← Rat.mul_assoc, Rat.mul_comm _ k, Rat.mul_assoc]
  simp only [rmul]

/-- Arbitrary nonnegative rational weights on the actual triangles, not just uniform sampling. -/
theorem weighted_triangle_cap {B : Rat} (hB : (G.maxTriDegSum : Rat) ≤ B)
    (W : Fin n → Fin n → Fin n → Rat) (hW : ∀ u v w, G.Triangle u v w → 0 ≤ W u v w) :
    G.ratTriSum (fun u v w => (G.triDegSum u v w : Rat) * W u v w) ≤ B * G.ratTriSum W := by
  rw [← G.ratTriSum_scale]
  apply rmono; intro u; apply rmono; intro v; apply rmono; intro w
  by_cases ht : u < v ∧ v < w ∧ G.Triangle u v w
  · exact Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (G.triangle_cap hB ht.2.2) (hW u v w ht.2.2)) Rat.natCast_nonneg
  · simp [upTri, ht]

theorem triangle_degree_average {B : Rat} (hB : (G.maxTriDegSum : Rat) ≤ B) :
    (G.triSum G.triDegSum : Rat) ≤ B * (G.triCount : Rat) := by
  have h := G.weighted_triangle_cap hB (fun _ _ _ => 1) (by intros; decide)
  have one : G.ratTriSum (fun _ _ _ => 1) = (G.triCount : Rat) :=
    G.ratTriSum_natCast (fun _ _ _ => 1)
  simpa only [Rat.mul_one, G.ratTriSum_natCast, one] using h

/-- The `true` vertices form X; the `false` vertices form its disjoint complement Y. -/
def shoreSize (X : Fin n → Bool) : Nat := vsum fun u => bit (X u)

def shoreDegree (X : Fin n → Bool) : Nat := vsum fun u => G.deg u * bit (X u)

private def edgeClass (X : Fin n → Bool) (k : Nat) (u v : Fin n) : Nat :=
  if bit (X u) + bit (X v) = k then 1 else 0

private def triClass (X : Fin n → Bool) (k : Nat) (u v w : Fin n) : Nat :=
  if bit (X u) + bit (X v) + bit (X w) = k then 1 else 0

/-- `k` is the number of vertices of the edge in X: 2 = XX, 1 = XY, 0 = YY. -/
def edgeRoleCount (X : Fin n → Bool) (k : Nat) : Nat := G.edgeSum (edgeClass X k)

/-- `k` is the number of vertices of the triangle in X, independently of vertex order. -/
def triRoleCount (X : Fin n → Bool) (k : Nat) : Nat := G.triSum (triClass X k)

/-- Incidences of triangles with vertices in X; a triangle can contribute 0, 1, 2, or 3. -/
def triangleShoreSlots (X : Fin n → Bool) : Nat :=
  G.triSum fun u v w => bit (X u) + bit (X v) + bit (X w)

theorem partition_vertex_count (X : Fin n → Bool) :
    shoreSize X + shoreSize (fun v => !(X v)) = n := by
  have h (u : Fin n) : bit (X u) + bit (!(X u)) = 1 := by cases X u <;> decide
  simpa only [shoreSize, vadd, vconst, Nat.mul_one] using congrArg vsum (funext h)

theorem complement_size (X : Fin n → Bool) : shoreSize (fun v => !(X v)) = n - shoreSize X := by
  have := partition_vertex_count X; omega

theorem partition_edge_count (X : Fin n → Bool) :
    G.edgeCount = G.edgeRoleCount X 2 + G.edgeRoleCount X 0 + G.edgeRoleCount X 1 := by
  have h (u v : Fin n) : 1 = edgeClass X 2 u v + edgeClass X 0 u v + edgeClass X 1 u v := by
    cases hu : X u <;> cases hv : X v <;> simp [edgeClass, bit, hu, hv]
  simpa only [edgeCount, edgeRoleCount, G.edge_add] using congrArg G.edgeSum (funext fun u => funext (h u))

theorem partition_triangle_count (X : Fin n → Bool) :
    G.triCount = G.triRoleCount X 3 + G.triRoleCount X 2 + G.triRoleCount X 1 + G.triRoleCount X 0 := by
  have h (u v w : Fin n) :
      1 = triClass X 3 u v w + triClass X 2 u v w + triClass X 1 u v w + triClass X 0 u v w := by
    cases hu : X u <;> cases hv : X v <;> cases hw : X w <;> simp [triClass, bit, hu, hv, hw]
  simpa only [triCount, triRoleCount, G.tri_add] using
    congrArg G.triSum (funext fun u => funext fun v => funext (h u v))

theorem partition_degree_X (X : Fin n → Bool) :
    G.shoreDegree X = 2 * G.edgeRoleCount X 2 + G.edgeRoleCount X 1 := by
  have h (u v : Fin n) : bit (X u) + bit (X v) =
      edgeClass X 2 u v + edgeClass X 2 u v + edgeClass X 1 u v := by
    cases hu : X u <;> cases hv : X v <;> simp [edgeClass, bit, hu, hv]
  rw [shoreDegree, G.edge_endpoint_sum]
  simpa only [edgeRoleCount, G.edge_add, Nat.two_mul] using congrArg G.edgeSum (funext fun u => funext (h u))

theorem partition_degree_Y (X : Fin n → Bool) :
    G.shoreDegree (fun v => !(X v)) = 2 * G.edgeRoleCount X 0 + G.edgeRoleCount X 1 := by
  have h (u v : Fin n) : bit (!(X u)) + bit (!(X v)) =
      edgeClass X 0 u v + edgeClass X 0 u v + edgeClass X 1 u v := by
    cases hu : X u <;> cases hv : X v <;> simp [edgeClass, bit, hu, hv]
  rw [shoreDegree, G.edge_endpoint_sum]
  simpa only [edgeRoleCount, G.edge_add, Nat.two_mul] using congrArg G.edgeSum (funext fun u => funext (h u))

private theorem triangle_shore_slots (X : Fin n → Bool) :
    G.triangleShoreSlots X = 3 * G.triRoleCount X 3 + 2 * G.triRoleCount X 2 + G.triRoleCount X 1 ∧
    G.triangleShoreSlots (fun v => !(X v)) = G.triRoleCount X 2 + 2 * G.triRoleCount X 1 + 3 * G.triRoleCount X 0 := by
  have three (a : Nat) : 3*a = a+a+a := by omega
  have hx (u v w : Fin n) : bit (X u) + bit (X v) + bit (X w) =
      (triClass X 3 u v w + triClass X 3 u v w + triClass X 3 u v w) +
      (triClass X 2 u v w + triClass X 2 u v w) + triClass X 1 u v w := by
    cases hu : X u <;> cases hv : X v <;> cases hw : X w <;> simp [triClass, bit, hu, hv, hw]
  have hy (u v w : Fin n) : bit (!(X u)) + bit (!(X v)) + bit (!(X w)) =
      triClass X 2 u v w + (triClass X 1 u v w + triClass X 1 u v w) +
      (triClass X 0 u v w + triClass X 0 u v w + triClass X 0 u v w) := by
    cases hu : X u <;> cases hv : X v <;> cases hw : X w <;> simp [triClass, bit, hu, hv, hw]
  constructor
  · simpa only [triangleShoreSlots, triRoleCount, G.tri_add, three, Nat.two_mul] using
      congrArg G.triSum (funext fun u => funext fun v => funext (hx u v))
  · simpa only [triangleShoreSlots, triRoleCount, G.tri_add, three, Nat.two_mul] using
      congrArg G.triSum (funext fun u => funext fun v => funext (hy u v))

/-- Ambient normalization, not density conditional on a part. Lean's `0 / 0` is zero. -/
def mass (a d : Nat) : Rat := (a : Rat) / (d : Rat)

private theorem mass_add (a b d : Nat) : mass (a+b) d = mass a d + mass b d := by
  simp only [mass, Rat.natCast_add, Rat.div_def, Rat.add_mul]

private theorem mass_scale (k a d : Nat) : mass (k*a) d = (k : Rat) * mass a d := by
  simp only [mass, Rat.natCast_mul, Rat.div_def, Rat.mul_assoc]

private theorem mass_unscale (a k : Nat) (hn : 0 < n) :
    mass a (n^k) * (n : Rat)^k = (a : Rat) := by
  have hd : (↑(n^k) : Rat) ≠ 0 := fun h => (Nat.ne_of_gt (Nat.pow_pos hn)) (Rat.natCast_eq_zero_iff.mp h)
  simpa only [mass, Rat.natCast_pow] using (Rat.div_mul_cancel (a := (a : Rat)) hd)

private theorem ratPow_pos (k : Nat) (hn : 0 < n) : 0 < (n : Rat)^k := by
  simpa only [Rat.natCast_pow] using (Rat.natCast_pos.mpr (Nat.pow_pos (n := k) hn))

/-- In ambient units, `4E² ≤ S₂ ≤ E + 3T`, where `E=e/n²`, `T=t/n³`,
and `S₂ = (∑ d²)/n³` is the mean squared normalized degree. -/
theorem normalized_degree_moments (hn : 0 < n) :
    4 * (mass G.edgeCount (n^2))^2 ≤ mass (vsum (fun v => (G.deg v)^2)) (n^3) ∧
    mass (vsum (fun v => (G.deg v)^2)) (n^3) ≤ mass G.edgeCount (n^2) + 3 * mass G.triCount (n^3) := by
  let S := vsum (fun v => (G.deg v)^2)
  have hL : 4 * G.edgeCount^2 ≤ n * S := G.degree_sum_square ▸ G.degree_cauchy_schwarz
  have hR : S ≤ n * G.edgeCount + 3 * G.triCount :=
    Nat.le_trans (Nat.le_add_right S _) (Nat.le_of_eq G.second_moment_balance)
  have hl := Rat.natCast_le_natCast.mpr hL
  have hr := Rat.natCast_le_natCast.mpr hR
  simp only [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at hl
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at hr
  constructor
  · apply Rat.le_of_mul_le_mul_right (hc := ratPow_pos 4 hn)
    calc
      _ = 4 * (mass G.edgeCount (n^2) * (n : Rat)^2)^2 := by grind only
      _ ≤ (n : Rat) * (mass S (n^3) * (n : Rat)^3) := by rw [mass_unscale _ _ hn, mass_unscale _ _ hn]; exact hl
      _ = _ := by change _ = mass S (n^3) * (n : Rat)^4; grind only
  · apply Rat.le_of_mul_le_mul_right (hc := ratPow_pos 3 hn)
    calc
      _ = (S : Rat) := mass_unscale S 3 hn
      _ ≤ (n : Rat) * (G.edgeCount : Rat) + 3 * (G.triCount : Rat) := hr
      _ = _ := by rw [← mass_unscale G.edgeCount 2 hn, ← mass_unscale G.triCount 3 hn]; grind only

/-- A dimensionless cap `B` bounds the normalized triangle-score mass by `B T`. -/
theorem normalized_triangle_average (hn : 0 < n) {B : Rat} (hB : (G.maxTriDegSum : Rat) ≤ B * (n : Rat)) :
    mass (G.triSum G.triDegSum) (n^4) ≤ B * mass G.triCount (n^3) := by
  apply Rat.le_of_mul_le_mul_right (hc := ratPow_pos 4 hn)
  calc
    _ = (G.triSum G.triDegSum : Rat) := mass_unscale _ _ hn
    _ ≤ B * (n : Rat) * (G.triCount : Rat) := G.triangle_degree_average hB
    _ = _ := by rw [← mass_unscale G.triCount 3 hn]; grind only

/-- The edge and triangle fields are *unordered* counts divided by `n²` and `n³` respectively. -/
structure SplitDensities where
  q : Rat
  e_X : Rat
  e_Y : Rat
  e_XY : Rat
  t_XXX : Rat
  t_XXY : Rat
  t_XYY : Rat
  t_YYY : Rat

def splitDensities (X : Fin n → Bool) : SplitDensities where
  q := mass (shoreSize X) n
  e_X := mass (G.edgeRoleCount X 2) (n^2)
  e_Y := mass (G.edgeRoleCount X 0) (n^2)
  e_XY := mass (G.edgeRoleCount X 1) (n^2)
  t_XXX := mass (G.triRoleCount X 3) (n^3)
  t_XXY := mass (G.triRoleCount X 2) (n^3)
  t_XYY := mass (G.triRoleCount X 1) (n^3)
  t_YYY := mass (G.triRoleCount X 0) (n^3)

theorem split_shore_mass (X : Fin n → Bool) (hn : 0 < n) :
    (G.splitDensities X).q + mass (shoreSize (fun v => !(X v))) n = 1 := by
  change mass (shoreSize X) n + _ = 1
  rw [← mass_add, partition_vertex_count, mass, Rat.div_def]
  exact Rat.mul_inv_cancel _ (fun h => (Nat.ne_of_gt hn) (Rat.natCast_eq_zero_iff.mp h))

theorem split_edge_mass (X : Fin n → Bool) :
    mass G.edgeCount (n^2) = (G.splitDensities X).e_X + (G.splitDensities X).e_Y + (G.splitDensities X).e_XY := by
  rw [G.partition_edge_count X]
  simp only [splitDensities, mass_add]

theorem split_triangle_mass (X : Fin n → Bool) :
    mass G.triCount (n^3) = (G.splitDensities X).t_XXX + (G.splitDensities X).t_XXY +
      (G.splitDensities X).t_XYY + (G.splitDensities X).t_YYY := by
  rw [G.partition_triangle_count X]
  simp only [splitDensities, mass_add]

theorem split_ordered_triangle_mass (X : Fin n → Bool) :
    mass G.orderedTriangleCount (n^3) = 6 * ((G.splitDensities X).t_XXX + (G.splitDensities X).t_XXY +
      (G.splitDensities X).t_XYY + (G.splitDensities X).t_YYY) := by
  rw [G.ordered_triangle_count, mass_scale, G.split_triangle_mass X, Rat.natCast_ofNat]

theorem split_degree_mass (X : Fin n → Bool) :
    mass (vsum G.deg) (n^2) =
      2 * ((G.splitDensities X).e_X + (G.splitDensities X).e_Y + (G.splitDensities X).e_XY) := by
  rw [G.handshake, mass_scale, G.split_edge_mass X, Rat.natCast_ofNat]

theorem split_shore_degree_masses (X : Fin n → Bool) :
    mass (G.shoreDegree X) (n^2) = 2 * (G.splitDensities X).e_X + (G.splitDensities X).e_XY ∧
    mass (G.shoreDegree (fun v => !(X v))) (n^2) = 2 * (G.splitDensities X).e_Y + (G.splitDensities X).e_XY := by
  rw [G.partition_degree_X X, G.partition_degree_Y X]
  simp only [splitDensities, mass_add, mass_scale, Rat.natCast_ofNat, and_self]

theorem split_triangle_slot_masses (X : Fin n → Bool) :
    mass (G.triangleShoreSlots X) (n^3) =
      3 * (G.splitDensities X).t_XXX + 2 * (G.splitDensities X).t_XXY + (G.splitDensities X).t_XYY ∧
    mass (G.triangleShoreSlots (fun v => !(X v))) (n^3) =
      (G.splitDensities X).t_XXY + 2 * (G.splitDensities X).t_XYY + 3 * (G.splitDensities X).t_YYY := by
  rw [(G.triangle_shore_slots X).1, (G.triangle_shore_slots X).2]
  simp only [splitDensities, mass_add, mass_scale, Rat.natCast_ofNat, and_self]


end FinGraph
end Erdos1033.FiniteGraphMoments
