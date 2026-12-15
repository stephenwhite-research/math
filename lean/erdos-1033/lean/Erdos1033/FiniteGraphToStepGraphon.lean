import Erdos1033.CutNormDegreeAndCapContinuity
import Erdos1033.SharpnessConstruction
import Erdos1033.RealRootWitness
import Erdos1033.EndToEndBridgeV3

/-! The unthinned, equal-cell embedding of a finite simple graph. Edges in
`edgeSum` are unordered; triangles in the graphon integral are ordered. -/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.FiniteGraphToStepGraphon
open Lean.Grind FiniteGraphMoments FiniteGraphToStarLaws CutNormDegreeAndCapContinuity
open EndToEndBridgeV3 (realY0)

abbrev FiniteSimpleGraph (n : Nat) := FinGraph n
variable {n : Nat}

abbrev deg (G : FiniteSimpleGraph n) := G.deg
abbrev edgeCount (G : FiniteSimpleGraph n) := G.edgeCount
abbrev Triangle (G : FiniteSimpleGraph n) := G.Triangle
abbrev orderedTriCount (G : FiniteSimpleGraph n) := G.orderedTriangleCount
abbrev endpointSum (G : FiniteSimpleGraph n) := G.edgeSum (fun u v => deg G u + deg G v)

theorem handshaking (G : FiniteSimpleGraph n) : 2 * edgeCount G = vsum (deg G) :=
  G.handshake.symm

theorem six_orderings (G : FiniteSimpleGraph n) : orderedTriCount G = 6 * G.triCount :=
  G.ordered_triangle_count

/-- Denominator-free Cauchy–Schwarz, valid even for the empty graph. -/
theorem endpoint_cauchy (G : FiniteSimpleGraph n) :
    (2 * edgeCount G)^2 ≤ n * endpointSum G := by
  rw [handshaking, show endpointSum G = _ from G.edge_degree_sum]
  exact G.degree_cauchy_schwarz

/-- Sum the common-neighbor bound over both orientations of every edge. -/
theorem endpoint_goodman (G : FiniteSimpleGraph n) :
    2 * endpointSum G ≤ 2 * (n * edgeCount G) + orderedTriCount G := by
  rw [six_orderings, show endpointSum G = _ from G.edge_degree_sum]
  have h := G.second_moment_balance
  change _ ≤ 2 * (n * G.edgeCount) + 6 * G.triCount
  omega

private theorem sum_mono_nat {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    vsum f ≤ vsum g := by
  unfold vsum
  generalize List.finRange n = l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih => exact Nat.add_le_add (h i) ih

/-- Even retaining the *positive part on each edge* is a valid lower bound. -/
theorem edge_surplus (G : FiniteSimpleGraph n) :
    2 * G.edgeSum (fun u v => deg G u + deg G v - n) ≤ orderedTriCount G := by
  have localBound (u v : Fin n) : deg G u + deg G v - n ≤ G.codeg u v := by
    have := G.degree_codegree_balance u v
    change G.deg u + G.deg v - n ≤ _
    omega
  have bound : G.edgeSum (fun u v => deg G u + deg G v - n) ≤ G.edgeSum G.codeg :=
    sum_mono_nat fun u => sum_mono_nat fun v => Nat.mul_le_mul_left _ (localBound u v)
  rw [G.edge_codegree_sum] at bound
  rw [six_orderings]
  omega

/-- The sharp factor is `2*e`, not `4*e`. Natural subtraction truncates only
when the resulting lower bound would be negative. -/
theorem goodman (G : FiniteSimpleGraph n) :
    2 * edgeCount G * (4 * edgeCount G - n^2) ≤ n * orderedTriCount G := by
  rw [six_orderings]
  change 2 * G.edgeCount * (4 * G.edgeCount - n^2) ≤ n * (6 * G.triCount)
  have h := G.moon_moser
  have h₁ : 2 * G.edgeCount * (4 * G.edgeCount) = 2 * (4 * G.edgeCount^2) := by grind
  have h₂ : 2 * G.edgeCount * n^2 = 2 * (n^2 * G.edgeCount) := by grind
  have h₃ : n * (6 * G.triCount) = 2 * (3 * n * G.triCount) := by grind
  rw [Nat.mul_sub, h₁, h₂, h₃]
  omega

theorem mantel (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n^2) :
    ∃ u v w, Triangle G u v w := by
  obtain ⟨_, _, _, u, v, w, _, _, ht⟩ := mantel_triangle_existence G he
  exact ⟨u, v, w, ht⟩

private theorem cast_mono {a b : Nat} (h : a ≤ b) : (a : Real1033) ≤ (b : Real1033) := by
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · exact eq ▸ Std.le_refl _
  · exact Std.le_of_lt (Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr lt))

private theorem cast_pos {k : Nat} (h : 0 < k) : 0 < (k : Real1033) :=
  OrderedRing.pos_natCast_of_pos _ h

private theorem div_le {a b c : Real1033} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b*c := by
  have eq : a / c * c = a := Field.div_mul_cancel (show c ≠ 0 by grind only)
  constructor
  · intro h
    exact eq ▸ OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hc)
  · intro h
    apply Std.not_lt.mp
    intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad hc
    grind only

private theorem eq_div {a b c : Real1033} (hc : 0 < c) (h : a*c = b) : a = b/c := by
  rw [← h, Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.mul_inv_cancel (show c ≠ 0 by grind only), Semiring.mul_one]

/-- The signed endpoint surplus is `endpointSum − n*e` on unordered edges.
The multiplier two restores the two orientations in the triangle integral. -/
theorem goodman_chain (G : FiniteSimpleGraph n) (hn : 0 < n) :
    (2 * (edgeCount G : Real1033))^2 / (n : Real1033) ≤ (endpointSum G : Real1033) ∧
    2 * (edgeCount G : Real1033) * (4 * (edgeCount G : Real1033) - (n : Real1033)^2) /
      (n : Real1033) ≤ 2 * ((endpointSum G : Real1033) - (n : Real1033) * (edgeCount G : Real1033)) ∧
    2 * ((endpointSum G : Real1033) - (n : Real1033) * (edgeCount G : Real1033)) ≤
      (orderedTriCount G : Real1033) := by
  have h₁ := cast_mono (endpoint_cauchy G)
  have h₂ := cast_mono (endpoint_goodman G)
  simp only [Nat.pow_two, Semiring.natCast_add, Semiring.natCast_mul] at h₁ h₂
  refine ⟨(div_le (cast_pos hn)).2 ?_, (div_le (cast_pos hn)).2 ?_, ?_⟩ <;> grind only

/-- The finite witness runs the original construction's Boolean adjacency test. -/
def sharpnessGraph (n : Nat) : FiniteSimpleGraph n where
  adj := SharpnessConstruction.adjacent n
  symm i j := by
    have f : SharpnessConstruction.adjacent n i j = true → SharpnessConstruction.adjacent n j i = true :=
      (SharpnessConstruction.explicitGraph n).symm
    have r : SharpnessConstruction.adjacent n j i = true → SharpnessConstruction.adjacent n i j = true :=
      (SharpnessConstruction.explicitGraph n).symm
    cases h : SharpnessConstruction.adjacent n i j <;> cases k : SharpnessConstruction.adjacent n j i <;> simp_all
  loopless i := by
    have h : ¬ SharpnessConstruction.adjacent n i i = true := (SharpnessConstruction.explicitGraph n).loopless i
    cases k : SharpnessConstruction.adjacent n i i <;> simp_all

noncomputable section

/-- Each existing vertex is one cell; there is no thinning or diagonal padding. -/
def uniform (n : Nat) (_ : Fin n) : Real1033 := (n : Real1033)⁻¹
def W (G : FiniteSimpleGraph n) : Kernel n Real1033 := fun i j => if G.adj i j then 1 else 0

abbrev edgeDensity (G : FiniteSimpleGraph n) := pairMean (uniform n) (W G)
abbrev triangleDensity (G : FiniteSimpleGraph n) := tripleMean (uniform n) (triangle (W G))

theorem uniform_probability (hn : 0 < n) : Probability (uniform n) := by
  have hp := cast_pos hn
  constructor
  · intro _
    exact Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hp)
  · unfold uniform
    rw [fsum_const, Field.mul_inv_cancel (show (n : Real1033) ≠ 0 by grind only)]

theorem step_unit (G : FiniteSimpleGraph n) : UnitKernel (W G) := by
  intro i j
  unfold W
  split <;> constructor <;> grind only

theorem step_simple (G : FiniteSimpleGraph n) :
    (∀ i j, W G i j = W G j i) ∧ (∀ i, W G i i = 0) :=
  ⟨fun i j => by simp only [W, G.symm i j], fun i => by simp [W, G.loopless]⟩

private theorem sum_cast (f : Fin n → Nat) :
    fsum (fun i => (f i : Real1033)) = (vsum f : Real1033) := by
  unfold fsum vsum
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (f x : Real1033) + _ = ((f x + _ : Nat) : Real1033)
    rw [Semiring.natCast_add, ih]

private theorem uniform_mean (f : Fin n → Real1033) :
    mean (uniform n) f = (n : Real1033)⁻¹ * fsum f := fsum_scale _ _

private theorem row_sum (G : FiniteSimpleGraph n) (i : Fin n) :
    fsum (W G i) = (deg G i : Real1033) := by
  change _ = (vsum (fun j => if G.adj i j then 1 else 0) : Real1033)
  rw [← sum_cast]
  apply fsum_congr
  intro j
  cases h : G.adj i j <;> simp [W, h] <;> rfl

theorem step_degree (G : FiniteSimpleGraph n) (i : Fin n) :
    degree (uniform n) (W G) i = (deg G i : Real1033) / (n : Real1033) := by
  rw [degree, uniform_mean, row_sum, Field.div_eq_mul_inv, CommSemiring.mul_comm]

theorem step_edge_density (G : FiniteSimpleGraph n) (hn : 0 < n) :
    edgeDensity G = (2 * (edgeCount G : Real1033)) / ((n : Real1033) * (n : Real1033)) := by
  have hp := cast_pos hn
  have hc := Field.mul_inv_cancel (show (n : Real1033) ≠ 0 by grind only)
  have h : edgeDensity G = (n : Real1033)⁻¹ * ((n : Real1033)⁻¹ * (vsum G.deg : Real1033)) := by
    simp only [edgeDensity, pairMean, uniform_mean, row_sum, fsum_scale, sum_cast, deg]
  apply eq_div (OrderedRing.mul_pos hp hp)
  rw [h, G.handshake, Semiring.natCast_mul]
  grind only

private theorem triangle_entry (G : FiniteSimpleGraph n) (i j k : Fin n) :
    triangle (W G) i j k = ((if Triangle G i j k then 1 else 0 : Nat) : Real1033) := by
  simp only [triangle, W, Triangle, FinGraph.Triangle, G.symm k i]
  cases G.adj i j <;> cases G.adj j k <;> cases G.adj i k <;> simp <;> grind only

theorem step_triangle_density (G : FiniteSimpleGraph n) (hn : 0 < n) :
    triangleDensity G = (orderedTriCount G : Real1033) / (n : Real1033)^3 := by
  have hp := cast_pos hn
  have hc := Field.mul_inv_cancel (show (n : Real1033) ≠ 0 by grind only)
  have h : triangleDensity G =
      (n : Real1033)⁻¹ * ((n : Real1033)⁻¹ * ((n : Real1033)⁻¹ * (orderedTriCount G : Real1033))) := by
    have repr : triangle (W G) =
        fun i j k => ((if G.Triangle i j k then 1 else 0 : Nat) : Real1033) :=
      funext fun i => funext fun j => funext (triangle_entry G i j)
    rw [triangleDensity, repr]
    simp only [tripleMean, pairMean, uniform_mean, fsum_scale,
      sum_cast, orderedTriCount, FinGraph.orderedTriangleCount]
  have h₃ : (n : Real1033)^3 = (n : Real1033) * (n : Real1033) * (n : Real1033) := by grind only
  apply eq_div (h₃ ▸ OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) hp)
  rw [h, h₃]
  grind only

theorem edge_above_half (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n^2) :
    (1 : Real1033)/2 < edgeDensity G := by
  have hn := (mantel_triangle_existence G he).1
  have hp := cast_pos hn
  have hh : ((n^2 : Nat) : Real1033) < ((4 * edgeCount G : Nat) : Real1033) :=
    Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr he)
  simp only [Nat.pow_two, Semiring.natCast_mul] at hh
  rw [step_edge_density G hn]
  apply Std.not_le.mp
  intro h
  have := (div_le (OrderedRing.mul_pos hp hp)).1 h
  grind only

def FiniteCap (G : FiniteSimpleGraph n) (β : Real1033) : Prop :=
  ∀ i j k, Triangle G i j k → (G.triDegSum i j k : Real1033) ≤ β * (n : Real1033)

theorem positive_atom_iff (G : FiniteSimpleGraph n) (hn : 0 < n) (i j k : Fin n) :
    0 < triangleAtom (uniform n) (W G) i j k ↔ Triangle G i j k := by
  have h := Field.IsOrdered.inv_pos_iff.mpr (cast_pos hn)
  have p := OrderedRing.mul_pos (OrderedRing.mul_pos h h) h
  rw [triangleAtom, triangle_entry]
  split
  · rename_i ht
    refine ⟨fun _ => ht, fun _ => ?_⟩
    change 0 < (n : Real1033)⁻¹ * (n : Real1033)⁻¹ * (n : Real1033)⁻¹ * 1
    rwa [Semiring.mul_one]
  · rename_i ht
    constructor
    · intro ha
      change 0 < _ * (0 : Real1033) at ha
      rw [Semiring.mul_zero] at ha
      exact False.elim (Std.lt_irrefl ha)
    · exact fun t => False.elim (ht t)

theorem step_cap_iff (G : FiniteSimpleGraph n) (hn : 0 < n) (β : Real1033) :
    Cap (uniform n) (W G) β ↔ FiniteCap G β := by
  have score (i j k : Fin n) :
      degree (uniform n) (W G) i + degree (uniform n) (W G) j + degree (uniform n) (W G) k =
      (G.triDegSum i j k : Real1033)/(n : Real1033) := by
    simp only [step_degree, FinGraph.triDegSum, Semiring.natCast_add, Field.div_eq_mul_inv, deg]
    grind only
  constructor
  · intro h i j k ht
    have b := h i j k ((positive_atom_iff G hn i j k).2 ht)
    rw [score] at b
    exact (div_le (cast_pos hn)).1 b
  · intro h i j k ha
    rw [score]
    exact (div_le (cast_pos hn)).2 (h i j k ((positive_atom_iff G hn i j k).1 ha))

theorem finite_cap_iff_max (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n^2) (β : Real1033) :
    FiniteCap G β ↔ (G.maxTriDegSum : Real1033) ≤ β * (n : Real1033) := by
  constructor
  · intro h
    obtain ⟨u,v,w,ht,eq⟩ := G.maxTriDegSum_attained (mantel_triangle_existence G he).2.2.1
    have b := h u v w ht
    rwa [eq] at b
  · intro h i j k ht
    exact Std.le_trans (cast_mono (G.triangle_score_le_max ht)) h

/-- Every graph strictly over the edge threshold enters the actual cut-norm
framework with positive (not necessarily uniformly positive) triangle mass. -/
theorem finite_graph_entry (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n^2) :
    Probability (uniform n) ∧ UnitKernel (W G) ∧ 1/2 < edgeDensity G ∧ 0 < triangleDensity G ∧
      ∀ β : Real1033, Cap (uniform n) (W G) β ↔ (G.maxTriDegSum : Real1033) ≤ β * (n : Real1033) := by
  obtain ⟨hn, _, ht, _⟩ := mantel_triangle_existence G he
  refine ⟨uniform_probability hn, step_unit G, edge_above_half G he, ?_,
    fun β => (step_cap_iff G hn β).trans (finite_cap_iff_max G he β)⟩
  rw [step_triangle_density G hn, Field.div_eq_mul_inv]
  apply OrderedRing.mul_pos
  · exact cast_pos (by rw [six_orderings]; omega)
  · apply Field.IsOrdered.inv_pos_iff.mpr
    have hp := cast_pos hn
    have := OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) hp
    grind only

private theorem edge_mass (G : FiniteSimpleGraph n) (hn : 0 < n) :
    edgeDensity G * ((n : Real1033) * (n : Real1033)) = 2 * (edgeCount G : Real1033) := by
  have hp := OrderedRing.mul_pos (cast_pos hn) (cast_pos hn)
  rw [step_edge_density G hn, Field.div_mul_cancel (show (n : Real1033) * n ≠ 0 by grind only)]

theorem density_goodman (G : FiniteSimpleGraph n) (hn : 0 < n) :
    edgeDensity G * (2 * edgeDensity G - 1) ≤ triangleDensity G := by
  let s := (n : Real1033) * (n : Real1033)
  have hp := cast_pos hn
  have sp : 0 < s := OrderedRing.mul_pos hp hp
  have eq : edgeDensity G * s = 2 * (edgeCount G : Real1033) := edge_mass G hn
  have cp : 0 < (n : Real1033)^3 := by
    have := OrderedRing.mul_pos sp hp
    dsimp [s] at this
    grind only
  have tq : triangleDensity G * (n : Real1033)^3 = (orderedTriCount G : Real1033) := by
    rw [step_triangle_density G hn, Field.div_mul_cancel (show (n : Real1033)^3 ≠ 0 by grind only)]
  have ch := (goodman_chain G hn).2
  have b := (div_le hp).1 (Std.le_trans ch.1 ch.2)
  have scaled : (edgeDensity G * (2 * edgeDensity G - 1)) * (s*s) ≤ triangleDensity G * (s*s) := calc
    _ = (edgeDensity G*s) * (2*(edgeDensity G*s) - s) := by grind only
    _ = 2 * (edgeCount G : Real1033) * (4 * (edgeCount G : Real1033) - (n : Real1033)^2) := by
      rw [eq]; dsimp [s]; grind only
    _ ≤ (orderedTriCount G : Real1033) * (n : Real1033) := b
    _ = _ := by rw [← tq]; dsimp [s]; grind only
  apply Std.not_lt.mp
  intro bad
  exact Std.not_lt_of_ge scaled (OrderedRing.mul_lt_mul_of_pos_right bad (OrderedRing.mul_pos sp sp))

/-- A fixed excess of undirected edges gives a bound independent of `n`. -/
theorem positive_triangle_density (G : FiniteSimpleGraph n) (hn : 0 < n)
    {δ : Real1033} (hδ : 0 < δ)
    (he : (1/4 + δ) * (n : Real1033)^2 ≤ (edgeCount G : Real1033)) :
    0 < triangleDensity G ∧ 2*δ + 8*δ^2 ≤ triangleDensity G := by
  have hp := cast_pos hn
  have lower : (1/2 + 2*δ) ≤ edgeDensity G := by
    apply Std.not_lt.mp
    intro bad
    have h := OrderedRing.mul_lt_mul_of_pos_right bad (OrderedRing.mul_pos hp hp)
    rw [edge_mass G hn] at h
    grind only
  have b₁ := OrderedRing.mul_le_mul_of_nonneg_right lower (show 0 ≤ 4*δ by grind only)
  have b₂ := OrderedRing.mul_le_mul_of_nonneg_left (show 4*δ ≤ 2*edgeDensity G - 1 by grind only)
    (show 0 ≤ edgeDensity G by grind only)
  have bound := Std.le_trans (Std.le_trans b₁ b₂) (density_goodman G hn)
  have pos := OrderedRing.mul_pos hδ hδ
  constructor <;> grind only

/-- Interpret the actual prop-valued sharpness graph by its adjacency decisions. -/
def ofSharp (H : SharpnessConstruction.SimpleGraph n) : FiniteSimpleGraph n := by
  classical
  exact {
    adj := fun u v => decide (H.Adj u v)
    symm := fun u v => by rw [propext (show H.Adj u v ↔ H.Adj v u from ⟨H.symm, H.symm⟩)]
    loopless := fun u => by simp [H.loopless] }

private theorem sharpnessGraph_eq (n : Nat) : sharpnessGraph n = ofSharp (SharpnessConstruction.explicitGraph n) := by
  classical
  have ext {A B : FiniteSimpleGraph n} (eq : ∀ i j, A.adj i j = B.adj i j) : A = B := by
    cases A with | mk a sa la =>
      cases B with | mk b sb lb =>
        have e : a = b := funext fun i => funext (eq i)
        cases e
        rfl
  apply ext
  intro i j
  cases h : SharpnessConstruction.adjacent n i j <;>
    simp [sharpnessGraph, ofSharp, SharpnessConstruction.explicitGraph, h]

theorem ofSharp_triangle (H : SharpnessConstruction.SimpleGraph n) (u v w : Fin n) :
    Triangle (ofSharp H) u v w ↔ H.Triangle u v w := by
  classical
  simp only [Triangle, FinGraph.Triangle, ofSharp, decide_eq_true_eq, SharpnessConstruction.SimpleGraph.Triangle]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,c,H.symm b⟩, fun ⟨a,b,c⟩ => ⟨a,H.symm c,b⟩⟩

private theorem sum_map_nat (f : Fin n → Nat) : vsum f = ((List.finRange n).map f).sum := by
  unfold vsum
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (f x + ·) ih

private theorem sum_filter (p : Fin n → Bool) :
    vsum (fun i => if p i then 1 else 0) = ((List.finRange n).filter p).length := by
  rw [sum_map_nat]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih, Nat.add_comm]

theorem ofSharp_degree (H : SharpnessConstruction.SimpleGraph n) (u : Fin n) :
    deg (ofSharp H) u = H.degree u := by
  classical
  exact sum_filter fun v => decide (H.Adj u v)

private theorem count_pairs {α γ : Type} (xs : List α) (ys : List γ) (p : α × γ → Bool) :
    ((xs.flatMap fun i => ys.map fun j => (i,j)).filter p).length =
      (xs.map fun i => (ys.filter fun j => p (i,j)).length).sum := by
  have row (i : α) : ((ys.map fun j => (i,j)).filter p).length =
      (ys.filter fun j => p (i,j)).length := by
    induction ys with
    | nil => rfl
    | cons j ys ih => cases h : p (i,j) <;> simp [h,ih]
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, row, ih]

theorem ofSharp_edge_count (H : SharpnessConstruction.SimpleGraph n) :
    edgeCount (ofSharp H) = H.edgeCount := by
  classical
  let p (x : Fin n × Fin n) := decide (x.1 < x.2 ∧ H.Adj x.1 x.2)
  have row (u v : Fin n) : (if u < v then (if (ofSharp H).adj u v then 1 else 0) else 0) * 1 =
      (if p (u,v) then 1 else 0 : Nat) := by
    by_cases h : u < v <;> simp [ofSharp,p,h]
  change vsum (fun u => vsum (fun v =>
    (if u < v then (if (ofSharp H).adj u v then 1 else 0) else 0)*1)) =
    (((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)).filter p).length
  simp only [row, count_pairs]
  exact (congrArg vsum (funext fun i => sum_filter fun j => p (i,j))).trans (sum_map_nat _)

theorem ofSharp_score (H : SharpnessConstruction.SimpleGraph n) (u v w : Fin n) :
    (ofSharp H).triDegSum u v w = H.score u v w := by
  change deg (ofSharp H) u + deg (ofSharp H) v + deg (ofSharp H) w = _
  rw [ofSharp_degree, ofSharp_degree, ofSharp_degree]
  rfl

private theorem root_is_y0 : SharpnessConstruction.IsY0 realY0 := by
  obtain ⟨lo, hi⟩ := Real1033.decimal_enclosure
  exact ⟨Std.lt_trans (by grind only) lo, Std.lt_trans hi (by grind only), Real1033.rootWitness.isRoot⟩

/-- The same explicit construction, with its exact edge count and additive five. -/
theorem sharpness_all_n (n : Nat) (hn : 100 ≤ n) :
    let G := sharpnessGraph n
    edgeCount G = n^2/4 + 1 ∧ 4 * edgeCount G > n^2 ∧
      (∃ u v w, Triangle G u v w) ∧
      ∀ u v w, Triangle G u v w → (G.triDegSum u v w : Real1033) < realY0*(n : Real1033) + 5 := by
  rw [sharpnessGraph_eq]
  let H := SharpnessConstruction.explicitGraph n
  obtain ⟨edges, above, ⟨u,v,w,t⟩, scores, _⟩ := SharpnessConstruction.sharpness n hn root_is_y0
  refine ⟨(ofSharp_edge_count H).trans edges, by rw [ofSharp_edge_count]; exact above,
    ⟨u,v,w,(ofSharp_triangle H u v w).2 t⟩, ?_⟩
  intro i j k ht
  rw [ofSharp_score]
  exact scores i j k ((ofSharp_triangle H i j k).1 ht)

def AsymptoticUpper : Prop :=
  ∀ ε : Real1033, 0 < ε → ∃ N : Nat, ∀ n ≥ N, ∃ G : FiniteSimpleGraph n,
    4 * edgeCount G > n^2 ∧ ∀ u v w, Triangle G u v w →
      (G.triDegSum u v w : Real1033) < (realY0 + ε) * (n : Real1033)

def AsymptoticLower : Prop :=
  ∀ ε : Real1033, 0 < ε → ∃ N : Nat, ∀ n ≥ N, ∀ G : FiniteSimpleGraph n,
    4 * edgeCount G > n^2 → ∃ u v w, Triangle G u v w ∧
      (realY0 - ε) * (n : Real1033) ≤ (G.triDegSum u v w : Real1033)

def Erdos1033Asymptotic : Prop := AsymptoticLower ∧ AsymptoticUpper

theorem sharpness_upper : AsymptoticUpper := by
  intro ε hε
  obtain ⟨k, hk⟩ := Real1033Compactness.archimedean (5/ε)
  refine ⟨max 100 k, fun n hn => ?_⟩
  have hn₁ : 100 ≤ n := by omega
  have hn₂ : k ≤ n := by omega
  have h₅ := (div_le hε).1 (Std.le_trans (Std.le_of_lt hk) (cast_mono hn₂))
  obtain ⟨_, he, _, hs⟩ := sharpness_all_n n hn₁
  refine ⟨sharpnessGraph n, he, fun u v w ht => ?_⟩
  have h := hs u v w ht
  grind only

/-- The cap here is on the attained finite maximum, not a surrogate average. -/
def BadSequence (β : Real1033) : Prop :=
  ∃ (s : Nat → Nat) (G : (k : Nat) → FiniteSimpleGraph (s k)),
    (∀ M : Nat, ∃ K : Nat, ∀ k ≥ K, M ≤ s k) ∧
    ∀ k, 4 * edgeCount (G k) > (s k)^2 ∧ ((G k).maxTriDegSum : Real1033) ≤ β * (s k : Real1033)

theorem lower_of_no_bad_sequence (exclude : ∀ β : Real1033, β < realY0 → ¬ BadSequence β) :
    AsymptoticLower := by
  intro ε hε
  apply Classical.byContradiction
  intro fail
  let β := realY0 - ε
  have bad (k : Nat) : ∃ (m : Nat) (G : FiniteSimpleGraph m),
      k ≤ m ∧ 4 * edgeCount G > m^2 ∧ (G.maxTriDegSum : Real1033) ≤ β * (m : Real1033) := by
    apply Classical.byContradiction
    intro none
    apply fail
    refine ⟨k, fun m hm G he => ?_⟩
    obtain ⟨u,v,w,ht,hs⟩ := G.maxTriDegSum_attained (mantel_triangle_existence G he).2.2.1
    have gt : β * (m : Real1033) < (G.maxTriDegSum : Real1033) :=
      Std.not_le.mp (fun h => none ⟨m,G,hm,he,h⟩)
    exact ⟨u,v,w,ht,by rw [hs]; exact Std.le_of_lt gt⟩
  let s (k : Nat) := (bad k).choose
  let G (k : Nat) : FiniteSimpleGraph (s k) := (bad k).choose_spec.choose
  have spec (k : Nat) := (bad k).choose_spec.choose_spec
  exact exclude β (by dsimp [β]; grind only) ⟨s,G,
    fun M => ⟨M,fun k hk => Nat.le_trans hk (spec k).1⟩,fun k => (spec k).2⟩

theorem asymptotic_of_no_bad_sequence (exclude : ∀ β : Real1033, β < realY0 → ¬ BadSequence β) :
    Erdos1033Asymptotic := ⟨lower_of_no_bad_sequence exclude, sharpness_upper⟩

end

def complete (n : Nat) : FiniteSimpleGraph n where
  adj i j := decide (i ≠ j)
  symm i j := by simp only [ne_comm]
  loopless i := by simp

def bipartite22 : FiniteSimpleGraph 4 where
  adj i j := decide (i.val / 2 ≠ j.val / 2)
  symm i j := by simp only [ne_comm]
  loopless i := by simp

theorem K3_check :
    edgeCount (complete 3) = 3 ∧ endpointSum (complete 3) = 12 ∧
    orderedTriCount (complete 3) = 6 ∧ Triangle (complete 3) 0 1 2 ∧
    3 * orderedTriCount (complete 3) = 2 * edgeCount (complete 3) * (4 * edgeCount (complete 3) - 3^2) := by
  decide +kernel

theorem K4_check :
    edgeCount (complete 4) = 6 ∧ endpointSum (complete 4) = 36 ∧
    orderedTriCount (complete 4) = 24 ∧ Triangle (complete 4) 0 1 2 ∧
    4 * orderedTriCount (complete 4) = 2 * edgeCount (complete 4) * (4 * edgeCount (complete 4) - 4^2) := by
  decide +kernel

theorem K22_check :
    4 * edgeCount bipartite22 = 4^2 ∧ endpointSum bipartite22 = 16 ∧
    orderedTriCount bipartite22 = 0 ∧ ∀ u v w, ¬ Triangle bipartite22 u v w := by
  decide +kernel

/-- `K₃` refutes both proposed larger constants, even with exact integral quotients. -/
theorem K3_refutes_larger_constants :
    endpointSum (complete 3) < (4 * edgeCount (complete 3))^2 / 3 ∧
    2 * endpointSum (complete 3) < (4 * edgeCount (complete 3))^2 / 3 ∧
    orderedTriCount (complete 3) < 4 * edgeCount (complete 3) * (4 * edgeCount (complete 3) - 3^2) / 3 := by
  decide +kernel


end Erdos1033.FiniteGraphToStepGraphon
