import Erdos1033.FiniteGraphToStepGraphon
import Erdos1033.Real1033Compactness
import Erdos1033.CutNormDegreeAndCapContinuity
import Erdos1033.StepGraphonMaximizationToKKT

/-! Optimize the exact cap on the original `n` cells. The objective counts ordered
edges; the diagonal is unrestricted in the optimization, not in the simple graph. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
namespace Erdos1033.FiniteStepExactAllNBridge
open Lean.Grind Real1033Compactness
open CutNormDegreeAndCapContinuity (Kernel UnitKernel Cap degree pairMean triangle triangleAtom)
open FiniteGraphToStepGraphon (FiniteSimpleGraph Triangle deg edgeCount W uniform FiniteCap)
open StepGraphonMaximizationToKKT (Entrywise ClosedFamily IsMaximizer)
open EndToEndBridgeV3 (realY0)

local notation "R" => Real1033
variable {n : Nat}

/-- The existing fixed-mass family, specialized to the original equal cells. -/
abbrev FeasibleStep (n : Nat) (β : R) :=
  StepGraphonMaximizationToKKT.FeasibleStep n (uniform n) β

abbrev edgeDensity (U : Kernel n R) := pairMean (uniform n) U

abbrev GlobalMaximizer (n : Nat) (β : R) :=
  IsMaximizer (uniform n) (FeasibleStep n β)

theorem feasible_iff (U : Kernel n R) (β : R) :
    FeasibleStep n β U ↔ UnitKernel U ∧ (∀ i j, U i j = U j i) ∧
      ∀ i j k, 0 < U i j → 0 < U j k → 0 < U k i →
        degree (uniform n) U i + degree (uniform n) U j + degree (uniform n) U k ≤ β := by
  constructor
  · intro h
    exact ⟨h.2.1, h.1, fun i j k a b c => h.2.2 (i,j,k) ⟨a,b,c⟩⟩
  · rintro ⟨box,sym,cap⟩
    exact ⟨sym, box, fun ⟨i,j,k⟩ ⟨a,b,c⟩ => cap i j k a b c⟩

theorem global_maximizer_iff (U : Kernel n R) (β : R) :
    GlobalMaximizer n β U ↔
      FeasibleStep n β U ∧ ∀ V, FeasibleStep n β V → edgeDensity V ≤ edgeDensity U := Iff.rfl

theorem uniform_pos (hn : 0 < n) (i : Fin n) : 0 < uniform n i :=
  Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.pos_natCast_of_pos n hn)

/-- All three edges are positive on the same tail; the limit need not be boxed. -/
theorem occupied_tail {U : Nat → Kernel n R} {V : Kernel n R}
    (h : Entrywise U V) (t : ExtremalKKT.Triple n) (occ : ExtremalKKT.Occupied V t) :
    ∃ N, ∀ m ≥ N, ExtremalKKT.Occupied (U m) t := by
  obtain ⟨i,j,k⟩ := t
  have tail (a b : Fin n) (p : 0 < V a b) : ∃ N, ∀ m ≥ N, 0 < U m a b := by
    obtain ⟨N,hN⟩ := h a b (V a b) p
    exact ⟨N, fun m hm => by have := (absR_lt_iff.mp (hN m hm)).1; grind only⟩
  obtain ⟨A,hA⟩ := tail i j occ.1
  obtain ⟨B,hB⟩ := tail j k occ.2.1
  obtain ⟨C,hC⟩ := tail k i occ.2.2
  exact ⟨A+B+C, fun m hm => ⟨hA m (by omega), hB m (by omega), hC m (by omega)⟩⟩

theorem feasible_closed (n : Nat) (β : R) : ClosedFamily (FeasibleStep n β) :=
  StepGraphonMaximizationToKKT.feasible_closed (uniform n) β

/-- The same cap holds eventually at a surviving triangle and at its limit. -/
theorem triangle_cap_on_tail_and_limit {U : Nat → Kernel n R} {V : Kernel n R} {β : R}
    (ok : ∀ m, FeasibleStep n β (U m)) (h : Entrywise U V)
    (t : ExtremalKKT.Triple n) (occ : ExtremalKKT.Occupied V t) :
    (∃ N, ∀ m ≥ N, ExtremalKKT.Occupied (U m) t ∧
      ExtremalKKT.slots t (degree (uniform n) (U m)) ≤ β) ∧
      ExtremalKKT.slots t (degree (uniform n) V) ≤ β := by
  obtain ⟨N,hN⟩ := occupied_tail h t occ
  exact ⟨⟨N, fun m hm => ⟨hN m hm, (ok m).2.2 t (hN m hm)⟩⟩,
    (feasible_closed n β U V ok h).2.2 t occ⟩

theorem feasible_sequentially_compact {β : R} (U : Nat → Kernel n R)
    (ok : ∀ m, FeasibleStep n β (U m)) :
    ∃ φ V, StrictlyIncreasing φ ∧ FeasibleStep n β V ∧ Entrywise (fun m => U (φ m)) V := by
  obtain ⟨φ,V,inc,_,lim⟩ := StepGraphonMaximizationToKKT.box_subsequence U (fun m => (ok m).2.1)
  exact ⟨φ,V,inc,feasible_closed n β _ V (fun m => ok (φ m)) lim,lim⟩

theorem edge_density_tendsto {U : Nat → Kernel n R} {V : Kernel n R} (h : Entrywise U V) :
    Tendsto (fun m => edgeDensity (U m)) (edgeDensity V) :=
  StepGraphonMaximizationToKKT.density_limit (uniform n) h

/-- No extra nonemptiness hypothesis is needed: the zero kernel satisfies every cap. -/
theorem exists_global_maximizer (hn : 0 < n) (β : R) : ∃ U, GlobalMaximizer n β U :=
  StepGraphonMaximizationToKKT.feasible_maximizer (uniform n) (uniform_pos hn)
    (FiniteGraphToStepGraphon.uniform_probability hn).2 β

/-- Positive uniform masses identify the cut-norm module's atoms with the KKT
module's occupied triples, including repeated indices. -/
theorem positive_atom_iff_occupied (hn : 0 < n) {U : Kernel n R} (box : UnitKernel U)
    (i j k : Fin n) :
    0 < triangleAtom (uniform n) U i j k ↔ ExtremalKKT.Occupied U (i,j,k) := by
  have mass := OrderedRing.mul_pos (OrderedRing.mul_pos (uniform_pos hn i) (uniform_pos hn j))
    (uniform_pos hn k)
  have prod := StepGraphonMaximizationToKKT.occupied_iff_product box (i,j,k)
  constructor
  · intro p
    apply prod.mpr
    show 0 < triangle U i j k
    apply Std.not_le.mp
    intro bad
    have b := OrderedRing.mul_le_mul_of_nonneg_left bad (Std.le_of_lt mass)
    rw [Semiring.mul_zero] at b
    exact Std.not_lt_of_ge b p
  · intro occ
    exact OrderedRing.mul_pos mass (prod.mp occ)

theorem capped_iff_cap (hn : 0 < n) {U : Kernel n R} (box : UnitKernel U) (β : R) :
    ExtremalKKT.Capped (uniform n) U β ↔ Cap (uniform n) U β :=
  ⟨fun h i j k p => h (i,j,k) ((positive_atom_iff_occupied hn box i j k).mp p),
   fun h ⟨i,j,k⟩ occ => h i j k ((positive_atom_iff_occupied hn box i j k).mpr occ)⟩

theorem graph_occupied_iff (hn : 0 < n) (G : FiniteSimpleGraph n) (i j k : Fin n) :
    ExtremalKKT.Occupied (W G) (i,j,k) ↔ i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ Triangle G i j k := by
  have tri := (positive_atom_iff_occupied hn (FiniteGraphToStepGraphon.step_unit G) i j k).symm.trans
    (FiniteGraphToStepGraphon.positive_atom_iff G hn i j k)
  have distinct (a b : Fin n) (p : 0 < W G a b) : a ≠ b := by
    rintro rfl
    rw [(FiniteGraphToStepGraphon.step_simple G).2] at p
    exact Std.lt_irrefl p
  exact ⟨fun occ => ⟨distinct _ _ occ.1, distinct _ _ occ.2.1, distinct _ _ occ.2.2, tri.mp occ⟩,
    fun h => tri.mpr h.2.2.2⟩

theorem graph_feasible_iff (hn : 0 < n) (G : FiniteSimpleGraph n) (β : R) :
    FeasibleStep n β (W G) ↔ FiniteCap G β := by
  have box := FiniteGraphToStepGraphon.step_unit G
  have cap := (capped_iff_cap hn box β).trans (FiniteGraphToStepGraphon.step_cap_iff G hn β)
  exact ⟨fun h => cap.mp h.2.2, fun h => ⟨(FiniteGraphToStepGraphon.step_simple G).1,box,cap.mpr h⟩⟩

theorem finite_cap_iff_degrees (G : FiniteSimpleGraph n) (β : R) :
    FiniteCap G β ↔ ∀ i j k, Triangle G i j k →
      (deg G i : R) + (deg G j : R) + (deg G k : R) ≤ β * (n : R) := by
  simp only [FiniteCap, FiniteGraphMoments.FinGraph.triDegSum, deg, Semiring.natCast_add]

/-- The graph and a global maximizer lie in the same box, at the same cap and
order. In particular no passage to larger graphs is needed to preserve strict density. -/
theorem finite_graph_to_maximizer (hn : 0 < n) (G : FiniteSimpleGraph n) {β : R}
    (he : 4 * edgeCount G > n^2) (cap : ∀ i j k, Triangle G i j k →
      (deg G i : R) + (deg G j : R) + (deg G k : R) ≤ β * (n : R)) :
    FeasibleStep n β (W G) ∧ 1/2 < edgeDensity (W G) ∧
      ∃ U, GlobalMaximizer n β U ∧ edgeDensity (W G) ≤ edgeDensity U ∧ 1/2 < edgeDensity U := by
  have ok := (graph_feasible_iff hn G β).mpr ((finite_cap_iff_degrees G β).mpr cap)
  have high := FiniteGraphToStepGraphon.edge_above_half G he
  obtain ⟨U,best⟩ := exists_global_maximizer hn β
  have le : edgeDensity (W G) ≤ edgeDensity U := best.2 _ ok
  exact ⟨ok,high,U,best,le,Std.lt_of_lt_of_le high le⟩

abbrev NoDenseMaximizer (n : Nat) (β : R) : Prop :=
  ¬ ∃ U, GlobalMaximizer n β U ∧ 1/2 < edgeDensity U

theorem max_score_gt_of_exclusion (hn : 0 < n) {β : R} (exclude : NoDenseMaximizer n β)
    (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n^2) :
    β * (n : R) < (G.maxTriDegSum : R) := by
  apply Std.not_le.mp
  intro bound
  have cap := (FiniteGraphToStepGraphon.finite_cap_iff_max G he β).mpr bound
  obtain ⟨_,_,U,best,_,high⟩ := finite_graph_to_maximizer hn G he ((finite_cap_iff_degrees G β).mp cap)
  exact exclude ⟨U,best,high⟩

theorem triangle_gt_of_exclusion (hn : 0 < n) {β : R} (exclude : NoDenseMaximizer n β)
    (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n^2) :
    ∃ i j k, Triangle G i j k ∧ β * (n : R) < (G.triDegSum i j k : R) := by
  obtain ⟨i,j,k,ht,eq⟩ := G.maxTriDegSum_attained (FiniteGraphToStarLaws.mantel_triangle_existence G he).2.2.1
  exact ⟨i,j,k,ht,by rw [eq]; exact max_score_gt_of_exclusion hn exclude G he⟩

/-- If the attained finite maximum were below `b*n`, its own normalized value
would be a forbidden cap strictly below `b`. The endpoint witness is one triangle. -/
theorem triangle_ge_endpoint (hn : 0 < n) {b : R}
    (exclude : ∀ β : R, β < b → NoDenseMaximizer n β)
    (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n^2) :
    ∃ i j k, Triangle G i j k ∧ b * (n : R) ≤ (G.triDegSum i j k : R) := by
  obtain ⟨i,j,k,ht,eq⟩ := G.maxTriDegSum_attained (FiniteGraphToStarLaws.mantel_triangle_existence G he).2.2.1
  refine ⟨i,j,k,ht,?_⟩
  rw [eq]
  apply Std.not_lt.mp
  intro below
  let β := (G.maxTriDegSum : R) / (n : R)
  have hp : (0 : R) < (n : R) := OrderedRing.pos_natCast_of_pos n hn
  have scale : β * (n : R) = (G.maxTriDegSum : R) := Field.div_mul_cancel (by grind only)
  have hb : β < b := by
    apply Std.not_le.mp
    intro ge
    have le := OrderedRing.mul_le_mul_of_nonneg_right ge (Std.le_of_lt hp)
    rw [scale] at le
    exact Std.not_lt_of_ge le below
  have gt := max_score_gt_of_exclusion hn (exclude β hb) G he
  rw [scale] at gt
  exact Std.lt_irrefl gt

theorem exact_all_n_at_realY0
    (exclude : ∀ n : Nat, 0 < n → ∀ β : R, β < realY0 → NoDenseMaximizer n β) :
    ∀ n : Nat, 0 < n → ∀ G : FiniteSimpleGraph n, 4 * edgeCount G > n^2 →
      ∃ i j k, Triangle G i j k ∧ realY0 * (n : R) ≤ (G.triDegSum i j k : R) :=
  fun n hn => triangle_ge_endpoint hn (exclude n hn)

/-- Maximality alone is not the marked-measure stationarity hypothesis. Each
of these additional sufficient conditions is from the fixed-mass KKT module. -/
theorem calibrated_if_qualified (hn : 0 < n) {β : R} {U : Kernel n R}
    (best : GlobalMaximizer n β U)
    (qual : StepGraphonMaximizationToKKT.DormantSlack (uniform n) U β ∨
      StepGraphonMaximizationToKKT.FreeDegreeLift (uniform n) U) :
    ∃ w, ExtremalKKT.Calibrated (uniform n) (FiniteGraphToStepGraphon.uniform_probability hn).2 U β w := by
  rcases qual with slack | lift
  · exact StepGraphonMaximizationToKKT.calibrated_of_dormant_slack (uniform_pos hn) _ best slack
  · exact StepGraphonMaximizationToKKT.calibrated_of_free_degree_lift (uniform_pos hn) _ best lift

theorem K3_sanity :
    let G := FiniteGraphToStepGraphon.complete 3
    Triangle G 0 1 2 ∧ FeasibleStep 3 2 (W G) ∧ edgeDensity (W G) = 2/3 ∧
      ∃ U, GlobalMaximizer 3 2 U ∧ 2/3 ≤ edgeDensity U ∧ 1/2 < edgeDensity U := by
  let G := FiniteGraphToStepGraphon.complete 3
  have e : edgeCount G = 3 := FiniteGraphToStepGraphon.K3_check.1
  have he : 4 * edgeCount G > 3^2 := by rw [e]; decide
  have six : ∀ i j k, G.triDegSum i j k = 6 := by decide +kernel
  have cap : FiniteCap G 2 := by
    intro i j k _
    rw [six]
    grind only
  have d : edgeDensity (W G) = 2/3 := by
    change FiniteGraphToStepGraphon.edgeDensity G = _
    rw [FiniteGraphToStepGraphon.step_edge_density G (by decide), e]
    grind only
  obtain ⟨ok,_,U,best,le,high⟩ := finite_graph_to_maximizer (by decide) G he ((finite_cap_iff_degrees G 2).mp cap)
  exact ⟨FiniteGraphToStepGraphon.K3_check.2.2.2.1,ok,d,U,best,d ▸ le,high⟩


end Erdos1033.FiniteStepExactAllNBridge
