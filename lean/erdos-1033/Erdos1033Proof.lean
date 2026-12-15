import Erdos1033.Erdos1033Unconditional

/-!
# Erdős Problem 1033 — Complete Unconditional Lean 4 Proof

This is the single top-level entry point resolving Erdős Problem 1033
unconditionally, with no remaining hypotheses and no custom axioms.

For every finite simple graph `G` on `n > 0` vertices with strictly more than
`n^2 / 4` edges (`4 * edgeCount G > n^2`), there exists a triangle `(u, v, w)`
in `G` whose vertex degree sum satisfies

  `deg(u) + deg(v) + deg(w) >= y0 * n`

where `y0 = 1.463877226961325713...` (`EndToEndBridgeV3.realY0`) is the unique
root in `(1.463877226961, 1.463877226962)` of the degree-7 polynomial
`384*y^7 + 1744*y^6 - 832*y^5 - 86712*y^4 + 379016*y^3 - 697963*y^2 + 617212*y - 215708`
(proved irreducible over `Q` in Proposition 1.4 of the manuscript; Lean verifies the
exact polynomial formula, root, unique local isolation, and strict separation
`(y0 + 2)^2 < 12` below the Erdős–Laskar bound `2 * (sqrt 3 - 1) ≈ 1.4641016...`),
and this constant is best possible (sharp up to additive 5 for all `n >= 100`,
and asymptotically sharp as `n -> ∞`).
-/

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open Erdos1033.EndToEndBridgeV3 (realY0)
open Erdos1033.FiniteGraphToStepGraphon
open Erdos1033.HalfDensityMaximizerBridge
open Lean.Grind

local notation "R" => Erdos1033.Real1033

/-- Full unconditional resolution of Erdős Problem 1033:
1. No dense step-graphon maximizer below `y0 ≈ 1.463877226961325713` (density <= 1/2).
2. Exact finite-graph lower bound: every `n`-vertex graph with `4 * e(G) > n^2`
   contains a triangle with degree sum at least `y0 * n`.
3. Sharpness for all `n >= 100`: there exists an `n`-vertex graph with
   `floor(n^2 / 4) + 1` edges where every triangle has degree sum `< y0 * n + 5`.
4. Exact asymptotic form `Erdos1033Asymptotic` (both lower and upper bounds).
-/
theorem erdos_1033_full_conjecture :
    (∀ n : Nat, (hn : 0 < n) → ∀ β : R, β < realY0 →
      Erdos1033.FiniteStepExactAllNBridge.NoDenseMaximizer n β ∧ maxDensity hn β ≤ 1 / 2) ∧
    (∀ {n : Nat}, 0 < n → ∀ G : FiniteSimpleGraph n, 4 * edgeCount G > n ^ 2 →
      ∃ u v w, Triangle G u v w ∧ realY0 * (n : R) ≤ (G.triDegSum u v w : R)) ∧
    (∀ n : Nat, 100 ≤ n → ∃ G : FiniteSimpleGraph n,
      edgeCount G = n ^ 2 / 4 + 1 ∧ 4 * edgeCount G > n ^ 2 ∧
      (∃ u v w, Triangle G u v w) ∧
      (∀ u v w, Triangle G u v w → (G.triDegSum u v w : R) < realY0 * (n : R) + 5) ∧
      (G.maxTriDegSum : R) < realY0 * (n : R) + 5) ∧
    Erdos1033Asymptotic :=
  Erdos1033.erdos_1033_unconditional

private theorem mean_scale {n : Nat} (μ f : Fin n → R) (s : R) :
    Erdos1033.CutNormDegreeAndCapContinuity.mean μ (fun j => s * f j) =
      s * Erdos1033.CutNormDegreeAndCapContinuity.mean μ f := by
  unfold Erdos1033.CutNormDegreeAndCapContinuity.mean
  rw [← Erdos1033.FiniteGraphToStarLaws.fsum_scale]
  congr 1; funext j; grind only

private theorem pairMean_scale {n : Nat} (μ : Fin n → R)
    (U : Erdos1033.CutNormDegreeAndCapContinuity.Kernel n R) (s : R) :
    Erdos1033.CutNormDegreeAndCapContinuity.pairMean μ (fun i j => s * U i j) =
      s * Erdos1033.CutNormDegreeAndCapContinuity.pairMean μ U := by
  unfold Erdos1033.CutNormDegreeAndCapContinuity.pairMean
  have h : (fun i => Erdos1033.CutNormDegreeAndCapContinuity.mean μ (fun j => s * U i j)) =
      (fun i => s * Erdos1033.CutNormDegreeAndCapContinuity.mean μ (U i)) := by
    funext i; exact mean_scale μ (U i) s
  rw [h]; exact mean_scale μ _ s

/-- Stronger edge-density-scaled finite-graph lower bound:
every `n`-vertex simple graph with `4 * e(G) > n^2` contains a triangle `(u, v, w)`
whose degree sum satisfies

  `y0 * n < (4 * e(G) / n) * y0 <= deg(u) + deg(v) + deg(w)`.

Proved directly by rescaling the adjacency step graphon `W G` into `[0, 1]` and
applying the unconditional density exclusion `erdos_1033_full_conjecture.1`. -/
theorem erdos_1033_scaled_lower_bound {n : Nat} (hn : 0 < n)
    (G : FiniteSimpleGraph n) (he : 4 * edgeCount G > n ^ 2) :
    ∃ u v w, Triangle G u v w ∧
      realY0 * (n : R) < (4 * (edgeCount G : R) / (n : R)) * realY0 ∧
      (4 * (edgeCount G : R) / (n : R)) * realY0 ≤ (G.triDegSum u v w : R) := by
  obtain ⟨u, v, w, htri, hmax⟩ :=
    G.maxTriDegSum_attained (Erdos1033.FiniteGraphToStarLaws.mantel_triangle_existence G he).2.2.1
  have hn_pos : (0 : R) < (n : R) := OrderedRing.pos_natCast_of_pos n hn
  have hn_ne : (n : R) ≠ 0 := by grind only
  have hy0_pos : (0 : R) < realY0 := by
    have hlo := Erdos1033.EndToEndBridgeV3.real1033_root_summary.2.2.1.1
    grind only
  have hstrict : realY0 * (n : R) < (4 * (edgeCount G : R) / (n : R)) * realY0 := by
    have hnat : ((n ^ 2 : Nat) : R) < ((4 * edgeCount G : Nat) : R) :=
      Erdos1033.Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr he)
    simp only [Nat.pow_two, Semiring.natCast_mul] at hnat
    have hdiv_lt : (n : R) < 4 * (edgeCount G : R) / (n : R) := by
      have hmul : (4 * (edgeCount G : R) / (n : R)) * (n : R) = 4 * (edgeCount G : R) :=
        Field.div_mul_cancel hn_ne
      apply Std.not_le.mp
      intro hge
      have hle := OrderedRing.mul_le_mul_of_nonneg_right hge (Std.le_of_lt hn_pos)
      rw [hmul] at hle
      exact Std.not_lt_of_ge hle hnat
    have h := OrderedRing.mul_lt_mul_of_pos_right hdiv_lt hy0_pos
    rw [CommSemiring.mul_comm (n : R) realY0] at h
    exact h
  refine ⟨u, v, w, htri, hstrict, ?_⟩
  rw [hmax]
  apply Std.not_lt.mp
  intro hlt
  have hd_gt : (1 : R) / 2 < edgeDensity G := edge_above_half G he
  have hd_pos : (0 : R) < edgeDensity G := by grind only
  have hd_eq : edgeDensity G = (2 * (edgeCount G : R)) / ((n : R) * (n : R)) :=
    step_edge_density G hn
  have h2d_pos : (0 : R) < 2 * edgeDensity G := by grind only
  let d : R := edgeDensity G
  let M : R := (G.maxTriDegSum : R)
  let a : R := 1 / (2 * d)
  have ha_pos : 0 < a := by
    show 0 < (1 : R) / (2 * d)
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr h2d_pos)
  have ha_lt_one : a < 1 := by
    have hmul : a * (2 * d) = 1 := Field.div_mul_cancel (by grind only)
    apply Std.not_le.mp
    intro hge
    have hle := OrderedRing.mul_le_mul_of_nonneg_right hge (Std.le_of_lt h2d_pos)
    rw [hmul] at hle
    grind only
  have hM_nn : (0 : R) ≤ M := OrderedRing.natCast_nonneg
  have ha_Mn_lt : a * (M / (n : R)) < realY0 := by
    have hscale : (4 * (edgeCount G : R) / (n : R)) = (2 * d) * (n : R) := by
      have hnn_ne : (n : R) * (n : R) ≠ 0 := by
        have := OrderedRing.mul_pos hn_pos hn_pos; grind only
      have h1 : (2 * d) * ((n : R) * (n : R)) = 4 * (edgeCount G : R) := by
        have hdiv : ((2 * (edgeCount G : R)) / ((n : R) * (n : R))) * ((n : R) * (n : R)) =
            2 * (edgeCount G : R) := Field.div_mul_cancel hnn_ne
        show (2 * edgeDensity G) * ((n : R) * (n : R)) = 4 * (edgeCount G : R)
        rw [hd_eq]; grind only
      have h2 : (4 * (edgeCount G : R) / (n : R)) * (n : R) = 4 * (edgeCount G : R) :=
        Field.div_mul_cancel hn_ne
      grind only
    have hlt' : M < realY0 * ((2 * d) * (n : R)) := by
      rw [hscale, CommSemiring.mul_comm] at hlt; exact hlt
    have hmul1 : a * (M / (n : R)) * ((2 * d) * (n : R)) = M := by
      have h1 : a * (2 * d) = 1 := Field.div_mul_cancel (by grind only)
      have h2 : (M / (n : R)) * (n : R) = M := Field.div_mul_cancel hn_ne
      grind only
    have h2dn_pos : 0 < (2 * d) * (n : R) := OrderedRing.mul_pos h2d_pos hn_pos
    apply Std.not_le.mp
    intro hge
    have := OrderedRing.mul_le_mul_of_nonneg_right hge (Std.le_of_lt h2dn_pos)
    rw [hmul1] at this
    exact Std.not_lt_of_ge this hlt'
  have hs_exists : ∃ s : R, a < s ∧ s ≤ 1 ∧ s * (M / (n : R)) < realY0 := by
    by_cases hM0 : M = 0
    · refine ⟨1, ha_lt_one, Std.le_refl _, ?_⟩
      have h0 : (1 : R) * (M / (n : R)) = 0 := by
        rw [hM0, Field.div_eq_mul_inv]; grind only
      rw [h0]
      have hy0_lo := Erdos1033.EndToEndBridgeV3.real1033_root_summary.2.2.1.1
      grind only
    · have hM_pos : 0 < M := by grind only
      have hMn_pos : 0 < M / (n : R) := by
        rw [Field.div_eq_mul_inv]
        exact OrderedRing.mul_pos hM_pos (Field.IsOrdered.inv_pos_iff.mpr hn_pos)
      let r : R := realY0 / (M / (n : R))
      have hr_mul : r * (M / (n : R)) = realY0 := Field.div_mul_cancel (by grind only)
      have ha_lt_r : a < r := by
        apply Std.not_le.mp
        intro hge
        have := OrderedRing.mul_le_mul_of_nonneg_right hge (Std.le_of_lt hMn_pos)
        rw [hr_mul] at this
        exact Std.not_lt_of_ge this ha_Mn_lt
      by_cases hr1 : 1 ≤ r
      · refine ⟨(a + 1) / 2, by grind only, by grind only, ?_⟩
        have hs_lt_r : (a + 1) / 2 < r := by grind only
        have := OrderedRing.mul_lt_mul_of_pos_right hs_lt_r hMn_pos
        rwa [hr_mul] at this
      · refine ⟨(a + r) / 2, by grind only, by grind only, ?_⟩
        have hs_lt_r : (a + r) / 2 < r := by grind only
        have := OrderedRing.mul_lt_mul_of_pos_right hs_lt_r hMn_pos
        rwa [hr_mul] at this
  obtain ⟨s, ha_lt_s, hs_le_one, hβ_lt⟩ := hs_exists
  have hs_pos : 0 < s := Std.lt_trans ha_pos ha_lt_s
  let β : R := s * (M / (n : R))
  let U : Erdos1033.CutNormDegreeAndCapContinuity.Kernel n R := fun i j => s * W G i j
  have hU_feas : Erdos1033.FiniteStepExactAllNBridge.FeasibleStep n β U := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      show s * W G i j = s * W G j i
      rw [(step_simple G).1 i j]
    · intro i j
      have hbox := step_unit G i j
      constructor
      · exact OrderedRing.mul_nonneg (Std.le_of_lt hs_pos) hbox.1
      · have := OrderedRing.mul_le_mul_of_nonneg_left hbox.2 (Std.le_of_lt hs_pos)
        grind only
    · rintro ⟨i, j, k⟩ ⟨hij, hjk, hki⟩
      have hpos : ∀ x y, 0 < s * W G x y → 0 < W G x y := by
        intro x y hxy
        apply Std.not_le.mp
        intro hle
        have := OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hs_pos)
        grind only
      have hocc : Erdos1033.ExtremalKKT.Occupied (W G) (i, j, k) :=
        ⟨hpos i j hij, hpos j k hjk, hpos k i hki⟩
      have htri_ijk : Triangle G i j k :=
        (Erdos1033.FiniteStepExactAllNBridge.graph_occupied_iff hn G i j k).mp hocc |>.2.2.2
      have hsum_le : (G.triDegSum i j k : R) ≤ M := by
        rcases Nat.eq_or_lt_of_le ((G.maxTriDegSum_le_iff _).1 (Nat.le_refl _) i j k htri_ijk) with heq | hlt_nat
        · show (G.triDegSum i j k : R) ≤ (G.maxTriDegSum : R)
          rw [heq]; exact Std.le_refl _
        · exact Std.le_of_lt (Erdos1033.Real1033.rat_lt.mpr (Rat.natCast_lt_natCast.mpr hlt_nat))
      show Erdos1033.CutNormDegreeAndCapContinuity.degree (uniform n) U i +
           Erdos1033.CutNormDegreeAndCapContinuity.degree (uniform n) U j +
           Erdos1033.CutNormDegreeAndCapContinuity.degree (uniform n) U k ≤ β
      have hdeg : ∀ x, Erdos1033.CutNormDegreeAndCapContinuity.degree (uniform n) U x =
          s * ((deg G x : R) / (n : R)) := by
        intro x
        show Erdos1033.CutNormDegreeAndCapContinuity.mean (uniform n) (fun y => s * W G x y) = _
        rw [mean_scale, ← Erdos1033.CutNormDegreeAndCapContinuity.degree, step_degree G x]
      rw [hdeg i, hdeg j, hdeg k]
      have hadd : (deg G i : R) / (n : R) + (deg G j : R) / (n : R) + (deg G k : R) / (n : R) =
          (G.triDegSum i j k : R) / (n : R) := by
        simp only [Erdos1033.FiniteGraphMoments.FinGraph.triDegSum, deg, Semiring.natCast_add,
          Field.div_eq_mul_inv]
        grind only
      have h1 : s * ((deg G i : R) / (n : R)) + s * ((deg G j : R) / (n : R)) +
          s * ((deg G k : R) / (n : R)) = s * ((G.triDegSum i j k : R) / (n : R)) := by
        rw [← hadd]; grind only
      rw [h1]
      have hdiv_le : (G.triDegSum i j k : R) / (n : R) ≤ M / (n : R) := by
        simp only [Field.div_eq_mul_inv]
        exact OrderedRing.mul_le_mul_of_nonneg_right hsum_le
          (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hn_pos))
      exact OrderedRing.mul_le_mul_of_nonneg_left hdiv_le (Std.le_of_lt hs_pos)
  have hU_dens : (1 : R) / 2 < Erdos1033.FiniteStepExactAllNBridge.edgeDensity U := by
    show (1 : R) / 2 < Erdos1033.CutNormDegreeAndCapContinuity.pairMean (uniform n) U
    rw [pairMean_scale]
    have hmul : a * d = 1 / 2 := by
      have h1 : a * (2 * d) = 1 := Field.div_mul_cancel (by grind only)
      grind only
    have := OrderedRing.mul_lt_mul_of_pos_right ha_lt_s hd_pos
    rwa [hmul] at this
  obtain ⟨V, hV_best⟩ := Erdos1033.FiniteStepExactAllNBridge.exists_global_maximizer hn β
  have hV_dens : (1 : R) / 2 < Erdos1033.FiniteStepExactAllNBridge.edgeDensity V :=
    Std.lt_of_lt_of_le hU_dens (hV_best.2 U hU_feas)
  exact (erdos_1033_full_conjecture.1 n hn β hβ_lt).1 ⟨V, hV_best, hV_dens⟩

/-- Explicit formula for the degree-7 polynomial `Erdos1033.P`
whose unique root in `(1.463877226961, 1.463877226962)` is `realY0`
(irreducibility over `Q` is proved in Proposition 1.4 of the manuscript). -/
theorem erdos_1033_septic_formula (y : R) :
    Erdos1033.P y =
      ((((((384 * y + 1744) * y - 832) * y - 86712) * y + 379016) * y - 697963) * y + 617212) * y - 215708 :=
  rfl

/-- Exact root isolation for `realY0`:
it is the unique root of `Erdos1033.P` in `(1.463877226961, 1.463877226962)`. -/
theorem erdos_1033_constant_y0_spec :
    Erdos1033.P realY0 = 0 ∧
    ((1463877226961 : R) / 1000000000000 < realY0 ∧
      realY0 < (1463877226962 : R) / 1000000000000) ∧
    (∀ x : R,
      (1463877226961 : R) / 1000000000000 < x →
      x < (1463877226962 : R) / 1000000000000 →
      Erdos1033.P x = 0 → x = realY0) :=
  ⟨Erdos1033.EndToEndBridgeV3.real1033_root_summary.1,
   Erdos1033.EndToEndBridgeV3.real1033_root_summary.2.2.1,
   Erdos1033.EndToEndBridgeV3.real1033_root_summary.2.2.2.1⟩

/-- Separation from the Erdős–Laskar upper bound `2 * (sqrt 3 - 1) ≈ 1.4641016...`:
`realY0 > 0` and `(realY0 + 2)^2 < 12`, i.e., `realY0 < 2 * (sqrt 3 - 1)`. -/
theorem erdos_1033_strictly_below_erdos_laskar :
    (0 : R) < realY0 ∧ (realY0 + 2) * (realY0 + 2) < 12 := by
  have hlo := Erdos1033.EndToEndBridgeV3.real1033_root_summary.2.2.1.1
  have hhi := Erdos1033.EndToEndBridgeV3.real1033_root_summary.2.2.1.2
  have hpos : (0 : R) < realY0 := by grind only
  have hlt : realY0 + 2 < (3463877226962 : R) / 1000000000000 := by grind only
  have hnn : (0 : R) ≤ realY0 + 2 := by grind only
  have hsq1 : (realY0 + 2) * (realY0 + 2) < ((3463877226962 : R) / 1000000000000) * (realY0 + 2) :=
    OrderedRing.mul_lt_mul_of_pos_right hlt (by grind only)
  have hsq2 : ((3463877226962 : R) / 1000000000000) * (realY0 + 2) <
      ((3463877226962 : R) / 1000000000000) * ((3463877226962 : R) / 1000000000000) :=
    OrderedRing.mul_lt_mul_of_pos_left hlt (by grind only)
  have hnum : ((3463877226962 : R) / 1000000000000) * ((3463877226962 : R) / 1000000000000) < 12 := by
    grind only
  exact ⟨hpos, Std.lt_trans (Std.lt_trans hsq1 hsq2) hnum⟩

/-- Definitional transparency check: `Triangle` and `triDegSum` are literally
adjacency on all three pairs and the sum of the three vertex degrees. -/
theorem erdos_1033_semantics_check {n : Nat} (G : FiniteSimpleGraph n) (u v w : Fin n) :
    (Triangle G u v w = (G.adj u v = true ∧ G.adj u w = true ∧ G.adj v w = true)) ∧
    (G.triDegSum u v w = G.deg u + G.deg v + G.deg w) :=
  ⟨rfl, rfl⟩

#print axioms erdos_1033_full_conjecture
#print axioms erdos_1033_scaled_lower_bound
#print axioms erdos_1033_constant_y0_spec
#print axioms erdos_1033_septic_formula
#print axioms erdos_1033_strictly_below_erdos_laskar
#print axioms erdos_1033_semantics_check
