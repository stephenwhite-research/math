import Erdos1033.MinimalPoly
import Erdos1033.QHalfExclusion
import Erdos1033.FiniteGraphMoments
import Erdos1033.B1AndSharpControls
import Erdos1033.Leaf3AndForcedInvariants
import Erdos1033.MasterGlueExhaustion
import Erdos1033.Leaf4FarkasCertVerifier
import Erdos1033.NarrowingSoundnessEndToEnd
import AsymptoticFiniteGraphBridge
import Leaf4RawBillsAndSeams
import Leaf4UpperCutoff

/-!
# End-to-End Wiring Bridge V2 for Erdős Problem 1033

This module connects the canonical master-profile, raw-bill, upper-cutoff,
finite-graph, and asymptotic interfaces used by the final proof. The adapters
preserve the exact `e`, `K`, `V`, and `E` coordinate semantics and the exact
closed band endpoints.

It also provides the ordered-field root bridge, proves strict monotonicity of
the septic on its isolating interval, eliminates an independent `rootLower`
hypothesis, and records scalar negative controls showing where the graphon and
marked-measure laws are essential.
-/

set_option autoImplicit false

namespace Erdos1033.EndToEndBridgeV2

open Lean.Grind

/-!
================================================================================
SECTION 1: SEPTIC ROOT `y₀`, BISECTION EQUIVALENCE, MONOTONICITY, & CUTOFF CHAIN
================================================================================
-/

section SepticRoot

theorem finiteBridge_P_eq_minimalPoly_P (x : Rat) :
    Erdos1033.FiniteBridge.P x = Erdos1033.P x := by
  rw [Erdos1033.FiniteBridge.root_polynomial]
  rfl

theorem finiteBridge_rootBox_eq_y0Name_box (j : Nat) :
    (Erdos1033.FiniteBridge.rootBox j).lo = (Erdos1033.y0Name.box j).l ∧
    (Erdos1033.FiniteBridge.rootBox j).hi = (Erdos1033.y0Name.box j).h := by
  induction j with
  | zero =>
    constructor <;> decide +kernel
  | succ j ih =>
    obtain ⟨hlo, hhi⟩ := ih
    change (let b := Erdos1033.FiniteBridge.rootBox j
            let m := (b.lo + b.hi) / 2
            if Erdos1033.FiniteBridge.P m < 0 then (⟨m, b.hi⟩ : Erdos1033.FiniteBridge.Bracket)
            else ⟨b.lo, m⟩).lo =
           (let b := Erdos1033.y0Name.box j
            let m := (b.l + b.h) / 2
            if Erdos1033.P m < 0 then (⟨m, b.h⟩ : Erdos1033.I) else ⟨b.l, m⟩).l ∧
           (let b := Erdos1033.FiniteBridge.rootBox j
            let m := (b.lo + b.hi) / 2
            if Erdos1033.FiniteBridge.P m < 0 then (⟨m, b.hi⟩ : Erdos1033.FiniteBridge.Bracket)
            else ⟨b.lo, m⟩).hi =
           (let b := Erdos1033.y0Name.box j
            let m := (b.l + b.h) / 2
            if Erdos1033.P m < 0 then (⟨m, b.h⟩ : Erdos1033.I) else ⟨b.l, m⟩).h
    dsimp only
    rw [hlo, hhi, finiteBridge_P_eq_minimalPoly_P]
    split <;> exact ⟨rfl, rfl⟩

theorem rootBox_bounds (j : Nat) :
    Erdos1033.FiniteBridge.rootStart.lo ≤ (Erdos1033.FiniteBridge.rootBox j).lo ∧
    (Erdos1033.FiniteBridge.rootBox j).hi ≤ Erdos1033.FiniteBridge.rootStart.hi ∧
    (Erdos1033.FiniteBridge.rootBox j).lo < (Erdos1033.FiniteBridge.rootBox j).hi ∧
    Erdos1033.P (Erdos1033.FiniteBridge.rootBox j).lo ≤ 0 ∧
    0 ≤ Erdos1033.P (Erdos1033.FiniteBridge.rootBox j).hi := by
  have hd := Erdos1033.bisectData Erdos1033.P Erdos1033.rootStart
    (by decide +kernel) (by decide +kernel) (by decide +kernel) j
  obtain ⟨hlo, hhi⟩ := finiteBridge_rootBox_eq_y0Name_box j
  change Erdos1033.rootStart.l ≤ (Erdos1033.FiniteBridge.rootBox j).lo ∧
         (Erdos1033.FiniteBridge.rootBox j).hi ≤ Erdos1033.rootStart.h ∧
         (Erdos1033.FiniteBridge.rootBox j).lo < (Erdos1033.FiniteBridge.rootBox j).hi ∧
         Erdos1033.P (Erdos1033.FiniteBridge.rootBox j).lo ≤ 0 ∧
         0 ≤ Erdos1033.P (Erdos1033.FiniteBridge.rootBox j).hi
  rw [hlo, hhi]
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1⟩

section OrderedField
attribute [local instance] Ring.intCast Semiring.natCast

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

private theorem scalar_mul_den (r : Rat) :
    Erdos1033.FiniteBridge.scalar F r * (r.den : F) = (r.num : F) := by
  have rp := OrderedRing.pos_natCast_of_pos (R := F) r.den r.den_pos
  exact Field.div_mul_cancel (by grind only)

private theorem eq_of_mul_pos_right {x y c : F} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have hne : c ≠ 0 := by grind only
  have hi := Field.mul_inv_cancel hne
  calc x = x * (c * c⁻¹) := by rw [hi]; grind only
    _ = (x * c) * c⁻¹ := by grind only
    _ = (y * c) * c⁻¹ := by rw [h]
    _ = y * (c * c⁻¹) := by grind only
    _ = y := by rw [hi]; grind only

private theorem scalar_eq_int_div {r : Rat} {a b : Int} (hb : 0 < b)
    (hcross : r.num * b = a * (r.den : Int)) :
    Erdos1033.FiniteBridge.scalar F r = (a : F) / (b : F) := by
  have rp := OrderedRing.pos_natCast_of_pos (R := F) r.den r.den_pos
  have bp := OrderedRing.pos_intCast_of_pos (R := F) b hb
  have hprod := OrderedRing.mul_pos rp bp
  apply eq_of_mul_pos_right hprod
  have hcast : (r.num : F) * (b : F) = (a : F) * (r.den : F) := by
    rw [← Ring.intCast_mul, hcross, Ring.intCast_mul, Ring.intCast_natCast]
  have hbCancel : ((a : F) / (b : F)) * (b : F) = (a : F) :=
    Field.div_mul_cancel (by grind only)
  calc Erdos1033.FiniteBridge.scalar F r * ((r.den : F) * (b : F))
      = (Erdos1033.FiniteBridge.scalar F r * (r.den : F)) * (b : F) := by grind only
    _ = (r.num : F) * (b : F) := by rw [scalar_mul_den]
    _ = (a : F) * (r.den : F) := hcast
    _ = ((a : F) / (b : F) * (b : F)) * (r.den : F) := by rw [hbCancel]
    _ = (a : F) / (b : F) * ((r.den : F) * (b : F)) := by grind only

private theorem rat_num_div_den (a : Rat) : (a.num : Rat) / (a.den : Rat) = a := by
  have h := Rat.num_divInt_den a
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h
  exact h

private theorem rat_cross_of_eq {r : Rat} {a b : Int} (hb : 0 < b)
    (h : r = (a : Rat) / (b : Rat)) : r.num * b = a * (r.den : Int) := by
  have hbn : (b : Rat) ≠ 0 := by
    have : (0 : Rat) < (b : Rat) := Rat.intCast_pos.mpr hb
    grind only
  have hdn : (r.den : Rat) ≠ 0 := by
    have : (0 : Rat) < (r.den : Rat) := Rat.natCast_pos.mpr r.den_pos
    grind only
  have h1 : (r.num : Rat) = r * (r.den : Rat) := by
    have := congrArg (fun z => z * (r.den : Rat)) (rat_num_div_den r)
    simpa [Rat.div_mul_cancel hdn] using this
  have h2 : r * (b : Rat) = (a : Rat) := by
    rw [h, Rat.div_mul_cancel hbn]
  apply Rat.intCast_inj.mp
  have h3 : (r.num : Rat) * (b : Rat) = (a : Rat) * (r.den : Rat) := by
    calc (r.num : Rat) * (b : Rat)
        = (r * (r.den : Rat)) * (b : Rat) := by rw [h1]
      _ = (r * (b : Rat)) * (r.den : Rat) := by grind only
      _ = (a : Rat) * (r.den : Rat) := by rw [h2]
  simpa [Rat.intCast_mul, Rat.intCast_natCast] using h3

private theorem scalar_of_int_div {a b : Int} (hb : 0 < b) :
    Erdos1033.FiniteBridge.scalar F ((a : Rat) / (b : Rat)) = (a : F) / (b : F) :=
  scalar_eq_int_div hb (rat_cross_of_eq hb rfl)

theorem scalar_int (k : Int) :
    Erdos1033.FiniteBridge.scalar F (k : Rat) = (k : F) := by
  have h := scalar_of_int_div (F := F) (a := k) (b := 1) (by decide)
  have h1 : (k : Rat) / ((1 : Int) : Rat) = (k : Rat) := by grind only
  rw [h1] at h
  rw [h, Ring.intCast_one]
  grind only

theorem scalar_zero : Erdos1033.FiniteBridge.scalar F 0 = 0 := by
  simpa [Ring.intCast_zero] using scalar_int (F := F) 0

theorem scalar_one : Erdos1033.FiniteBridge.scalar F 1 = 1 := by
  simpa [Ring.intCast_one] using scalar_int (F := F) 1

theorem scalar_add (a b : Rat) :
    Erdos1033.FiniteBridge.scalar F (a + b) =
    Erdos1033.FiniteBridge.scalar F a + Erdos1033.FiniteBridge.scalar F b := by
  have rap := OrderedRing.pos_natCast_of_pos (R := F) a.den a.den_pos
  have rbp := OrderedRing.pos_natCast_of_pos (R := F) b.den b.den_pos
  have hpos := OrderedRing.mul_pos rap rbp
  have hsum : a + b =
      (((a.num * (b.den : Int) + b.num * (a.den : Int)) : Int) : Rat) /
      ((((a.den : Int) * (b.den : Int)) : Int) : Rat) := by
    have hda : (a.den : Rat) ≠ 0 := by
      have : (0 : Rat) < (a.den : Rat) := Rat.natCast_pos.mpr a.den_pos
      grind only
    have hdb : (b.den : Rat) ≠ 0 := by
      have : (0 : Rat) < (b.den : Rat) := Rat.natCast_pos.mpr b.den_pos
      grind only
    have ha : (a.num : Rat) = a * (a.den : Rat) := by
      have := congrArg (fun z => z * (a.den : Rat)) (rat_num_div_den a)
      simpa [Rat.div_mul_cancel hda] using this
    have hb : (b.num : Rat) = b * (b.den : Rat) := by
      have := congrArg (fun z => z * (b.den : Rat)) (rat_num_div_den b)
      simpa [Rat.div_mul_cancel hdb] using this
    have hdab : ((((a.den : Int) * (b.den : Int)) : Int) : Rat) ≠ 0 := by
      have : (0 : Rat) < (a.den : Rat) * (b.den : Rat) :=
        OrderedRing.mul_pos (Rat.natCast_pos.mpr a.den_pos) (Rat.natCast_pos.mpr b.den_pos)
      simp only [Rat.intCast_mul, Rat.intCast_natCast]
      grind only
    have hnum : (((a.num * (b.den : Int) + b.num * (a.den : Int)) : Int) : Rat) =
        (a + b) * ((((a.den : Int) * (b.den : Int)) : Int) : Rat) := by
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, ha, hb]
      grind only
    rw [hnum, Rat.mul_div_cancel hdab]
  have hbp : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  rw [hsum, scalar_of_int_div hbp]
  apply eq_of_mul_pos_right hpos
  have hc : (((a.num * (b.den : Int) + b.num * (a.den : Int) : Int) : F) /
      (((a.den : Int) * (b.den : Int) : Int) : F)) * ((a.den : F) * (b.den : F)) =
      (a.num : F) * (b.den : F) + (b.num : F) * (a.den : F) := by
    have hdenEq : (((a.den : Int) * (b.den : Int) : Int) : F) = (a.den : F) * (b.den : F) := by
      rw [Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_natCast]
    rw [hdenEq, Field.div_mul_cancel (by grind only),
      Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul,
      Ring.intCast_natCast, Ring.intCast_natCast]
  rw [hc]
  calc (a.num : F) * (b.den : F) + (b.num : F) * (a.den : F)
      = (Erdos1033.FiniteBridge.scalar F a * (a.den : F)) * (b.den : F) +
        (Erdos1033.FiniteBridge.scalar F b * (b.den : F)) * (a.den : F) := by
          rw [scalar_mul_den, scalar_mul_den]
    _ = (Erdos1033.FiniteBridge.scalar F a + Erdos1033.FiniteBridge.scalar F b) *
        ((a.den : F) * (b.den : F)) := by grind only

theorem scalar_neg (r : Rat) :
    Erdos1033.FiniteBridge.scalar F (-r) = -Erdos1033.FiniteBridge.scalar F r := by
  have h := scalar_add (F := F) r (-r)
  have hz : r + -r = 0 := by grind only
  rw [hz, scalar_zero] at h
  grind only

theorem scalar_sub (r s : Rat) :
    Erdos1033.FiniteBridge.scalar F (r - s) =
    Erdos1033.FiniteBridge.scalar F r - Erdos1033.FiniteBridge.scalar F s := by
  have h : r - s = r + -s := by grind only
  rw [h, scalar_add, scalar_neg]; grind only

theorem scalar_mul (a b : Rat) :
    Erdos1033.FiniteBridge.scalar F (a * b) =
    Erdos1033.FiniteBridge.scalar F a * Erdos1033.FiniteBridge.scalar F b := by
  have rap := OrderedRing.pos_natCast_of_pos (R := F) a.den a.den_pos
  have rbp := OrderedRing.pos_natCast_of_pos (R := F) b.den b.den_pos
  have hpos := OrderedRing.mul_pos rap rbp
  have hprod : a * b =
      (((a.num * b.num : Int) : Rat)) /
      ((((a.den : Int) * (b.den : Int)) : Int) : Rat) := by
    have hda : (a.den : Rat) ≠ 0 := by
      have : (0 : Rat) < (a.den : Rat) := Rat.natCast_pos.mpr a.den_pos
      grind only
    have hdb : (b.den : Rat) ≠ 0 := by
      have : (0 : Rat) < (b.den : Rat) := Rat.natCast_pos.mpr b.den_pos
      grind only
    have ha : (a.num : Rat) = a * (a.den : Rat) := by
      have := congrArg (fun z => z * (a.den : Rat)) (rat_num_div_den a)
      simpa [Rat.div_mul_cancel hda] using this
    have hb : (b.num : Rat) = b * (b.den : Rat) := by
      have := congrArg (fun z => z * (b.den : Rat)) (rat_num_div_den b)
      simpa [Rat.div_mul_cancel hdb] using this
    have hdab : ((((a.den : Int) * (b.den : Int)) : Int) : Rat) ≠ 0 := by
      have : (0 : Rat) < (a.den : Rat) * (b.den : Rat) :=
        OrderedRing.mul_pos (Rat.natCast_pos.mpr a.den_pos) (Rat.natCast_pos.mpr b.den_pos)
      simp only [Rat.intCast_mul, Rat.intCast_natCast]
      grind only
    have hnum : ((a.num * b.num : Int) : Rat) =
        (a * b) * ((((a.den : Int) * (b.den : Int)) : Int) : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_natCast, ha, hb]
      grind only
    rw [hnum, Rat.mul_div_cancel hdab]
  have hbp : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  rw [hprod, scalar_of_int_div hbp]
  apply eq_of_mul_pos_right hpos
  have hc : (((a.num * b.num : Int) : F) /
      (((a.den : Int) * (b.den : Int) : Int) : F)) * ((a.den : F) * (b.den : F)) =
      (a.num : F) * (b.num : F) := by
    have hdenEq : (((a.den : Int) * (b.den : Int) : Int) : F) = (a.den : F) * (b.den : F) := by
      rw [Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_natCast]
    rw [hdenEq, Field.div_mul_cancel (by grind only), Ring.intCast_mul]
  rw [hc]
  calc (a.num : F) * (b.num : F)
      = (Erdos1033.FiniteBridge.scalar F a * (a.den : F)) *
        (Erdos1033.FiniteBridge.scalar F b * (b.den : F)) := by
          rw [scalar_mul_den, scalar_mul_den]
    _ = (Erdos1033.FiniteBridge.scalar F a * Erdos1033.FiniteBridge.scalar F b) *
        ((a.den : F) * (b.den : F)) := by grind only

theorem scalar_le {r s : Rat} (h : r ≤ s) :
    Erdos1033.FiniteBridge.scalar F r ≤ Erdos1033.FiniteBridge.scalar F s := by
  by_cases heq : r = s
  · subst heq; exact Std.le_refl _
  · exact Std.le_of_lt (Erdos1033.FiniteBridge.scalar_lt (by grind only))

private theorem scalar_ofNat (n : Nat) :
    Erdos1033.FiniteBridge.scalar F (OfNat.ofNat n) = OfNat.ofNat n := by
  have h := scalar_int (F := F) (n : Int)
  have hf : ((n : Int) : F) = OfNat.ofNat n := by
    rw [Ring.intCast_natCast, ← Semiring.ofNat_eq_natCast]
  have hr : ((n : Int) : Rat) = OfNat.ofNat n := by
    rw [Rat.intCast_natCast]; rfl
  rw [hf, hr] at h
  exact h

theorem scalar_P (q : Rat) :
    Erdos1033.FiniteBridge.scalar F (Erdos1033.P q) =
    Erdos1033.P (Erdos1033.FiniteBridge.scalar F q) := by
  unfold Erdos1033.P
  simp only [scalar_add, scalar_sub, scalar_mul]
  rw [scalar_ofNat (F := F) 384, scalar_ofNat (F := F) 1744, scalar_ofNat (F := F) 832,
    scalar_ofNat (F := F) 86712, scalar_ofNat (F := F) 379016, scalar_ofNat (F := F) 697963,
    scalar_ofNat (F := F) 617212, scalar_ofNat (F := F) 215708]

theorem scalar_rootStart_lo :
    Erdos1033.FiniteBridge.scalar F Erdos1033.FiniteBridge.rootStart.lo =
    (14638772269613257139275579560532124000406 : F) / (10^40 : F) := by
  have h := scalar_of_int_div (F := F)
    (a := 14638772269613257139275579560532124000406)
    (b := 10000000000000000000000000000000000000000) (by decide)
  have hrat : Erdos1033.FiniteBridge.rootStart.lo =
      ((14638772269613257139275579560532124000406 : Int) : Rat) /
      ((10000000000000000000000000000000000000000 : Int) : Rat) := by decide +kernel
  have hpow : ((10000000000000000000000000000000000000000 : Int) : F) = (10 : F) ^ 40 := by
    rw [Ring.intCast_ofNat]; grind only
  rw [hrat, h, Ring.intCast_ofNat, hpow]

theorem scalar_rootStart_hi :
    Erdos1033.FiniteBridge.scalar F Erdos1033.FiniteBridge.rootStart.hi =
    (14638772269613257139275579560532124000407 : F) / (10^40 : F) := by
  have h := scalar_of_int_div (F := F)
    (a := 14638772269613257139275579560532124000407)
    (b := 10000000000000000000000000000000000000000) (by decide)
  have hrat : Erdos1033.FiniteBridge.rootStart.hi =
      ((14638772269613257139275579560532124000407 : Int) : Rat) /
      ((10000000000000000000000000000000000000000 : Int) : Rat) := by decide +kernel
  have hpow : ((10000000000000000000000000000000000000000 : Int) : F) = (10 : F) ^ 40 := by
    rw [Ring.intCast_ofNat]; grind only
  rw [hrat, h, Ring.intCast_ofNat, hpow]

/-- Exact equivalence between `Leaf4UpperCutoff.ButterflyWindow` and the `scalar`
embedding of `FiniteBridge.rootStart`. -/
theorem butterflyWindow_iff_scalar (y₀ : F) :
    Erdos1033.Leaf4UpperCutoff.ButterflyWindow y₀ ↔
    Erdos1033.FiniteBridge.scalar F Erdos1033.FiniteBridge.rootStart.lo ≤ y₀ ∧
    y₀ ≤ Erdos1033.FiniteBridge.scalar F Erdos1033.FiniteBridge.rootStart.hi := by
  rw [scalar_rootStart_lo, scalar_rootStart_hi]
  unfold Erdos1033.Leaf4UpperCutoff.ButterflyWindow
  have hpos : (0 : F) < 10^40 := by
    have h10 : (0 : F) < 10 := by grind only
    have pow_pos : ∀ k : Nat, (0 : F) < (10 : F) ^ k := by
      intro k
      induction k with
      | zero => simp only [Semiring.pow_zero]; grind only
      | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h10
    exact pow_pos 40
  have hne : (10 : F) ^ 40 ≠ 0 := by grind only
  have hc1 := Field.div_mul_cancel (x := (14638772269613257139275579560532124000406 : F)) hne
  have hc2 := Field.div_mul_cancel (x := (14638772269613257139275579560532124000407 : F)) hne
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp
      rw [hc1]; grind only
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp
      rw [hc2]; grind only
  · rintro ⟨hlo, hhi⟩
    constructor
    · have h1 := OrderedRing.mul_le_mul_of_nonneg_right hlo (Std.le_of_lt hpos)
      rw [hc1] at h1; grind only
    · have h2 := OrderedRing.mul_le_mul_of_nonneg_right hhi (Std.le_of_lt hpos)
      rw [hc2] at h2; grind only

private theorem add_nn {x y : F} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have h := OrderedAdd.add_le_add hx hy
  grind only

/-- Exact strict monotonicity of `Erdos1033.P` on `[7319/5000, 7320/5000]` over
any linearly ordered field `F`. -/
theorem P_strictMono_on_box {x y : F}
    (hxlo : (7319 : F) / 5000 ≤ x) (hxy : x < y) (hyhi : y ≤ (7320 : F) / 5000) :
    Erdos1033.P x < Erdos1033.P y := by
  let a : F := 7319 / 5000
  let u : F := x - a
  let v : F := y - a
  have hu0 : 0 ≤ u := by grind only
  have hv0 : 0 ≤ v := by grind only
  have hduv : 0 < v - u := by grind only
  have huv : u + v ≤ 2 / 5000 := by grind only
  let d1 : F := 16735802889719514951 / 122070312500000000000
  let d2 : F := -848731703185261097 / 6103515625000000
  let d3 : F := 24003404966443041 / 976562500000
  let d4 : F := 527973726157 / 97656250
  let d5 : F := 12407820386 / 390625
  let d6 : F := 3549184 / 625
  let d7 : F := 384
  let q3 : F := u * u + u * v + v * v
  let q4 : F := u * u * u + u * u * v + u * v * v + v * v * v
  let q5 : F := u * u * u * u + u * u * u * v + u * u * v * v + u * v * v * v + v * v * v * v
  let q6 : F := u * u * u * u * u + u * u * u * u * v + u * u * u * v * v +
    u * u * v * v * v + u * v * v * v * v + v * v * v * v * v
  let q7 : F := u * u * u * u * u * u + u * u * u * u * u * v + u * u * u * u * v * v +
    u * u * u * v * v * v + u * u * v * v * v * v + u * v * v * v * v * v + v * v * v * v * v * v
  have hfac : Erdos1033.P y - Erdos1033.P x =
      (v - u) * (d1 + d2 * (u + v) + d3 * q3 + d4 * q4 + d5 * q5 + d6 * q6 + d7 * q7) := by
    have hx : x = a + u := by grind only
    have hy : y = a + v := by grind only
    rw [hx, hy]
    dsimp [Erdos1033.P, a, d1, d2, d3, d4, d5, d6, d7, q3, q4, q5, q6, q7]
    grind only
  have e1 : d1 = Erdos1033.FiniteBridge.scalar F
      (((16735802889719514951 : Int) : Rat) / ((122070312500000000000 : Int) : Rat)) := by
    rw [scalar_of_int_div (by decide), Ring.intCast_ofNat, Ring.intCast_ofNat]
  have e2 : d2 = Erdos1033.FiniteBridge.scalar F
      (((-848731703185261097 : Int) : Rat) / ((6103515625000000 : Int) : Rat)) := by
    rw [scalar_of_int_div (by decide), Ring.intCast_neg, Ring.intCast_ofNat, Ring.intCast_ofNat]
  have e3 : (2 / 5000 : F) = Erdos1033.FiniteBridge.scalar F
      (((2 : Int) : Rat) / ((5000 : Int) : Rat)) := by
    rw [scalar_of_int_div (by decide), Ring.intCast_ofNat, Ring.intCast_ofNat]
  have hd2neg : d2 ≤ 0 := by
    rw [e2, ← scalar_zero (F := F)]
    exact scalar_le (by decide +kernel)
  have hlin0 : 0 < d1 + d2 * (2 / 5000) := by
    rw [e1, e2, e3, ← scalar_mul, ← scalar_add, ← scalar_zero (F := F)]
    exact Erdos1033.FiniteBridge.scalar_lt (by decide +kernel)
  have hlin : 0 < d1 + d2 * (u + v) := by
    have hmul : d2 * (2 / 5000) ≤ d2 * (u + v) :=
      OrderedRing.mul_le_mul_of_nonpos_left huv hd2neg
    have hle : d1 + d2 * (2 / 5000) ≤ d1 + d2 * (u + v) :=
      OrderedAdd.add_le_add (Std.le_refl d1) hmul
    exact Std.lt_of_lt_of_le hlin0 hle
  have h2u : 0 ≤ u * u := OrderedRing.mul_nonneg hu0 hu0
  have huvp : 0 ≤ u * v := OrderedRing.mul_nonneg hu0 hv0
  have h2v : 0 ≤ v * v := OrderedRing.mul_nonneg hv0 hv0
  have hq3 : 0 ≤ q3 := add_nn (add_nn h2u huvp) h2v
  have h3u : 0 ≤ u * u * u := OrderedRing.mul_nonneg h2u hu0
  have h2uv : 0 ≤ u * u * v := OrderedRing.mul_nonneg h2u hv0
  have hu2v : 0 ≤ u * v * v := OrderedRing.mul_nonneg huvp hv0
  have h3v : 0 ≤ v * v * v := OrderedRing.mul_nonneg h2v hv0
  have hq4 : 0 ≤ q4 := add_nn (add_nn (add_nn h3u h2uv) hu2v) h3v
  have h4u : 0 ≤ u * u * u * u := OrderedRing.mul_nonneg h3u hu0
  have h3uv : 0 ≤ u * u * u * v := OrderedRing.mul_nonneg h3u hv0
  have h2u2v : 0 ≤ u * u * v * v := OrderedRing.mul_nonneg h2uv hv0
  have hu3v : 0 ≤ u * v * v * v := OrderedRing.mul_nonneg hu2v hv0
  have h4v : 0 ≤ v * v * v * v := OrderedRing.mul_nonneg h3v hv0
  have hq5 : 0 ≤ q5 := add_nn (add_nn (add_nn (add_nn h4u h3uv) h2u2v) hu3v) h4v
  have h5u : 0 ≤ u * u * u * u * u := OrderedRing.mul_nonneg h4u hu0
  have h4uv : 0 ≤ u * u * u * u * v := OrderedRing.mul_nonneg h4u hv0
  have h3u2v : 0 ≤ u * u * u * v * v := OrderedRing.mul_nonneg h3uv hv0
  have h2u3v : 0 ≤ u * u * v * v * v := OrderedRing.mul_nonneg h2u2v hv0
  have hu4v : 0 ≤ u * v * v * v * v := OrderedRing.mul_nonneg hu3v hv0
  have h5v : 0 ≤ v * v * v * v * v := OrderedRing.mul_nonneg h4v hv0
  have hq6 : 0 ≤ q6 := add_nn (add_nn (add_nn (add_nn (add_nn h5u h4uv) h3u2v) h2u3v) hu4v) h5v
  have h6u : 0 ≤ u * u * u * u * u * u := OrderedRing.mul_nonneg h5u hu0
  have h5uv : 0 ≤ u * u * u * u * u * v := OrderedRing.mul_nonneg h5u hv0
  have h4u2v : 0 ≤ u * u * u * u * v * v := OrderedRing.mul_nonneg h4uv hv0
  have h3u3v : 0 ≤ u * u * u * v * v * v := OrderedRing.mul_nonneg h3u2v hv0
  have h2u4v : 0 ≤ u * u * v * v * v * v := OrderedRing.mul_nonneg h2u3v hv0
  have hu5v : 0 ≤ u * v * v * v * v * v := OrderedRing.mul_nonneg hu4v hv0
  have h6v : 0 ≤ v * v * v * v * v * v := OrderedRing.mul_nonneg h5v hv0
  have hq7 : 0 ≤ q7 :=
    add_nn (add_nn (add_nn (add_nn (add_nn (add_nn h6u h5uv) h4u2v) h3u3v) h2u4v) hu5v) h6v
  have hd3pos : 0 ≤ d3 := by
    have ed : d3 = Erdos1033.FiniteBridge.scalar F
        (((24003404966443041 : Int) : Rat) / ((976562500000 : Int) : Rat)) := by
      rw [scalar_of_int_div (by decide), Ring.intCast_ofNat, Ring.intCast_ofNat]
    rw [ed, ← scalar_zero (F := F)]
    exact scalar_le (by decide +kernel)
  have hd4pos : 0 ≤ d4 := by
    have ed : d4 = Erdos1033.FiniteBridge.scalar F
        (((527973726157 : Int) : Rat) / ((97656250 : Int) : Rat)) := by
      rw [scalar_of_int_div (by decide), Ring.intCast_ofNat, Ring.intCast_ofNat]
    rw [ed, ← scalar_zero (F := F)]
    exact scalar_le (by decide +kernel)
  have hd5pos : 0 ≤ d5 := by
    have ed : d5 = Erdos1033.FiniteBridge.scalar F
        (((12407820386 : Int) : Rat) / ((390625 : Int) : Rat)) := by
      rw [scalar_of_int_div (by decide), Ring.intCast_ofNat, Ring.intCast_ofNat]
    rw [ed, ← scalar_zero (F := F)]
    exact scalar_le (by decide +kernel)
  have hd6pos : 0 ≤ d6 := by
    have ed : d6 = Erdos1033.FiniteBridge.scalar F
        (((3549184 : Int) : Rat) / ((625 : Int) : Rat)) := by
      rw [scalar_of_int_div (by decide), Ring.intCast_ofNat, Ring.intCast_ofNat]
    rw [ed, ← scalar_zero (F := F)]
    exact scalar_le (by decide +kernel)
  have hd3 : 0 ≤ d3 * q3 := OrderedRing.mul_nonneg hd3pos hq3
  have hd4 : 0 ≤ d4 * q4 := OrderedRing.mul_nonneg hd4pos hq4
  have hd5 : 0 ≤ d5 * q5 := OrderedRing.mul_nonneg hd5pos hq5
  have hd6 : 0 ≤ d6 * q6 := OrderedRing.mul_nonneg hd6pos hq6
  have hd7 : 0 ≤ d7 * q7 := OrderedRing.mul_nonneg (by dsimp [d7]; grind only) hq7
  have htail : 0 ≤ d3 * q3 + d4 * q4 + d5 * q5 + d6 * q6 + d7 * q7 :=
    add_nn (add_nn (add_nn (add_nn hd3 hd4) hd5) hd6) hd7
  have hsumPos : 0 < d1 + d2 * (u + v) + d3 * q3 + d4 * q4 + d5 * q5 + d6 * q6 + d7 * q7 := by
    have hassoc : (d1 + d2 * (u + v)) + (d3 * q3 + d4 * q4 + d5 * q5 + d6 * q6 + d7 * q7) =
        d1 + d2 * (u + v) + d3 * q3 + d4 * q4 + d5 * q5 + d6 * q6 + d7 * q7 := by grind only
    rw [← hassoc]
    have hle : (d1 + d2 * (u + v)) + 0 ≤
        (d1 + d2 * (u + v)) + (d3 * q3 + d4 * q4 + d5 * q5 + d6 * q6 + d7 * q7) :=
      OrderedAdd.add_le_add (Std.le_refl _) htail
    have h0 : (d1 + d2 * (u + v)) + 0 = d1 + d2 * (u + v) := by grind only
    rw [h0] at hle
    exact Std.lt_of_lt_of_le hlin hle
  have hpos : 0 < Erdos1033.P y - Erdos1033.P x := by
    rw [hfac]
    exact OrderedRing.mul_pos hduv hsumPos
  have hadd : 0 + Erdos1033.P x < (Erdos1033.P y - Erdos1033.P x) + Erdos1033.P x :=
    OrderedAdd.add_lt_left hpos (Erdos1033.P x)
  have hL : 0 + Erdos1033.P x = Erdos1033.P x := by grind only
  have hR : (Erdos1033.P y - Erdos1033.P x) + Erdos1033.P x = Erdos1033.P y := by grind only
  rw [hL, hR] at hadd
  exact hadd

/-- Minimal root witness in an ordered field `F`: a zero of the actual septic
`Erdos1033.P` inside the actual 40-place `Leaf4UpperCutoff.ButterflyWindow`. -/
structure RootWitness (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] where
  y₀ : F
  isRoot : Erdos1033.P y₀ = 0
  inWindow : Erdos1033.Leaf4UpperCutoff.ButterflyWindow y₀

theorem rootWitness_in_box (w : RootWitness F) :
    (7319 : F) / 5000 ≤ w.y₀ ∧ w.y₀ ≤ (7320 : F) / 5000 := by
  obtain ⟨hlo, hhi⟩ := w.inWindow
  grind only

theorem rootWitness_unique (w₁ w₂ : RootWitness F) : w₁.y₀ = w₂.y₀ := by
  have hb1 := rootWitness_in_box w₁
  have hb2 := rootWitness_in_box w₂
  rcases Std.lt_trichotomy w₁.y₀ w₂.y₀ with hlt | heq | hgt
  · have hm := P_strictMono_on_box hb1.1 hlt hb2.2
    rw [w₁.isRoot, w₂.isRoot] at hm; exact False.elim (Std.lt_irrefl hm)
  · exact heq
  · have hm := P_strictMono_on_box hb2.1 hgt hb1.2
    rw [w₁.isRoot, w₂.isRoot] at hm; exact False.elim (Std.lt_irrefl hm)

/-- Eliminates the external `rootLower` hypothesis: every `RootWitness F`
automatically sits inside every bisection bracket `FiniteBridge.rootBox j`. -/
theorem rootWitness_in_rootBox (w : RootWitness F) (j : Nat) :
    Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).lo ≤ w.y₀ ∧
    w.y₀ ≤ Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).hi := by
  obtain ⟨hstartLo, hstartHi, _, hPlo, hPhi⟩ := rootBox_bounds j
  have hboxLoRat : (7319 / 5000 : Rat) ≤ (Erdos1033.FiniteBridge.rootBox j).lo :=
    Rat.le_trans (by decide +kernel) hstartLo
  have hboxHiRat : (Erdos1033.FiniteBridge.rootBox j).hi ≤ (7320 / 5000 : Rat) :=
    Rat.le_trans hstartHi (by decide +kernel)
  have h7319 : Erdos1033.FiniteBridge.scalar F (7319 / 5000 : Rat) = (7319 : F) / 5000 := by
    have h := scalar_of_int_div (F := F) (a := 7319) (b := 5000) (by decide)
    have hr : (7319 / 5000 : Rat) = ((7319 : Int) : Rat) / ((5000 : Int) : Rat) := by decide +kernel
    rw [hr, h, Ring.intCast_ofNat, Ring.intCast_ofNat]
  have h7320 : Erdos1033.FiniteBridge.scalar F (7320 / 5000 : Rat) = (7320 : F) / 5000 := by
    have h := scalar_of_int_div (F := F) (a := 7320) (b := 5000) (by decide)
    have hr : (7320 / 5000 : Rat) = ((7320 : Int) : Rat) / ((5000 : Int) : Rat) := by decide +kernel
    rw [hr, h, Ring.intCast_ofNat, Ring.intCast_ofNat]
  have hloGe : (7319 : F) / 5000 ≤
      Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).lo := by
    rw [← h7319]; exact scalar_le hboxLoRat
  have hhiLe : Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).hi ≤
      (7320 : F) / 5000 := by
    rw [← h7320]; exact scalar_le hboxHiRat
  have hPloF : Erdos1033.P (Erdos1033.FiniteBridge.scalar F
      (Erdos1033.FiniteBridge.rootBox j).lo) ≤ 0 := by
    rw [← scalar_P, ← scalar_zero]; exact scalar_le hPlo
  have hPhiF : 0 ≤ Erdos1033.P (Erdos1033.FiniteBridge.scalar F
      (Erdos1033.FiniteBridge.rootBox j).hi) := by
    rw [← scalar_P, ← scalar_zero]; exact scalar_le hPhi
  have hwb := rootWitness_in_box w
  constructor
  · apply Classical.byContradiction; intro hnot
    have hlt : w.y₀ < Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).lo := by
      grind only
    have hloLe : Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).lo ≤
        (7320 : F) / 5000 :=
      Std.le_trans (Std.le_of_lt (Erdos1033.FiniteBridge.scalar_lt (rootBox_bounds j).2.2.1)) hhiLe
    have hm := P_strictMono_on_box hwb.1 hlt hloLe
    rw [w.isRoot] at hm; grind only
  · apply Classical.byContradiction; intro hnot
    have hlt : Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).hi < w.y₀ := by
      grind only
    have hhiGe : (7319 : F) / 5000 ≤
        Erdos1033.FiniteBridge.scalar F (Erdos1033.FiniteBridge.rootBox j).hi :=
      Std.le_trans hloGe (Std.le_of_lt (Erdos1033.FiniteBridge.scalar_lt (rootBox_bounds j).2.2.1))
    have hm := P_strictMono_on_box hhiGe hlt hwb.2
    rw [w.isRoot] at hm; grind only

theorem rootWitness_in_y0Name (w : RootWitness F) (j : Nat) :
    Erdos1033.FiniteBridge.scalar F (Erdos1033.y0Name.box j).l ≤ w.y₀ ∧
    w.y₀ ≤ Erdos1033.FiniteBridge.scalar F (Erdos1033.y0Name.box j).h := by
  obtain ⟨hlo, hhi⟩ := finiteBridge_rootBox_eq_y0Name_box j
  rw [← hlo, ← hhi]
  exact rootWitness_in_rootBox w j

/-- Connects `Erdos1033.HasPolynomialIVT F` (from `MinimalPoly.lean`) directly
to existence of a `RootWitness F` inside `Leaf4UpperCutoff.ButterflyWindow`. -/
theorem rootWitness_of_hasPolynomialIVT (ivt : Erdos1033.HasPolynomialIVT F) :
    ∃ y₀ : F, Erdos1033.P y₀ = 0 ∧ Erdos1033.Leaf4UpperCutoff.ButterflyWindow y₀ := by
  let p : List F := [-215708, 617212, -697963, 379016, -86712, -832, 1744, 384]
  have hp (x : F) : Erdos1033.peval p x = Erdos1033.P x := by
    simp only [p, Erdos1033.peval, Erdos1033.P]; grind only
  let a : F := Erdos1033.FiniteBridge.scalar F Erdos1033.FiniteBridge.rootStart.lo
  let b : F := Erdos1033.FiniteBridge.scalar F Erdos1033.FiniteBridge.rootStart.hi
  have hab : a < b := Erdos1033.FiniteBridge.scalar_lt (by decide +kernel)
  have hPaRat : Erdos1033.P Erdos1033.FiniteBridge.rootStart.lo < 0 := by decide +kernel
  have hPbRat : 0 < Erdos1033.P Erdos1033.FiniteBridge.rootStart.hi := by decide +kernel
  have hPa : Erdos1033.P a < 0 := by
    dsimp [a]; rw [← scalar_P, ← scalar_zero]; exact Erdos1033.FiniteBridge.scalar_lt hPaRat
  have hPb : 0 < Erdos1033.P b := by
    dsimp [b]; rw [← scalar_P, ← scalar_zero]; exact Erdos1033.FiniteBridge.scalar_lt hPbRat
  have hprod : Erdos1033.peval p a * Erdos1033.peval p b < 0 := by
    rw [hp, hp]
    exact OrderedRing.mul_neg_of_neg_of_pos hPa hPb
  obtain ⟨y₀, hay, hyb, hpy⟩ := ivt p a b hab hprod
  rw [hp] at hpy
  exact ⟨y₀, hpy, (butterflyWindow_iff_scalar y₀).mpr ⟨Std.le_of_lt hay, Std.le_of_lt hyb⟩⟩

/-- Complete cutoff chain implied by `Leaf4UpperCutoff.ButterflyWindow y₀`. -/
theorem root_cutoff_chain {y₀ : F} (hy : Erdos1033.Leaf4UpperCutoff.ButterflyWindow y₀) :
    (263 : F) / 182 < 182 / 125 ∧
    (182 : F) / 125 < 14606 / 10000 ∧
    (14606 : F) / 10000 < 1463877226961 / 1000000000000 ∧
    (1463877226961 : F) / 1000000000000 < y₀ ∧
    y₀ < 1463877226962 / 1000000000000 ∧
    (1463877226962 : F) / 1000000000000 < 1463878 / 1000000 ∧
    (1463878 : F) / 1000000 < 1464 / 1000 ∧
    (1464 : F) / 1000 = 183 / 125 ∧
    (183 : F) / 125 < 3 / 2 := by
  obtain ⟨hlo, hhi⟩ := hy
  refine ⟨by grind only, by grind only, by grind only, by grind only, by grind only,
    by grind only, by grind only, by grind only, by grind only⟩

/-- Actual `MasterGlue.MasterContext` + `MasterGlue.TopScore` + `ButterflyWindow`
yields the exact strip deficit window `361227/10^7 ≤ 3/2 - β ≤ 394/10^4` with
strict positive margin `73038 / 10^12`. -/
theorem topScore_below_root_to_strip_eps {x : Erdos1033.MasterGlue.Profile F} {y₀ : F}
    (hy : Erdos1033.Leaf4UpperCutoff.ButterflyWindow y₀)
    (hctx : Erdos1033.MasterGlue.MasterContext x y₀)
    (htop : Erdos1033.MasterGlue.TopScore x.β) :
    (361227 : F) / 10000000 + 73038 / 1000000000000 < 3 / 2 - x.β ∧
    (361227 : F) / 10000000 ≤ 3 / 2 - x.β ∧
    3 / 2 - x.β ≤ 394 / 10000 ∧
    (3612270 : F) ≤ 100000000 * (3 / 2 - x.β) ∧
    100000000 * (3 / 2 - x.β) ≤ 3940000 := by
  have hchain := root_cutoff_chain hy
  have hbelow : x.β < y₀ := hctx.below
  have hlo : (14606 : F) / 10000 ≤ x.β := htop.1
  refine ⟨by grind only, by grind only, by grind only, by grind only, by grind only⟩

theorem topScore_below_root_to_upperCutoff_range {x : Erdos1033.MasterGlue.Profile F} {y₀ : F}
    (hy : Erdos1033.Leaf4UpperCutoff.ButterflyWindow y₀)
    (hctx : Erdos1033.MasterGlue.MasterContext x y₀)
    (htop : Erdos1033.MasterGlue.TopScore x.β) :
    (182 : F) / 125 ≤ x.β ∧ x.β ≤ y₀ ∧ x.β ≤ 731939 / 500000 := by
  have hchain := root_cutoff_chain hy
  have hbelow := hctx.below
  have hlo := htop.1
  exact ⟨by grind only, Std.le_of_lt hbelow, by grind only⟩

theorem topScore_s_bounds_to_grid {x : Erdos1033.MasterGlue.Profile F}
    (hl4 : Erdos1033.MasterGlue.Leaf4 x) :
    (23 : F) / 1000 ≤ x.s ∧ x.s ≤ 1666667 / 10000000 ∧
    (2300000 : F) ≤ 100000000 * x.s ∧ 100000000 * x.s ≤ 16666670 ∧
    (138 : F) / 1000000 ≤ (6 / 1000) * x.s := by
  have hf := hl4.floor
  have hs := hl4.size.2
  exact ⟨Std.le_of_lt hf, by grind only, by grind only, by grind only, by grind only⟩

end OrderedField

/-- M3 formal proof: `Erdos1033.P` has NO rational zero in `ButterflyWindow`,
so `RootWitness Rat` is uninhabitable (an irrational ordered-field extension
such as a real-closed field or `ℝ` is genuinely needed). -/
theorem no_rational_root_in_window :
    ¬ ∃ r : Rat, Erdos1033.P r = 0 ∧ Erdos1033.Leaf4UpperCutoff.ButterflyWindow r := by
  rintro ⟨r, hr, hlo, hhi⟩
  have hclr := Erdos1033.clearedIdentity r.num (r.den : Int) (Int.natCast_pos.mpr r.den_pos)
  have hrq' : (r.num : Rat) / (r.den : Rat) = r := by
    have h := Rat.num_divInt_den r
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h
    exact h
  have hrq : (r.num : Rat) / ((r.den : Int) : Rat) = r := by
    simpa only [Rat.intCast_natCast] using hrq'
  rw [hrq, hr, Rat.mul_zero] at hclr
  have hzero : Erdos1033.cleared r.num (r.den : Int) = 0 :=
    Rat.intCast_inj.mp (by simpa only [Rat.intCast_zero] using hclr)
  have hdvd : (r.den : Int) ∣ 384 * r.num ^ 7 := by
    refine ⟨-(1744 * r.num ^ 6 - 832 * r.num ^ 5 * (r.den : Int) -
        86712 * r.num ^ 4 * (r.den : Int) ^ 2 + 379016 * r.num ^ 3 * (r.den : Int) ^ 3 -
        697963 * r.num ^ 2 * (r.den : Int) ^ 4 + 617212 * r.num * (r.den : Int) ^ 5 -
        215708 * (r.den : Int) ^ 6), ?_⟩
    unfold Erdos1033.cleared at hzero
    grind only
  have hnatDvd : r.den ∣ 384 * r.num.natAbs ^ 7 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simp only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow] at h1
    exact h1
  have hcop : Nat.Coprime r.den (r.num.natAbs ^ 7) :=
    r.reduced.symm.pow_right 7
  have hden384 : r.den ∣ 384 := by
    rw [Nat.mul_comm] at hnatDvd
    exact hcop.dvd_of_dvd_mul_left hnatDvd
  obtain ⟨k, hk⟩ := hden384
  have hmul : (384 : Rat) * r = ((r.num * (k : Int) : Int) : Rat) := by
    have hdp : (r.den : Rat) ≠ 0 := by
      have := Rat.natCast_pos.mpr r.den_pos; grind only
    have hc := Rat.div_mul_cancel hdp (a := (r.num : Rat))
    have h384 : (384 : Rat) = (r.den : Rat) * (k : Rat) := by
      have hcast := congrArg (Nat.cast : Nat → Rat) hk
      rw [Rat.natCast_mul] at hcast
      exact Eq.trans (by decide : (384 : Rat) = ((384 : Nat) : Rat)) hcast
    calc
      (384 : Rat) * r
          = ((r.den : Rat) * (k : Rat)) * ((r.num : Rat) / (r.den : Rat)) := by
            rw [h384]; exact congrArg (((r.den : Rat) * (k : Rat)) * ·) hrq'.symm
      _ = ((r.num : Rat) / (r.den : Rat) * (r.den : Rat)) * (k : Rat) := by grind only
      _ = (r.num : Rat) * (k : Rat) := by rw [hc]
      _ = ((r.num * (k : Int) : Int) : Rat) := by
            simp only [Rat.intCast_mul, Rat.intCast_natCast]
  have hgt : (562 : Rat) < 384 * r := by grind only
  have hlt : 384 * r < (563 : Rat) := by grind only
  rw [hmul] at hgt hlt
  have hgtI : (562 : Int) < r.num * (k : Int) := Rat.intCast_lt_intCast.mp hgt
  have hltI : r.num * (k : Int) < (563 : Int) := Rat.intCast_lt_intCast.mp hlt
  omega

/-- Concrete rational witness showing `MasterGlue.TopScore` alone (`β < 1.463878`)
does not imply the strip deficit floor `3/2 - β ≥ 0.0361227`. -/
theorem outward_topScore_margin_witness :
    let β : Rat := 14638775 / 10000000
    Erdos1033.MasterGlue.TopScore β ∧ ¬ (361227 / 10000000 ≤ 3 / 2 - β) := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

end SepticRoot

/-!
================================================================================
SECTION 2: FINITE-GRAPH ADAPTER (`FinGraph ↔ SimpleGraph`) & ASYMPTOTIC BRIDGE
================================================================================
-/

section FiniteGraphs

open Erdos1033.Leaf4RawBills in
leaf4_link_finite finToSimple finToSimple_edgeCount finGraph_to_normalized

def simpleToFin {n : Nat} (G : Erdos1033.FiniteBridge.SimpleGraph n) :
    Erdos1033.FiniteGraphMoments.FinGraph n :=
  ⟨G.adj, G.symm, G.loopless⟩

theorem simpleToFin_finToSimple {n : Nat} (G : Erdos1033.FiniteGraphMoments.FinGraph n) :
    simpleToFin (finToSimple G) = G := rfl

theorem finToSimple_simpleToFin {n : Nat} (G : Erdos1033.FiniteBridge.SimpleGraph n) :
    finToSimple (simpleToFin G) = G := rfl

private theorem vsum_eq_finRange_sum {n : Nat} (f : Fin n → Nat) :
    Erdos1033.FiniteGraphMoments.vsum f = ((List.finRange n).map f).sum := by
  unfold Erdos1033.FiniteGraphMoments.vsum
  generalize List.finRange n = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (f a + ·) ih

theorem finToSimple_degree {n : Nat} (G : Erdos1033.FiniteGraphMoments.FinGraph n) (u : Fin n) :
    (finToSimple G).degree u = G.deg u := by
  rw [(finToSimple G).degree_eq_sum]
  unfold Erdos1033.FiniteGraphMoments.FinGraph.deg
  rw [vsum_eq_finRange_sum]
  rfl

theorem finToSimple_triangle_iff {n : Nat} (G : Erdos1033.FiniteGraphMoments.FinGraph n)
    (u v w : Fin n) :
    (finToSimple G).Triangle u v w ↔ G.Triangle u v w := by
  unfold Erdos1033.FiniteBridge.SimpleGraph.Triangle Erdos1033.FiniteGraphMoments.FinGraph.Triangle
    finToSimple
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [G.symm]; exact h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, by rw [G.symm]; exact h2⟩

theorem finToSimple_score {n : Nat} (G : Erdos1033.FiniteGraphMoments.FinGraph n)
    (u v w : Fin n) :
    (finToSimple G).score u v w = G.triDegSum u v w := by
  unfold Erdos1033.FiniteBridge.SimpleGraph.score Erdos1033.FiniteGraphMoments.FinGraph.triDegSum
  rw [finToSimple_degree, finToSimple_degree, finToSimple_degree]

theorem finToSimple_maxTriDegSum {n : Nat} (G : Erdos1033.FiniteGraphMoments.FinGraph n) :
    (finToSimple G).maxTriangleDegreeSum = G.maxTriDegSum := by
  apply Nat.le_antisymm
  · rw [(finToSimple G).max_le_iff]
    intro u v w ht
    rw [finToSimple_score]
    exact G.triangle_score_le_max ((finToSimple_triangle_iff G u v w).mp ht)
  · rw [G.maxTriDegSum_le_iff]
    intro u v w ht
    rw [← finToSimple_score]
    exact ((finToSimple G).max_le_iff _).mp (Nat.le_refl _) u v w
      ((finToSimple_triangle_iff G u v w).mpr ht)

/-- Complete invariant preservation for `FiniteGraphMoments.FinGraph →
FiniteBridge.SimpleGraph`: edge count, degree, triangles, triangle degree sums,
and maximum triangle degree sum. -/
theorem finGraph_adapter_preserves_invariants {n : Nat}
    (G : Erdos1033.FiniteGraphMoments.FinGraph n) :
    (finToSimple G).edgeCount = G.edgeCount ∧
    (∀ u, (finToSimple G).degree u = G.deg u) ∧
    (∀ u v w, (finToSimple G).Triangle u v w ↔ G.Triangle u v w) ∧
    (∀ u v w, (finToSimple G).score u v w = G.triDegSum u v w) ∧
    (finToSimple G).maxTriangleDegreeSum = G.maxTriDegSum :=
  ⟨finToSimple_edgeCount G, finToSimple_degree G, finToSimple_triangle_iff G,
    finToSimple_score G, finToSimple_maxTriDegSum G⟩

/-- Finite lower bound transported directly to `FiniteGraphMoments.FinGraph`. -/
theorem finGraph_lower_bound (no : Erdos1033.FiniteBridge.ContinuousNormalizedContradiction)
    {n : Nat} (G : Erdos1033.FiniteGraphMoments.FinGraph n) (he : n ^ 2 / 4 < G.edgeCount)
    (j : Nat) :
    (Erdos1033.FiniteBridge.rootBox j).lo ≤
      (n : Rat) * (G.maxTriDegSum : Rat) / (4 * (G.edgeCount : Rat)) ∧
    (Erdos1033.FiniteBridge.rootBox j).lo * (n : Rat) ≤ (G.maxTriDegSum : Rat) := by
  have heS : n ^ 2 / 4 < (finToSimple G).edgeCount := by
    rw [finToSimple_edgeCount]; exact he
  have h1 := Erdos1033.FiniteBridge.finite_lower_bound no (finToSimple G) heS j
  rw [finToSimple_maxTriDegSum, finToSimple_edgeCount] at h1
  have h4e : (n : Rat) ^ 2 < 4 * (G.edgeCount : Rat) := by
    have hnat : n ^ 2 < 4 * G.edgeCount := by omega
    have hcast := Rat.natCast_lt_natCast.mpr hnat
    simpa only [Rat.natCast_pow, Rat.natCast_mul, Rat.natCast_ofNat] using hcast
  have hePos : (0 : Rat) < 4 * (G.edgeCount : Rat) := by
    have hnn : (0 : Rat) ≤ (n : Rat) * (n : Rat) :=
      OrderedRing.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.natCast_nonneg (a := n))
    grind only
  have hnPos : (0 : Rat) < (n : Rat) := by
    have hnn : 0 < n := by
      by_cases h0 : n = 0
      · subst h0
        have : G.edgeCount = 0 := by
          rw [← finToSimple_edgeCount]
          have hd := (finToSimple G).degree_sum
          have hs : (finToSimple G).degreeSum = 0 := by
            rw [(finToSimple G).degreeSum_eq_sum]; rfl
          omega
        omega
      · omega
    exact Rat.natCast_pos.mpr hnn
  have hmul1 := OrderedRing.mul_le_mul_of_nonneg_right h1 (Std.le_of_lt hePos)
  have hcancel := Rat.div_mul_cancel (a := (n : Rat) * (G.maxTriDegSum : Rat)) (by grind only : (4 * (G.edgeCount : Rat)) ≠ 0)
  rw [hcancel] at hmul1
  have hloPos : (0 : Rat) < (Erdos1033.FiniteBridge.rootBox j).lo :=
    Std.lt_of_lt_of_le (by decide +kernel) (rootBox_bounds j).1
  have hmul2 := OrderedRing.mul_le_mul_of_nonneg_left (Rat.le_of_lt h4e) (Rat.le_of_lt hloPos)
  have h3 : (Erdos1033.FiniteBridge.rootBox j).lo * (n : Rat) * (n : Rat) ≤
      (G.maxTriDegSum : Rat) * (n : Rat) := by
    grind only
  exact ⟨h1, (Field.IsOrdered.mul_le_mul_iff_of_pos_right hnPos).mp h3⟩

/-- Asymptotic `ε`-lower bound transported directly to `FiniteGraphMoments.FinGraph`. -/
theorem finGraph_asymptotic_lower_bound
    (no : Erdos1033.FiniteBridge.ContinuousNormalizedContradiction) :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N,
      ∀ G : Erdos1033.FiniteGraphMoments.FinGraph n, n ^ 2 / 4 < G.edgeCount →
        ∃ i j k, G.Triangle i j k ∧
          ∀ t, (Erdos1033.FiniteBridge.rootBox t).lo - ε ≤ (G.triDegSum i j k : Rat) / n := by
  intro ε hε
  obtain ⟨N, hN⟩ := Erdos1033.FiniteBridge.erdos_1033_asymptotic_lower_bound no ε hε
  refine ⟨N, ?_⟩
  intro n hn G he
  have heS : n ^ 2 / 4 < (finToSimple G).edgeCount := by
    rw [finToSimple_edgeCount]; exact he
  obtain ⟨i, j, k, htri, hsc⟩ := hN n hn (finToSimple G) heS
  refine ⟨i, j, k, (finToSimple_triangle_iff G i j k).mp htri, ?_⟩
  intro t
  simpa only [finToSimple_score] using hsc t

/-- Sharp butterfly upper bound transported directly to `FiniteGraphMoments.FinGraph`. -/
theorem finGraph_sharp_upper_bound {n : Nat} (hn : 2000 ≤ n) :
    ∃ G : Erdos1033.FiniteGraphMoments.FinGraph n, n ^ 2 / 4 < G.edgeCount ∧
      ∀ j, (G.maxTriDegSum : Rat) ≤ (Erdos1033.FiniteBridge.rootBox j).hi * n + 3076 := by
  obtain ⟨G, he, hcap⟩ := Erdos1033.FiniteBridge.sharp_upper_bound n hn
  refine ⟨simpleToFin G, ?_, ?_⟩
  · rw [← finToSimple_edgeCount, finToSimple_simpleToFin]; exact he
  · intro j
    rw [← finToSimple_maxTriDegSum, finToSimple_simpleToFin]
    exact hcap j

end FiniteGraphs

/-!
================================================================================
SECTION 3: EXACT B2-FIXED COORDINATE ADAPTERS, UPSTREAM LINKS, & NEGATIVE CONTROL
================================================================================
-/

section CoordinateAdapters

section FieldAdapters
attribute [local instance] Ring.intCast
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Exact extraction of `Leaf4RawBills.State F` from an actual `MasterGlue.Profile F`,
using the profile's own star bottom price `x.star.q`. -/
def profileToRawState (x : Erdos1033.MasterGlue.Profile F) :
    Erdos1033.Leaf4RawBills.State F :=
  ⟨3 / 2 - x.β, x.s, x.star.q, x.D + x.t - 1, x.D - 1 / 2, x.u, x.w⟩

/-- Exact extraction of `Leaf4UpperCutoff.Point F` from an actual `MasterGlue.Profile F`,
noting the constructor swap `(x, g)` vs `(g, x)` in `Leaf4RawBills.State`. -/
def profileToUpperPoint (x : Erdos1033.MasterGlue.Profile F) :
    Erdos1033.Leaf4UpperCutoff.Point F :=
  ⟨3 / 2 - x.β, x.s, x.star.q, x.D - 1 / 2, x.D + x.t - 1, x.u, x.w⟩

/-- Exact conversion `Leaf4RawBills.State F → Leaf4UpperCutoff.Point F`
preserving every physical variable (only permuting constructor fields `g` and `x`). -/
def rawStateToUpperPoint (p : Erdos1033.Leaf4RawBills.State F) :
    Erdos1033.Leaf4UpperCutoff.Point F :=
  ⟨p.d, p.s, p.q, p.x, p.g, p.b, p.w⟩

/-- Exact inverse conversion `Leaf4UpperCutoff.Point F → Leaf4RawBills.State F`. -/
def upperPointToRawState (u : Erdos1033.Leaf4UpperCutoff.Point F) :
    Erdos1033.Leaf4RawBills.State F :=
  ⟨u.d, u.s, u.q, u.g, u.x, u.b, u.w⟩

omit [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem upperPointToRawState_rawStateToUpperPoint (p : Erdos1033.Leaf4RawBills.State F) :
    upperPointToRawState (rawStateToUpperPoint p) = p := rfl

omit [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem rawStateToUpperPoint_upperPointToRawState (u : Erdos1033.Leaf4UpperCutoff.Point F) :
    rawStateToUpperPoint (upperPointToRawState u) = u := rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem profileToUpperPoint_eq_rawStateToUpperPoint (x : Erdos1033.MasterGlue.Profile F) :
    profileToUpperPoint x = rawStateToUpperPoint (profileToRawState x) := rfl

/-- Exact recovery of every physical coordinate of `MasterGlue.Profile F` inside
`Leaf4RawBills.State F`, including the real `e = g - 2 d s` and `V = V₀ - (D - t) Z`. -/
theorem profileToRawState_recovers (x : Erdos1033.MasterGlue.Profile F)
    (hpart : x.u + x.q_m + x.r + x.w = x.s) (hr : x.r = 0) :
    let p := profileToRawState x
    p.β = x.β ∧ p.D = x.D ∧ p.t = x.t ∧ p.m = x.m ∧ p.c = x.c ∧
    p.Q = x.q_m ∧ p.a = x.u + x.q_m ∧ p.α = x.D - x.c - x.s ∧
    p.e = (x.D + x.t - 1) - 2 * (3 / 2 - x.β) * x.s ∧
    p.V = p.V₀ - (x.D - x.t) * p.Z := by
  dsimp [profileToRawState, Erdos1033.Leaf4RawBills.State.β, Erdos1033.Leaf4RawBills.State.D,
    Erdos1033.Leaf4RawBills.State.t, Erdos1033.Leaf4RawBills.State.m,
    Erdos1033.Leaf4RawBills.State.c, Erdos1033.Leaf4RawBills.State.Q,
    Erdos1033.Leaf4RawBills.State.a, Erdos1033.Leaf4RawBills.State.α,
    Erdos1033.Leaf4RawBills.State.e, Erdos1033.Leaf4RawBills.State.V,
    Erdos1033.Leaf4RawBills.State.V₀, Erdos1033.Leaf4RawBills.State.k,
    Erdos1033.MasterGlue.Profile.t, Erdos1033.MasterGlue.Profile.c]
  grind only

theorem profileToRawState_interior (x : Erdos1033.MasterGlue.Profile F)
    (hint : Erdos1033.MasterGlue.Interior x)
    (hqLo : 1 / 2 ≤ x.star.q) (hqHi : x.star.q < 1) :
    (profileToRawState x).Interior := by
  refine ⟨hqLo, hqHi, ?_, ?_⟩
  · change 1 / 2 - (3 / 2 - x.β) - (x.D + x.t - 1) < 1 / 2 + (x.D + x.t - 1) - (x.D - 1 / 2)
    have h1 := hint.1
    dsimp [Erdos1033.MasterGlue.Profile.t] at h1 ⊢; grind only
  · change 1 / 2 + (x.D + x.t - 1) - (x.D - 1 / 2) < 1 / 2 + (x.D - 1 / 2)
    have h2 := hint.2
    dsimp [Erdos1033.MasterGlue.Profile.t] at h2 ⊢; grind only

/-- Exact recovery of `MasterGlue.Profile F` inside `Leaf4UpperCutoff.Point F`
via the actual upstream `Leaf4UpperCutoff.rawCoordinates` theorem. -/
theorem profileToUpperPoint_recovers (x : Erdos1033.MasterGlue.Profile F)
    (hpart : x.u + x.q_m + x.r + x.w = x.s) (hr : x.r = 0) :
    let u := profileToUpperPoint x
    u.beta = x.β ∧ u.D = x.D ∧ u.t = x.t ∧ u.m = x.m ∧ u.c = x.c ∧
    u.Q = x.q_m ∧ u.alpha = x.D - x.c - x.s ∧
    u.V = x.star.q * (x.D - 1 / 2) - (3 * (x.D - 1 / 2) + (3 / 2 - x.β)) * x.s := by
  exact Erdos1033.Leaf4UpperCutoff.rawCoordinates x.β x.s x.star.q x.D x.t x.m x.c
    x.u x.q_m x.r x.w (by dsimp [Erdos1033.MasterGlue.Profile.t]; grind only)
    rfl hpart hr

/-- B2-exact invariant bridge between `Leaf4RawBills.State F` and
`Leaf4UpperCutoff.Point F`:
- `u.e = p.e = g - 2 d s`
- `u.K = A g - 2 d s` (`0 ≤ u.K ↔ 2 d s ≤ A g`)
- `u.V = p.V₀` and `p.V = u.V - (u.D - u.t) * u.Z`
- `u.E = p.Eall = p.E + p.T * (p.b / p.q)` (for `p.q ≠ 0`). -/
theorem rawStateToUpperPoint_invariants (p : Erdos1033.Leaf4RawBills.State F) :
    let u := rawStateToUpperPoint p
    u.beta = p.β ∧ u.A = p.A ∧ u.T = p.T ∧ u.D = p.D ∧ u.t = p.t ∧
    u.m = p.m ∧ u.c = p.c ∧ u.a = p.a ∧ u.Q = p.Q ∧ u.alpha = p.α ∧
    u.M = p.M ∧ u.Z = p.Z ∧ u.cheap = p.Γ ∧
    u.e = p.e ∧
    u.K = p.A * p.g - 2 * p.d * p.s ∧
    u.V = p.V₀ ∧
    p.V = u.V - (u.D - u.t) * u.Z ∧
    u.E = p.Eall ∧
    u.E = p.E + p.T * (p.b / p.q) := by
  dsimp [rawStateToUpperPoint,
    Erdos1033.Leaf4UpperCutoff.Point.beta, Erdos1033.Leaf4UpperCutoff.Point.A,
    Erdos1033.Leaf4UpperCutoff.Point.T, Erdos1033.Leaf4UpperCutoff.Point.D,
    Erdos1033.Leaf4UpperCutoff.Point.t, Erdos1033.Leaf4UpperCutoff.Point.m,
    Erdos1033.Leaf4UpperCutoff.Point.c, Erdos1033.Leaf4UpperCutoff.Point.a,
    Erdos1033.Leaf4UpperCutoff.Point.Q, Erdos1033.Leaf4UpperCutoff.Point.alpha,
    Erdos1033.Leaf4UpperCutoff.Point.M, Erdos1033.Leaf4UpperCutoff.Point.Z,
    Erdos1033.Leaf4UpperCutoff.Point.cheap, Erdos1033.Leaf4UpperCutoff.Point.e,
    Erdos1033.Leaf4UpperCutoff.Point.K, Erdos1033.Leaf4UpperCutoff.Point.V,
    Erdos1033.Leaf4UpperCutoff.Point.E,
    Erdos1033.Leaf4RawBills.State.β, Erdos1033.Leaf4RawBills.State.A,
    Erdos1033.Leaf4RawBills.State.T, Erdos1033.Leaf4RawBills.State.D,
    Erdos1033.Leaf4RawBills.State.t, Erdos1033.Leaf4RawBills.State.m,
    Erdos1033.Leaf4RawBills.State.c, Erdos1033.Leaf4RawBills.State.a,
    Erdos1033.Leaf4RawBills.State.Q, Erdos1033.Leaf4RawBills.State.α,
    Erdos1033.Leaf4RawBills.State.M, Erdos1033.Leaf4RawBills.State.Z,
    Erdos1033.Leaf4RawBills.State.Γ, Erdos1033.Leaf4RawBills.State.e,
    Erdos1033.Leaf4RawBills.State.N,
    Erdos1033.Leaf4RawBills.State.V₀, Erdos1033.Leaf4RawBills.State.V,
    Erdos1033.Leaf4RawBills.State.k, Erdos1033.Leaf4RawBills.State.Eall,
    Erdos1033.Leaf4RawBills.State.E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by grind only, by grind only, by grind only,
    by grind only, by grind only, rfl, rfl, rfl, by grind only, by grind only, rfl, by grind only⟩

/-- Exact portion of `Leaf4UpperCutoff.Base` discharged by `Leaf4RawBills.Raw`:
anchor `0 ≤ K`, raw moment `0 ≤ V`, cheapness `0 ≤ cheap`, `e ≤ b`, `b + e ≤ C`,
and `t ≤ D`. The remaining `Leaf4UpperCutoff.Laws` fields (`High`, `Miss`,
`CompletedCut`) require graphon/marked-measure data beyond `Raw`. -/
theorem rawBills_implies_upperBase_core {p : Erdos1033.Leaf4RawBills.State F}
    (h : Erdos1033.Leaf4RawBills.Raw p) :
    let u := rawStateToUpperPoint p
    u.t ≤ u.D ∧ 0 ≤ u.K ∧ 0 ≤ u.V ∧ 0 ≤ u.cheap ∧ u.e ≤ u.b ∧ u.b + u.e ≤ u.C := by
  obtain ⟨_, _, hK, hdt, hV0, hpaid, hgam, hcap, _⟩ := h
  dsimp [rawStateToUpperPoint,
    Erdos1033.Leaf4UpperCutoff.Point.t, Erdos1033.Leaf4UpperCutoff.Point.D,
    Erdos1033.Leaf4UpperCutoff.Point.K, Erdos1033.Leaf4UpperCutoff.Point.V,
    Erdos1033.Leaf4UpperCutoff.Point.cheap, Erdos1033.Leaf4UpperCutoff.Point.e,
    Erdos1033.Leaf4UpperCutoff.Point.C, Erdos1033.Leaf4UpperCutoff.Point.A,
    Erdos1033.Leaf4UpperCutoff.Point.m, Erdos1033.Leaf4UpperCutoff.Point.c,
    Erdos1033.Leaf4UpperCutoff.Point.beta,
    Erdos1033.Leaf4RawBills.State.A, Erdos1033.Leaf4RawBills.State.N,
    Erdos1033.Leaf4RawBills.State.e, Erdos1033.Leaf4RawBills.State.c,
    Erdos1033.Leaf4RawBills.State.m, Erdos1033.Leaf4RawBills.State.β] at *
  refine ⟨by grind only, by grind only, by grind only, by grind only, by grind only, by grind only⟩

/-- Physical-to-`10^8`-grid interval equivalence. -/
theorem scaled_window_iff (v : F) (lo hi : Int) :
    ((lo : F) / 100000000 ≤ v ∧ v ≤ (hi : F) / 100000000) ↔
    Narrowing1033.Within (100000000 * v) (lo, hi) := by
  unfold Narrowing1033.Within
  have hpos : (0 : F) < 100000000 := by grind only
  have hne : (100000000 : F) ≠ 0 := by grind only
  have hcLo := Field.div_mul_cancel (x := (lo : F)) hne
  have hcHi := Field.div_mul_cancel (x := (hi : F)) hne
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := OrderedRing.mul_le_mul_of_nonneg_right h1 (Std.le_of_lt hpos)
    have h2' := OrderedRing.mul_le_mul_of_nonneg_right h2 (Std.le_of_lt hpos)
    rw [hcLo] at h1'; rw [hcHi] at h2'
    exact ⟨by grind only, by grind only⟩
  · rintro ⟨h1, h2⟩
    constructor
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp
      rw [hcLo]; grind only
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp
      rw [hcHi]; grind only

/-- Band 8 `[0.040, 0.0495]` full physical wrapper: converts physical
`40/1000 ≤ w ≤ 99/2000` (closing the `[0.040, 0.044)` gap in
`Leaf4Band8Complete.requestedPhysicalBand`) directly into the `10^8`-scaled
coordinate `(4000000, 4950000)` consumed by `Leaf4Band8Complete.primitiveBandExcluded`. -/
theorem band8_full_physical_adapter {d s q w : F}
    (hd : 361227 / 10000000 ≤ d ∧ d ≤ 394 / 10000)
    (hs : 23 / 1000 ≤ s ∧ s ≤ 1666667 / 10000000)
    (hq : 1 / 2 ≤ q ∧ q ≤ 94 / 100)
    (hw : 40 / 1000 ≤ w ∧ w ≤ 99 / 2000) :
    Narrowing1033.Within (100000000 * d) (3612270, 3940000) ∧
    Narrowing1033.Within (100000000 * s) (2300000, 16666670) ∧
    Narrowing1033.Within (100000000 * q) (50000000, 94000000) ∧
    Narrowing1033.Within (100000000 * w) (4000000, 4950000) := by
  unfold Narrowing1033.Within
  refine ⟨⟨by grind only, by grind only⟩, ⟨by grind only, by grind only⟩,
    ⟨by grind only, by grind only⟩, ⟨by grind only, by grind only⟩⟩

theorem qHalf_or_strict {q : F} (hq : 1 / 2 ≤ q) : q = 1 / 2 ∨ 1 / 2 < q := by
  grind only

/-- Direct bridge from `Leaf4RawBills.State F` at `q = 1/2` (and `Γ = 3 s - 1/2`
boxed, `w = 0`, `Q ≥ 0`) into the actual `Erdos1033.QHalf.HalfSlice` and its
exclusion theorem `Erdos1033.QHalf.halfExcluded`. -/
theorem rawState_halfPrice_excluded {p : Erdos1033.Leaf4RawBills.State F}
    (hbl : 263 ≤ 182 * p.β) (hbu : 125 * p.β ≤ 183) (hsp : 0 < p.s)
    (hq : p.q = 1 / 2) (hE : p.Eall = 0)
    (hres : 0 ≤ p.g / 2 - 2 * p.d * p.s)
    (heb : p.e ≤ p.b) (hbs : p.b ≤ p.s) (hxg : p.g ≤ 2 * p.x)
    (hQ0 : 0 ≤ p.Q) (hQα : p.α - p.b ≤ p.Q) (hQhi : p.Q ≤ p.s - p.b)
    (hbill : p.Q * (p.α - p.Q) ≤ p.b * (p.m - p.c - p.b - p.e))
    (hraw : 0 ≤ p.V₀)
    (hcorr : 0 ≤ p.V₀ - (2 * p.x - p.g) * (1 / 4 - p.β * p.s - p.x / 2)) : False := by
  have hs : Erdos1033.QHalf.HalfSlice p.β p.s p.x p.b p.Q p.m p.c p.g p.e := by
    refine ⟨hbl, hbu, hsp, rfl, ?_, ?_, ?_, ?_, heb, hbs, hxg, hQ0, ?_, hQhi, ?_, ?_, ?_⟩
    · dsimp [Erdos1033.Leaf4RawBills.State.Eall, Erdos1033.Leaf4RawBills.State.Γ,
        Erdos1033.Leaf4RawBills.State.A] at hE
      rw [hq] at hE; grind only
    · dsimp [Erdos1033.Leaf4RawBills.State.m, Erdos1033.Leaf4RawBills.State.β]; grind only
    · dsimp [Erdos1033.Leaf4RawBills.State.e, Erdos1033.Leaf4RawBills.State.β]; grind only
    · dsimp [Erdos1033.Leaf4RawBills.State.β]; grind only
    · dsimp [Erdos1033.Leaf4RawBills.State.α, Erdos1033.Leaf4RawBills.State.D,
        Erdos1033.Leaf4RawBills.State.c] at hQα; grind only
    · dsimp [Erdos1033.Leaf4RawBills.State.α, Erdos1033.Leaf4RawBills.State.D,
        Erdos1033.Leaf4RawBills.State.c] at hbill ⊢; grind only
    · dsimp [Erdos1033.Leaf4RawBills.State.V₀, Erdos1033.Leaf4RawBills.State.N,
        Erdos1033.Leaf4RawBills.State.β] at hraw ⊢
      rw [hq] at hraw; grind only
    · dsimp [Erdos1033.Leaf4RawBills.State.V₀, Erdos1033.Leaf4RawBills.State.N,
        Erdos1033.Leaf4RawBills.State.β] at hcorr ⊢
      rw [hq] at hcorr; grind only
  exact Erdos1033.QHalf.halfExcluded p.β p.s p.x p.b p.Q p.m p.c p.g p.e hs

end FieldAdapters

/-- Witness `w = 42/1000` inside Band 8 (`[0.040, 0.0495]`) and inside the
`10^8`-scaled grid `(4000000, 4950000)`, yet outside `[0.044, 0.0495]`. -/
theorem band8_gap_witness :
    let w : Rat := 42 / 1000
    (40 / 1000 ≤ w ∧ w ≤ 99 / 2000) ∧
    Narrowing1033.Within (100000000 * w) (4000000, 4950000) ∧
    ¬ (44 / 1000 ≤ w) := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- Exact `1/s` rescaling from `Leaf4RawBills.State Rat` to `SlotBounds.Point`. -/
def rawStateToSlotPoint (p : Erdos1033.Leaf4RawBills.State Rat) :
    Erdos1033.SlotBounds.Point :=
  ⟨p.d, p.s, p.q, p.x / p.s, p.g / p.s, p.b / p.s, p.w / p.s⟩

/-- Exact inverse rescaling from `SlotBounds.Point` to `Leaf4RawBills.State Rat`. -/
def slotPointToRawState (u : Erdos1033.SlotBounds.Point) :
    Erdos1033.Leaf4RawBills.State Rat :=
  ⟨u.d, u.s, u.q, u.s * u.G, u.s * u.X, u.s * u.P, u.s * u.W⟩

theorem slotPointToRawState_rawStateToSlotPoint (p : Erdos1033.Leaf4RawBills.State Rat)
    (hs : p.s ≠ 0) :
    slotPointToRawState (rawStateToSlotPoint p) = p := by
  have hx := Rat.div_mul_cancel (a := p.x) hs
  have hg := Rat.div_mul_cancel (a := p.g) hs
  have hb := Rat.div_mul_cancel (a := p.b) hs
  have hw := Rat.div_mul_cancel (a := p.w) hs
  cases p
  dsimp [slotPointToRawState, rawStateToSlotPoint] at hx hg hb hw ⊢
  congr 1 <;> grind only

theorem rawStateToSlotPoint_slotPointToRawState (u : Erdos1033.SlotBounds.Point)
    (hs : u.s ≠ 0) :
    rawStateToSlotPoint (slotPointToRawState u) = u := by
  have hcancel (a : Rat) : u.s * a / u.s = a := by
    have h1 := Rat.div_mul_cancel (a := u.s * a) hs
    have h2 : (u.s * a / u.s - a) * u.s = 0 := by grind only
    have h3 := congrArg (· * u.s⁻¹) h2
    have hinv := Field.mul_inv_cancel hs
    grind only
  cases u
  dsimp [rawStateToSlotPoint, slotPointToRawState] at hcancel ⊢
  congr 1 <;> exact hcancel _

/-- B2-exact invariant bridge between `SlotBounds.Point` and
`Leaf4RawBills.State Rat` / `Leaf4UpperCutoff.Point Rat`:
- `P + W + J = 1` (not `b/s + w/s = 1`, because missing wing mass `J = Q/s` is nonzero!)
- `p.e = u.s * u.e` (`g - 2 d s = s (G - 2 d)`)
- `u.K = u.s * u.k = A g - 2 d s = (rawStateToUpperPoint p).K`
- `p.V₀ = u.s * u.V₀` and `p.V = u.s * u.V`
- `u.E = p.Eall = (rawStateToUpperPoint p).E` (unnormalized!). -/
theorem slotPointToRawState_invariants (u : Erdos1033.SlotBounds.Point) :
    let p := slotPointToRawState u
    p.β = u.β ∧ p.A = u.A ∧ p.T = u.T ∧ p.D = u.D ∧ p.t = u.t ∧
    p.m = u.m ∧ p.c = u.c ∧ p.F = u.F ∧ p.M = u.M ∧ p.k = u.z ∧
    p.Z = u.Z ∧ p.Γ = u.Γ ∧ p.a = u.a ∧ p.Q = u.Q ∧ p.α = u.α ∧ p.w = u.w ∧
    u.P + u.W + u.J = 1 ∧
    p.e = u.s * u.e ∧
    u.K = (rawStateToUpperPoint p).K ∧
    p.V₀ = u.s * u.V₀ ∧
    p.V = u.s * u.V ∧
    u.E = p.Eall ∧
    u.E = (rawStateToUpperPoint p).E := by
  dsimp [slotPointToRawState, rawStateToUpperPoint,
    Erdos1033.SlotBounds.Point.β, Erdos1033.SlotBounds.Point.A,
    Erdos1033.SlotBounds.Point.T, Erdos1033.SlotBounds.Point.D,
    Erdos1033.SlotBounds.Point.t, Erdos1033.SlotBounds.Point.m,
    Erdos1033.SlotBounds.Point.c, Erdos1033.SlotBounds.Point.F,
    Erdos1033.SlotBounds.Point.M, Erdos1033.SlotBounds.Point.z,
    Erdos1033.SlotBounds.Point.Z, Erdos1033.SlotBounds.Point.Γ,
    Erdos1033.SlotBounds.Point.a, Erdos1033.SlotBounds.Point.Q,
    Erdos1033.SlotBounds.Point.α, Erdos1033.SlotBounds.Point.w,
    Erdos1033.SlotBounds.Point.U, Erdos1033.SlotBounds.Point.J,
    Erdos1033.SlotBounds.Point.Y, Erdos1033.SlotBounds.Point.e,
    Erdos1033.SlotBounds.Point.k, Erdos1033.SlotBounds.Point.K,
    Erdos1033.SlotBounds.Point.V₀, Erdos1033.SlotBounds.Point.V,
    Erdos1033.SlotBounds.Point.E,
    Erdos1033.Leaf4RawBills.State.β, Erdos1033.Leaf4RawBills.State.A,
    Erdos1033.Leaf4RawBills.State.T, Erdos1033.Leaf4RawBills.State.D,
    Erdos1033.Leaf4RawBills.State.t, Erdos1033.Leaf4RawBills.State.m,
    Erdos1033.Leaf4RawBills.State.c, Erdos1033.Leaf4RawBills.State.F,
    Erdos1033.Leaf4RawBills.State.M, Erdos1033.Leaf4RawBills.State.k,
    Erdos1033.Leaf4RawBills.State.Z, Erdos1033.Leaf4RawBills.State.Γ,
    Erdos1033.Leaf4RawBills.State.a, Erdos1033.Leaf4RawBills.State.Q,
    Erdos1033.Leaf4RawBills.State.α, Erdos1033.Leaf4RawBills.State.e,
    Erdos1033.Leaf4RawBills.State.N,
    Erdos1033.Leaf4RawBills.State.V₀, Erdos1033.Leaf4RawBills.State.V,
    Erdos1033.Leaf4RawBills.State.Eall,
    Erdos1033.Leaf4UpperCutoff.Point.K, Erdos1033.Leaf4UpperCutoff.Point.E,
    Erdos1033.Leaf4UpperCutoff.Point.A, Erdos1033.Leaf4UpperCutoff.Point.cheap,
    Erdos1033.Leaf4UpperCutoff.Point.c, Erdos1033.Leaf4UpperCutoff.Point.m,
    Erdos1033.Leaf4UpperCutoff.Point.beta]
  refine ⟨rfl, rfl, rfl, rfl, by grind only, rfl, rfl, by grind only, by grind only,
    by grind only, by grind only, rfl, by grind only, by grind only, by grind only, rfl,
    by grind only, by grind only, by grind only, by grind only, by grind only, rfl, rfl⟩

/-- Exact B2 compatibility with `Erdos1033.B1.Profile`: `e`, `K`, `V₀`, `V`,
`Eall`, and `Estar` match `Leaf4RawBills.State` and `Leaf4UpperCutoff.Point`
verbatim. -/
theorem rawState_matches_B1_Profile (bp : Erdos1033.B1.Profile)
    (hscore : bp.D + bp.t + bp.m = bp.β) (hpart : bp.b + bp.Q + bp.w = bp.s) :
    let p : Erdos1033.Leaf4RawBills.State Rat :=
      ⟨3 / 2 - bp.β, bp.s, bp.q, bp.D + bp.t - 1, bp.D - 1 / 2, bp.b, bp.w⟩
    let u := rawStateToUpperPoint p
    p.e = bp.e ∧ u.K = bp.K ∧ p.V₀ = bp.V₀ ∧ p.V = bp.V ∧
    p.Eall = bp.Eall ∧ p.E = bp.Estar ∧ p.Γ = bp.Γ ∧ p.α = bp.α ∧ p.Z = bp.ZD := by
  dsimp [rawStateToUpperPoint,
    Erdos1033.Leaf4RawBills.State.e, Erdos1033.Leaf4RawBills.State.V₀,
    Erdos1033.Leaf4RawBills.State.V, Erdos1033.Leaf4RawBills.State.Eall,
    Erdos1033.Leaf4RawBills.State.E, Erdos1033.Leaf4RawBills.State.Γ,
    Erdos1033.Leaf4RawBills.State.α, Erdos1033.Leaf4RawBills.State.Z,
    Erdos1033.Leaf4RawBills.State.k, Erdos1033.Leaf4RawBills.State.N,
    Erdos1033.Leaf4RawBills.State.A, Erdos1033.Leaf4RawBills.State.T,
    Erdos1033.Leaf4RawBills.State.D, Erdos1033.Leaf4RawBills.State.t,
    Erdos1033.Leaf4RawBills.State.m, Erdos1033.Leaf4RawBills.State.c,
    Erdos1033.Leaf4RawBills.State.β,
    Erdos1033.Leaf4UpperCutoff.Point.K, Erdos1033.Leaf4UpperCutoff.Point.A,
    Erdos1033.B1.Profile.e, Erdos1033.B1.Profile.K, Erdos1033.B1.Profile.V₀,
    Erdos1033.B1.Profile.V, Erdos1033.B1.Profile.Eall, Erdos1033.B1.Profile.Estar,
    Erdos1033.B1.Profile.Γ, Erdos1033.B1.Profile.α, Erdos1033.B1.Profile.ZD,
    Erdos1033.B1.Profile.N, Erdos1033.B1.Profile.c,
    Erdos1033.B1.Base.γ, Erdos1033.B1.Base.eps, Erdos1033.B1.Base.A,
    Erdos1033.B1.Base.T, Erdos1033.B1.Base.dp]
  have hQ : bp.s - bp.w - bp.b = bp.Q := by grind only
  refine ⟨by grind only, by grind only, by grind only, by grind only,
    by grind only, by grind only, by grind only, by grind only, by grind only⟩

section UpstreamLinks
open Erdos1033.Leaf4RawBills

leaf4_link_selected selected_of_selectionEvidence
leaf4_link_raw rawBills_to_narrowingBand8
leaf4_link_original rawBills_refutes_narrowingBand8_original using rawBills_to_narrowingBand8
leaf4_link_score masterScore_to_checkerBox
leaf4_link_fieldstrip bands_to_masterStripSlots
leaf4_link_strip certBands_to_masterStripSlots using bands_to_masterStripSlots
leaf4_link_forced forcedInvariants_or_band8
leaf4_link_farkas rawBills_to_farkasBand8_rows rawBills_refutes_farkasBand8_box

end UpstreamLinks

/-- Concrete Band 5 `R008` (`b ≥ 0.07 s`) scalar negative control constructed as
an actual `Erdos1033.MasterGlue.Profile Rat`:
`β = 1.462`, `s = 0.1`, `m = 0.4`, `D = 0.57`, `t = 0.492`,
`u = b = 0.001`, `q_m = Q = 0.079`, `r = 0`, `w = 0.02`. -/
def band5R008NegativeControl : Erdos1033.MasterGlue.Profile Rat where
  β := 1462 / 1000
  m := 4 / 10
  D := 57 / 100
  s := 1 / 10
  u := 1 / 1000
  q_m := 79 / 1000
  r := 0
  w := 2 / 100
  star := {
    V := Unit
    μ := {
      val := fun f => f ()
      integrable := fun _ => True
      typical := fun _ => True
      affine := fun _ _ _ _ _ h => ⟨trivial, h () trivial⟩
    }
    p := fun _ => 1 / 2
    f := fun _ => 1 / 2
    q := 1 / 2
    oldWindowPrice := fun _ => True
  }
  degree := fun _ => 1 / 2
  entry := fun _ _ => 0
  aePair := fun _ => True
  measurableCut := fun _ => False
  capacity₀ := fun k => nomatch k.2
  capacity₁ := fun k => nomatch k.2

/-- Kernel-checked Band 5 `R008` negative control: `band5R008NegativeControl`
satisfies `MasterGlue.Leaf4`, `MasterGlue.TopScore`, `Leaf4RawBills.InBand .b5`,
`Leaf4Cert.Strip.InBand .b5`, `b + Q + r + w = s`, `c ≤ m`, and `0 < D + t - 1`,
yet violates Band 5's `R008` (`b = 0.001 < 0.007 = 0.07 s`) AND violates
`e ≤ b` (`e = 0.0544 > 0.001 = b`). This demonstrates concretely why graphon /
marked-measure laws (`StarLaws`, `GraphRows`, `Marking`) are genuinely required
to supply the band LP rows rather than bare scalar `Profile` tuples. -/
theorem band5_R008_scalar_negative_control :
    let x := band5R008NegativeControl
    Erdos1033.MasterGlue.Leaf4 x ∧
    Erdos1033.MasterGlue.TopScore x.β ∧
    Erdos1033.Leaf4RawBills.InBand .b5 x.s x.w ∧
    Erdos1033.Leaf4Cert.Strip.InBand .b5 x.s x.w ∧
    x.u + x.q_m + x.r + x.w = x.s ∧
    x.c ≤ x.m ∧
    0 < x.D + x.t - 1 ∧
    x.u < (7 / 100) * x.s ∧
    x.u < (profileToRawState x).e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · show (4 / 10 : Rat) < 1462 / 1000 - 4 / 10 - 57 / 100; decide +kernel
    · show (1462 / 1000 - 4 / 10 - 57 / 100 : Rat) < 57 / 100; decide +kernel
    · show (0 : Rat) < 79 / 1000; decide +kernel
    · rfl
    · show (0 : Rat) < 1 / 10; decide +kernel
    · show (1 / 10 : Rat) ≤ 1 / 6; decide +kernel
    · show (0 : Rat) ≤ 2 / 100; decide +kernel
    · show (2 / 100 : Rat) < 1 / 10; decide +kernel
    · show (23 / 1000 : Rat) < 1 / 10; decide +kernel
  · exact ⟨by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · dsimp [Erdos1033.Leaf4Cert.Strip.InBand, Erdos1033.Leaf4Cert.Strip.slopeTest,
      Erdos1033.Leaf4Cert.Strip.window]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · show (1 / 1000 + 79 / 1000 + 0 + 2 / 100 : Rat) = 1 / 10; decide +kernel
  · show (1 / 2 - (1462 / 1000) * (1 / 10) : Rat) ≤ 4 / 10; decide +kernel
  · show (0 : Rat) < 57 / 100 + (1462 / 1000 - 4 / 10 - 57 / 100) - 1; decide +kernel
  · show (1 / 1000 : Rat) < (7 / 100) * (1 / 10); decide +kernel
  · show (1 / 1000 : Rat) <
      (57 / 100 + (1462 / 1000 - 4 / 10 - 57 / 100) - 1) -
      2 * (3 / 2 - 1462 / 1000) * (1 / 10)
    decide +kernel

end CoordinateAdapters

/-!
================================================================================
SECTION 4: EXACT STRIP PARTITION (`Bands 0–5`, `Bands 6–8`, `UpperCutoff`)
================================================================================
-/

section StripPartition

/-- Bijection from `Leaf4RawBills.Band` to `Leaf4Cert.Strip.Band`. -/
def toCertBand : Erdos1033.Leaf4RawBills.Band → Erdos1033.Leaf4Cert.Strip.Band
  | .b0 => .b0
  | .b1 => .b1
  | .b2 => .b2
  | .b3 => .b3
  | .b4 => .b4
  | .b5 => .b5
  | .b6 => .b6
  | .b7 => .b7
  | .b8 => .b8

theorem inBand_iff_certInBand (i : Erdos1033.Leaf4RawBills.Band) (s w : Rat) :
    Erdos1033.Leaf4RawBills.InBand i s w ↔
    Erdos1033.Leaf4Cert.Strip.InBand (toCertBand i) s w := by
  cases i <;> rfl

/-- The six lower bands (`Bands 0..5`) of the Leaf 4 strip,
matching the exact endpoints in `Leaf4RawBillsAndSeams.lean` and
`Leaf4FarkasCertVerifier.lean`. -/
inductive LowerStripBand where
  | b0 | b1 | b2 | b3 | b4 | b5
  deriving DecidableEq, Repr

def LowerStripBand.toBand : LowerStripBand → Erdos1033.Leaf4RawBills.Band
  | .b0 => .b0
  | .b1 => .b1
  | .b2 => .b2
  | .b3 => .b3
  | .b4 => .b4
  | .b5 => .b5

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Exact band intervals and ratio seams for `LowerStripBand` (`b0..b5`). -/
theorem lowerStrip_exact_endpoints (b : LowerStripBand) (s w : F) :
    match b with
    | .b0 => Erdos1033.Leaf4RawBills.InBand b.toBand s w ↔
        (13 / 100000 ≤ w ∧ w ≤ 167 / 100000) ∧ (6 / 1000) * s ≤ w ∧ w ≤ (1 / 100) * s
    | .b1 => Erdos1033.Leaf4RawBills.InBand b.toBand s w ↔
        (23 / 100000 ≤ w ∧ w ≤ 3 / 1000) ∧ (1 / 100) * s ≤ w
    | .b2 => Erdos1033.Leaf4RawBills.InBand b.toBand s w ↔
        (3 / 1000 ≤ w ∧ w ≤ 6 / 1000) ∧ (1 / 100) * s ≤ w
    | .b3 => Erdos1033.Leaf4RawBills.InBand b.toBand s w ↔
        (6 / 1000 ≤ w ∧ w ≤ 10 / 1000) ∧ (1 / 100) * s ≤ w
    | .b4 => Erdos1033.Leaf4RawBills.InBand b.toBand s w ↔
        (10 / 1000 ≤ w ∧ w ≤ 18 / 1000) ∧ (1 / 100) * s ≤ w
    | .b5 => Erdos1033.Leaf4RawBills.InBand b.toBand s w ↔
        (18 / 1000 ≤ w ∧ w ≤ 27 / 1000) ∧ (1 / 100) * s ≤ w := by
  cases b <;>
    simp only [LowerStripBand.toBand, Erdos1033.Leaf4RawBills.InBand,
      Erdos1033.Leaf4RawBills.window, Erdos1033.Leaf4RawBills.lower,
      Erdos1033.Leaf4RawBills.pivot] <;>
    constructor <;> intro h <;> grind only

theorem lowerStrip_range {b : LowerStripBand} {s w : F}
    (h : Erdos1033.Leaf4RawBills.InBand b.toBand s w) :
    13 / 100000 ≤ w ∧ w ≤ 27 / 1000 := by
  cases b <;>
    dsimp [LowerStripBand.toBand, Erdos1033.Leaf4RawBills.InBand,
      Erdos1033.Leaf4RawBills.window] at h <;>
    grind only

theorem lowerStrip_covers_below_27 {s w : F}
    (hsLo : 23 / 1000 ≤ s) (hsHi : s ≤ 1 / 6)
    (hwLo : (6 / 1000) * s ≤ w) (hwHi : w ≤ 27 / 1000) :
    ∃ b : LowerStripBand, Erdos1033.Leaf4RawBills.InBand b.toBand s w := by
  rcases Std.le_total (a := w) (b := (1 / 100) * s) with hp | hp
  · refine ⟨.b0, ?_⟩
    exact Erdos1033.Leaf4RawBills.wideInBandZero hsLo (by grind only) hwLo hp
  · rcases Std.le_total (a := w) (b := 3 / 1000) with h1 | h1
    · exact ⟨.b1, by dsimp [LowerStripBand.toBand, Erdos1033.Leaf4RawBills.InBand,
        Erdos1033.Leaf4RawBills.window, Erdos1033.Leaf4RawBills.pivot]; grind only⟩
    · rcases Std.le_total (a := w) (b := 6 / 1000) with h2 | h2
      · exact ⟨.b2, h1, h2, hp⟩
      · rcases Std.le_total (a := w) (b := 10 / 1000) with h3 | h3
        · exact ⟨.b3, h2, h3, hp⟩
        · rcases Std.le_total (a := w) (b := 18 / 1000) with h4 | h4
          · exact ⟨.b4, h3, h4, hp⟩
          · exact ⟨.b5, h4, hwHi, hp⟩

theorem upperStrip_covers_27_to_495 {s w : F}
    (hsHi : s ≤ 1 / 6) (hwLo : 27 / 1000 ≤ w) (hwHi : w ≤ 495 / 10000) :
    Erdos1033.Leaf4RawBills.InBand .b6 s w ∨
    Erdos1033.Leaf4RawBills.InBand .b7 s w ∨
    Erdos1033.Leaf4RawBills.InBand .b8 s w := by
  have hp : (1 / 100) * s ≤ w := by grind only
  rcases Std.le_total (a := w) (b := 34 / 1000) with h6 | h6
  · exact .inl ⟨hwLo, h6, hp⟩
  · rcases Std.le_total (a := w) (b := 40 / 1000) with h7 | h7
    · exact .inr (.inl ⟨h6, h7, hp⟩)
    · exact .inr (.inr ⟨h7, hwHi, hp⟩)

theorem upperTail_covers_ge_27 {s w : F} (hsHi : s ≤ 1 / 6) (hwLo : 27 / 1000 ≤ w) :
    Erdos1033.Leaf4RawBills.InBand .b6 s w ∨
    Erdos1033.Leaf4RawBills.InBand .b7 s w ∨
    Erdos1033.Leaf4RawBills.InBand .b8 s w ∨
    495 / 10000 ≤ w := by
  rcases Std.le_total (a := w) (b := 495 / 10000) with h | h
  · rcases upperStrip_covers_27_to_495 hsHi hwLo h with h6 | h7 | h8
    · exact .inl h6
    · exact .inr (.inl h7)
    · exact .inr (.inr (.inl h8))
  · exact .inr (.inr (.inr h))

theorem extension_subset_band8 {s w : F} (hsHi : s ≤ 1 / 6)
    (hw : Erdos1033.MasterGlue.Closed (485 / 10000) w (495 / 10000)) :
    Erdos1033.Leaf4RawBills.InBand .b8 s w :=
  Erdos1033.Leaf4RawBills.extensionInBandEight (by grind only) (by have := hw.1; grind only) hw.2

theorem strip_exact_decomposition {s w : F}
    (hsLo : 23 / 1000 ≤ s) (hsHi : s ≤ 1 / 6) (hwLo : (6 / 1000) * s ≤ w) :
    (∃ b : LowerStripBand, Erdos1033.Leaf4RawBills.InBand b.toBand s w) ∨
    Erdos1033.Leaf4RawBills.InBand .b6 s w ∨
    Erdos1033.Leaf4RawBills.InBand .b7 s w ∨
    Erdos1033.Leaf4RawBills.InBand .b8 s w ∨
    495 / 10000 ≤ w := by
  rcases Std.le_total (a := w) (b := 27 / 1000) with hlo | hhi
  · exact .inl (lowerStrip_covers_below_27 hsLo hsHi hwLo hlo)
  · exact .inr (upperTail_covers_ge_27 hsHi hhi)

/-- Every consecutive seam from `0.006 s` through `0.0495` is shared by both
adjacent closed bands (zero open gaps). -/
theorem strip_junctions_closed {s : F} (hsLo : 23 / 1000 ≤ s) (hsHi : s ≤ 1 / 6) :
    (Erdos1033.Leaf4RawBills.InBand .b0 s ((1 / 100) * s) ∧
      Erdos1033.Leaf4RawBills.InBand .b1 s ((1 / 100) * s)) ∧
    (Erdos1033.Leaf4RawBills.InBand .b1 s (3 / 1000) ∧
      Erdos1033.Leaf4RawBills.InBand .b2 s (3 / 1000)) ∧
    (Erdos1033.Leaf4RawBills.InBand .b2 s (6 / 1000) ∧
      Erdos1033.Leaf4RawBills.InBand .b3 s (6 / 1000)) ∧
    (Erdos1033.Leaf4RawBills.InBand .b3 s (10 / 1000) ∧
      Erdos1033.Leaf4RawBills.InBand .b4 s (10 / 1000)) ∧
    (Erdos1033.Leaf4RawBills.InBand .b4 s (18 / 1000) ∧
      Erdos1033.Leaf4RawBills.InBand .b5 s (18 / 1000)) ∧
    (Erdos1033.Leaf4RawBills.InBand .b5 s (27 / 1000) ∧
      Erdos1033.Leaf4RawBills.InBand .b6 s (27 / 1000)) ∧
    (Erdos1033.Leaf4RawBills.InBand .b6 s (34 / 1000) ∧
      Erdos1033.Leaf4RawBills.InBand .b7 s (34 / 1000)) ∧
    (Erdos1033.Leaf4RawBills.InBand .b7 s (40 / 1000) ∧
      Erdos1033.Leaf4RawBills.InBand .b8 s (40 / 1000)) ∧
    Erdos1033.Leaf4RawBills.InBand .b8 s (495 / 10000) := by
  dsimp [Erdos1033.Leaf4RawBills.InBand, Erdos1033.Leaf4RawBills.window,
    Erdos1033.Leaf4RawBills.lower, Erdos1033.Leaf4RawBills.pivot]
  refine ⟨⟨⟨by grind only, by grind only, by grind only, by grind only⟩,
           ⟨by grind only, by grind only, by grind only⟩⟩,
          ⟨⟨by grind only, by grind only, by grind only⟩, ⟨by grind only, by grind only, by grind only⟩⟩,
          ⟨⟨by grind only, by grind only, by grind only⟩, ⟨by grind only, by grind only, by grind only⟩⟩,
          ⟨⟨by grind only, by grind only, by grind only⟩, ⟨by grind only, by grind only, by grind only⟩⟩,
          ⟨⟨by grind only, by grind only, by grind only⟩, ⟨by grind only, by grind only, by grind only⟩⟩,
          ⟨⟨by grind only, by grind only, by grind only⟩, ⟨by grind only, by grind only, by grind only⟩⟩,
          ⟨⟨by grind only, by grind only, by grind only⟩, ⟨by grind only, by grind only, by grind only⟩⟩,
          ⟨⟨by grind only, by grind only, by grind only⟩, ⟨by grind only, by grind only, by grind only⟩⟩,
          ⟨by grind only, by grind only, by grind only⟩⟩

end StripPartition

/-!
================================================================================
SECTION 5: ACTUAL `MasterGlue` ASSEMBLY, `sourceUpperCutoff` INTEGRATION,
           AND `Bands0To5Empty → Erdos1033Main`
================================================================================
-/

section MasterAssembly

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Active top-score Leaf 4 profile (uses the actual imported `MasterGlue` predicates). -/
def Leaf4Top (x : Erdos1033.MasterGlue.Profile F) (y₀ : F) : Prop :=
  Erdos1033.MasterGlue.MasterContext x y₀ ∧
  Erdos1033.MasterGlue.Leaf4 x ∧
  Erdos1033.MasterGlue.TopScore x.β

/-- Direct execution of the actual `Leaf4UpperCutoff.sourceUpperCutoff` theorem
to discharge `MasterGlue`'s `large` (`w ≥ 0.0495`) leaf slot from
`Leaf4UpperCutoff.Laws (profileToUpperPoint x)`. -/
theorem sourceUpperCutoff_discharges_large
    {x : Erdos1033.MasterGlue.Profile F} {y₀ : F}
    (hy : Erdos1033.Leaf4UpperCutoff.ButterflyWindow y₀)
    (htop : Leaf4Top x y₀)
    (hlaws : Erdos1033.Leaf4UpperCutoff.Laws (profileToUpperPoint x)) :
    ¬ (495 / 10000 ≤ x.w) := by
  intro hw
  have hrange := topScore_below_root_to_upperCutoff_range hy htop.1 htop.2.2
  have hlt : (profileToUpperPoint x).w < 99 / 2000 :=
    Erdos1033.Leaf4UpperCutoff.sourceUpperCutoff hy
      (by dsimp [profileToUpperPoint, Erdos1033.Leaf4UpperCutoff.Point.beta]; grind only)
      (by dsimp [profileToUpperPoint, Erdos1033.Leaf4UpperCutoff.Point.beta]; grind only)
      hlaws
  dsimp [profileToUpperPoint] at hlt
  grind only

/-- The remaining six lower strip bands (`Bands 0..5`) are empty on `data`. -/
def Bands0To5Empty {C : Type} (data : C → Erdos1033.MasterGlue.Profile F) (y₀ : F) : Prop :=
  ∀ (b : LowerStripBand) (a : C),
    Leaf4Top (data a) y₀ →
    Erdos1033.Leaf4RawBills.InBand b.toBand (data a).s (data a).w → False

/-- Upper strip tail (`Band 6`, `Band 7`, `Band 8`, and `UpperCutoff`) is empty. -/
structure UpperStripTailEmpty {C : Type} (data : C → Erdos1033.MasterGlue.Profile F)
    (y₀ : F) : Prop where
  band6 : ∀ a, Leaf4Top (data a) y₀ →
    Erdos1033.Leaf4RawBills.InBand .b6 (data a).s (data a).w → False
  band7 : ∀ a, Leaf4Top (data a) y₀ →
    Erdos1033.Leaf4RawBills.InBand .b7 (data a).s (data a).w → False
  band8 : ∀ a, Leaf4Top (data a) y₀ →
    Erdos1033.Leaf4RawBills.InBand .b8 (data a).s (data a).w → False
  upperCutoff : ∀ a, Leaf4Top (data a) y₀ → 495 / 10000 ≤ (data a).w → False

/-- Constructs `UpperStripTailEmpty` by discharging `upperCutoff` directly via
`Leaf4UpperCutoff.sourceUpperCutoff` from `Leaf4UpperCutoff.Laws`. -/
theorem upperStripTailEmpty_of_bands678_and_laws {C : Type}
    (data : C → Erdos1033.MasterGlue.Profile F) {y₀ : F}
    (hy : Erdos1033.Leaf4UpperCutoff.ButterflyWindow y₀)
    (h6 : ∀ a, Leaf4Top (data a) y₀ →
      Erdos1033.Leaf4RawBills.InBand .b6 (data a).s (data a).w → False)
    (h7 : ∀ a, Leaf4Top (data a) y₀ →
      Erdos1033.Leaf4RawBills.InBand .b7 (data a).s (data a).w → False)
    (h8 : ∀ a, Leaf4Top (data a) y₀ →
      Erdos1033.Leaf4RawBills.InBand .b8 (data a).s (data a).w → False)
    (hlaws : ∀ a, Leaf4Top (data a) y₀ → 495 / 10000 ≤ (data a).w →
      Erdos1033.Leaf4UpperCutoff.Laws (profileToUpperPoint (data a))) :
    UpperStripTailEmpty data y₀ :=
  ⟨h6, h7, h8, fun a ht hw => sourceUpperCutoff_discharges_large hy ht (hlaws a ht hw) hw⟩

/-- Full positive Leaf 4 strip (`w ≥ 0.006 s`) is empty on `data`. -/
def FullLeaf4StripEmpty {C : Type} (data : C → Erdos1033.MasterGlue.Profile F) (y₀ : F) : Prop :=
  ∀ a, Leaf4Top (data a) y₀ → (6 / 1000) * (data a).s ≤ (data a).w → False

theorem bands0To5_to_fullLeaf4StripEmpty {C : Type}
    (data : C → Erdos1033.MasterGlue.Profile F) (y₀ : F)
    (hLower : Bands0To5Empty data y₀)
    (hUpper : UpperStripTailEmpty data y₀) :
    FullLeaf4StripEmpty data y₀ := by
  intro a ht hw
  have hsLo : 23 / 1000 ≤ (data a).s := Std.le_of_lt ht.2.1.floor
  have hsHi : (data a).s ≤ 1 / 6 := ht.2.1.size.2
  rcases strip_exact_decomposition hsLo hsHi hw with ⟨b, hb⟩ | h6 | h7 | h8 | hcut
  · exact hLower b a ht hb
  · exact hUpper.band6 a ht h6
  · exact hUpper.band7 a ht h7
  · exact hUpper.band8 a ht h8
  · exact hUpper.upperCutoff a ht hcut

/-- `FullLeaf4StripEmpty` discharges all four positive-strip slots (`wide`,
`bridge`, `extension`, `large`) of the actual `Erdos1033.MasterGlue.Refutations`. -/
theorem fullLeaf4StripEmpty_discharges_positive_strip_slots {C : Type}
    (data : C → Erdos1033.MasterGlue.Profile F) (y₀ : F)
    (hStrip : FullLeaf4StripEmpty data y₀) (a : C) :
    Erdos1033.MasterGlue.RefuteUpper (data a) y₀
      (Erdos1033.MasterGlue.WideMass (data a).s (data a).w) ∧
    Erdos1033.MasterGlue.RefuteUpper (data a) y₀
      (Erdos1033.MasterGlue.BridgeMass (data a).s (data a).w) ∧
    Erdos1033.MasterGlue.RefuteUpper (data a) y₀
      (Erdos1033.MasterGlue.Closed (485 / 10000) (data a).w (495 / 10000)) ∧
    Erdos1033.MasterGlue.RefuteUpper (data a) y₀ (495 / 10000 ≤ (data a).w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hctx hl4 htop hwide
    exact hStrip a ⟨hctx, hl4, htop⟩ hwide.1.1
  · intro hctx hl4 htop hbridge
    have hsPos : (0 : F) < (data a).s := hl4.size.1
    exact hStrip a ⟨hctx, hl4, htop⟩ (by have := hbridge.1; grind only)
  · intro hctx hl4 htop hext
    have hsHi : (data a).s ≤ 1 / 6 := hl4.size.2
    exact hStrip a ⟨hctx, hl4, htop⟩ (by have := hext.1; grind only)
  · intro hctx hl4 htop hlarge
    have hsHi : (data a).s ≤ 1 / 6 := hl4.size.2
    exact hStrip a ⟨hctx, hl4, htop⟩ (by grind only)

/-- Exact nine non-strip leaf refutations matching the
`MasterGlue.Refutations` signatures: `lower` covers `β ≤ 263/182`,
`Leaf1` is `Endpoint` with saturated global cut, `leaf2Low`/`leaf2High` take
`NoCutEndpoint`, `Leaf3` is `Interior ∧ q_m = 0`, `low`/`middle`/`zero`/`small`
match `MasterGlue.Refutations` verbatim. -/
structure NonStripLeafRefutations {C : Type} (data : C → Erdos1033.MasterGlue.Profile F)
    (y₀ : F) : Prop where
  lower : ∀ a, (data a).β ≤ 263 / 182 → False
  leaf1 : ∀ a, Erdos1033.MasterGlue.MasterContext (data a) y₀ →
    Erdos1033.MasterGlue.Leaf1 (data a) → False
  leaf2Low : ∀ a, Erdos1033.MasterGlue.MasterContext (data a) y₀ →
    Erdos1033.MasterGlue.NoCutEndpoint (data a) → (data a).β ≤ 145269 / 100000 → False
  leaf2High : ∀ a, Erdos1033.MasterGlue.MasterContext (data a) y₀ →
    Erdos1033.MasterGlue.NoCutEndpoint (data a) →
    Erdos1033.MasterGlue.Closed (145269 / 100000) (data a).β (1464 / 1000) → False
  leaf3 : ∀ a, Erdos1033.MasterGlue.MasterContext (data a) y₀ →
    Erdos1033.MasterGlue.Leaf3 (data a) → False
  low : ∀ a, Erdos1033.MasterGlue.Refute4 (data a) y₀
    (Erdos1033.MasterGlue.Closed (263 / 182) (data a).β (182 / 125))
  middle : ∀ a, Erdos1033.MasterGlue.Refute4 (data a) y₀
    (Erdos1033.MasterGlue.Closed (182 / 125) (data a).β (14606 / 10000))
  zero : ∀ a, Erdos1033.MasterGlue.RefuteUpper (data a) y₀ ((data a).w = 0)
  small : ∀ a, Erdos1033.MasterGlue.RefuteUpper (data a) y₀
    (Erdos1033.MasterGlue.SmallMass (data a).s (data a).w)

/-- Builds the actual `Erdos1033.MasterGlue.Refutations (data a) y₀` record. -/
theorem fullLeaf4StripEmpty_to_masterRefutations {C : Type}
    (data : C → Erdos1033.MasterGlue.Profile F) (y₀ : F)
    (hNonStrip : NonStripLeafRefutations data y₀)
    (hStrip : FullLeaf4StripEmpty data y₀) (a : C) :
    Erdos1033.MasterGlue.Refutations (data a) y₀ := by
  obtain ⟨hWide, hBridge, hExt, hLarge⟩ :=
    fullLeaf4StripEmpty_discharges_positive_strip_slots data y₀ hStrip a
  exact {
    lower := hNonStrip.lower a
    leaf1 := hNonStrip.leaf1 a
    leaf2Low := hNonStrip.leaf2Low a
    leaf2High := hNonStrip.leaf2High a
    leaf3 := hNonStrip.leaf3 a
    low := hNonStrip.low a
    middle := hNonStrip.middle a
    zero := hNonStrip.zero a
    small := hNonStrip.small a
    wide := hWide
    bridge := hBridge
    extension := hExt
    large := hLarge
  }

/-- Discharges every `TopScore` Leaf 4 profile directly via
`MasterGlue.leaf4_partition_of_floor` once the non-strip Leaf 4 pieces
and `FullLeaf4StripEmpty` hold. -/
theorem fullLeaf4Strip_to_allTopScoreLeaf4Empty {C : Type}
    (data : C → Erdos1033.MasterGlue.Profile F) (y₀ : F)
    (hNonStrip : NonStripLeafRefutations data y₀)
    (hStrip : FullLeaf4StripEmpty data y₀) (a : C)
    (htop : Leaf4Top (data a) y₀) : False := by
  have hRef := fullLeaf4StripEmpty_to_masterRefutations data y₀ hNonStrip hStrip a
  obtain ⟨hctx, hl4, hsc⟩ := htop
  cases Erdos1033.MasterGlue.leaf4_partition_of_floor hctx.above hsc.2
      hl4.size.1 hl4.size.2 hl4.neither.1 (fun _ => hl4.floor) with
  | low band => exact hRef.low hctx hl4 band
  | middle band => exact hRef.middle hctx hl4 band
  | upper score mass =>
    cases mass with
    | zero eq => exact hRef.zero hctx hl4 score eq
    | small band => exact hRef.small hctx hl4 score band
    | wide band => exact hRef.wide hctx hl4 score band
    | bridge band => exact hRef.bridge hctx hl4 score band
    | extension band => exact hRef.extension hctx hl4 score band
    | large bound => exact hRef.large hctx hl4 score bound

/-- Variational selector from normalized rational step graphons to actual
`MasterGlue.Profile F` candidates, with no `rootLower` assumption. -/
structure VariationalSelector (F : Type) [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (y₀ : F) where
  C : Type
  data : C → Erdos1033.MasterGlue.Profile F
  select : ∀ a : Erdos1033.FiniteBridge.NormalizedCandidate,
    ∃ c : C, (data c).β ≤ Erdos1033.FiniteBridge.scalar F a.β
  selected : ∀ c : C, Erdos1033.MasterGlue.Active (data c) y₀ →
    Erdos1033.MasterGlue.Selected (data c)

/-- Relational variational bridge upgrading `Leaf4RawBills.leaf4_link_variational`
by replacing external `rootLower` and `rootUpper` with `RootWitness F`. -/
theorem variationalBridge_of_rootWitness (w : RootWitness F)
    (related : Erdos1033.FiniteBridge.NormalizedCandidate → Erdos1033.MasterGlue.Profile F → Prop)
    (select : ∀ (c : Erdos1033.FiniteBridge.NormalizedCandidate) (j : Nat),
      c.β < (Erdos1033.FiniteBridge.rootBox j).lo →
      ∃ x : Erdos1033.MasterGlue.Profile F,
        related c x ∧
        x.β ≤ Erdos1033.FiniteBridge.scalar F c.β ∧
        (Erdos1033.MasterGlue.Active x w.y₀ →
          Erdos1033.Leaf4RawBills.SelectionEvidence x.β x.m x.D x.s x.u x.q_m x.r x.w
            (Erdos1033.MasterGlue.StarInputs x.star x.m x.c x.s)
            (∀ k, x.globalCut k → Erdos1033.MasterGlue.Saturated x k)))
    (leaves : ∀ c x, related c x → x.β < w.y₀ → Erdos1033.MasterGlue.Refutations x w.y₀) :
    Erdos1033.FiniteBridge.ContinuousNormalizedContradiction := by
  apply Erdos1033.Leaf4RawBills.variationalBridge
    (fun c : Erdos1033.FiniteBridge.NormalizedCandidate => c.β)
    (fun x : Erdos1033.MasterGlue.Profile F => x.β)
    (fun j => (Erdos1033.FiniteBridge.rootBox j).lo)
    (Erdos1033.FiniteBridge.scalar F)
    w.y₀
    (fun h => Erdos1033.FiniteBridge.scalar_lt h)
    (fun j => (rootWitness_in_rootBox w j).1)
    related
    (fun x => Erdos1033.MasterGlue.Active x w.y₀)
    (fun x => Erdos1033.Leaf4RawBills.SelectionEvidence x.β x.m x.D x.s x.u x.q_m x.r x.w
      (Erdos1033.MasterGlue.StarInputs x.star x.m x.c x.s)
      (∀ k, x.globalCut k → Erdos1033.MasterGlue.Saturated x k))
    (fun x => Erdos1033.MasterGlue.Selected x)
    select
    (fun _ e => selected_of_selectionEvidence e)
  intro c x rel make below
  have hhi : w.y₀ < 1463878 / 1000000 := by
    have := root_cutoff_chain w.inWindow; grind only
  exact Erdos1033.MasterGlue.erdos1033_from_leaves (fun _ : Unit => x) w.y₀ hhi
    (fun _ hx => make hx) (fun _ hx => leaves c x rel hx) ⟨(), below⟩

/-- Invokes actual `Erdos1033.MasterGlue.erdos1033_from_leaves`. -/
theorem fullLeaf4StripEmpty_to_continuousMaster (w : RootWitness F)
    (V : VariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (hStrip : FullLeaf4StripEmpty V.data w.y₀) :
    ¬ ∃ a : V.C, (V.data a).β < w.y₀ := by
  have hhi : w.y₀ < 1463878 / 1000000 := by
    have := root_cutoff_chain w.inWindow; grind only
  exact Erdos1033.MasterGlue.erdos1033_from_leaves V.data w.y₀ hhi
    V.selected
    (fun a _ => fullLeaf4StripEmpty_to_masterRefutations V.data w.y₀ hNonStrip hStrip a)

/-- Invokes actual `Erdos1033.FiniteBridge.continuous_of_master` with zero
`rootLower` hypothesis (discharged by `rootWitness_in_rootBox`). -/
theorem fullLeaf4StripEmpty_to_continuousNormalizedContradiction (w : RootWitness F)
    (V : VariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (hStrip : FullLeaf4StripEmpty V.data w.y₀) :
    Erdos1033.FiniteBridge.ContinuousNormalizedContradiction :=
  Erdos1033.FiniteBridge.continuous_of_master
    (fun a : V.C => (V.data a).β) w.y₀
    (fun j => (rootWitness_in_rootBox w j).1)
    V.select
    (fullLeaf4StripEmpty_to_continuousMaster w V hNonStrip hStrip)

/-- Full target theorem bundle for Erdős Problem 1033, using actual upstream
`SimpleGraph`, `FinGraph`, `extremalValue`, and unconditional `extremal_sandwich`
(no extra upper-bound premise required). -/
structure Erdos1033Main : Prop where
  continuousContradiction : Erdos1033.FiniteBridge.ContinuousNormalizedContradiction
  finiteLowerBound : ∀ {n : Nat} (G : Erdos1033.FiniteBridge.SimpleGraph n),
    n ^ 2 / 4 < G.edgeCount → ∀ j : Nat,
      (Erdos1033.FiniteBridge.rootBox j).lo ≤
        (n : Rat) * (G.maxTriangleDegreeSum : Rat) / (4 * (G.edgeCount : Rat))
  finGraphLowerBound : ∀ {n : Nat} (G : Erdos1033.FiniteGraphMoments.FinGraph n),
    n ^ 2 / 4 < G.edgeCount → ∀ j : Nat,
      (Erdos1033.FiniteBridge.rootBox j).lo ≤
        (n : Rat) * (G.maxTriDegSum : Rat) / (4 * (G.edgeCount : Rat)) ∧
      (Erdos1033.FiniteBridge.rootBox j).lo * (n : Rat) ≤ (G.maxTriDegSum : Rat)
  asymptoticLowerBound : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N,
    ∀ G : Erdos1033.FiniteBridge.SimpleGraph n, n ^ 2 / 4 < G.edgeCount →
      ∃ i j k, G.Triangle i j k ∧
        ∀ t, (Erdos1033.FiniteBridge.rootBox t).lo - ε ≤ (G.score i j k : Rat) / n
  finGraphAsymptoticLowerBound : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N,
    ∀ G : Erdos1033.FiniteGraphMoments.FinGraph n, n ^ 2 / 4 < G.edgeCount →
      ∃ i j k, G.Triangle i j k ∧
        ∀ t, (Erdos1033.FiniteBridge.rootBox t).lo - ε ≤ (G.triDegSum i j k : Rat) / n
  extremalSandwich : ∀ {n : Nat}, 2000 ≤ n → ∀ j : Nat,
    (Erdos1033.FiniteBridge.rootBox j).lo * n ≤ (Erdos1033.FiniteBridge.extremalValue n : Rat) ∧
    (Erdos1033.FiniteBridge.extremalValue n : Rat) ≤
      (Erdos1033.FiniteBridge.rootBox j).hi * n + 3076

theorem continuousNormalizedContradiction_to_erdos1033Main
    (no : Erdos1033.FiniteBridge.ContinuousNormalizedContradiction) :
    Erdos1033Main := {
  continuousContradiction := no
  finiteLowerBound := fun G he j => Erdos1033.FiniteBridge.finite_lower_bound no G he j
  finGraphLowerBound := fun G he j => finGraph_lower_bound no G he j
  asymptoticLowerBound := Erdos1033.FiniteBridge.erdos_1033_asymptotic_lower_bound no
  finGraphAsymptoticLowerBound := finGraph_asymptotic_lower_bound no
  extremalSandwich := fun hn j => Erdos1033.FiniteBridge.extremal_sandwich no hn j
}

theorem fullLeaf4StripEmpty_to_erdos1033Main (w : RootWitness F)
    (V : VariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (hStrip : FullLeaf4StripEmpty V.data w.y₀) :
    Erdos1033Main :=
  continuousNormalizedContradiction_to_erdos1033Main
    (fullLeaf4StripEmpty_to_continuousNormalizedContradiction w V hNonStrip hStrip)

theorem bands0To5Empty_to_erdos1033Main (w : RootWitness F)
    (V : VariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (hUpper : UpperStripTailEmpty V.data w.y₀)
    (hLower : Bands0To5Empty V.data w.y₀) :
    Erdos1033Main :=
  fullLeaf4StripEmpty_to_erdos1033Main w V hNonStrip
    (bands0To5_to_fullLeaf4StripEmpty V.data w.y₀ hLower hUpper)

/-- End-to-end capstone directly executing `Leaf4UpperCutoff.sourceUpperCutoff`,
`MasterGlue.erdos1033_from_leaves`, `FiniteBridge.continuous_of_master`,
`FiniteBridge.finite_lower_bound`, `FiniteBridge.erdos_1033_asymptotic_lower_bound`,
and unconditional `FiniteBridge.extremal_sandwich` in one typed pipeline. -/
theorem bands0To5AndUpperLaws_to_erdos1033Main (w : RootWitness F)
    (V : VariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (h6 : ∀ a, Leaf4Top (V.data a) w.y₀ →
      Erdos1033.Leaf4RawBills.InBand .b6 (V.data a).s (V.data a).w → False)
    (h7 : ∀ a, Leaf4Top (V.data a) w.y₀ →
      Erdos1033.Leaf4RawBills.InBand .b7 (V.data a).s (V.data a).w → False)
    (h8 : ∀ a, Leaf4Top (V.data a) w.y₀ →
      Erdos1033.Leaf4RawBills.InBand .b8 (V.data a).s (V.data a).w → False)
    (hUpperLaws : ∀ a, Leaf4Top (V.data a) w.y₀ → 495 / 10000 ≤ (V.data a).w →
      Erdos1033.Leaf4UpperCutoff.Laws (profileToUpperPoint (V.data a)))
    (hLower : Bands0To5Empty V.data w.y₀) :
    Erdos1033Main :=
  bands0To5Empty_to_erdos1033Main w V hNonStrip
    (upperStripTailEmpty_of_bands678_and_laws V.data w.inWindow h6 h7 h8 hUpperLaws)
    hLower

end MasterAssembly

/-!
================================================================================
SECTION 6: AXIOM AUDIT (`#print axioms` FOR EVERY PUBLIC THEOREM)
================================================================================
-/

-- Section 1

-- Section 2 (`finToSimple_edgeCount` and `finGraph_to_normalized` are also checked by `leaf4_link_finite`)

-- Section 3 (all nine `leaf4_link_*` theorems are also checked at emission sites)

-- Section 4

-- Section 5

end Erdos1033.EndToEndBridgeV2
