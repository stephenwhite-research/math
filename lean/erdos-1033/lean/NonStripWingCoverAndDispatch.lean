import NonStripLeafRefutations
import NonStripLeafRefutationsPart2
import NonStripLeafRefutationsPart3
import Erdos1033.RealRootWitness
import Erdos1033.EndToEndBridgeV3

/-!
# Non-Strip Wing Cover (2992) and Tiny-Mass Exhaustive Dispatch (3011)

Discharges both remaining scalar/combinatorial conditional inputs of
`NonStripPart3.NonStripLeafRefutations` over an arbitrary linearly ordered field `F`
and specifically at `EndToEndBridgeV3.realY0 : Real1033`:

1. **`2992` Wing Cover (`wingBoxEmpty`, `wingBoxEmpty_real1033`)**:
   Exact monotonicity reduction to the lower bottom boundary `b = α` (`wingReduceAtAlpha`)
   followed by two exact-verified symmetric paired-`q` LP-Farkas box trees
   (`wing_branchA`: 30 leaves, `wing_branchB`: 37 leaves; 67 leaves total).
   Discharges `NonStripPart3.WingBoxEmpty` unconditionally.

2. **`3011` Tiny-Mass Scalar Cover and Dispatch (`tiny3011ScalarCover`, `tinyDispatch3011`)**:
   On `d ∈ [361227/10^7, 37/1000]`, `s ∈ (23/1000, 1/6]`, `W = w/s ∈ [0, 3/500]`,
   14 exact-verified LP-Farkas box trees (1,074 leaves total) prove unconditionally that
   every feasible `(BandBills p ∧ WingPayments p)` state satisfies `p.s - p.α < 2*p.b + p.w`
   (`allTopsForced`) and, once the top anchors fit (`0 ≤ R0 p ∧ p.D + h0 p ≤ 1`), satisfies
   either `ApexTrigger p` (including the degree-2 sufficient hidden-edge condition
   `hiddenEdge_quadratic`) or `0 < p.w ∧ UncenteredTrigger p` (with strict anchor margin
   `K * (gap + outside) < p.w * p.T * gap` and `0 < p.T`). Neither `CutTrigger` nor an
   extra 3005 `cheap`/`first` bill is needed.

3. **Exhaustive Zero-Gap Routing & Unified Non-Strip Closure at `realY0`**:
   `subrootExhaustiveDispatch` and `subrootBranchesDisjoint` partition every subroot
   profile (`x.β < y₀`) with zero gaps and zero boundary double-counting into the 14
   non-strip leaves or the open-seamed `MainStrip`. `unifiedNonStripClosureAtRealY0`
   composes `NonStripPart3.NonStripLeafRefutations` with `wingBoxEmpty_real1033` and
   `tinyDispatch3011`, and `erdos1033_from_nonStripClosure` closes the global target
   via `MasterGlue.erdos1033_from_leaves`.
-/

set_option autoImplicit false

namespace Erdos1033.NonStripWingCoverAndDispatch
open Lean.Grind
open Erdos1033.MasterGlue Erdos1033.NonStrip Erdos1033.NonStripPart2 Erdos1033.NonStripPart3
open SlotBounds.Check Leaf4RawBills

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-! ## Section 1: Generic Helpers and Symmetric Paired-Coordinate Box Verifier -/

private theorem cancelPosEq {s a b : F} (hs : 0 < s) (h : s * a = s * b) : a = b := by
  have ne : s ≠ 0 := by grind only
  have := congrArg (s⁻¹ * ·) h
  rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, Field.inv_mul_cancel ne,
      Semiring.one_mul, Semiring.one_mul] at this
  exact this

private theorem cancelPos {s a b : F} (hs : 0 < s) (h : s * a ≤ s * b) : a ≤ b := by
  apply Std.not_lt.mp; intro opp
  exact (Std.not_lt_of_ge h) (OrderedRing.mul_lt_mul_of_pos_left opp hs)

private theorem unscale {s a : F} (hs : 0 < s) (h : 0 ≤ s * a) : 0 ≤ a :=
  cancelPos hs (by grind only)

private theorem scaledDiv (a : F) {s : F} (sp : 0 < s) : s * (a / s) = a := by
  have := Field.div_mul_cancel (x := a) (by grind only : s ≠ 0); grind only

private theorem divMulCancel (a : F) {s : F} (sp : 0 < s) : (a / s) * s = a := by
  have := scaledDiv a sp; grind only

private theorem div_le_of_le_mul {a b c : F} (cp : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  apply cancelPos cp; rw [scaledDiv a cp]; grind only

private theorem le_div_of_mul_le {a b c : F} (cp : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  apply cancelPos cp; rw [scaledDiv b cp]; grind only

namespace PairedBoxes
open SlotBounds.Check NonStrip.SlotField
attribute [local instance] Ring.intCast Semiring.natCast

/-- Maps polynomial coordinates `(q₀, q₁, x₁, ..., x_{m-1})` back to physical
coordinates `(q, x₁, ..., x_{m-1})`, pairing coordinate `0` symmetrically. -/
def project : Nat → Nat
  | 0 | 1 => 0
  | k + 2 => k + 1

/-- Lifts a degree-≤-2 polynomial in coordinate `0` (`Poly (n+1)`) into the
symmetric paired representation (`Poly (n+2)`) with exact factor `6`. -/
def liftPair0 : {n : Nat} → Poly (n + 1) → Poly (n + 2)
  | 0, .c k => .c (6 * k)
  | 0, .x (.c a) (.c b) (.c c) =>
      .x (.x (.c (6 * a)) (.c (3 * b)) (.c c))
         (.x (.c (3 * b)) (.c (4 * c)) (.c 0))
         (.x (.c c) (.c 0) (.c 0))
  | _ + 1, .c k => .c (6 * k)
  | _ + 1, .x a b c => .x (liftPair0 a) (liftPair0 b) (liftPair0 c)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem liftPair0_value (u : Nat → F) : {n : Nat} → (p : Poly (n + 1)) →
    value (u ∘ project) (liftPair0 p) = 6 * value u p
  | 0, .c k => by simp only [liftPair0, value, Ring.intCast_mul]; grind only
  | 0, .x (.c a) (.c b) (.c c) => by
      simp only [liftPair0, value, Function.comp_apply, project, Ring.intCast_mul, Ring.intCast_zero]
      grind only
  | n + 1, .c k => by simp only [liftPair0, value, Ring.intCast_mul]; grind only
  | n + 1, .x a b c => by
      simp only [liftPair0, value, liftPair0_value u a, liftPair0_value u b, liftPair0_value u c,
        Function.comp_apply, project]
      grind only

inductive Split where
  | stop (w : List Weight)
  | cut (i : Nat) (iv : SlotBounds.Check.I) (left right : Split)

private def update (B : Nat → SlotBounds.Check.I) (i : Nat) (v : SlotBounds.Check.I) :
    Nat → SlotBounds.Check.I :=
  fun j => if i = j then v else B j

def check {n : Nat} (ps : List (Poly n)) (B : Nat → SlotBounds.Check.I) : Split → Bool
  | .stop w => Boxes.verify ps (B ∘ project) (.stop w)
  | .cut i iv l r => decide (B i = iv) &&
      (check ps (update B i iv.left) l && check ps (update B i iv.right) r)

private theorem splitInside {b : SlotBounds.Check.I} {x : F} (h : inside b x) :
    inside b.left x ∨ inside b.right x := by
  obtain ⟨den, lo, hi⟩ := h
  have two : ((2 : Nat) : F) = 2 := by rw [← Semiring.ofNat_eq_natCast]
  have scale : ((2 * b.d : Nat) : F) = 2 * (b.d : F) := by rw [Semiring.natCast_mul, two]
  simp only [inside, SlotBounds.Check.I.left, SlotBounds.Check.I.right,
    Ring.intCast_add, Ring.intCast_mul, scale]
  by_cases side : 2 * x * (b.d : F) ≤ Int.cast b.l + Int.cast b.h
  · left; exact ⟨by omega, by grind only, by grind only⟩
  · right; exact ⟨by omega, by grind only, by grind only⟩

theorem sound {n : Nat} (v : Nat → F) (ps : List (Poly n))
    (rows : ∀ p ∈ ps, 0 ≤ value (v ∘ project) p)
    (B : Nat → SlotBounds.Check.I) (box : ∀ i, inside (B i) (v i)) (t : Split)
    (ok : check ps B t = true) : False := by
  induction t generalizing B with
  | stop w => exact Boxes.sound rows (B ∘ project) (fun i => box (project i)) (.stop w) ok
  | cut i iv l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨rfl, left, right⟩ := ok
    rcases splitInside (box i) with h | h
    · apply il _ _ left
      intro j; by_cases eq : i = j
      · subst j; simpa [update] using h
      · simpa [update, eq] using box j
    · apply ir _ _ right
      intro j; by_cases eq : i = j
      · subst j; simpa [update] using h
      · simpa [update, eq] using box j

end PairedBoxes


/-! ## Section 2: Unconditional `2992` Wing Cover (`WingBoxEmpty`) -/

namespace Wing2992
open SlotBounds.Check NonStrip.SlotField PairedBoxes
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxRecDepth 8192

private def wingRoot : Nat → SlotBounds.Check.I
  | 0 => ⟨128,175,200⟩
  | 1 => ⟨27,125,750⟩
  | 2 => ⟨36,55,1000⟩
  | 3 => ⟨20,111,100⟩
  | 4 => ⟨0,111,100⟩
  | 5 => ⟨0,1,2⟩
  | _ => ⟨0,0,1⟩

private def wp_K_nn : Poly 7 := (.x (.x (.x (.x (.c 0) (.c (-12)) (.c 0)) (.x (.x (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def wp_K_ub : Poly 7 := (.x (.x (.x (.x (.c 78) (.c 1200) (.c 0)) (.x (.x (.x (.x (.c (-600)) (.c 300) (.c 0)) (.c 300) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def wp_ds_lo : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.c (-162)) (.c 0)) (.c 750) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def wp_ds_hi : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.c 6) (.c 0)) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def wp_w_nn : Poly 7 := (.x (.x (.x (.x (.c 6) (.c 12) (.c 0)) (.c (-6)) (.c 0)) (.c (-6)) (.c 0)) (.c 0) (.c 0))
private def wp_eta_ub : Poly 7 := (.x (.x (.x (.x (.c 6) (.c 12) (.c 0)) (.c (-6)) (.c 0)) (.c (-6)) (.c 0)) (.c (-12)) (.c 0))
private def wp_k_ub : Poly 7 := (.x (.x (.x (.x (.c 0) (.c 12) (.c 0)) (.x (.x (.c 0) (.c 18) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-18)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
private def wp_V_nn : Poly 7 := (.x (.x (.x (.x (.c 0) (.c (-12)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 3) (.c 0)) (.c (-18)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-12)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
private def wp_S_nn : Poly 7 := (.x (.x (.x (.x (.c 0) (.x (.x (.x (.c (-12)) (.c 6) (.c 0)) (.c 6) (.c 0)) (.c 12) (.c 0)) (.x (.x (.x (.c 0) (.c 12) (.c 0)) (.c 12) (.c 0)) (.c 24) (.c 0))) (.x (.x (.c 0) (.x (.x (.c (-6)) (.c 3) (.c 0)) (.c 3) (.c 0)) (.c 18)) (.x (.c 0) (.x (.x (.c 0) (.c 30) (.c 0)) (.c 30) (.c 0)) (.c 36)) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c 0) (.c 18) (.c 0)) (.c 18) (.c 0))) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c (-18))) (.x (.c 0) (.x (.x (.c 0) (.c 6) (.c 0)) (.c 6) (.c 0)) (.c 12)) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c 0) (.c 6) (.c 0)) (.c 6) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0))
private def wp_E_nn : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-3)) (.c 1)) (.x (.c (-3)) (.c 4) (.c 0)) (.c 1)) (.x (.x (.c 6) (.c 3) (.c 0)) (.c 3) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 8) (.c 0)) (.c 2)) (.x (.x (.c (-12)) (.c 18) (.c 0)) (.c 18) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-6)) (.c 2)) (.x (.c (-6)) (.c 8) (.c 0)) (.c 2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 6) (.c (-6)) (.c 0)) (.c (-6)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
private def wp_E_ub : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 3) (.c (-2))) (.x (.c 3) (.c (-8)) (.c 3)) (.x (.c (-2)) (.c 3) (.c 0))) (.x (.x (.c (-6)) (.c (-6)) (.c 7)) (.x (.c (-6)) (.c 28) (.c (-12))) (.x (.c 7) (.c (-12)) (.c 0))) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-2))) (.x (.c 0) (.c (-8)) (.c 6)) (.x (.c (-2)) (.c 6) (.c 0))) (.x (.x (.c 12) (.c (-36)) (.c 14)) (.x (.c (-36)) (.c 56) (.c (-24))) (.x (.c 14) (.c (-24)) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-6)) (.c 15) (.c (-8))) (.x (.c 15) (.c (-32)) (.c 12)) (.x (.c (-8)) (.c 12) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c (-6)) (.c 15) (.c (-8))) (.x (.c 15) (.c (-32)) (.c 12)) (.x (.c (-8)) (.c 12) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
private def wp_mix : Poly 7 := (.x (.x (.x (.x (.c 0) (.c (-12)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 3) (.c 0)) (.c (-18)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-12)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
private def wp_jW_nn : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.c 12) (.c 0)) (.x (.c (-12)) (.c 24) (.c 0)) (.c 24)) (.x (.x (.c 0) (.c (-30)) (.c 0)) (.x (.c (-12)) (.c 36) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-18)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.c 6) (.c 0)) (.x (.c (-12)) (.c 12) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-24)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
private def wp_jW_del : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.c 12) (.c 0)) (.x (.c (-12)) (.c 24) (.c 0)) (.c 24)) (.x (.x (.c 0) (.c (-30)) (.c 0)) (.x (.c (-12)) (.c 36) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-18)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.c 6) (.c 0)) (.x (.c (-12)) (.c 12) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-24)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.c 0) (.c (-12)) (.c 0)) (.x (.c 0) (.c (-24)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 12) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-12)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0))
private def wp_sp1 : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.x (.c (-6)) (.c 9) (.c (-2))) (.x (.c 9) (.c (-8)) (.c 0)) (.c (-2))) (.c 0)) (.x (.x (.x (.c 0) (.c (-12)) (.c 4)) (.x (.c (-12)) (.c 16) (.c 0)) (.c 4)) (.x (.x (.c (-24)) (.c 30) (.c (-6))) (.x (.c 30) (.c (-24)) (.c 0)) (.c (-6))) (.c 0)) (.x (.c 0) (.x (.x (.c (-24)) (.c 24) (.c (-4))) (.x (.c 24) (.c (-16)) (.c 0)) (.c (-4))) (.c 0))) (.x (.x (.x (.x (.c 0) (.c 3) (.c (-1))) (.x (.c 3) (.c (-4)) (.c 0)) (.c (-1))) (.x (.x (.c 12) (.c (-36)) (.c 11)) (.x (.c (-36)) (.c 44) (.c (-3))) (.x (.c 11) (.c (-3)) (.c 0))) (.c 0)) (.x (.c 0) (.x (.x (.c 24) (.c (-30)) (.c 8)) (.x (.c (-30)) (.c 32) (.c (-6))) (.x (.c 8) (.c (-6)) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-6)) (.c 9) (.c (-3))) (.x (.c 9) (.c (-12)) (.c 3)) (.x (.c (-3)) (.c 3) (.c 0))) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.c 3) (.c (-1))) (.x (.c 3) (.c (-4)) (.c 0)) (.c (-1))) (.x (.x (.c (-6)) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 12) (.c (-12)) (.c 2)) (.x (.c (-12)) (.c 8) (.c 0)) (.c 2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-6)) (.c 9) (.c (-3))) (.x (.c 9) (.c (-12)) (.c 3)) (.x (.c (-3)) (.c 3) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-18)) (.c 27) (.c (-6))) (.x (.c 27) (.c (-24)) (.c 0)) (.c (-6))) (.c 0)) (.x (.x (.x (.c (-12)) (.c 18) (.c (-4))) (.x (.c 18) (.c (-16)) (.c 0)) (.c (-4))) (.x (.x (.c (-12)) (.c 18) (.c (-4))) (.x (.c 18) (.c (-16)) (.c 0)) (.c (-4))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-12)) (.c 18) (.c (-4))) (.x (.c 18) (.c (-16)) (.c 0)) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c (-6)) (.c 4)) (.x (.c (-6)) (.c 16) (.c 0)) (.c 4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0))
private def wp_sp2 : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.x (.c (-12)) (.c 18) (.c (-4))) (.x (.c 18) (.c (-16)) (.c 0)) (.c (-4)))) (.x (.x (.x (.c 0) (.c (-6)) (.c 4)) (.x (.c (-6)) (.c 16) (.c (-6))) (.x (.c 4) (.c (-6)) (.c 0))) (.x (.x (.c 0) (.c (-6)) (.c 2)) (.x (.c (-6)) (.c 8) (.c 0)) (.c 2)) (.x (.x (.c (-48)) (.c 60) (.c (-12))) (.x (.c 60) (.c (-48)) (.c 0)) (.c (-12)))) (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 16) (.c (-12))) (.x (.c 4) (.c (-12)) (.c 0))) (.x (.x (.c 0) (.c 12) (.c (-20))) (.x (.c 12) (.c (-80)) (.c 0)) (.c (-20))) (.x (.x (.c (-48)) (.c 48) (.c (-8))) (.x (.c 48) (.c (-32)) (.c 0)) (.c (-8))))) (.x (.x (.c 0) (.x (.x (.c 0) (.c 3) (.c (-2))) (.x (.c 3) (.c (-8)) (.c 3)) (.x (.c (-2)) (.c 3) (.c 0))) (.x (.x (.c 24) (.c (-45)) (.c 13)) (.x (.c (-45)) (.c 52) (.c (-6))) (.x (.c 13) (.c (-6)) (.c 0)))) (.x (.c 0) (.x (.x (.c 0) (.c 0) (.c 18)) (.x (.c 0) (.c 72) (.c (-54))) (.x (.c 18) (.c (-54)) (.c 0))) (.x (.x (.c 48) (.c (-42)) (.c (-14))) (.x (.c (-42)) (.c (-56)) (.c (-12))) (.x (.c (-14)) (.c (-12)) (.c 0)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c (-12)) (.c 18) (.c 12)) (.x (.c 18) (.c 48) (.c (-48))) (.x (.c 12) (.c (-48)) (.c 0)))) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c 9) (.c (-6))) (.x (.c 9) (.c (-24)) (.c 9)) (.x (.c (-6)) (.c 9) (.c 0))) (.x (.x (.c (-12)) (.c (-9)) (.c 5)) (.x (.c (-9)) (.c 20) (.c 0)) (.c 5))) (.x (.c 0) (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 8) (.c (-6))) (.x (.c 2) (.c (-6)) (.c 0))) (.x (.x (.c 24) (.c (-18)) (.c (-6))) (.x (.c (-18)) (.c (-24)) (.c 0)) (.c (-6)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c (-12)) (.c 18) (.c 0)) (.x (.c 18) (.c 0) (.c (-12))) (.x (.c 0) (.c (-12)) (.c 0)))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 0) (.x (.x (.c (-36)) (.c 54) (.c (-12))) (.x (.c 54) (.c (-48)) (.c 0)) (.c (-12)))) (.x (.c 0) (.x (.x (.c (-24)) (.c 36) (.c (-8))) (.x (.c 36) (.c (-32)) (.c 0)) (.c (-8))) (.x (.x (.c (-24)) (.c 36) (.c (-8))) (.x (.c 36) (.c (-32)) (.c 0)) (.c (-8)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c (-24)) (.c 36) (.c (-8))) (.x (.c 36) (.c (-32)) (.c 0)) (.c (-8)))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.x (.x (.c 24) (.c (-36)) (.c 8)) (.x (.c (-36)) (.c 32) (.c 0)) (.c 8))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0))
private def wp_sp3 : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.x (.c (-12)) (.c 12) (.c 0)) (.c 12) (.c 0))) (.x (.x (.x (.c 0) (.c (-6)) (.c 2)) (.x (.c (-6)) (.c 8) (.c 0)) (.c 2)) (.x (.x (.c 0) (.c (-6)) (.c 0)) (.c (-6)) (.c 0)) (.x (.x (.c (-48)) (.c 36) (.c 0)) (.c 36) (.c 0))) (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 16) (.c 0)) (.c 4)) (.x (.x (.c 0) (.c 12) (.c 0)) (.c 12) (.c 0)) (.x (.x (.c (-48)) (.c 24) (.c 0)) (.c 24) (.c 0)))) (.x (.x (.c 0) (.x (.x (.c 0) (.c 3) (.c (-1))) (.x (.c 3) (.c (-4)) (.c 0)) (.c (-1))) (.x (.x (.c 24) (.c (-33)) (.c 2)) (.x (.c (-33)) (.c 8) (.c 0)) (.c 2))) (.x (.c 0) (.x (.x (.c 0) (.c 0) (.c 10)) (.x (.c 0) (.c 40) (.c 0)) (.c 10)) (.x (.x (.c 48) (.c (-18)) (.c 4)) (.x (.c (-18)) (.c 16) (.c 0)) (.c 4))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c (-12)) (.c 12) (.c 4)) (.x (.c 12) (.c 16) (.c 0)) (.c 4))) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c 9) (.c (-3))) (.x (.c 9) (.c (-12)) (.c 0)) (.c (-3))) (.x (.x (.c (-12)) (.c (-15)) (.c 0)) (.c (-15)) (.c 0))) (.x (.c 0) (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 8) (.c 0)) (.c 2)) (.x (.x (.c 24) (.c (-6)) (.c 0)) (.c (-6)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c (-12)) (.c 12) (.c 0)) (.c 12) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 0) (.x (.x (.c (-36)) (.c 36) (.c 0)) (.c 36) (.c 0))) (.x (.c 0) (.x (.x (.c (-48)) (.c 48) (.c 0)) (.c 48) (.c 0)) (.x (.x (.c (-24)) (.c 24) (.c 0)) (.c 24) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c (-60)) (.c 60) (.c 0)) (.c 60) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.x (.x (.c (-36)) (.c 36) (.c 0)) (.c 36) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0))
private def wp_del_le : Poly 7 := (.x (.x (.x (.x (.c 0) (.c (-12)) (.c 0)) (.x (.x (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 6) (.c (-6)) (.c 0)) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def wp_del_ge : Poly 7 := (.x (.x (.x (.x (.c 0) (.c 12) (.c 0)) (.x (.x (.x (.x (.c (-6)) (.c 3) (.c 0)) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.x (.c (-6)) (.c 6) (.c 0)) (.c 6) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def wp_buy1 : Poly 7 := (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-36)) (.c 0)) (.x (.c 0) (.c 24) (.c 0))) (.x (.x (.c 0) (.x (.x (.c 18) (.c (-9)) (.c 0)) (.c (-9)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c (-24)) (.c 6) (.c 0)) (.c 6) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.c 0) (.x (.c 0) (.c (-12)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-3)) (.c 0)) (.c (-3)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c 3) (.c (-1))) (.x (.c 3) (.c (-4)) (.c 0)) (.c (-1))) (.x (.x (.c 0) (.c (-9)) (.c 0)) (.c (-9)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 0) (.c 18) (.c 0)) (.c 18) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 0) (.c (-6)) (.c 1)) (.x (.c (-6)) (.c 4) (.c 0)) (.c 1)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 12) (.c (-12)) (.c 1)) (.x (.c (-12)) (.c 4) (.c 0)) (.c 1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-12)) (.c 12) (.c 0)) (.c 12) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def wp_buy2 : Poly 7 := (.x (.x (.x (.x (.c 0) (.x (.c 0) (.x (.x (.c (-48)) (.c 6) (.c 0)) (.c 6) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 48) (.c (-12)) (.c 0)) (.c (-12)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.x (.x (.c 24) (.c (-15)) (.c 1)) (.x (.c (-15)) (.c 4) (.c 0)) (.c 1)) (.c 0)) (.x (.c 0) (.x (.x (.c (-48)) (.c 24) (.c (-2))) (.x (.c 24) (.c (-8)) (.c 0)) (.c (-2))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 12) (.c (-9)) (.c 1)) (.x (.c (-9)) (.c 4) (.c 0)) (.c 1)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.c 0) (.x (.c 0) (.x (.x (.c (-24)) (.c 6) (.c 0)) (.c 6) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 12) (.c (-9)) (.c 1)) (.x (.c (-9)) (.c 4) (.c 0)) (.c 1)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 6) (.c (-6)) (.c 0)) (.c (-6)) (.c 0)) (.c 0)) (.x (.x (.x (.c (-12)) (.c 12) (.c 0)) (.c 12) (.c 0)) (.x (.x (.c (-12)) (.c 36) (.c 0)) (.c 36) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-12)) (.c 6) (.c 0)) (.c 6) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 12) (.c (-12)) (.c 0)) (.c (-12)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-12)) (.c 12) (.c 0)) (.c 12) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def wp_buy3 : Poly 7 := (.x (.x (.x (.x (.c 0) (.x (.c 0) (.x (.x (.c (-12)) (.c (-6)) (.c (-2))) (.x (.c (-6)) (.c (-8)) (.c 0)) (.c (-2))) (.c 0)) (.x (.c 0) (.x (.x (.c 24) (.c (-12)) (.c 4)) (.x (.c (-12)) (.c 16) (.c 0)) (.c 4)) (.c 0))) (.x (.x (.c 0) (.x (.c 6) (.x (.c 0) (.c 0) (.c (-3))) (.x (.c 0) (.c (-3)) (.c 0))) (.c 0)) (.x (.c 0) (.x (.x (.c (-24)) (.c 18) (.c (-6))) (.x (.c 18) (.c (-24)) (.c 6)) (.x (.c (-6)) (.c 6) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-6)) (.c 2)) (.x (.c (-6)) (.c 8) (.c (-3))) (.x (.c 2) (.c (-3)) (.c 0))) (.c 0)) (.c 0) (.c 0))) (.x (.x (.c 0) (.x (.c 0) (.x (.x (.c (-12)) (.c 6) (.c (-2))) (.x (.c 6) (.c (-8)) (.c 0)) (.c (-2))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-6)) (.c 2)) (.x (.c (-6)) (.c 8) (.c (-3))) (.x (.c 2) (.c (-3)) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c (-3)) (.c 3)) (.x (.c (-3)) (.c 12) (.c (-6))) (.x (.c 3) (.c (-6)) (.c 0))) (.x (.x (.c 6) (.c 0) (.c (-4))) (.x (.c 0) (.c (-16)) (.c 0)) (.c (-4))) (.c 0)) (.x (.x (.x (.c 0) (.c (-6)) (.c 6)) (.x (.c (-6)) (.c 24) (.c (-12))) (.x (.c 6) (.c (-12)) (.c 0))) (.x (.x (.c (-12)) (.c 24) (.c 0)) (.c 24) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-18)) (.c 8)) (.x (.c (-18)) (.c 32) (.c (-12))) (.x (.c 8) (.c (-12)) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 6) (.c (-6)) (.c 0)) (.c (-6)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c (-6)) (.c 4)) (.x (.c (-6)) (.c 16) (.c 0)) (.c 4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def wp_buy4 : Poly 7 := (.x (.x (.x (.x (.c 0) (.x (.c 0) (.x (.x (.c (-12)) (.c 18) (.c (-12))) (.x (.c 18) (.c (-48)) (.c 6)) (.x (.c (-12)) (.c 6) (.c 0))) (.c 0)) (.x (.c 0) (.x (.x (.c 24) (.c (-36)) (.c 16)) (.x (.c (-36)) (.c 64) (.c (-12))) (.x (.c 16) (.c (-12)) (.c 0))) (.c 0))) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-12)) (.c 9)) (.x (.c (-12)) (.c 36) (.c (-21))) (.x (.c 9) (.c (-21)) (.c 6))) (.c 0)) (.x (.c 0) (.x (.x (.c (-24)) (.c 42) (.c (-22))) (.x (.c 42) (.c (-88)) (.c 36)) (.x (.c (-22)) (.c 36) (.c (-12)))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-12)) (.c 7)) (.x (.c (-12)) (.c 28) (.c (-15))) (.x (.c 7) (.c (-15)) (.c 6))) (.c 0)) (.c 0) (.c 0))) (.x (.x (.c 0) (.x (.c 0) (.x (.x (.c (-12)) (.c 18) (.c (-8))) (.x (.c 18) (.c (-32)) (.c 6)) (.x (.c (-8)) (.c 6) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-12)) (.c 7)) (.x (.c (-12)) (.c 28) (.c (-15))) (.x (.c 7) (.c (-15)) (.c 6))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c (-3)) (.c 3)) (.x (.c (-3)) (.c 12) (.c (-6))) (.x (.c 3) (.c (-6)) (.c 0))) (.x (.x (.c 6) (.c (-3)) (.c (-1))) (.x (.c (-3)) (.c (-4)) (.c (-6))) (.x (.c (-1)) (.c (-6)) (.c 0))) (.c 0)) (.x (.c 0) (.x (.x (.c (-12)) (.c 30) (.c (-14))) (.x (.c 30) (.c (-56)) (.c 36)) (.x (.c (-14)) (.c 36) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 6) (.c (-12)) (.c 4)) (.x (.c (-12)) (.c 16) (.c (-6))) (.x (.c 4) (.c (-6)) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 6) (.c (-12)) (.c 6)) (.x (.c (-12)) (.c 24) (.c (-12))) (.x (.c 6) (.c (-12)) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c 0) (.c (-2))) (.x (.c 0) (.c (-8)) (.c 12)) (.x (.c (-2)) (.c 12) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def wing_branchAP : List (Poly 7) := [wp_K_nn, wp_K_ub, wp_ds_lo, wp_ds_hi, wp_w_nn, wp_eta_ub, wp_k_ub, wp_V_nn, wp_S_nn, wp_E_nn, wp_E_ub, wp_mix, wp_jW_nn, wp_jW_del, wp_sp1, wp_sp2, wp_sp3, wp_del_le]
private def wing_branchAT : PairedBoxes.Split := (.cut 3 ⟨20,111,100⟩ (.cut 1 ⟨27,125,750⟩ (.stop [(0,540),(8,1000),(12,368),(15,561),(17,13)]) (.cut 3 ⟨40,131,200⟩ (.cut 5 ⟨0,1,2⟩ (.cut 4 ⟨0,111,100⟩ (.cut 0 ⟨128,175,200⟩ (.cut 3 ⟨80,171,400⟩ (.cut 4 ⟨0,111,200⟩ (.cut 5 ⟨0,1,4⟩ (.cut 1 ⟨152,250,1500⟩ (.cut 0 ⟨256,303,400⟩ (.cut 3 ⟨160,251,800⟩ (.cut 5 ⟨0,1,8⟩ (.cut 2 ⟨36,55,1000⟩ (.cut 1 ⟨304,402,3000⟩ (.stop [(13,2),(16,25),(17,3)]) (.cut 3 ⟨320,411,1600⟩ (.stop [(7,1),(16,10),(17,2)]) (.cut 4 ⟨0,111,400⟩ (.stop [(13,2),(14,10),(16,7),(17,2)]) (.stop [(7,10),(13,15),(14,27),(16,100),(17,16)])))) (.stop [(0,2),(7,1),(12,2),(14,2),(15,10),(17,1)])) (.stop [(7,5),(13,4),(14,1),(16,10),(17,6)])) (.stop [(12,2),(13,3),(14,10)])) (.cut 5 ⟨0,1,8⟩ (.cut 3 ⟨160,251,800⟩ (.cut 2 ⟨36,55,1000⟩ (.cut 1 ⟨304,402,3000⟩ (.stop [(0,3),(13,4),(14,8),(15,100),(17,3)]) (.stop [(13,1),(14,10),(17,1)])) (.stop [(0,1)])) (.stop [(10,4),(12,2),(13,3),(14,10)])) (.stop [(17,1)]))) (.stop [(10,1)])) (.stop [(7,1),(13,4),(17,10)])) (.cut 5 ⟨0,1,4⟩ (.cut 1 ⟨152,250,1500⟩ (.cut 3 ⟨160,251,800⟩ (.cut 5 ⟨0,1,8⟩ (.cut 2 ⟨36,55,1000⟩ (.cut 0 ⟨256,303,400⟩ (.cut 3 ⟨320,411,1600⟩ (.cut 4 ⟨111,222,400⟩ (.stop [(7,8),(13,10),(15,100),(16,57),(17,8)]) (.stop [(0,23),(7,30),(12,18),(13,4),(15,100)])) (.stop [(7,2),(13,11),(14,7),(15,100),(16,23),(17,2)])) (.stop [(0,12),(13,7),(14,7),(15,100)])) (.stop [(0,2),(7,1),(13,1),(15,10),(16,2)])) (.stop [(7,3),(13,4),(17,10)])) (.stop [(12,1)])) (.stop [(10,1)])) (.stop [(7,10),(13,8),(17,9)]))) (.stop [(12,1)])) (.stop [(10,1)])) (.stop [(0,4),(6,10),(9,1),(12,5)])) (.stop [(13,2),(17,5)])) (.stop [(12,1)]))) (.stop [(12,1)]))
private def wing_branchBP : List (Poly 7) := [wp_K_nn, wp_K_ub, wp_ds_lo, wp_ds_hi, wp_w_nn, wp_eta_ub, wp_k_ub, wp_V_nn, wp_S_nn, wp_E_nn, wp_E_ub, wp_mix, wp_jW_nn, wp_jW_del, wp_sp1, wp_sp2, wp_sp3, wp_del_ge, wp_buy1, wp_buy2, wp_buy3, wp_buy4]
private def wing_branchBT : PairedBoxes.Split := (.cut 3 ⟨20,111,100⟩ (.cut 1 ⟨27,125,750⟩ (.stop [(0,315),(8,1000),(12,172),(13,154),(16,76),(19,231),(21,876)]) (.cut 0 ⟨128,175,200⟩ (.cut 3 ⟨40,131,200⟩ (.cut 4 ⟨0,111,100⟩ (.cut 5 ⟨0,1,2⟩ (.cut 3 ⟨80,171,400⟩ (.cut 5 ⟨0,1,4⟩ (.cut 1 ⟨152,250,1500⟩ (.cut 0 ⟨256,303,400⟩ (.cut 3 ⟨160,251,800⟩ (.cut 4 ⟨0,111,200⟩ (.cut 2 ⟨36,55,1000⟩ (.cut 1 ⟨304,402,3000⟩ (.cut 3 ⟨320,411,1600⟩ (.cut 4 ⟨0,111,400⟩ (.stop [(8,8),(13,3),(15,100),(21,46)]) (.stop [(7,1),(13,4),(15,100),(21,19)])) (.cut 4 ⟨0,111,400⟩ (.stop [(13,53),(14,34),(15,1000),(21,340)]) (.stop [(13,4),(15,100),(21,17)]))) (.cut 3 ⟨320,411,1600⟩ (.cut 0 ⟨512,559,800⟩ (.cut 2 ⟨72,91,2000⟩ (.cut 4 ⟨0,111,400⟩ (.stop [(7,7),(8,1),(13,3),(15,100),(21,51)]) (.stop [(7,8),(13,5),(15,100),(21,12)])) (.stop [(7,1)])) (.cut 5 ⟨0,1,8⟩ (.stop [(7,18),(13,12),(15,1000),(21,443)]) (.stop [(21,1)]))) (.cut 5 ⟨0,1,8⟩ (.cut 4 ⟨0,111,400⟩ (.cut 2 ⟨72,91,2000⟩ (.cut 0 ⟨512,559,800⟩ (.stop [(7,555),(13,948),(14,2651),(15,10000),(21,4400)]) (.cut 5 ⟨0,1,16⟩ (.stop [(13,3),(14,20),(15,50),(21,4)]) (.stop [(13,110),(14,407),(15,1000),(21,848)]))) (.stop [(14,1)])) (.cut 2 ⟨72,91,2000⟩ (.cut 3 ⟨731,822,3200⟩ (.cut 0 ⟨512,559,800⟩ (.stop [(7,5),(13,6),(14,8),(15,100),(21,14)]) (.stop [(7,14),(13,57),(14,111),(15,1000),(21,275)])) (.stop [(13,3),(14,6),(15,10),(16,2)])) (.stop [(13,1),(14,1),(15,10),(21,2)]))) (.cut 4 ⟨0,111,400⟩ (.cut 2 ⟨72,91,2000⟩ (.cut 0 ⟨512,559,800⟩ (.stop [(7,82),(13,118),(14,293),(15,1000),(21,581)]) (.stop [(13,11),(14,35),(15,65),(21,100)])) (.stop [(7,1),(13,1),(14,4),(15,10),(21,8)])) (.stop [(7,14),(13,13),(15,100),(21,78)]))))) (.stop [(0,2),(7,2),(13,1),(14,2),(15,10)])) (.stop [(7,148),(13,161),(15,1000),(16,725),(21,859)])) (.stop [(10,4),(13,7),(14,10),(17,2)])) (.cut 4 ⟨0,111,200⟩ (.cut 3 ⟨160,251,800⟩ (.cut 1 ⟨304,402,3000⟩ (.stop [(13,7),(14,14),(15,100),(21,50)]) (.stop [(13,1),(14,7),(21,10)])) (.stop [(10,4),(12,2),(13,3),(14,10),(19,1)])) (.stop [(10,1),(12,2),(14,1),(15,6),(19,10)]))) (.stop [(10,1)])) (.stop [(7,160),(8,129),(13,162),(21,1000)])) (.stop [(12,1)])) (.stop [(0,8),(7,9),(13,10),(18,1),(21,1)])) (.stop [(0,5),(6,10),(9,2),(12,5)])) (.stop [(12,1)])) (.stop [(10,1)]))) (.stop [(12,1)]))

set_option maxHeartbeats 1000000000 in
private theorem wing_branchA_ok : PairedBoxes.check wing_branchAP wingRoot wing_branchAT = true := by
  decide +kernel

set_option maxHeartbeats 1000000000 in
private theorem wing_branchB_ok : PairedBoxes.check wing_branchBP wingRoot wing_branchBT = true := by
  decide +kernel

private def coord2992 (q s d G r η : F) : Nat → F
  | 0 => q | 1 => s | 2 => d | 3 => G | 4 => r | 5 => η | _ => 0

private def wingState (q s d G r : F) : State F :=
  let g := s * G
  let x := s * (G + r) / 2
  let α := x + (1/2 - d) * s
  ⟨d, s, q, g, x, α, s - α⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 800000 in
private theorem val_wp_K_nn (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_K_nn = 6 * ((1 - q) * G - 2 * d) := by
  dsimp only [wp_K_nn, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_K_ub (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_K_ub = 6 * (100 * (13/100 - ((1 - q) * G - 2 * d))) := by
  dsimp only [wp_K_ub, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_ds_lo (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_ds_lo = 6 * (125 * (d - 27/125 * s)) := by
  dsimp only [wp_ds_lo, Function.comp_apply, coord2992, project, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 800000 in
private theorem val_wp_ds_hi (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_ds_hi = 6 * (s - d) := by
  dsimp only [wp_ds_hi, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_w_nn (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_w_nn = 6 * (2 * (1/2 + d - (G + r)/2)) := by
  dsimp only [wp_w_nn, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_eta_ub (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_eta_ub = 6 * (2 * (1/2 + d - (G + r)/2 - η)) := by
  dsimp only [wp_eta_ub, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_k_ub (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_k_ub = 6 * (3 * (s * G + 2/3 * d - s * r)) := by
  dsimp only [wp_k_ub, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_V_nn (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_V_nn = 6 * (2 * ((q - 3*s) * (G + r)/2 - d - r * ((1/2 - (3/2 - d)*s) - (1 - q)*(1/2 + s*(G + r)/2)))) := by
  dsimp only [wp_V_nn, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_S_nn (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_S_nn = 6 * (4 * ((1 - q) * (s*(G + r)/2) + (d + s*(G + (G + r)/2)) * (3*s - (1 - q) + ((1/2 - (3/2 - d)*s) - q*(1/2 - d - s*G))) - (3*(s*(G + r)/2) + d)*s)) := by
  dsimp only [wp_S_nn, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_E_nn (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_E_nn = 6 * (2 * (q * (3*s - (1 - q) + ((1/2 - (3/2 - d)*s) - q*(1/2 - d - s*G))) - (2*q - 1) * (s*(G + r)/2 + (1/2 - d)*s))) := by
  dsimp only [wp_E_nn, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_E_ub (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_E_ub = 6 * (2 * ((1 - q) * (q * (2*(2*q - 1)*(s*(1/2 + d - (G + r)/2)) - (3*s - (1 - q) + ((1/2 - (3/2 - d)*s) - q*(1/2 - d - s*G)))) + (2*q - 1)*(s*(G + r)/2 + (1/2 - d)*s)) + q*q*s*((1 - q)*G - 2*d))) := by
  dsimp only [wp_E_ub, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_mix (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_mix = 6 * (2 * (q * G / 2 - d - (3 * (G + r)/2 - r * ((3/2 - d) + (1 - q) * (G + r)/2)) * s)) := by
  dsimp only [wp_mix, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_jW_nn (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_jW_nn = 6 * (4 * ((1/2 - d + (G + r)/2) * ((3/2 - d)*s - d - s*G - s*(G - 2*d) - s*(1/2 - d + (G + r)/2)) - (G - 2*d) * s * (1/2 + d - (G + r)/2))) := by
  dsimp only [wp_jW_nn, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_jW_del (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_jW_del = 6 * (4 * (((1/2 - d + (G + r)/2) * ((3/2 - d)*s - d - s*G - s*(G - 2*d) - s*(1/2 - d + (G + r)/2)) - (G - 2*d) * s * (1/2 + d - (G + r)/2)) - (1/2 - d + (G + r)/2 - (G - 2*d)) * s * η)) := by
  dsimp only [wp_jW_del, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_sp1 (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_sp1 = 6 * (2 * ((1 - q) * ((q - 3*s)*(G + r)/2 - d) - r*(1 - η)*s*(2*q - 1) - (1 - q)*(2*q - 1)*((d + s*(G + (G + r)/2))*(1/2 + d - (G + r)/2 - η) - ((1/2 - d + (G + r)/2)*((3/2 - d)*s - d - s*G - s*(G - 2*d) - s*(1/2 - d + (G + r)/2)) - (G - 2*d)*s*(1/2 + d - (G + r)/2) + ((G - 2*d) + 3*(1/2 + d - (G + r)/2))*s*η)) + (1 - q)*(1 - q)*(1/2 + d - (G + r)/2)*s*((1 - q)*G - 2*d))) := by
  dsimp only [wp_sp1, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_sp2 (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_sp2 = 6 * (4 * (2*q*(1 - q)*((1 - q)*(s*(G + r)/2) + (d + s*(G + (G + r)/2))*(3*s - (1 - q) + ((1/2 - (3/2 - d)*s) - q*(1/2 - d - s*G))) - (3*(s*(G + r)/2) + d)*s) - (1 - q)*(d + s*(G + (G + r)/2))*(q*(3*s - (1 - q) + ((1/2 - (3/2 - d)*s) - q*(1/2 - d - s*G))) - (2*q - 1)*(s*(G + r)/2 + (1/2 - d)*s) - (2*q - 1)*s*η) + 2*q*q*(d + s*(G + (G + r)/2))*s*((1 - q)*G - 2*d) + (1 - q)*((1 - q)*s*(1/2 + d - (G + r)/2)*s*((1 - q)*G - 2*d) + (2*q - 1)*(s*(1/2 - d + (G + r)/2)*((3/2 - d)*s - d - s*G - s*(G - 2*d) - s*(1/2 - d + (G + r)/2)) - (G - 2*d)*s*s*(1/2 + d - (G + r)/2) + ((G - 2*d) + 3*(1/2 + d - (G + r)/2))*s*s*η)))) := by
  dsimp only [wp_sp2, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_sp3 (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_sp3 = 6 * (4 * (2*(1 - q)*((q - 3*s)*(s*(G + r)/2) - d*s) - 2*s*r*(s - s*η)*(2*q - 1) - 2*(2*q - 1)*(d + s*(G + (G + r)/2))*s*(1/2 + d - (G + r)/2 - η) + (d + s*(G + (G + r)/2))*(q*(3*s - (1 - q) + ((1/2 - (3/2 - d)*s) - q*(1/2 - d - s*G))) - (2*q - 1)*(s*(G + r)/2 + (1/2 - d)*s)) + ((1 - q)*s*(1/2 + d - (G + r)/2)*s*((1 - q)*G - 2*d) + (2*q - 1)*(s*(1/2 - d + (G + r)/2)*((3/2 - d)*s - d - s*G - s*(G - 2*d) - s*(1/2 - d + (G + r)/2)) - (G - 2*d)*s*s*(1/2 + d - (G + r)/2) + ((G - 2*d) + 3*(1/2 + d - (G + r)/2))*s*s*η)))) := by
  dsimp only [wp_sp3, Function.comp_apply, coord2992, project, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 800000 in
private theorem val_wp_del_le (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_del_le = 6 * ((1 - q) * G - 2 * d - (2 * q - 1) * η) := by
  dsimp only [wp_del_le, Function.comp_apply, coord2992, project, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 800000 in
private theorem val_wp_del_ge (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_del_ge = 6 * ((2 * q - 1) * η - ((1 - q) * G - 2 * d)) := by
  dsimp only [wp_del_ge, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_buy1 (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_buy1 = 6 * (2 * (s*(1 + (1/2 - d + (G + r)/2) - η)*((1 - q)*G - 2*d) - η*((2*q - 1)*s*(1 + (1/2 - d + (G + r)/2) - η) + (1 - q)*(((1/2 - (3/2 - d)*s) - (1 - q)*(1/2 + s*(G + r)/2)) - (q - 3*s))))) := by
  dsimp only [wp_buy1, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_buy2 (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_buy2 = 6 * (2 * ((s*(1 + (1/2 - d + (G + r)/2) - η) + (1 - q)*s*(1/2 - d + (G + r)/2))*((1 - q)*G - 2*d) - (2*q - 1)*η*(s*(1 + (1/2 - d + (G + r)/2) - η) + ((3/2 - d)*s - d - s*G) + s*(1/2 - d + (G + r)/2) - 3*s))) := by
  dsimp only [wp_buy2, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_buy3 (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_buy3 = 6 * (2 * ((q*s*(1 + (1/2 - d + (G + r)/2) - η) + (1 - q)*(1 - q)*s*(1/2 - d + (G + r)/2))*((1 - q)*G - 2*d) - (2*q - 1)*η*(q*s*(1 + (1/2 - d + (G + r)/2) - η) + q*(1 - q)*(1/2 - d - s*G - 1) + (1 - q)*s*(1/2 - d + (G + r)/2)))) := by
  dsimp only [wp_buy3, Function.comp_apply, coord2992, project, value]
  grind only

set_option maxHeartbeats 800000 in
private theorem val_wp_buy4 (q s d G r η : F) :
    value (coord2992 q s d G r η ∘ project) wp_buy4 = 6 * (2 * ((q*q*s*(1 + (1/2 - d + (G + r)/2) - η) + (1 - q)*(1 - q)*(1 - q)*s*(1/2 - d + (G + r)/2))*((1 - q)*G - 2*d) - (2*q - 1)*η*(q*q*s*(1 + (1/2 - d + (G + r)/2) - η) + q*(1 - q)*((1/2 - (3/2 - d)*s) - (1 - 3*s)) + (1 - q)*(1 - q)*s*(1/2 - d + (G + r)/2)))) := by
  dsimp only [wp_buy4, Function.comp_apply, coord2992, project, value]
  grind only


/-- Exact monotonicity reduction of `2992` to the lower bottom boundary `b = α`,
`w = s - α`. Every `WingOther` and `SpreadBills` inequality is preserved
(with exact cancellation of `M * (b - α)` in all three spread bills, and
monotone weakening of all four `buy` bills whenever `K / T ≤ δ`). -/
private theorem wingReduceAtAlpha {p : State F} {δ : F}
    (other : WingOther p δ) (bills : SpreadBills p δ (spreadCap p δ)) :
    let p' : State F := { p with b := p.α, w := p.s - p.α }
    WingOther p' δ ∧ SpreadBills p' δ (spreadCap p' δ) := by
  obtain ⟨qb, dsb, db, kb, rkb, sp, scap, sbw, ab, wn, kub, vnn, snn, enn, eub, mix,
    delb, jwnn, jwdel, buy1, buy2, buy3, buy4⟩ := other
  obtain ⟨sp1, sp2, sp3⟩ := bills
  let p' : State F := { p with b := p.α, w := p.s - p.α }
  let Δ := p.b - p.α
  have Δn : 0 ≤ Δ := by dsimp [Δ]; grind only
  have qp : 0 < p.q := by have := qb.1; grind only
  have ap : 0 < p.A := by change 0 < 1 - p.q; have := qb.2; grind only
  have tp : 0 < p.T := by change 0 < 2 * p.q - 1; have := qb.1; grind only
  have kn : 0 ≤ unseen p := by
    have := kb.1; have := scaledDiv (unseen p) sp
    have := OrderedRing.mul_nonneg (Std.le_of_lt sp) kb.1; grind only
  have d0 : 0 ≤ δ := delb.1
  have wb : p'.w = p.w + Δ := by dsimp [p', Δ]; grind only
  have gW : gWing p' = gWing p - Δ := by
    dsimp [p', Δ, gWing, State.e, State.α, State.D, State.c, State.β]; grind only
  have jW : jWing p' = jWing p + p.M * Δ := by
    dsimp [p', Δ, jWing, gWing, State.e, State.M, State.α, State.D, State.m, State.c, State.β]
    grind only
  have Mp : 0 ≤ p.M := by
    have := kb.1; have := db.1; have := rkb.1
    have kp := OrderedRing.mul_nonneg (Std.le_of_lt sp) rkb.1
    have kss := scaledDiv p.k sp
    have gn : 0 ≤ p.g := by
      apply Std.not_lt.mp; intro neg
      have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Std.le_of_lt ap) (Std.le_of_lt neg)
      have := OrderedRing.mul_pos (show 0 < p.d by grind only) sp
      dsimp [unseen] at kn; grind only
    have xk : p.x = (p.g + p.k) / 2 := by
      dsimp [State.k, State.D, State.t]; grind only
    dsimp [State.M, State.D, State.m]
    grind only
  have MΔ : 0 ≤ p.M * Δ := OrderedRing.mul_nonneg Mp Δn
  -- Exact E, Pcap shifts
  have Eshift : p'.E = p.E + p.T * Δ / p.q := by
    dsimp [p', Δ, State.E, State.A, State.T, State.Γ, State.c, State.β, State.m]
    rw [Field.div_eq_mul_inv (a := p.α), Field.div_eq_mul_inv (a := p.b),
        Field.div_eq_mul_inv (a := (2 * p.q - 1) * (p.b - p.α))]
    grind only
  have Pshift : spreadCap p' δ = spreadCap p δ + Δ * (p.A * unseen p / p.T + p.M + 2 * δ) := by
    dsimp only [spreadCap]
    rw [wb, gW, jW]
    have hA' : p'.A = p.A := rfl
    have hT' : p'.T = p.T := rfl
    have hK' : unseen p' = unseen p := rfl
    rw [hA', hT', hK']
    rw [Field.div_eq_mul_inv (b := p.T), Field.div_eq_mul_inv (b := p.T),
        Field.div_eq_mul_inv (b := p.T)]
    grind only
  have extraN : 0 ≤ Δ * (p.A * unseen p + 2 * p.T * δ) := by
    have := OrderedRing.mul_nonneg (Std.le_of_lt ap) kn
    have := OrderedRing.mul_nonneg (Std.le_of_lt tp) d0
    exact OrderedRing.mul_nonneg Δn (by grind only)
  -- Buy monotonicity helper: when K/T ≤ δ, reducing b by Δ ≥ 0 weakens buy
  have buyMono : ∀ (cR cl tot D0 : F), 0 ≤ cR → 0 ≤ cl →
      (δ ≤ unseen p / p.T ∨
        δ * (cR * (p.s + p.b - δ) + D0 + cl * p.b - tot) ≤
        (cR * (p.s + p.b - δ) + p.A * (cl * p.b)) * unseen p / p.T) →
      (δ ≤ unseen p / p.T ∨
        δ * (cR * (p.s + p.α - δ) + D0 + cl * p.α - tot) ≤
        (cR * (p.s + p.α - δ) + p.A * (cl * p.α)) * unseen p / p.T) := by
    intro cR cl tot D0 hR hL hb
    rcases hb with lo | hi
    · exact .inl lo
    · by_cases small : δ ≤ unseen p / p.T
      · exact .inl small
      · right
        have ge : unseen p / p.T ≤ δ := by grind only
        have KTn : 0 ≤ unseen p / p.T := by
          have := Field.IsOrdered.inv_pos_iff.mpr tp
          rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg kn (Std.le_of_lt this)
        have a1 : p.A ≤ 1 := by change 1 - p.q ≤ 1; grind only
        have geA : p.A * (unseen p / p.T) ≤ δ := by
          have := OrderedRing.mul_le_mul_of_nonneg_right a1 KTn; grind only
        have m1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg Δn hR) (show 0 ≤ δ - unseen p / p.T by grind only)
        have m2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg Δn hL) (show 0 ≤ δ - p.A * (unseen p / p.T) by grind only)
        have eq1 : (cR * (p.s + p.b - δ) + p.A * (cl * p.b)) * unseen p / p.T =
            (cR * (p.s + p.b - δ) + p.A * (cl * p.b)) * (unseen p / p.T) := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
        have eq2 : (cR * (p.s + p.α - δ) + p.A * (cl * p.α)) * unseen p / p.T =
            (cR * (p.s + p.α - δ) + p.A * (cl * p.α)) * (unseen p / p.T) := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
        rw [eq1] at hi; rw [eq2]
        dsimp [Δ] at m1 m2; grind only
  have iAp : 0 ≤ 1 / p.A := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul]; exact Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ap)
  have iqp : 0 ≤ 1 / p.q := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul]; exact Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr qp)
  have TA_nn : 0 ≤ p.T / p.A := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg (Std.le_of_lt tp) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ap))
  have qA_nn : 0 ≤ p.q / p.A := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg (Std.le_of_lt qp) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ap))
  have Aq_nn : 0 ≤ p.A / p.q := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg (Std.le_of_lt ap) (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr qp))
  constructor
  · -- WingOther p' δ
    refine ⟨qb, dsb, db, kb, rkb, sp, scap, by dsimp [p']; grind only, Std.le_refl _,
      by rw [wb]; grind only, kub, vnn, snn, ?_, ?_, mix, ⟨d0, by rw [wb]; have := delb.2; grind only⟩,
      by rw [jW]; grind only, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Eshift]
      have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt tp) Δn)
        (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr qp))
      rw [Field.div_eq_mul_inv]; grind only
    · rw [Eshift, wb]
      have h2q : 0 ≤ 2 * p.q - 1 := Std.le_of_lt tp
      have diff := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt tp) Δn)
        (OrderedRing.mul_nonneg h2q (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr qp)))
      have qne : p.q ≠ 0 := by grind only
      have qcancel : (2 * p.q - 1) * p.q⁻¹ = 2 - p.q⁻¹ := by
        have := Field.mul_inv_cancel qne; grind only
      have step : p.T * Δ / p.q ≤ 2 * p.T * Δ := by
        rw [Field.div_eq_mul_inv (a := p.T * Δ)]
        have : 2 * p.T * Δ - p.T * Δ * p.q⁻¹ = p.T * Δ * ((2 * p.q - 1) * p.q⁻¹) := by
          rw [qcancel]; grind only
        grind only
      change p.E + p.T * Δ / p.q ≤ 2 * p.T * (p.w + Δ) + p.q * unseen p / p.A
      grind only
    · have : p'.b - gWing p' = p.b - gWing p := by
        dsimp [p', gWing, State.e, State.α, State.D, State.c, State.β]; grind only
      rw [this, jW]; grind only
    · -- buy1
      have h1 := buyMono (p.T / p.A) 0 p.N p.Z TA_nn (Std.le_refl _) (by
        have eqA : p.T * (p.s + p.b - δ) / p.A = (p.T / p.A) * (p.s + p.b - δ) := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
        simpa only [eqA, Semiring.zero_mul] using buy1)
      have eqA' : p.T * (p.s + p.α - δ) / p.A = (p.T / p.A) * (p.s + p.α - δ) := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
      change δ ≤ unseen p / p.T ∨
        δ * (p.T * (p.s + p.α - δ) / p.A + p.Z + 0 - p.N) ≤
        (p.T * (p.s + p.α - δ) / p.A + p.A * 0) * unseen p / p.T
      simpa only [eqA', Semiring.zero_mul] using h1
    · -- buy2
      have h2 := buyMono 1 1 (3 * p.s) (p.m - p.c) (by grind only) (by grind only) (by
        simpa only [Semiring.one_mul] using buy2)
      change δ ≤ unseen p / p.T ∨
        δ * ((p.s + p.α - δ) + (p.m - p.c) + p.α - 3 * p.s) ≤
        ((p.s + p.α - δ) + p.A * p.α) * unseen p / p.T
      simpa only [Semiring.one_mul] using h2
    · -- buy3
      have h3 := buyMono (1 / p.A) (1 / p.q) 1 p.m iAp iqp (by
        have e1 : (p.s + p.b - δ) / p.A = (1 / p.A) * (p.s + p.b - δ) := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
        have e2 : p.b / p.q = (1 / p.q) * p.b := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
        simpa only [e1, e2] using buy3)
      have e1' : (p.s + p.α - δ) / p.A = (1 / p.A) * (p.s + p.α - δ) := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
      have e2' : p.α / p.q = (1 / p.q) * p.α := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
      change δ ≤ unseen p / p.T ∨
        δ * ((p.s + p.α - δ) / p.A + p.m + p.α / p.q - 1) ≤
        ((p.s + p.α - δ) / p.A + p.A * (p.α / p.q)) * unseen p / p.T
      simpa only [e1', e2'] using h3
    · -- buy4
      have h4 := buyMono (p.q / p.A) (p.A / p.q) (1 - 3 * p.s) p.c qA_nn Aq_nn (by
        have e1 : p.q * (p.s + p.b - δ) / p.A = (p.q / p.A) * (p.s + p.b - δ) := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
        have e2 : p.A * p.b / p.q = (p.A / p.q) * p.b := by
          rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
        simpa only [e1, e2] using buy4)
      have e1' : p.q * (p.s + p.α - δ) / p.A = (p.q / p.A) * (p.s + p.α - δ) := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
      have e2' : p.A * p.α / p.q = (p.A / p.q) * p.α := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
      change δ ≤ unseen p / p.T ∨
        δ * (p.q * (p.s + p.α - δ) / p.A + p.c + p.A * p.α / p.q - (1 - 3 * p.s)) ≤
        (p.q * (p.s + p.α - δ) / p.A + p.A * (p.A * p.α / p.q)) * unseen p / p.T
      simpa only [e1', e2'] using h4
  · -- SpreadBills p' δ (spreadCap p' δ)
    have hq : p.q ≠ 0 := by grind only
    have hTP : p.T * (Δ * (p.A * unseen p / p.T + p.M + 2 * δ)) =
        Δ * (p.A * unseen p + 2 * p.T * δ) + p.T * p.M * Δ := by
      have c1 : p.T * (p.A * unseen p / p.T) = p.A * unseen p := scaledDiv _ tp
      grind only
    refine ⟨?_, ?_, ?_⟩
    · -- sp1: exact M*Δ cancellation!
      change p.k * (p.s - δ) * p.T / p.A + p.T * (p.M * (p'.w - δ) - spreadCap p' δ) ≤ p.V₀
      rw [wb, Pshift]
      have : p.T * (p.M * (p.w + Δ - δ) - (spreadCap p δ + Δ * (p.A * unseen p / p.T + p.M + 2 * δ))) =
          p.T * (p.M * (p.w - δ) - spreadCap p δ) - Δ * (p.A * unseen p + 2 * p.T * δ) := by
        grind only
      grind only
    · -- sp2: exact M*(T/(2q))*Δ cancellation!
      change p.M * (p'.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A) / 2 -
          p.T * spreadCap p' δ / (2 * p.q) ≤ _
      rw [Eshift, Pshift]
      have exq : 0 ≤ Δ * (p.A * unseen p + 2 * p.T * δ) / (2 * p.q) := by
        rw [Field.div_eq_mul_inv]
        exact OrderedRing.mul_nonneg extraN (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (by grind only : 0 < 2 * p.q)))
      have diff : p.M * (p.T * Δ / p.q) / 2 -
          p.T * (Δ * (p.A * unseen p / p.T + p.M + 2 * δ)) / (2 * p.q) =
          -(Δ * (p.A * unseen p + 2 * p.T * δ) / (2 * p.q)) := by
        apply cancelPosEq (show 0 < 2 * p.q by grind only)
        have c2 := scaledDiv (p.M * (p.T * Δ / p.q)) (show (0 : F) < 2 by grind only)
        have cq := scaledDiv (p.T * Δ) qp
        have c2q1 := scaledDiv (p.T * (Δ * (p.A * unseen p / p.T + p.M + 2 * δ))) (show 0 < 2 * p.q by grind only)
        have c2q2 := scaledDiv (Δ * (p.A * unseen p + 2 * p.T * δ)) (show 0 < 2 * p.q by grind only)
        have h1 : (2 * p.q) * (p.M * (p.T * Δ / p.q) / 2) = p.M * (p.T * Δ) := by
          have := congrArg (p.q * ·) c2
          have := congrArg (p.M * ·) cq
          grind only
        have h2 : (2 * p.q) * (p.M * (p.T * Δ / p.q) / 2 -
            p.T * (Δ * (p.A * unseen p / p.T + p.M + 2 * δ)) / (2 * p.q)) =
            (2 * p.q) * (p.M * (p.T * Δ / p.q) / 2) -
            (2 * p.q) * (p.T * (Δ * (p.A * unseen p / p.T + p.M + 2 * δ)) / (2 * p.q)) := by grind only
        have h3 : (2 * p.q) * (-(Δ * (p.A * unseen p + 2 * p.T * δ) / (2 * p.q))) =
            -((2 * p.q) * (Δ * (p.A * unseen p + 2 * p.T * δ) / (2 * p.q))) := by grind only
        rw [h2, h3, h1, c2q1, c2q2, hTP]; grind only
      have split1 : p.M * (p.E + p.T * Δ / p.q - p.T * δ / p.q - 2 * p.q * unseen p / p.A) / 2 =
          p.M * (p.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A) / 2 + p.M * (p.T * Δ / p.q) / 2 := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
      have split2 : p.T * (spreadCap p δ + Δ * (p.A * unseen p / p.T + p.M + 2 * δ)) / (2 * p.q) =
          p.T * spreadCap p δ / (2 * p.q) + p.T * (Δ * (p.A * unseen p / p.T + p.M + 2 * δ)) / (2 * p.q) := by
        rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
      have hA : p'.A = p.A := rfl
      have hM : p'.M = p.M := rfl
      have hΓ : p'.Γ = p.Γ := rfl
      rw [split1, split2, hA, hM, hΓ]
      grind only
    · -- sp3: exact -T*M*Δ + (T*M/2)*Δ + (T*M/2)*Δ = 0 cancellation!
      change p.k * (p.s - δ) * p.T + p.T * (p.M * (p'.w - δ)) - p.q * p.M * p'.E / 2 -
          p.T * spreadCap p' δ / 2 ≤ p.A * p.V₀
      rw [wb, Eshift, Pshift]
      have qcancel : p.q * (p.T * Δ / p.q) = p.T * Δ := scaledDiv _ qp
      have diff : p.T * (p.M * (p.w + Δ - δ)) - p.q * p.M * (p.E + p.T * Δ / p.q) / 2 -
          p.T * (spreadCap p δ + Δ * (p.A * unseen p / p.T + p.M + 2 * δ)) / 2 =
          p.T * (p.M * (p.w - δ)) - p.q * p.M * p.E / 2 - p.T * spreadCap p δ / 2 -
          Δ * (p.A * unseen p + 2 * p.T * δ) / 2 := by
        apply cancelPosEq (show (0 : F) < 2 by grind only)
        have c1 := scaledDiv (p.q * p.M * (p.E + p.T * Δ / p.q)) (show (0 : F) < 2 by grind only)
        have c2 := scaledDiv (p.T * (spreadCap p δ + Δ * (p.A * unseen p / p.T + p.M + 2 * δ))) (show (0 : F) < 2 by grind only)
        have c3 := scaledDiv (p.q * p.M * p.E) (show (0 : F) < 2 by grind only)
        have c4 := scaledDiv (p.T * spreadCap p δ) (show (0 : F) < 2 by grind only)
        have c5 := scaledDiv (Δ * (p.A * unseen p + 2 * p.T * δ)) (show (0 : F) < 2 by grind only)
        have hM := congrArg (p.M * ·) qcancel
        grind only
      have ex2 : 0 ≤ Δ * (p.A * unseen p + 2 * p.T * δ) / 2 := by
        rw [Field.div_eq_mul_inv]
        exact OrderedRing.mul_nonneg extraN (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0 : F) < 2)))
      grind only

set_option maxHeartbeats 1200000 in
/-- Core `2992` empty-box theorem at the reduced boundary `b = α`. -/
private theorem wingAtAlphaEmpty {p : State F} {δ : F}
    (eqb : p.b = p.α) (eqw : p.w = p.s - p.α)
    (other : WingOther p δ) (bills : SpreadBills p δ (spreadCap p δ)) : False := by
  obtain ⟨qb, dsb, db, kb, rkb, sp, scap, sbw, ab, wn, kub, vnn, snn, enn, eub, mix,
    delb, jwnn, jwdel, buy1, buy2, buy3, buy4⟩ := other
  obtain ⟨sp1, sp2, sp3⟩ := bills
  let q := p.q; let s := p.s; let d := p.d
  let G := p.g / s; let r := p.k / s; let η := δ / s
  have g_eq : s * G = p.g := scaledDiv _ sp
  have k_eq : s * r = p.k := scaledDiv _ sp
  have δ_eq : s * η = δ := scaledDiv _ sp
  have x_eq : p.x = s * (G + r) / 2 := by
    have : p.k = 2 * p.x - p.g := by dsimp [State.k, State.D, State.t]; grind only
    grind only
  have qp : 0 < q := by have := qb.1; grind only
  have ap : 0 < 1 - q := by have := qb.2; grind only
  have tp : 0 < 2 * q - 1 := by have := qb.1; grind only
  have ds_eq : s * (d / s) = d := scaledDiv _ sp
  have K_eq : unseen p = s * ((1 - q) * G - 2 * d) := by
    dsimp [unseen, State.A]; rw [← g_eq]; grind only
  have Ks_eq : unseen p / s = (1 - q) * G - 2 * d := by
    apply cancelPosEq sp; rw [scaledDiv _ sp, K_eq]
  -- Box bounds for (q, s, d, G, r, η)
  have s_lo : 9/250 ≤ s := by
    have := OrderedRing.mul_le_mul_of_nonneg_left dsb.2 (Std.le_of_lt sp)
    rw [ds_eq] at this; have := db.1; grind only
  have d_lo_s : 27/125 * s ≤ d := by
    have := OrderedRing.mul_le_mul_of_nonneg_left dsb.1 (Std.le_of_lt sp)
    rw [ds_eq] at this; grind only
  have d_hi_s : d ≤ s := by
    have := OrderedRing.mul_le_mul_of_nonneg_left dsb.2 (Std.le_of_lt sp)
    rw [ds_eq] at this; grind only
  have G_lo : 1/5 ≤ G := by
    have hK : 2 * d ≤ (1 - q) * G := by rw [Ks_eq] at kb; have := kb.1; grind only
    have Ahi : 1 - q ≤ 9/25 := by have := qb.1; grind only
    have Gn : 0 ≤ G := by
      apply Std.not_lt.mp; intro neg
      have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Std.le_of_lt ap) (Std.le_of_lt neg)
      have := db.1; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_right Ahi Gn
    have := db.1; grind only
  have r_lo : 0 ≤ r := rkb.1
  have r_hi : r ≤ 111/100 := rkb.2
  have w_eq_norm : p.w = s * (1/2 + d - (G + r) / 2) := by
    rw [eqw]; dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
  have G_hi : G ≤ 111/100 := by
    have wnn : 0 ≤ 1/2 + d - (G + r) / 2 := unscale sp (by rw [← w_eq_norm]; exact wn)
    have := db.2; grind only
  have η_lo : 0 ≤ η := unscale sp (by rw [δ_eq]; exact delb.1)
  have η_hi_w : η ≤ 1/2 + d - (G + r) / 2 := by
    apply cancelPos sp; rw [δ_eq, ← w_eq_norm]; exact delb.2
  have η_hi : η ≤ 1/2 := by
    have hK : 2 * d ≤ (1 - q) * G := by rw [Ks_eq] at kb; have := kb.1; grind only
    have Ahi : 1 - q ≤ 9/25 := by have := qb.1; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_right Ahi (show 0 ≤ G by grind only)
    grind only
  have box : ∀ i, inside (wingRoot i) (coord2992 q s d G r η i) := by
    intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (_ | i)))))
    all_goals simp only [wingRoot, coord2992, inside] <;>
      first | (have := qb.1; have := qb.2; grind only)
            | (have := db.1; have := db.2; grind only)
            | grind only
  -- Common nonnegativity of the 17 shared base rows
  have baseNN : ∀ p_row ∈ [wp_K_nn, wp_K_ub, wp_ds_lo, wp_ds_hi, wp_w_nn, wp_eta_ub,
      wp_k_ub, wp_V_nn, wp_S_nn, wp_E_nn, wp_E_ub, wp_mix, wp_jW_nn, wp_jW_del,
      wp_sp1, wp_sp2, wp_sp3],
      0 ≤ value (coord2992 q s d G r η ∘ project) p_row := by
    intro row hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [val_wp_K_nn]; rw [Ks_eq] at kb; have := kb.1; grind only
    · rw [val_wp_K_ub]; rw [Ks_eq] at kb; have := kb.2; grind only
    · rw [val_wp_ds_lo]; grind only
    · rw [val_wp_ds_hi]; grind only
    · rw [val_wp_w_nn]; have := unscale sp (by rw [← w_eq_norm]; exact wn); grind only
    · rw [val_wp_eta_ub]; grind only
    · rw [val_wp_k_ub]; rw [g_eq, k_eq]; grind only
    · rw [val_wp_V_nn]
      apply unscale sp
      dsimp [State.V, State.V₀, State.N, State.Z, State.c, State.β, State.A, State.D] at vnn
      rw [x_eq, ← k_eq] at vnn; grind only
    · rw [val_wp_S_nn]
      dsimp [State.A, State.M, State.D, State.m, State.Γ, State.c, State.β] at snn
      rw [x_eq, ← g_eq] at snn; grind only
    · rw [val_wp_E_nn]
      have hqE := OrderedRing.mul_nonneg (Std.le_of_lt qp) enn
      dsimp [State.E, State.A, State.Γ, State.c, State.β, State.m, State.T] at hqE
      have cb : q * (p.b / q) = p.b := scaledDiv _ qp
      have pb_eq : p.b = s * (G + r) / 2 + (1/2 - d) * s := by
        rw [eqb]; dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
      have hqE' : q * (3 * s - (1 - q) + (1/2 - (3/2 - d) * s - q * (1/2 - d - p.g)) -
          (2 * q - 1) * (p.b / q)) =
          q * (3 * s - (1 - q) + (1/2 - (3/2 - d) * s - q * (1/2 - d - p.g))) -
          (2 * q - 1) * p.b := by
        have := congrArg ((2 * q - 1) * ·) cb; grind only
      rw [hqE', pb_eq, ← g_eq] at hqE; grind only
    · rw [val_wp_E_ub]
      have h1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt ap) (Std.le_of_lt qp))
        (show 0 ≤ 2 * p.T * p.w + p.q * unseen p / p.A - p.E by grind only)
      have cA : (1 - q) * (q * unseen p / (1 - q)) = q * unseen p := scaledDiv _ ap
      have cb : q * (p.b / q) = p.b := scaledDiv _ qp
      have pb_eq : p.b = s * (G + r) / 2 + (1/2 - d) * s := by
        rw [eqb]; dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
      dsimp [State.T, State.A, State.E, State.Γ, State.c, State.β, State.m] at h1
      have hqE : q * ((3 * s - (1 - q) + (1/2 - (3/2 - d) * s - q * (1/2 - d - p.g))) -
          (2 * q - 1) * (p.b / q)) =
          q * (3 * s - (1 - q) + (1/2 - (3/2 - d) * s - q * (1/2 - d - p.g))) -
          (2 * q - 1) * p.b := by
        have := congrArg ((2 * q - 1) * ·) cb; grind only
      have : (1 - q) * q * (2 * (2 * q - 1) * p.w + q * unseen p / (1 - q) -
          (3 * s - (1 - q) + (1/2 - (3/2 - d) * s - q * (1/2 - d - p.g)) - (2 * q - 1) * (p.b / q))) =
          (1 - q) * (q * (2 * (2 * q - 1) * p.w - (3 * s - (1 - q) + (1/2 - (3/2 - d) * s - q * (1/2 - d - p.g)))) +
            (2 * q - 1) * p.b) + q * q * unseen p := by
        have := congrArg (q * ·) cA
        have := congrArg ((1 - q) * ·) hqE
        grind only
      rw [this, pb_eq, w_eq_norm, K_eq, ← g_eq] at h1; grind only
    · rw [val_wp_mix]
      have x_div : p.x / s = (G + r) / 2 := by apply cancelPosEq sp; rw [scaledDiv _ sp, x_eq]; grind only
      dsimp [State.β, State.A] at mix
      rw [x_div, x_eq, ← k_eq, ← g_eq] at mix
      have := unscale sp (show 0 ≤ s * (q * G / 2 - d - (3 * (G + r) / 2 - r * (3/2 - d + (1 - q) * ((G + r) / 2))) * s) by grind only)
      grind only
    · rw [val_wp_jW_nn]
      dsimp [jWing, gWing, State.e, State.m, State.c, State.β] at jwnn
      rw [eqb, w_eq_norm] at jwnn
      have al_eq : p.α = s * (1/2 - d + (G + r) / 2) := by
        dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
      rw [al_eq, ← g_eq] at jwnn
      have := unscale sp (show 0 ≤ s * ((1/2 - d + (G + r) / 2) *
          ((3/2 - d) * s - d - s * G - s * (G - 2 * d) - s * (1/2 - d + (G + r) / 2)) -
          (G - 2 * d) * s * (1/2 + d - (G + r) / 2)) by grind only)
      grind only
    · rw [val_wp_jW_del]
      dsimp [jWing, gWing, State.e, State.m, State.c, State.β] at jwdel
      rw [eqb, w_eq_norm, ← δ_eq] at jwdel
      have al_eq : p.α = s * (1/2 - d + (G + r) / 2) := by
        dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
      rw [al_eq, ← g_eq] at jwdel
      have := unscale sp (show 0 ≤ s * (((1/2 - d + (G + r) / 2) *
          ((3/2 - d) * s - d - s * G - s * (G - 2 * d) - s * (1/2 - d + (G + r) / 2)) -
          (G - 2 * d) * s * (1/2 + d - (G + r) / 2)) -
          (1/2 - d + (G + r) / 2 - (G - 2 * d)) * s * η) by grind only)
      grind only
    · rw [val_wp_sp1]
      have h1 := OrderedRing.mul_nonneg (Std.le_of_lt ap)
        (show 0 ≤ p.V₀ - p.k * (p.s - δ) * p.T / p.A - p.T * (p.M * (p.w - δ) - spreadCap p δ) by grind only)
      have cA : (1 - q) * (p.k * (p.s - δ) * p.T / (1 - q)) = p.k * (p.s - δ) * p.T := scaledDiv _ ap
      have cT : (2 * q - 1) * (p.w * (1 - q) * unseen p / (2 * q - 1)) = p.w * (1 - q) * unseen p := scaledDiv _ tp
      have al_eq : p.α = s * (1/2 - d + (G + r) / 2) := by
        dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
      dsimp [spreadCap, jWing, gWing, State.V₀, State.N, State.A, State.T, State.M,
        State.D, State.m, State.e, State.c, State.β] at h1 cA cT
      have hT_exp : (2 * q - 1) * (p.w * (1 - q) * unseen p / (2 * q - 1) +
          (p.b * (1/2 - d - p.g - (1/2 - (3/2 - d) * s) - (p.g - 2 * d * s) - p.b) -
            (p.g - 2 * d * s + p.b - p.α) * p.w) +
          (p.g - 2 * d * s + p.b - p.α + 3 * p.w) * δ) =
          p.w * (1 - q) * unseen p + (2 * q - 1) *
          (p.b * (1/2 - d - p.g - (1/2 - (3/2 - d) * s) - (p.g - 2 * d * s) - p.b) -
            (p.g - 2 * d * s + p.b - p.α) * p.w + (p.g - 2 * d * s + p.b - p.α + 3 * p.w) * δ) := by
        grind only
      have h1' : 0 ≤ (1 - q) * ((q - 3 * s) * p.x - d * s) - p.k * (s - δ) * (2 * q - 1) -
          (1 - q) * (2 * q - 1) * ((1/2 + p.x - (1/2 - d - p.g)) * (p.w - δ)) +
          (1 - q) * (p.w * (1 - q) * unseen p + (2 * q - 1) *
            (p.b * (1/2 - d - p.g - (1/2 - (3/2 - d) * s) - (p.g - 2 * d * s) - p.b) -
              (p.g - 2 * d * s + p.b - p.α) * p.w + (p.g - 2 * d * s + p.b - p.α + 3 * p.w) * δ)) := by
        have := congrArg ((1 - q) * ·) hT_exp; grind only
      rw [eqb, al_eq, w_eq_norm, K_eq, x_eq, ← g_eq, ← k_eq, ← δ_eq] at h1'
      have := unscale sp (show 0 ≤ s * ((1 - q) * ((q - 3 * s) * (G + r) / 2 - d) -
          r * (1 - η) * s * (2 * q - 1) -
          (1 - q) * (2 * q - 1) * ((d + s * (G + (G + r) / 2)) * (1/2 + d - (G + r) / 2 - η) -
            ((1/2 - d + (G + r) / 2) * ((3/2 - d) * s - d - s * G - s * (G - 2 * d) - s * (1/2 - d + (G + r) / 2)) -
              (G - 2 * d) * s * (1/2 + d - (G + r) / 2) + ((G - 2 * d) + 3 * (1/2 + d - (G + r) / 2)) * s * η)) +
          (1 - q) * (1 - q) * (1/2 + d - (G + r) / 2) * s * ((1 - q) * G - 2 * d)) by grind only)
      grind only
    · rw [val_wp_sp2]
      have h2 := OrderedRing.mul_nonneg
        (OrderedRing.mul_nonneg (show 0 ≤ 2 * q by grind only) (Std.le_of_lt ap))
        (show 0 ≤ (p.A * p.x + p.M * (3 * p.s - p.A + p.Γ) - (3 * p.x + p.d) * p.s) -
          p.M * (p.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A) / 2 +
          p.T * spreadCap p δ / (2 * p.q) by grind only)
      have c2q : (2 * q) * (p.T * spreadCap p δ / (2 * q)) = p.T * spreadCap p δ := scaledDiv _ (by grind only)
      have c2 : (2 : F) * (p.M * (p.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A) / 2) =
          p.M * (p.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A) := scaledDiv _ (by grind only)
      have cq1 : q * (p.b / q) = p.b := scaledDiv _ qp
      have cq2 : q * (p.T * δ / q) = p.T * δ := scaledDiv _ qp
      have cA : (1 - q) * (2 * q * unseen p / (1 - q)) = 2 * q * unseen p := scaledDiv _ ap
      have cT : (2 * q - 1) * (p.w * (1 - q) * unseen p / (2 * q - 1)) = p.w * (1 - q) * unseen p := scaledDiv _ tp
      have al_eq : p.α = s * (1/2 - d + (G + r) / 2) := by
        dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
      have hmid : (2 * q) * (1 - q) * (p.M * (p.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A) / 2) =
          (1 - q) * p.M * (q * (3 * s - (1 - q) + p.Γ) - p.T * p.b - p.T * δ) - 2 * q * q * p.M * unseen p := by
        have h1 : (2 * q) * (1 - q) * (p.M * (p.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A) / 2) =
            q * (1 - q) * (p.M * (p.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A)) := by
          have := congrArg (q * (1 - q) * ·) c2; grind only
        have h2 : q * (1 - q) * (p.E - p.T * δ / p.q - 2 * p.q * unseen p / p.A) =
            (1 - q) * (q * (3 * s - (1 - q) + p.Γ) - p.T * p.b - p.T * δ) - 2 * q * q * unseen p := by
          dsimp [State.E, State.A] at cA ⊢
          have := congrArg ((1 - q) * p.T * ·) cq1
          have := congrArg ((1 - q) * ·) cq2
          have := congrArg (q * ·) cA
          grind only
        rw [h1]
        have := congrArg (p.M * ·) h2; grind only
      have hcap : (2 * q) * (1 - q) * (p.T * spreadCap p δ / (2 * q)) =
          (1 - q) * (p.w * (1 - q) * unseen p + p.T * (jWing p + (gWing p + 3 * p.w) * δ)) := by
        have h1 := congrArg ((1 - q) * ·) c2q
        have h2 := congrArg ((1 - q) * ·) cT
        dsimp [spreadCap, State.A, State.T] at h1 h2 ⊢; grind only
      have h2' : 0 ≤ 2 * q * (1 - q) * (p.A * p.x + p.M * (3 * s - p.A + p.Γ) - (3 * p.x + d) * s) -
          (1 - q) * p.M * (q * (3 * s - (1 - q) + p.Γ) - p.T * p.b - p.T * δ) +
          2 * q * q * p.M * unseen p +
          (1 - q) * (p.w * (1 - q) * unseen p + p.T * (jWing p + (gWing p + 3 * p.w) * δ)) := by
        grind only
      dsimp [jWing, gWing, State.A, State.T, State.M, State.D, State.m, State.Γ, State.c, State.β, State.e] at h2'
      rw [eqb, al_eq, w_eq_norm, K_eq, x_eq, ← g_eq, ← δ_eq] at h2'
      grind only
    · rw [val_wp_sp3]
      have h3 := OrderedRing.mul_nonneg (show (0 : F) ≤ 2 by grind only)
        (show 0 ≤ p.A * p.V₀ - p.k * (p.s - δ) * p.T - p.T * (p.M * (p.w - δ)) +
          p.q * p.M * p.E / 2 + p.T * spreadCap p δ / 2 by grind only)
      have c2a : (2 : F) * (p.q * p.M * p.E / 2) = p.q * p.M * p.E := scaledDiv _ (by grind only)
      have c2b : (2 : F) * (p.T * spreadCap p δ / 2) = p.T * spreadCap p δ := scaledDiv _ (by grind only)
      have cq1 : q * (p.b / q) = p.b := scaledDiv _ qp
      have cT : (2 * q - 1) * (p.w * (1 - q) * unseen p / (2 * q - 1)) = p.w * (1 - q) * unseen p := scaledDiv _ tp
      have al_eq : p.α = s * (1/2 - d + (G + r) / 2) := by
        dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
      have hE : q * p.M * p.E = p.M * (q * (3 * s - (1 - q) + p.Γ) - p.T * p.b) := by
        dsimp [State.E, State.A]
        have := congrArg (p.T * ·) cq1; grind only
      have hcap : p.T * spreadCap p δ = p.w * (1 - q) * unseen p + p.T * (jWing p + (gWing p + 3 * p.w) * δ) := by
        dsimp [spreadCap, State.A, State.T] at cT ⊢; grind only
      have h3' : 0 ≤ 2 * (p.A * p.V₀) - 2 * (p.k * (s - δ) * p.T) - 2 * (p.T * (p.M * (p.w - δ))) +
          p.M * (q * (3 * s - (1 - q) + p.Γ) - p.T * p.b) +
          (p.w * (1 - q) * unseen p + p.T * (jWing p + (gWing p + 3 * p.w) * δ)) := by
        grind only
      dsimp [jWing, gWing, State.A, State.T, State.V₀, State.N, State.M, State.D, State.m, State.Γ, State.c, State.β, State.e] at h3'
      rw [eqb, al_eq, w_eq_norm, K_eq, x_eq, ← g_eq, ← k_eq, ← δ_eq] at h3'
      grind only
  -- Split on δ ≤ K / T (Branch A) vs K / T < δ (Branch B)
  by_cases branchA : δ ≤ unseen p / p.T
  · apply PairedBoxes.sound (coord2992 q s d G r η) wing_branchAP ?_ wingRoot box wing_branchAT wing_branchA_ok
    intro row hrow
    simp only [wing_branchAP, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | rfl
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · rw [val_wp_del_le]
      have hT := OrderedRing.mul_le_mul_of_nonneg_left branchA (Std.le_of_lt tp)
      dsimp [State.T] at hT
      rw [scaledDiv _ tp, K_eq, ← δ_eq] at hT
      have := unscale sp (show 0 ≤ s * ((1 - q) * G - 2 * d - (2 * q - 1) * η) by grind only)
      grind only
  · have b1 : δ * (p.T * (p.s + p.b - δ) / p.A + p.Z + 0 - p.N) ≤
        (p.T * (p.s + p.b - δ) / p.A + p.A * 0) * unseen p / p.T := buy1.resolve_left branchA
    have b2 : δ * ((p.s + p.b - δ) + (p.m - p.c) + p.b - 3 * p.s) ≤
        ((p.s + p.b - δ) + p.A * p.b) * unseen p / p.T := buy2.resolve_left branchA
    have b3 : δ * ((p.s + p.b - δ) / p.A + p.m + p.b / p.q - 1) ≤
        ((p.s + p.b - δ) / p.A + p.A * (p.b / p.q)) * unseen p / p.T := buy3.resolve_left branchA
    have b4 : δ * (p.q * (p.s + p.b - δ) / p.A + p.c + p.A * p.b / p.q - (1 - 3 * p.s)) ≤
        (p.q * (p.s + p.b - δ) / p.A + p.A * (p.A * p.b / p.q)) * unseen p / p.T := buy4.resolve_left branchA
    have al_eq : p.α = s * (1/2 - d + (G + r) / 2) := by
      dsimp [State.α, State.D, State.c, State.β]; rw [x_eq]; grind only
    apply PairedBoxes.sound (coord2992 q s d G r η) wing_branchBP ?_ wingRoot box wing_branchBT wing_branchB_ok
    intro row hrow
    simp only [wing_branchBP, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | rfl | rfl | rfl | rfl | rfl
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · exact baseNN _ (by simp [h])
    · -- del_ge
      rw [val_wp_del_ge]
      have gt : unseen p / p.T ≤ δ := by grind only
      have hT := OrderedRing.mul_le_mul_of_nonneg_left gt (Std.le_of_lt tp)
      dsimp [State.T] at hT
      rw [scaledDiv _ tp, K_eq, ← δ_eq] at hT
      have := unscale sp (show 0 ≤ s * ((2 * q - 1) * η - ((1 - q) * G - 2 * d)) by grind only)
      grind only
    · -- buy1
      rw [val_wp_buy1]
      have h1a := OrderedRing.mul_nonneg (Std.le_of_lt tp)
        (show 0 ≤ (p.T * (p.s + p.b - δ) / p.A + p.A * 0) * unseen p / p.T -
          δ * (p.T * (p.s + p.b - δ) / p.A + p.Z + 0 - p.N) by grind only)
      have cT := scaledDiv ((p.T * (p.s + p.b - δ) / p.A + p.A * 0) * unseen p) tp
      have h1b : 0 ≤ (p.T * (p.s + p.b - δ) / p.A) * unseen p -
          p.T * δ * (p.T * (p.s + p.b - δ) / p.A + p.Z - p.N) := by
        dsimp [State.T] at cT h1a ⊢; grind only
      have h1c := OrderedRing.mul_nonneg (Std.le_of_lt ap) h1b
      have cA := scaledDiv (p.T * (p.s + p.b - δ)) ap
      dsimp [State.A, State.T, State.Z, State.N, State.c, State.β, State.D] at h1c cA
      have h1' : 0 ≤ (2 * q - 1) * ((s + p.b - δ) * unseen p -
          δ * ((2 * q - 1) * (s + p.b - δ) + (1 - q) * ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + p.x) - (q - 3 * s)))) := by
        have := congrArg (unseen p * ·) cA
        have := congrArg ((2 * q - 1) * δ * ·) cA
        grind only
      have h1'' := unscale tp h1'
      rw [eqb, al_eq, K_eq, x_eq, ← δ_eq] at h1''
      have := unscale sp (show 0 ≤ s * (s * (1 + (1/2 - d + (G + r) / 2) - η) * ((1 - q) * G - 2 * d) -
          η * ((2 * q - 1) * s * (1 + (1/2 - d + (G + r) / 2) - η) +
            (1 - q) * ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * (G + r) / 2) - (q - 3 * s)))) by grind only)
      grind only
    · -- buy2
      rw [val_wp_buy2]
      have h2 := OrderedRing.mul_nonneg (Std.le_of_lt tp)
        (show 0 ≤ ((p.s + p.b - δ) + p.A * p.b) * unseen p / p.T -
          δ * ((p.s + p.b - δ) + (p.m - p.c) + p.b - 3 * p.s) by grind only)
      have cT := scaledDiv (((p.s + p.b - δ) + p.A * p.b) * unseen p) tp
      dsimp [State.A, State.T, State.m, State.c, State.β] at h2 cT
      have h2' : 0 ≤ (s + p.b - δ + (1 - q) * p.b) * unseen p -
          (2 * q - 1) * δ * (s + p.b - δ + ((3/2 - d) * s - d - p.g) + p.b - 3 * s) := by grind only
      rw [eqb, al_eq, K_eq, ← g_eq, ← δ_eq] at h2'
      have := unscale sp (show 0 ≤ s * ((s * (1 + (1/2 - d + (G + r) / 2) - η) + (1 - q) * s * (1/2 - d + (G + r) / 2)) *
          ((1 - q) * G - 2 * d) - (2 * q - 1) * η * (s * (1 + (1/2 - d + (G + r) / 2) - η) +
            ((3/2 - d) * s - d - s * G) + s * (1/2 - d + (G + r) / 2) - 3 * s)) by grind only)
      grind only
    · -- buy3
      rw [val_wp_buy3]
      have h3a := OrderedRing.mul_nonneg (Std.le_of_lt tp)
        (show 0 ≤ ((p.s + p.b - δ) / p.A + p.A * (p.b / p.q)) * unseen p / p.T -
          δ * ((p.s + p.b - δ) / p.A + p.m + p.b / p.q - 1) by grind only)
      have cT := scaledDiv (((p.s + p.b - δ) / p.A + p.A * (p.b / p.q)) * unseen p) tp
      have h3b : 0 ≤ ((p.s + p.b - δ) / p.A + p.A * (p.b / p.q)) * unseen p -
          p.T * δ * ((p.s + p.b - δ) / p.A + p.m + p.b / p.q - 1) := by
        dsimp [State.T] at cT h3a ⊢; grind only
      have h3c := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt qp) (Std.le_of_lt ap)) h3b
      have cA := scaledDiv (p.s + p.b - δ) ap
      have cq := scaledDiv p.b qp
      dsimp [State.A, State.T, State.m] at h3c cA cq
      have h3' : 0 ≤ (q * (s + p.b - δ) + (1 - q) * (1 - q) * p.b) * unseen p -
          (2 * q - 1) * δ * (q * (s + p.b - δ) + q * (1 - q) * (1/2 - d - p.g - 1) + (1 - q) * p.b) := by
        have e1 : q * (1 - q) * ((s + p.b - δ) / (1 - q) + (1 - q) * (p.b / q)) =
            q * (s + p.b - δ) + (1 - q) * (1 - q) * p.b := by
          have := congrArg (q * ·) cA; have := congrArg ((1 - q) * (1 - q) * ·) cq; grind only
        have e2 : q * (1 - q) * ((s + p.b - δ) / (1 - q) + (1/2 - d - p.g) + p.b / q - 1) =
            q * (s + p.b - δ) + q * (1 - q) * (1/2 - d - p.g - 1) + (1 - q) * p.b := by
          have := congrArg (q * ·) cA; have := congrArg ((1 - q) * ·) cq; grind only
        have := congrArg (unseen p * ·) e1
        have := congrArg ((2 * q - 1) * δ * ·) e2
        grind only
      rw [eqb, al_eq, K_eq, ← g_eq, ← δ_eq] at h3'
      have := unscale sp (show 0 ≤ s * ((q * s * (1 + (1/2 - d + (G + r) / 2) - η) +
          (1 - q) * (1 - q) * s * (1/2 - d + (G + r) / 2)) * ((1 - q) * G - 2 * d) -
          (2 * q - 1) * η * (q * s * (1 + (1/2 - d + (G + r) / 2) - η) +
            q * (1 - q) * (1/2 - d - s * G - 1) + (1 - q) * s * (1/2 - d + (G + r) / 2))) by grind only)
      grind only
    · -- buy4
      rw [val_wp_buy4]
      have h4a := OrderedRing.mul_nonneg (Std.le_of_lt tp)
        (show 0 ≤ (p.q * (p.s + p.b - δ) / p.A + p.A * (p.A * p.b / p.q)) * unseen p / p.T -
          δ * (p.q * (p.s + p.b - δ) / p.A + p.c + p.A * p.b / p.q - (1 - 3 * p.s)) by grind only)
      have cT := scaledDiv ((p.q * (p.s + p.b - δ) / p.A + p.A * (p.A * p.b / p.q)) * unseen p) tp
      have h4b : 0 ≤ (p.q * (p.s + p.b - δ) / p.A + p.A * (p.A * p.b / p.q)) * unseen p -
          p.T * δ * (p.q * (p.s + p.b - δ) / p.A + p.c + p.A * p.b / p.q - (1 - 3 * p.s)) := by
        dsimp [State.T] at cT h4a ⊢; grind only
      have h4c := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt qp) (Std.le_of_lt ap)) h4b
      have cA := scaledDiv (p.q * (p.s + p.b - δ)) ap
      have cq := scaledDiv (p.A * p.b) qp
      dsimp [State.A, State.T, State.c, State.β] at h4c cA cq
      have h4' : 0 ≤ (q * q * (s + p.b - δ) + (1 - q) * (1 - q) * (1 - q) * p.b) * unseen p -
          (2 * q - 1) * δ * (q * q * (s + p.b - δ) + q * (1 - q) * ((1/2 - (3/2 - d) * s) - (1 - 3 * s)) +
            (1 - q) * (1 - q) * p.b) := by
        have e1 : q * (1 - q) * (q * (s + p.b - δ) / (1 - q) + (1 - q) * ((1 - q) * p.b / q)) =
            q * q * (s + p.b - δ) + (1 - q) * (1 - q) * (1 - q) * p.b := by
          have := congrArg (q * ·) cA; have := congrArg ((1 - q) * (1 - q) * ·) cq; grind only
        have e2 : q * (1 - q) * (q * (s + p.b - δ) / (1 - q) + (1/2 - (3/2 - d) * s) + (1 - q) * p.b / q - (1 - 3 * s)) =
            q * q * (s + p.b - δ) + q * (1 - q) * ((1/2 - (3/2 - d) * s) - (1 - 3 * s)) + (1 - q) * (1 - q) * p.b := by
          have := congrArg (q * ·) cA; have := congrArg ((1 - q) * ·) cq; grind only
        have := congrArg (unseen p * ·) e1
        have := congrArg ((2 * q - 1) * δ * ·) e2
        grind only
      rw [eqb, al_eq, K_eq, ← δ_eq] at h4'
      have := unscale sp (show 0 ≤ s * ((q * q * s * (1 + (1/2 - d + (G + r) / 2) - η) +
          (1 - q) * (1 - q) * (1 - q) * s * (1/2 - d + (G + r) / 2)) * ((1 - q) * G - 2 * d) -
          (2 * q - 1) * η * (q * q * s * (1 + (1/2 - d + (G + r) / 2) - η) +
            q * (1 - q) * ((1/2 - (3/2 - d) * s) - (1 - 3 * s)) +
            (1 - q) * (1 - q) * s * (1/2 - d + (G + r) / 2))) by grind only)
      grind only

end Wing2992

/-- Unconditional discharge of the `2992` wing-cover hypothesis over any
linearly ordered field `F`. -/
theorem wingBoxEmpty : WingBoxEmpty F := by
  intro p δ other bills
  obtain ⟨other', bills'⟩ := Wing2992.wingReduceAtAlpha other bills
  exact Wing2992.wingAtAlphaEmpty rfl rfl other' bills'

/-- Specialization of `wingBoxEmpty` to `Real1033`. -/
theorem wingBoxEmpty_real1033 : WingBoxEmpty Real1033 := wingBoxEmpty


/-! ## Section 3: Unconditional `3011` Tiny-Mass Scalar Cover and Dispatch -/

/-- Physical anchor quantities used by the `3011` tiny-mass dispatch. -/
def h0 (p : State F) : F := p.a / p.A
def ell (p : State F) : F := p.b / p.q
def bridge (p : State F) : F := p.b / p.A
def R0 (p : State F) : F := p.N - p.Z - p.T * h0 p
def demand (p : State F) : F := p.A * p.k
def anchorGapVal (p : State F) : F := p.T * bridge p - R0 p

/-- Fit condition produced when all top vertices are forced into the top anchor. -/
def AllTopsFits (p : State F) : Prop :=
  0 ≤ R0 p ∧ p.D + h0 p ≤ 1

/-- Degree-2 sufficient hidden-edge inequality (`c = 1/5`): implies
`(max 0 (t - h0))^2 ≤ j * (h0 - j)` with `j = min (h0 / 2) ((demand - R0) / T)`. -/
def HiddenEdgeSufficient (p : State F) : Prop :=
  5 * p.t ≤ 7 * h0 p ∧ p.T * h0 p ≤ 5 * (demand p - R0 p)

open Classical in
/-- Exact scalar verification that `HiddenEdgeSufficient` implies the quadratic
hidden-edge inequality of `3011` for any `T > 0` (and trivially for `T = 0`). -/
theorem hiddenEdge_quadratic {p : State F} (hp : 0 < h0 p) (tp : 0 < p.T)
    (h : HiddenEdgeSufficient p) :
    let j := if h0 p / 2 ≤ (demand p - R0 p) / p.T then h0 p / 2 else (demand p - R0 p) / p.T
    let pos := if 0 ≤ p.t - h0 p then p.t - h0 p else 0
    pos * pos ≤ j * (h0 p - j) := by
  obtain ⟨ht, hj⟩ := h
  dsimp only
  have jlo : h0 p / 5 ≤ (demand p - R0 p) / p.T := by
    apply le_div_of_mul_le tp
    have : h0 p / 5 * p.T = p.T * h0 p / 5 := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
    rw [this]; exact div_le_of_le_mul (by grind only : (0 : F) < 5) (by grind only)
  let j := if h0 p / 2 ≤ (demand p - R0 p) / p.T then h0 p / 2 else (demand p - R0 p) / p.T
  have j_ge : h0 p / 5 ≤ j := by dsimp only [j]; split <;> grind only
  have j_le : j ≤ 4 * h0 p / 5 := by dsimp only [j]; split <;> grind only
  have jprod : (2 * h0 p / 5) * (2 * h0 p / 5) ≤ j * (h0 p - j) := by
    have p1 := OrderedRing.mul_nonneg (show 0 ≤ j - h0 p / 5 by grind only)
      (show 0 ≤ 4 * h0 p / 5 - j by grind only)
    have : j * (h0 p - j) - (2 * h0 p / 5) * (2 * h0 p / 5) =
        (j - h0 p / 5) * (4 * h0 p / 5 - j) := by
      rw [Field.div_eq_mul_inv (b := 5), Field.div_eq_mul_inv (b := 5),
          Field.div_eq_mul_inv (b := 5)]
      have h5 : (5 : F) * (5 : F)⁻¹ = 1 := Field.mul_inv_cancel (by grind only)
      grind only
    grind only
  have h25nn : 0 ≤ 2 * h0 p / 5 := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (by grind only)
      (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0 : F) < 5)))
  split
  · have diff : 0 ≤ p.t - h0 p := by assumption
    have ub : p.t - h0 p ≤ 2 * h0 p / 5 := by
      apply le_div_of_mul_le (by grind only : (0 : F) < 5); grind only
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left ub diff
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right ub h25nn
    grind only
  · have sq : 0 ≤ (2 * h0 p / 5) * (2 * h0 p / 5) := OrderedRing.mul_nonneg h25nn h25nn
    grind only

/-- All scalar triggers required by the `3011` enlarged-apex construction. -/
def ApexTrigger (p : State F) : Prop :=
  p.s - p.α < 2 * p.b + p.w ∧
  R0 p + unseen p < demand p ∧
  (2 * R0 p < demand p ∨ (2 * R0 p < p.T * bridge p ∧ 2 * R0 p < p.A * p.M)) ∧
  (R0 p < p.A * p.g ∨ 1 < 2 * p.t + h0 p * p.k / (1 - p.D)) ∧
  (1 < 2 * h0 p + ell p + bridge p ∨ HiddenEdgeSufficient p)

/-- All scalar triggers required by the `3011` uncentered-anchor contradiction
on `W ∈ (3/1000, 3/500]`. Records the strict lower mass threshold `(3/1000) * p.s < p.w`
as well as positivity of `p.T`, `anchorGapVal p`, and `p.N - p.Z`. -/
def UncenteredTrigger (p : State F) : Prop :=
  (3/1000) * p.s < p.w ∧ 0 < p.w ∧ 0 < p.T ∧ p.β < 3 * p.t ∧ p.Q < p.α ∧
  2 * unseen p < p.T * h0 p ∧ 2 * (R0 p + unseen p) < p.A * p.M ∧
  0 < anchorGapVal p ∧ 0 < p.N - p.Z ∧
  unseen p * (anchorGapVal p + (p.N - p.Z)) < p.w * p.T * anchorGapVal p

namespace Tiny3011
open SlotBounds.Check NonStrip.SlotField PairedBoxes
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxRecDepth 8192

private def boxAll : Nat → SlotBounds.Check.I
  | 0 => ⟨25,47,50⟩
  | 1 => ⟨361227,370000,10000000⟩
  | 2 => ⟨69,500,3000⟩
  | 3 => ⟨7,54,100⟩
  | 4 => ⟨7,54,50⟩
  | 5 => ⟨7,100,100⟩
  | 6 => ⟨0,3,500⟩
  | _ => ⟨0,0,1⟩
private def boxLoW : Nat → SlotBounds.Check.I
  | 0 => ⟨25,47,50⟩
  | 1 => ⟨361227,370000,10000000⟩
  | 2 => ⟨69,500,3000⟩
  | 3 => ⟨7,54,100⟩
  | 4 => ⟨7,54,50⟩
  | 5 => ⟨7,100,100⟩
  | 6 => ⟨0,3,1000⟩
  | _ => ⟨0,0,1⟩
private def boxHiW : Nat → SlotBounds.Check.I
  | 0 => ⟨25,47,50⟩
  | 1 => ⟨361227,370000,10000000⟩
  | 2 => ⟨69,500,3000⟩
  | 3 => ⟨7,54,100⟩
  | 4 => ⟨7,54,50⟩
  | 5 => ⟨7,100,100⟩
  | 6 => ⟨3,6,1000⟩
  | _ => ⟨0,0,1⟩

private def tp_K_nn : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_eb : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-1)) (.c 0)) (.c 1) (.c 0)) (.c 0) (.c 0))
private def tp_al : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0))
private def tp_Q_nn : Poly 7 := (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c (-1)) (.c 0))
private def tp_V0_nn : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c (-3)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_V_nn : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 4) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0))) (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c (-2)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_Gam_nn : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c (-1)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_chord : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.x (.c 0) (.c 0) (.c (-2))) (.c 0)) (.x (.x (.c (-6)) (.c 9) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 0) (.c 0) (.c (-2))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_excess : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 1)) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 3) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 0) (.c 0) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
private def tp_moment : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c 1) (.c 0)) (.x (.c 0) (.c 2) (.c 0))) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.c 0) (.x (.x (.c 1) (.c (-1)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.x (.c (-3)) (.c 2) (.c 0))) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-1)) (.c 1) (.c 0)) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.c 0) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_res : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
private def tp_oc_a : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_wo : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_wt : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def tp_sep : Poly 7 := (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_w_base : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def tp_w_spread : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c (-2)) (.c 0)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def tp_w_vpair : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.x (.c (-2)) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 4) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0))) (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-8)) (.c 0)) (.c 2) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c (-2)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-2)) (.c 4) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-4)) (.c 8) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def tp_w_pair : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-1)) (.c 1)) (.x (.c 0) (.c 0) (.c 2))) (.x (.c 0) (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 2) (.c 0))) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.x (.c (-2)) (.c 4) (.c 0)) (.c 0))) (.x (.c 0) (.x (.x (.c 0) (.c 1) (.c (-1))) (.x (.c 0) (.c 0) (.c (-2))) (.c 0)) (.x (.x (.c (-2)) (.c 1) (.c 0)) (.x (.c (-8)) (.c 6) (.c 0)) (.c 0))) (.x (.c 0) (.c 0) (.x (.x (.c 8) (.c (-16)) (.c 8)) (.c 0) (.c 0)))) (.x (.x (.c 0) (.x (.c 0) (.x (.c 0) (.c 0) (.c 6)) (.c 0)) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.x (.x (.c (-4)) (.c 8) (.c (-6))) (.c 0) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c 0) (.c 0) (.c 4)) (.c 0) (.c 0))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.x (.c (-4)) (.c 8) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0)) (.c 0))) (.x (.c 0) (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 0) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.c (-8)) (.c 16) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def tp_nat : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c (-4)) (.c 0)) (.c (-2)) (.c 0))
private def tp_R0_nn : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.c 0) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.x (.c (-2)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_h0_fit : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.x (.c 0) (.x (.x (.c (-2)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_ni1 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.c 0) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.x (.c (-2)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 1) (.c (-2)) (.c 1)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_ni2_Tb : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.c 0) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.x (.c (-2)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 1) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_ni2_AM : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.x (.c (-1)) (.c 2) (.c (-1))) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.x (.c (-2)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 1) (.c (-2)) (.c 1)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-1)) (.c 2) (.c (-1))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_nht : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.x (.c 0) (.c 3) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_ht : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.x (.c 0) (.c (-3)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp_oc_s : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
private def tp_ng1 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.c 0) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.x (.c (-2)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c (-2))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_ng2 : Poly 7 := (.x (.x (.x (.x (.c 0) (.x (.c 0) (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c (-2))) (.x (.c 0) (.c 0) (.x (.x (.c (-2)) (.c 2) (.c 0)) (.c 0) (.c 0)))) (.x (.x (.c 0) (.x (.x (.c (-1)) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 1)) (.x (.c 0) (.c 0) (.x (.x (.c 2) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-1))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_ne1 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_t7 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 5) (.c (-5)) (.c 0)) (.c 0) (.c 0)) (.c (-14)) (.c 0)) (.x (.c 0) (.x (.x (.c (-10)) (.c 10) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 10) (.c (-10)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 14) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_br : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 1)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c 1) (.c 0)) (.x (.c 6) (.c (-6)) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-4)) (.c 8) (.c (-4))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_j5 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 5) (.c (-5))) (.c 0) (.c 0)) (.x (.x (.c (-7)) (.c (-1)) (.c 0)) (.x (.c (-10)) (.c 10) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c (-10)) (.c 20) (.c (-10))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 10) (.c (-20)) (.c 10)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-8)) (.c 16) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_nb : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.c 0) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.x (.c (-6)) (.c 6) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c (-2))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 4) (.c (-8)) (.c 4)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_nQa : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_Qa : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_n2K : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.x (.c 1) (.c (-2)) (.c 0)) (.x (.c (-4)) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_2K : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.x (.c 4) (.c (-4)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c (-2))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 1) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_nRK : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.x (.c (-1)) (.c 2) (.c (-1))) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.x (.c (-6)) (.c 6) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 1) (.c (-2)) (.c 1)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c 1) (.c (-2)) (.c 1)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_RK : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 1)) (.x (.c 1) (.c (-2)) (.c 1)) (.c 0)) (.x (.x (.c 1) (.c 1) (.c 0)) (.x (.c 6) (.c (-6)) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c (-1)) (.c 2) (.c (-1))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.x (.c (-1)) (.c 2) (.c (-1))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_ngap : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c (-1))) (.c 0) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.x (.c (-2)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_gap : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 1)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c 1) (.c 0)) (.x (.c 2) (.c (-2)) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c (-2))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.x (.x (.c (-2)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.c 2) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private def tp_NZ : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 2) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private def tp8_not_unc : Poly 8 := (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.c 0) (.x (.x (.c 24) (.c (-24)) (.c 0)) (.c (-24)) (.c 0)) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.x (.c (-12)) (.c 18) (.c (-4))) (.x (.c 18) (.c (-16)) (.c 0)) (.c (-4))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.x (.c 0) (.x (.x (.c 24) (.c (-24)) (.c 0)) (.c (-24)) (.c 0)) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.x (.c (-12)) (.c 18) (.c (-4))) (.x (.c 18) (.c (-16)) (.c 0)) (.c (-4))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.x (.x (.c 0) (.c (-3)) (.c 3)) (.x (.c (-3)) (.c 12) (.c (-6))) (.x (.c 3) (.c (-6)) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.c 6) (.c (-3)) (.c (-2))) (.x (.c (-3)) (.c (-8)) (.c 0)) (.c (-2))) (.x (.x (.c (-12)) (.c 6) (.c 4)) (.x (.c 6) (.c 16) (.c 0)) (.c 4)) (.c 0))) (.x (.c 0) (.c 0) (.x (.x (.x (.c (-12)) (.c 24) (.c (-10))) (.x (.c 24) (.c (-40)) (.c 12)) (.x (.c (-10)) (.c 12) (.c 0))) (.c 0) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.x (.x (.c 12) (.c (-18)) (.c 4)) (.x (.c (-18)) (.c 16) (.c 0)) (.c 4)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.x (.x (.x (.c (-12)) (.c 24) (.c (-8))) (.x (.c 24) (.c (-32)) (.c 0)) (.c (-8))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 0) (.x (.x (.x (.c 12) (.c (-24)) (.c 8)) (.x (.c (-24)) (.c 32) (.c 0)) (.c 8)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private def t3011_allTopsP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_nat]
private def t3011_allTopsT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨14,61,100⟩ (.split 5 ⟨14,107,200⟩ (.split 0 ⟨25,47,50⟩ (.split 3 ⟨7,54,100⟩ (.split 4 ⟨28,75,200⟩ (.split 2 ⟨69,500,3000⟩ (.stop [(18,1)]) (.stop [(0,122),(11,99),(14,1),(17,135),(18,1000),(19,3)])) (.split 5 ⟨28,121,400⟩ (.stop [(11,1)]) (.stop [(11,10),(14,1),(19,1)]))) (.stop [(0,13),(1,8),(9,37),(17,10),(18,100),(19,2)])) (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 5 ⟨28,121,400⟩ (.stop [(11,1)]) (.stop [(0,3),(11,100),(14,3),(17,5),(19,3)])))) (.stop [(19,1)])) (.stop [(11,1)])) (.stop [(19,1)])) (.stop [(11,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_allTops_ok : Boxes.verify t3011_allTopsP boxAll t3011_allTopsT = true := by
  decide +kernel

private def t3011_indep_TbP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_ni1, tp_ni2_Tb]
private def t3011_indep_TbT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(11,24),(13,13),(18,1000)]) (.split 2 ⟨138,569,6000⟩ (.stop [(8,1)]) (.split 3 ⟨61,108,200⟩ (.stop [(11,1),(13,1),(18,50)]) (.split 4 ⟨28,75,200⟩ (.stop [(18,1)]) (.stop [(11,5),(13,7),(18,100)]))))) (.stop [(10,1),(11,5),(13,2)])) (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.split 0 ⟨50,72,100⟩ (.stop [(17,1),(18,20)]) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.split 4 ⟨56,103,400⟩ (.stop [(17,1)]) (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(18,1)]) (.stop [(11,1),(17,2),(18,100),(22,4)])))) (.split 2 ⟨1138,1569,12000⟩ (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(11,1)]) (.stop [(11,6),(18,100),(22,3)]))) (.split 0 ⟨122,144,200⟩ (.stop [(11,1),(17,1),(18,10)]) (.split 5 ⟨14,107,200⟩ (.stop [(11,8),(17,3),(18,100),(22,4)]) (.stop [(11,7),(17,3),(18,100),(22,5)]))))) (.stop [(11,47),(13,11),(17,26),(18,1000),(22,40)])) (.stop [(17,1)]))) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.stop [(11,5),(17,3),(18,1000),(22,19)]) (.split 3 ⟨169,216,400⟩ (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(11,1),(13,2),(18,100)]) (.split 4 ⟨56,103,400⟩ (.stop [(0,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(11,2),(13,1),(18,100),(22,1)]) (.stop [(13,5),(18,100),(22,2)]))))) (.stop [(0,4),(13,8),(17,5),(18,100)])) (.stop [(11,7),(13,18),(17,36),(18,1000),(21,17)]))) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨56,103,400⟩ (.split 3 ⟨385,432,800⟩ (.stop [(18,1)]) (.stop [(0,23),(11,9),(13,213),(18,2500)])) (.split 5 ⟨14,107,200⟩ (.split 3 ⟨385,432,800⟩ (.stop [(0,9),(11,18),(13,47),(18,1000),(21,7)]) (.stop [(0,2),(11,3),(13,14),(16,1),(18,100)])) (.stop [(13,1)]))) (.stop [(0,1),(13,2),(18,10)])) (.split 4 ⟨56,103,400⟩ (.split 3 ⟨385,432,800⟩ (.stop [(0,2),(17,3),(18,100)]) (.split 3 ⟨817,864,1600⟩ (.stop [(0,1),(13,1),(17,3),(18,100)]) (.split 4 ⟨112,159,800⟩ (.split 2 ⟨1569,2000,12000⟩ (.split 0 ⟨50,72,100⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 2 ⟨3138,3569,24000⟩ (.stop [(0,5),(2,8),(13,18),(16,39),(18,1000)]) (.stop [(2,167),(13,30),(17,439),(18,10000)])) (.stop [(18,1)])) (.stop [(0,1)])) (.stop [(2,1),(9,2),(17,10)])) (.stop [(0,12),(11,7),(13,248),(17,110),(18,1000)])))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨385,432,800⟩ (.stop [(0,17),(11,29),(13,76),(17,54),(18,1000),(21,6)]) (.stop [(11,3),(13,18),(17,6),(18,100),(21,1)])) (.stop [(0,1),(13,10),(17,8)])) (.stop [(13,1)])))))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 5 ⟨28,121,400⟩ (.stop [(11,1)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨569,1000,6000⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨61,108,200⟩ (.stop [(11,7),(18,100),(22,2)]) (.stop [(11,192),(13,160),(17,38),(18,1000),(22,25)])) (.stop [(11,1)])) (.stop [(11,7),(13,5),(17,10)])) (.stop [(11,1)]))) (.split 3 ⟨61,108,200⟩ (.split 0 ⟨50,72,100⟩ (.stop [(11,3),(13,3),(17,3),(18,100)]) (.split 2 ⟨569,1000,6000⟩ (.stop [(11,46),(13,20),(17,12),(18,1000),(22,23)]) (.stop [(11,2),(13,1),(17,10),(22,1)]))) (.stop [(13,17),(17,3),(18,100),(22,2)]))) (.stop [(13,25),(17,4),(18,100),(22,4)])))) (.split 5 ⟨7,100,100⟩ (.stop [(11,1)]) (.stop [(11,1)])))) (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 2 ⟨138,569,6000⟩ (.stop [(0,18),(10,4),(11,23),(13,4),(18,100)]) (.split 0 ⟨72,94,100⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 4 ⟨103,150,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,1)]) (.stop [(11,1)])) (.stop [(11,1)]))) (.stop [(0,3),(11,3),(13,1),(18,10)])) (.stop [(0,1)]))) (.stop [(10,1),(11,5),(13,2)])) (.split 4 ⟨14,61,100⟩ (.split 0 ⟨72,94,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨144,166,200⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,10),(22,1)]) (.split 2 ⟨1138,1569,12000⟩ (.split 4 ⟨103,150,400⟩ (.split 0 ⟨288,310,400⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨7,54,100⟩ (.stop [(0,5),(11,9),(18,100),(22,4)]) (.stop [(0,4),(11,7),(13,3),(18,100),(22,2)])) (.stop [(11,1)])) (.stop [(0,10),(11,9),(22,2)])) (.stop [(11,1)])) (.stop [(11,9),(13,1),(22,10)]))) (.stop [(0,10),(11,9),(22,1)]))) (.stop [(0,14),(11,14),(13,63),(18,1000),(22,65)])) (.stop [(21,1)])) (.stop [(22,1)])) (.stop [(11,10),(13,5),(22,3)])))) (.stop [(11,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_indep_Tb_ok : Boxes.verify t3011_indep_TbP boxAll t3011_indep_TbT = true := by
  decide +kernel

private def t3011_indep_AM_loP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_ni1, tp_ni2_AM, tp_nht]
private def t3011_indep_AM_loT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 4 ⟨28,75,200⟩ (.split 0 ⟨25,47,50⟩ (.stop [(18,1)]) (.stop [(0,1)])) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,1)]) (.stop [(11,1)])) (.stop [(11,1)]))) (.stop [(11,3),(13,5),(23,3)])) (.split 0 ⟨25,47,50⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(0,2),(18,100),(22,4),(23,5)]) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 2 ⟨569,1000,6000⟩ (.stop [(0,22),(18,1000),(22,15)]) (.stop [(17,1)])))) (.split 3 ⟨169,216,400⟩ (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(11,1),(13,2),(18,100)]) (.split 4 ⟨56,103,400⟩ (.stop [(0,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(0,1),(11,16),(13,14),(18,1000),(22,15)]) (.stop [(0,1),(13,7),(18,100),(22,2)]))))) (.stop [(0,4),(13,8),(17,5),(18,100)])) (.stop [(11,6),(13,15),(17,27),(18,1000),(22,18)]))) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨56,103,400⟩ (.split 3 ⟨385,432,800⟩ (.stop [(18,1)]) (.stop [(0,23),(11,9),(13,213),(18,2500)])) (.split 5 ⟨14,107,200⟩ (.split 3 ⟨385,432,800⟩ (.stop [(0,9),(11,17),(13,46),(18,1000),(22,7)]) (.stop [(0,2),(11,3),(13,14),(16,1),(18,100)])) (.stop [(13,1)]))) (.stop [(0,1),(13,2),(18,10)])) (.split 4 ⟨56,103,400⟩ (.split 3 ⟨385,432,800⟩ (.stop [(0,1),(17,1),(18,50)]) (.split 3 ⟨817,864,1600⟩ (.stop [(0,1),(13,1),(17,3),(18,100)]) (.split 4 ⟨112,159,800⟩ (.split 2 ⟨1569,2000,12000⟩ (.split 0 ⟨50,72,100⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 2 ⟨3138,3569,24000⟩ (.stop [(0,5),(2,8),(13,18),(16,39),(18,1000)]) (.stop [(2,167),(13,30),(17,439),(18,10000)])) (.stop [(18,1)])) (.stop [(0,1)])) (.stop [(2,1),(9,2),(17,10)])) (.stop [(0,12),(11,7),(13,248),(17,110),(18,1000)])))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨385,432,800⟩ (.stop [(11,15),(13,39),(17,13),(18,1000),(22,9)]) (.stop [(11,3),(13,16),(17,5),(18,100),(22,1)])) (.stop [(0,1),(13,10),(17,8)])) (.stop [(13,1)])))))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨28,121,400⟩ (.stop [(11,1)]) (.split 4 ⟨103,150,400⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨61,108,200⟩ (.stop [(11,179),(17,9),(18,1000),(22,27)]) (.stop [(11,20),(13,14),(17,4),(18,100),(22,3)])) (.stop [(11,1)])) (.stop [(11,1)]))) (.stop [(11,35),(13,24),(17,50),(22,1)])) (.split 3 ⟨61,108,200⟩ (.split 0 ⟨50,72,100⟩ (.stop [(11,3),(13,3),(17,3),(18,100)]) (.split 2 ⟨569,1000,6000⟩ (.split 4 ⟨103,150,400⟩ (.split 0 ⟨122,144,200⟩ (.stop [(11,3),(13,3),(17,2),(18,100)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(11,31),(13,22),(18,1000),(23,4)]) (.stop [(11,323),(13,226),(17,80),(18,10000),(22,275),(23,42)]))) (.stop [(11,1)])) (.stop [(11,2),(13,1),(17,10),(22,1)]))) (.stop [(13,22),(17,3),(18,100),(22,3)]))) (.stop [(13,10),(17,3),(23,2)])))) (.stop [(11,3),(13,5),(23,3)])) (.split 4 ⟨14,61,100⟩ (.split 0 ⟨72,94,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 5 ⟨7,100,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(23,1)]) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,10),(22,1)]) (.split 0 ⟨144,166,200⟩ (.split 4 ⟨103,150,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨61,108,200⟩ (.stop [(0,99),(11,85),(13,59),(18,1000),(23,22)]) (.stop [(13,1)])) (.stop [(11,1)])) (.split 0 ⟨288,310,400⟩ (.split 4 ⟨206,253,800⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 3 ⟨61,108,200⟩ (.stop [(0,21),(11,41),(13,29),(18,1000),(22,37),(23,7)]) (.stop [(13,1)])) (.stop [(22,1)])) (.stop [(11,5),(13,2),(22,1),(23,1)])) (.stop [(22,1)]))) (.stop [(11,1)])) (.stop [(0,10),(11,7),(13,1),(22,2)]))) (.stop [(22,1)]))) (.stop [(13,10),(22,2),(23,3)]))) (.stop [(22,1)])) (.stop [(11,10),(13,10),(22,3),(23,6)])))) (.stop [(23,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_indep_AM_lo_ok : Boxes.verify t3011_indep_AM_loP boxAll t3011_indep_AM_loT = true := by
  decide +kernel

private def t3011_indep_AM_hiP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_ni1, tp_ni2_AM, tp_ht, tp_oc_s]
private def t3011_indep_AM_hiT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(13,13),(18,1000),(24,24)]) (.split 2 ⟨138,569,6000⟩ (.stop [(8,1)]) (.split 4 ⟨28,75,200⟩ (.stop [(18,1)]) (.stop [(13,1),(18,20),(24,1)])))) (.stop [(10,1),(13,2),(24,5)])) (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 4 ⟨28,75,200⟩ (.split 4 ⟨56,103,400⟩ (.stop [(17,1)]) (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(18,1)]) (.stop [(17,1),(18,10)])))) (.split 5 ⟨7,100,100⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 4 ⟨103,150,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(24,1)]) (.split 0 ⟨266,288,400⟩ (.stop [(18,1)]) (.split 4 ⟨206,253,800⟩ (.split 2 ⟨2276,2707,24000⟩ (.stop [(18,1)]) (.split 3 ⟨14,61,200⟩ (.split 0 ⟨554,576,800⟩ (.stop [(18,1)]) (.split 2 ⟨4983,5414,48000⟩ (.stop [(18,1)]) (.split 3 ⟨28,75,400⟩ (.stop [(14,3),(17,9),(18,100)]) (.stop [(18,20),(24,1)])))) (.stop [(18,20),(24,1)]))) (.stop [(24,1)])))) (.stop [(24,1)]))) (.split 0 ⟨122,144,200⟩ (.stop [(17,1),(18,10),(24,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(17,14),(18,100),(24,15)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 0 ⟨266,288,400⟩ (.stop [(17,1),(18,10),(24,1)]) (.split 4 ⟨206,253,800⟩ (.split 0 ⟨554,576,800⟩ (.stop [(17,1),(18,10),(24,1)]) (.split 2 ⟨5414,5845,48000⟩ (.split 3 ⟨14,61,200⟩ (.split 5 ⟨121,214,400⟩ (.stop [(17,1),(18,5),(24,1)]) (.stop [(17,1),(18,5),(24,1)])) (.split 5 ⟨121,214,400⟩ (.stop [(18,100),(22,4),(24,5)]) (.stop [(18,25),(22,1),(24,1)]))) (.stop [(17,12),(18,100),(22,8),(24,9)]))) (.stop [(24,1)]))) (.stop [(17,5),(22,1),(24,2)])) (.stop [(24,1)]))))) (.split 5 ⟨107,200,200⟩ (.split 4 ⟨103,150,400⟩ (.split 5 ⟨214,307,400⟩ (.split 4 ⟨206,253,800⟩ (.split 2 ⟨1138,1569,12000⟩ (.stop [(17,1),(18,10),(24,1)]) (.stop [(13,1),(17,10),(18,50),(24,7)])) (.stop [(24,1)])) (.stop [(24,1)])) (.stop [(24,1)])) (.stop [(13,1)]))))) (.stop [(17,1)])) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.stop [(0,77),(18,10000),(22,213),(23,58)]) (.stop [(23,1)])) (.split 5 ⟨7,100,100⟩ (.split 3 ⟨61,108,200⟩ (.split 0 ⟨50,72,100⟩ (.stop [(13,4),(17,3),(18,100),(23,1),(24,4)]) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨14,107,200⟩ (.stop [(18,1000),(22,25),(23,4),(24,57)]) (.split 4 ⟨103,150,400⟩ (.split 0 ⟨122,144,200⟩ (.stop [(13,4),(17,3),(18,100),(24,4)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(13,1),(18,100),(24,4)]) (.split 0 ⟨266,288,400⟩ (.stop [(13,3),(17,4),(18,100),(24,4)]) (.stop [(13,207),(18,10000),(22,336),(24,352)])))) (.stop [(24,1)]))) (.stop [(13,2),(17,10),(22,1),(23,1),(24,2)]))) (.stop [(13,3),(18,10),(23,3),(24,3)])) (.stop [(13,5),(17,1)])))) (.split 5 ⟨7,100,100⟩ (.stop [(24,1)]) (.stop [(24,1)])))) (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨72,94,100⟩ (.split 2 ⟨138,569,6000⟩ (.stop [(24,1)]) (.split 4 ⟨103,150,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(24,1)]) (.stop [(24,1)])) (.stop [(24,1)]))) (.stop [(0,1)]))) (.stop [(0,3),(13,1),(18,10),(24,3)])) (.stop [(10,1),(13,2),(24,5)])) (.split 4 ⟨14,61,100⟩ (.split 0 ⟨72,94,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨144,166,200⟩ (.split 5 ⟨14,107,200⟩ (.stop [(22,1),(24,10)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 4 ⟨206,253,800⟩ (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2276,2707,24000⟩ (.split 3 ⟨7,54,100⟩ (.stop [(0,1),(18,10),(24,2)]) (.stop [(0,8),(13,3),(18,100),(24,10)])) (.split 3 ⟨7,54,100⟩ (.split 0 ⟨576,598,800⟩ (.split 2 ⟨4983,5414,48000⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,1),(18,10),(24,2)]) (.stop [(0,1),(18,10),(24,2)])) (.split 5 ⟨121,214,400⟩ (.split 3 ⟨14,61,200⟩ (.split 5 ⟨242,335,800⟩ (.stop [(0,3),(17,2),(18,10),(24,5)]) (.split 1 ⟨361227,370000,10000000⟩ (.split 3 ⟨28,75,400⟩ (.stop [(0,2),(14,1),(17,1),(18,10)]) (.split 5 ⟨577,670,1600⟩ (.stop [(0,24),(17,19),(18,100),(24,39)]) (.split 3 ⟨103,150,800⟩ (.split 1 ⟨722454,731227,20000000⟩ (.split 6 ⟨0,3,500⟩ (.stop [(0,4),(18,100),(22,5),(24,8)]) (.split 4 ⟨412,459,1600⟩ (.stop [(0,25),(17,21),(18,100),(24,39)]) (.stop [(24,1)]))) (.stop [(0,3),(17,3),(18,10),(24,5)])) (.stop [(0,3),(18,100),(22,5),(24,8)])))) (.stop [(0,3),(17,3),(18,10),(24,5)]))) (.stop [(0,1),(18,25),(22,1),(24,2)])) (.split 3 ⟨14,61,200⟩ (.split 3 ⟨28,75,400⟩ (.stop [(0,2),(14,1),(17,1),(18,10)]) (.split 5 ⟨335,428,800⟩ (.split 3 ⟨103,150,800⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 6 ⟨0,3,500⟩ (.stop [(0,3),(18,100),(22,5),(24,7)]) (.split 4 ⟨412,459,1600⟩ (.split 0 ⟨1152,1174,1600⟩ (.split 2 ⟨10397,10828,96000⟩ (.stop [(18,25),(24,1)]) (.split 3 ⟨206,253,1600⟩ (.split 1 ⟨722454,731227,20000000⟩ (.split 6 ⟨3,6,1000⟩ (.stop [(18,20),(22,1),(24,1)]) (.split 4 ⟨824,871,3200⟩ (.split 0 ⟨2304,2326,3200⟩ (.stop [(18,1)]) (.split 2 ⟨21225,21656,192000⟩ (.stop [(14,1),(18,1000),(24,43)]) (.split 5 ⟨670,763,1600⟩ (.split 1 ⟨1444908,1453681,40000000⟩ (.split 1 ⟨2889816,2898589,80000000⟩ (.split 5 ⟨1340,1433,3200⟩ (.stop [(0,25),(17,24),(18,100),(24,39)]) (.stop [(0,25),(17,24),(18,100),(24,39)])) (.stop [(0,25),(17,24),(18,100),(24,39)])) (.stop [(17,1)])) (.stop [(0,25),(17,24),(18,100),(24,39)])))) (.split 2 ⟨21225,21656,192000⟩ (.stop [(24,1)]) (.split 5 ⟨670,763,1600⟩ (.stop [(17,23),(22,6),(24,100)]) (.stop [(17,12),(22,3),(24,50)]))))) (.stop [(0,3),(17,3),(18,10),(24,4)])) (.stop [(18,200),(22,10),(24,9)]))) (.split 2 ⟨10397,10828,96000⟩ (.stop [(0,15),(18,100),(24,17)]) (.split 1 ⟨722454,731227,20000000⟩ (.split 5 ⟨670,763,1600⟩ (.split 1 ⟨1444908,1453681,40000000⟩ (.split 1 ⟨2889816,2898589,80000000⟩ (.split 5 ⟨1340,1433,3200⟩ (.stop [(0,100),(18,68),(22,16),(24,87)]) (.stop [(0,100),(18,69),(22,16),(24,87)])) (.stop [(0,9),(17,4),(18,5),(24,10)])) (.stop [(0,9),(17,4),(18,5),(24,10)])) (.stop [(0,100),(18,70),(22,16),(24,87)])) (.stop [(0,8),(17,5),(18,7),(24,10)])))) (.stop [(24,1)]))) (.stop [(0,3),(17,3),(18,10),(24,5)])) (.stop [(0,3),(18,100),(22,5),(24,7)])) (.stop [(0,235),(17,180),(18,1000),(24,344)]))) (.stop [(0,39),(18,1000),(22,40),(24,76)])))) (.split 5 ⟨121,214,400⟩ (.stop [(0,10),(22,1),(24,8)]) (.stop [(0,10),(22,1),(24,8)]))) (.split 3 ⟨61,108,200⟩ (.split 0 ⟨576,598,800⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,9),(13,1),(18,100),(24,11)]) (.stop [(0,3),(13,2),(18,100),(22,3),(24,6)])) (.stop [(0,100),(13,25),(18,35),(22,14),(24,69)])) (.stop [(23,1)])))) (.stop [(0,10),(22,1),(24,8)])) (.stop [(24,1)])) (.split 3 ⟨7,54,100⟩ (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 0 ⟨576,598,800⟩ (.split 4 ⟨206,253,800⟩ (.split 2 ⟨5414,5845,48000⟩ (.split 3 ⟨14,61,200⟩ (.split 3 ⟨28,75,400⟩ (.stop [(14,1),(17,5),(22,1)]) (.split 5 ⟨121,214,400⟩ (.stop [(17,35),(18,100),(22,15),(24,24)]) (.stop [(17,35),(18,100),(22,15),(24,23)]))) (.split 5 ⟨121,214,400⟩ (.stop [(18,100),(22,6),(24,5)]) (.stop [(18,50),(22,3),(24,2)]))) (.stop [(22,1)])) (.stop [(24,1)])) (.stop [(22,1)])) (.stop [(22,1)])) (.stop [(22,1)])) (.split 0 ⟨288,310,400⟩ (.split 4 ⟨206,253,800⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 3 ⟨61,108,200⟩ (.split 0 ⟨576,598,800⟩ (.split 2 ⟨5414,5845,48000⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,19),(13,15),(18,1000),(22,36),(24,50)]) (.stop [(13,2),(18,100),(22,5),(24,3)])) (.stop [(22,1)])) (.stop [(22,1)])) (.stop [(23,1)])) (.stop [(22,1)])) (.stop [(22,1),(24,10)])) (.stop [(22,1)])))) (.stop [(24,1)]))) (.stop [(0,10),(22,1),(24,9)]))) (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 5 ⟨107,200,200⟩ (.split 4 ⟨103,150,400⟩ (.split 0 ⟨144,166,200⟩ (.split 4 ⟨206,253,800⟩ (.split 5 ⟨214,307,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 0 ⟨288,310,400⟩ (.split 3 ⟨7,54,100⟩ (.stop [(0,10),(17,3),(18,50),(24,12)]) (.stop [(13,1)])) (.stop [(0,10),(22,1),(24,7)])) (.split 3 ⟨7,54,100⟩ (.stop [(0,20),(13,3),(17,23),(18,50),(24,29)]) (.stop [(13,1)]))) (.stop [(24,1)])) (.stop [(24,1)])) (.stop [(0,1)])) (.stop [(24,1)])) (.stop [(13,1)])))) (.stop [(22,1)])) (.stop [(22,1)])) (.stop [(13,53),(14,2),(22,30),(24,100)])))) (.stop [(24,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_indep_AM_hi_ok : Boxes.verify t3011_indep_AM_hiP boxAll t3011_indep_AM_hiT = true := by
  decide +kernel

private def t3011_gammaP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_ng1, tp_ng2]
private def t3011_gammaT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(18,5),(22,3)]) (.split 2 ⟨138,569,6000⟩ (.stop [(8,1)]) (.split 3 ⟨61,108,200⟩ (.stop [(18,2),(22,1)]) (.split 4 ⟨28,75,200⟩ (.stop [(18,1)]) (.stop [(11,2),(13,3),(18,50),(22,5)]))))) (.stop [(11,2),(13,1),(18,3),(22,10)])) (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(18,7),(22,10)]) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.stop [(18,5),(22,2)]) (.split 3 ⟨169,216,400⟩ (.stop [(18,5),(22,1)]) (.split 2 ⟨569,1000,6000⟩ (.split 4 ⟨56,103,400⟩ (.split 3 ⟨385,432,800⟩ (.stop [(18,1)]) (.stop [(0,92),(11,26),(13,851),(18,10000)])) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨385,432,800⟩ (.stop [(11,1),(13,3),(18,100),(22,11)]) (.stop [(11,3),(13,15),(16,1),(18,100),(22,10)])) (.stop [(13,1)])) (.stop [(13,1)]))) (.split 4 ⟨56,103,400⟩ (.split 3 ⟨385,432,800⟩ (.stop [(18,10),(22,1)]) (.split 3 ⟨817,864,1600⟩ (.stop [(18,20),(22,1)]) (.split 4 ⟨112,159,800⟩ (.split 2 ⟨1569,2000,12000⟩ (.split 0 ⟨50,72,100⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 2 ⟨3138,3569,24000⟩ (.stop [(0,5),(2,8),(13,18),(16,39),(18,1000)]) (.stop [(2,167),(13,30),(17,439),(18,10000)])) (.stop [(18,1)])) (.stop [(0,1)])) (.stop [(2,1),(9,2),(17,10)])) (.stop [(0,4),(11,7),(13,249),(17,110),(18,1000),(22,33)])))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨385,432,800⟩ (.stop [(18,10),(22,1)]) (.stop [(11,5),(13,22),(16,3),(17,8),(18,100),(22,14)])) (.stop [(13,3),(18,10),(22,3)])) (.stop [(13,1)])))))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,37),(13,19),(17,6),(22,100)]) (.split 2 ⟨569,1000,6000⟩ (.stop [(11,18),(13,18),(18,25),(22,100)]) (.stop [(13,2),(17,1),(22,10)]))) (.stop [(13,3),(18,1),(22,10)])))) (.stop [(11,1),(13,1),(22,10)]))) (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.stop [(0,8),(11,13),(13,3),(18,30),(22,50)])) (.stop [(0,2),(13,2),(18,5),(22,10)])) (.stop [(10,1),(11,4),(13,1),(22,10)])) (.split 4 ⟨14,61,100⟩ (.stop [(0,53),(21,5),(22,1000)]) (.stop [(11,4),(13,3),(21,3),(22,100)])))) (.stop [(11,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_gamma_ok : Boxes.verify t3011_gammaP boxAll t3011_gammaT = true := by
  decide +kernel

private def t3011_edge_5tP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_ne1, tp_t7]
private def t3011_edge_5tT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(11,24),(13,13),(18,1000)]) (.split 2 ⟨138,569,6000⟩ (.stop [(8,1)]) (.split 3 ⟨61,108,200⟩ (.stop [(11,1),(13,1),(18,50)]) (.split 4 ⟨28,75,200⟩ (.stop [(18,1)]) (.stop [(11,5),(13,7),(18,100)]))))) (.stop [(10,1),(11,5),(13,2)])) (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 4 ⟨28,75,200⟩ (.stop [(17,27),(18,1000),(22,4)]) (.split 5 ⟨7,100,100⟩ (.split 2 ⟨1138,1569,12000⟩ (.stop [(11,66),(14,1),(18,1000),(22,4)]) (.split 0 ⟨122,144,200⟩ (.stop [(11,1),(17,1),(18,10)]) (.stop [(11,81),(17,12),(18,1000),(22,8)]))) (.stop [(11,6),(17,3),(18,100),(21,4)])))) (.stop [(17,1)])) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.stop [(17,5),(18,1000),(22,2)]) (.split 3 ⟨169,216,400⟩ (.stop [(11,40),(13,107),(17,71),(18,10000),(22,16)]) (.split 4 ⟨56,103,400⟩ (.split 2 ⟨569,1000,6000⟩ (.split 3 ⟨385,432,800⟩ (.stop [(18,1)]) (.stop [(0,369),(11,140),(13,8499),(18,100000),(22,25)])) (.split 3 ⟨385,432,800⟩ (.stop [(18,1000),(22,1)]) (.split 4 ⟨112,159,800⟩ (.split 3 ⟨817,864,1600⟩ (.stop [(0,2),(17,7),(18,100)]) (.split 2 ⟨1569,2000,12000⟩ (.split 0 ⟨50,72,100⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 2 ⟨3138,3569,24000⟩ (.stop [(0,5),(2,8),(13,18),(16,39),(18,1000)]) (.stop [(2,167),(13,30),(17,439),(18,10000)])) (.stop [(18,1)])) (.stop [(22,1)])) (.stop [(2,1),(9,3),(17,10)]))) (.stop [(1,74),(11,330),(13,13684),(17,5854),(18,100000),(22,55)])))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 2 ⟨569,1000,6000⟩ (.stop [(11,199),(13,937),(18,10000),(22,9)]) (.stop [(11,158),(13,947),(17,134),(18,8764),(22,10)])) (.stop [(13,3),(17,1),(18,10)])) (.stop [(13,1)]))))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 5 ⟨28,121,400⟩ (.stop [(11,1)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨569,1000,6000⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨61,108,200⟩ (.stop [(11,24),(17,3),(18,500),(22,1)]) (.stop [(11,148),(13,135),(18,1000),(22,3)])) (.stop [(11,1)])) (.stop [(11,7),(13,5),(17,10)])) (.stop [(11,1)]))) (.split 3 ⟨61,108,200⟩ (.stop [(11,73),(13,25),(17,39),(18,1000),(22,3)]) (.stop [(13,148),(17,1),(18,1000),(22,3)]))) (.stop [(13,13),(17,2),(18,50),(21,1)])))) (.split 5 ⟨7,100,100⟩ (.stop [(11,1)]) (.stop [(11,1)])))) (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 2 ⟨138,569,6000⟩ (.stop [(0,18),(10,4),(11,23),(13,4),(18,100)]) (.split 0 ⟨72,94,100⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨144,166,200⟩ (.split 2 ⟨707,1138,12000⟩ (.stop [(11,1),(18,10)]) (.split 4 ⟨103,150,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,1)]) (.stop [(11,1)])) (.stop [(11,1)]))) (.stop [(0,10),(11,9)]))) (.stop [(0,3),(11,3),(13,1),(18,10)])) (.stop [(0,1)]))) (.stop [(10,1),(11,5),(13,2)])) (.split 4 ⟨14,61,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 0 ⟨72,94,100⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 2 ⟨1138,1569,12000⟩ (.split 0 ⟨144,166,200⟩ (.split 4 ⟨103,150,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,1)]) (.stop [(0,1),(11,7),(13,1),(18,100),(22,1)])) (.stop [(11,1)])) (.stop [(22,1)])) (.stop [(22,1)]))) (.stop [(0,2),(11,6),(13,2),(18,100),(22,1)])) (.stop [(22,1)])) (.stop [(22,1)])) (.stop [(11,100),(13,54),(14,3),(22,4)])))) (.stop [(11,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_edge_5t_ok : Boxes.verify t3011_edge_5tP boxAll t3011_edge_5tT = true := by
  decide +kernel

private def t3011_edge_5jP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_ne1, tp_br, tp_j5]
private def t3011_edge_5jT : Boxes.Proof := (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.stop [(22,1)]) (.split 4 ⟨7,54,50⟩ (.split 0 ⟨50,72,100⟩ (.split 2 ⟨569,1000,6000⟩ (.stop [(22,1)]) (.split 3 ⟨7,54,100⟩ (.stop [(17,2),(22,1)]) (.split 4 ⟨14,61,100⟩ (.split 3 ⟨61,108,200⟩ (.stop [(17,1)]) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨169,216,400⟩ (.stop [(17,1)]) (.split 3 ⟨385,432,800⟩ (.stop [(18,1)]) (.split 4 ⟨56,103,400⟩ (.split 3 ⟨817,864,1600⟩ (.stop [(18,1)]) (.split 2 ⟨1569,2000,12000⟩ (.split 4 ⟨112,159,800⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 2 ⟨3138,3569,24000⟩ (.stop [(0,3),(2,7),(13,2),(16,22),(18,1000),(22,6)]) (.stop [(2,19),(17,71),(18,1000),(22,1)])) (.stop [(18,1)])) (.stop [(11,1),(13,20),(17,17),(18,100),(22,1)])) (.stop [(0,1),(2,6),(17,50),(23,1)]))) (.stop [(11,1),(13,12),(17,5),(18,100)])))) (.stop [(11,5),(13,21),(17,23),(18,100),(22,6)]))) (.stop [(11,2),(13,3),(17,5),(22,3)])))) (.split 2 ⟨569,1000,6000⟩ (.split 4 ⟨14,61,100⟩ (.split 0 ⟨122,144,200⟩ (.split 3 ⟨7,54,100⟩ (.stop [(17,5),(22,4)]) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.stop [(18,1)]) (.split 5 ⟨7,100,100⟩ (.split 3 ⟨169,216,400⟩ (.stop [(18,1)]) (.split 4 ⟨56,103,400⟩ (.stop [(0,3),(11,1),(13,5),(18,100),(22,1)]) (.stop [(11,1),(13,6),(18,100)]))) (.stop [(0,1),(13,1),(18,10)]))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,4),(13,3),(18,100)]) (.stop [(11,3),(13,5),(17,2),(18,100)])) (.stop [(13,1)])))) (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.split 3 ⟨7,54,100⟩ (.stop [(17,10),(18,50),(22,3)]) (.split 4 ⟨56,103,400⟩ (.stop [(0,1)]) (.split 3 ⟨61,108,200⟩ (.split 0 ⟨266,288,400⟩ (.stop [(18,1)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(18,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(0,6),(11,34),(17,3),(18,1000),(21,19)]) (.stop [(11,3),(18,100),(21,2)])))) (.split 5 ⟨14,107,200⟩ (.split 5 ⟨28,121,400⟩ (.stop [(0,6),(11,7),(13,4),(18,100)]) (.split 4 ⟨159,206,800⟩ (.stop [(0,72),(11,18),(13,57),(17,22),(18,1000)]) (.split 3 ⟨169,216,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.stop [(22,1)]) (.split 0 ⟨266,288,400⟩ (.stop [(11,2),(13,3),(17,2),(18,100)]) (.split 5 ⟨149,242,800⟩ (.stop [(0,276),(11,451),(13,243),(17,3),(18,10000),(21,126)]) (.split 2 ⟨2707,3138,24000⟩ (.stop [(0,3),(11,4),(13,3),(18,100),(21,1)]) (.stop [(0,180),(11,345),(13,293),(17,40),(18,10000),(21,159)]))))) (.stop [(0,4),(11,4),(13,9),(18,100)])))) (.stop [(0,1),(13,7),(18,100),(21,2)]))))) (.split 2 ⟨1138,1569,12000⟩ (.stop [(22,1)]) (.split 5 ⟨14,107,200⟩ (.split 5 ⟨28,121,400⟩ (.stop [(11,1)]) (.split 4 ⟨103,150,400⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨7,54,100⟩ (.stop [(11,8),(17,3),(18,10)]) (.split 5 ⟨149,242,800⟩ (.stop [(11,1)]) (.split 3 ⟨61,108,200⟩ (.stop [(11,7),(17,1),(18,100),(21,2)]) (.stop [(11,10),(13,5),(18,100),(21,2)])))) (.stop [(11,1)])) (.stop [(11,1)]))) (.split 4 ⟨103,150,400⟩ (.split 3 ⟨7,54,100⟩ (.stop [(11,13),(17,16),(18,100),(21,7),(22,9)]) (.split 2 ⟨2707,3138,24000⟩ (.split 5 ⟨121,214,400⟩ (.split 0 ⟨266,288,400⟩ (.stop [(11,3),(13,3),(18,100),(22,3)]) (.split 4 ⟨206,253,800⟩ (.split 3 ⟨61,108,200⟩ (.stop [(11,2),(18,50),(21,1)]) (.stop [(13,1)])) (.stop [(11,1)]))) (.stop [(13,1),(18,10),(21,2),(22,2)])) (.split 3 ⟨61,108,200⟩ (.stop [(11,46),(13,7),(17,12),(18,1000),(21,23)]) (.stop [(11,2),(13,5),(18,100),(21,2)])))) (.stop [(11,1)]))))) (.stop [(0,4),(13,2),(21,9),(22,10)]))) (.stop [(11,4),(13,1),(21,4),(22,5)])) (.split 5 ⟨7,100,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(11,3),(17,10),(19,2)]) (.split 4 ⟨14,61,100⟩ (.split 3 ⟨61,108,200⟩ (.stop [(11,2),(13,1),(17,10),(21,1)]) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨169,216,400⟩ (.stop [(11,9),(13,24),(17,100),(19,6)]) (.split 4 ⟨56,103,400⟩ (.split 4 ⟨112,159,800⟩ (.stop [(0,1)]) (.stop [(0,5),(11,1),(13,9),(17,3),(18,100)])) (.split 5 ⟨14,107,200⟩ (.split 5 ⟨28,121,400⟩ (.stop [(0,5),(11,6),(13,18),(17,14),(18,100)]) (.stop [(0,5),(11,5),(13,19),(17,15),(18,100)])) (.stop [(0,1),(13,2),(17,1),(18,10)])))) (.stop [(11,265),(13,587),(17,1000),(19,26)]))) (.stop [(11,1)]))) (.stop [(0,3),(13,8),(17,10),(21,3),(22,1)])))) (.stop [(11,1)]))) (.split 2 ⟨69,500,3000⟩ (.split 0 ⟨72,94,100⟩ (.split 2 ⟨138,569,6000⟩ (.stop [(22,1)]) (.split 4 ⟨7,54,50⟩ (.stop [(0,44),(11,46),(13,3),(21,73),(22,100)]) (.stop [(11,1)]))) (.stop [(0,54),(1,5),(11,18),(13,3),(21,81),(22,100)])) (.split 0 ⟨72,94,100⟩ (.split 4 ⟨7,54,50⟩ (.split 5 ⟨7,100,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 0 ⟨144,166,200⟩ (.split 4 ⟨14,61,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 2 ⟨1138,1569,12000⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,1)]) (.stop [(0,10),(11,8),(13,1),(21,4),(22,9)])) (.split 5 ⟨14,107,200⟩ (.stop [(11,10),(21,1)]) (.split 4 ⟨103,150,400⟩ (.split 0 ⟨288,310,400⟩ (.split 4 ⟨206,253,800⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 5 ⟨121,214,400⟩ (.split 0 ⟨576,598,800⟩ (.split 2 ⟨5414,5845,48000⟩ (.split 5 ⟨242,335,800⟩ (.stop [(0,1000),(11,899),(13,39),(21,446),(22,334)]) (.stop [(21,1)])) (.stop [(21,1)])) (.stop [(21,1)])) (.stop [(21,1)])) (.stop [(21,1)])) (.stop [(11,10),(21,1)])) (.stop [(21,1)])) (.stop [(11,1)]))))) (.stop [(11,1)])) (.stop [(0,10),(11,9),(21,3)])) (.stop [(19,1)])) (.stop [(0,2),(13,2),(21,9),(22,10)])) (.stop [(11,1)])) (.stop [(19,1)]))))
set_option maxHeartbeats 1000000000 in
private theorem t3011_edge_5j_ok : Boxes.verify t3011_edge_5jP boxAll t3011_edge_5jT = true := by
  decide +kernel

private def t3011_bridge_loTP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_nb, tp_nht]
private def t3011_bridge_loTT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 4 ⟨28,75,200⟩ (.split 0 ⟨25,47,50⟩ (.stop [(18,1)]) (.stop [(0,1)])) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,1)]) (.stop [(11,1)])) (.stop [(11,1)]))) (.stop [(11,3),(13,5),(22,3)])) (.split 4 ⟨14,61,100⟩ (.split 0 ⟨25,47,50⟩ (.split 3 ⟨7,54,100⟩ (.stop [(0,1),(18,100),(21,3),(22,5)]) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.stop [(0,87),(18,10000),(21,206)]) (.split 3 ⟨169,216,400⟩ (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 2 ⟨1138,1569,12000⟩ (.stop [(11,1),(13,2),(18,100)]) (.stop [(11,7),(13,14),(18,1000),(21,15)])) (.stop [(0,4),(13,8),(17,5),(18,100)])) (.stop [(18,50),(21,1)]))) (.split 4 ⟨56,103,400⟩ (.split 2 ⟨569,1000,6000⟩ (.split 3 ⟨385,432,800⟩ (.stop [(18,1)]) (.stop [(0,3),(11,1),(13,82),(18,1000),(21,4)])) (.split 0 ⟨50,72,100⟩ (.split 3 ⟨385,432,800⟩ (.stop [(17,1)]) (.split 3 ⟨817,864,1600⟩ (.stop [(18,1)]) (.split 2 ⟨1569,2000,12000⟩ (.split 4 ⟨112,159,800⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 2 ⟨3138,3569,24000⟩ (.stop [(0,5),(2,8),(13,18),(16,39),(18,1000)]) (.stop [(2,167),(13,30),(17,439),(18,10000)])) (.stop [(18,1)])) (.stop [(13,2),(17,1),(18,10)])) (.stop [(2,1),(17,10),(21,1)])))) (.stop [(0,159),(2,13),(11,18),(13,573),(18,10000),(21,94)]))) (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.split 2 ⟨569,1000,6000⟩ (.split 0 ⟨50,72,100⟩ (.stop [(11,1),(13,6),(16,2),(18,100)]) (.stop [(0,1),(11,2),(13,7),(18,100),(21,1)])) (.split 0 ⟨50,72,100⟩ (.stop [(11,3),(13,14),(16,2),(17,12),(18,100)]) (.stop [(11,2),(13,7),(18,100),(21,2)]))) (.stop [(0,6),(13,37),(17,17),(18,100)])) (.stop [(13,1)]))))) (.split 5 ⟨7,100,100⟩ (.split 3 ⟨61,108,200⟩ (.split 0 ⟨50,72,100⟩ (.stop [(11,3),(13,3),(17,3),(18,100)]) (.split 2 ⟨569,1000,6000⟩ (.split 4 ⟨103,150,400⟩ (.split 0 ⟨122,144,200⟩ (.stop [(11,3),(13,3),(17,3),(18,100)]) (.split 2 ⟨1138,1569,12000⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,1)]) (.stop [(11,31),(13,22),(18,1000),(22,4)])) (.split 5 ⟨14,107,200⟩ (.stop [(11,5),(18,100),(21,2)]) (.split 0 ⟨266,288,400⟩ (.stop [(11,4),(13,3),(17,4),(18,100),(21,1)]) (.stop [(11,332),(13,233),(17,56),(18,10000),(21,291),(22,64)]))))) (.stop [(11,1)])) (.stop [(11,2),(13,2),(17,10),(21,1)]))) (.split 5 ⟨14,107,200⟩ (.stop [(11,365),(13,174),(17,98),(18,1000),(21,37)]) (.stop [(13,21),(17,3),(18,100),(21,3)]))) (.stop [(13,10),(17,3),(22,2)])))) (.split 0 ⟨72,94,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 5 ⟨7,100,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(22,1)]) (.split 2 ⟨569,1000,6000⟩ (.split 0 ⟨144,166,200⟩ (.split 5 ⟨14,107,200⟩ (.stop [(11,10),(21,1)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨61,108,200⟩ (.stop [(0,99),(11,85),(13,59),(18,1000),(22,22)]) (.stop [(13,1)])) (.stop [(11,1)])) (.split 3 ⟨61,108,200⟩ (.stop [(0,135),(11,399),(13,280),(18,10000),(21,383),(22,94)]) (.stop [(11,5),(13,4),(18,10),(21,1)]))) (.stop [(11,1)]))) (.stop [(0,10),(11,5),(13,4),(21,2),(22,2)])) (.stop [(21,1)]))) (.stop [(13,10),(21,2),(22,3)]))) (.stop [(21,1)]))) (.stop [(11,3),(13,5),(22,3)]))) (.stop [(22,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_bridge_loT_ok : Boxes.verify t3011_bridge_loTP boxAll t3011_bridge_loTT = true := by
  decide +kernel

private def t3011_bridge_loWP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_nb, tp_ht, tp_oc_s]
private def t3011_bridge_loWT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(13,1),(18,100),(23,2)]) (.split 2 ⟨138,569,6000⟩ (.stop [(8,1)]) (.split 4 ⟨28,75,200⟩ (.stop [(18,1)]) (.stop [(13,1),(18,20),(23,1)])))) (.stop [(10,1),(13,2),(23,5)])) (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 4 ⟨28,75,200⟩ (.stop [(0,11),(17,9),(18,100)]) (.split 5 ⟨7,100,100⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 4 ⟨103,150,400⟩ (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(23,1)]) (.split 0 ⟨266,288,400⟩ (.stop [(18,1)]) (.split 4 ⟨206,253,800⟩ (.split 2 ⟨2276,2707,24000⟩ (.stop [(18,1)]) (.split 3 ⟨14,61,200⟩ (.stop [(14,1),(18,1000),(23,42)]) (.stop [(18,20),(23,1)]))) (.stop [(23,1)]))))) (.stop [(23,1)])) (.split 5 ⟨14,107,200⟩ (.stop [(17,7),(18,50),(23,7)]) (.split 4 ⟨103,150,400⟩ (.split 0 ⟨122,144,200⟩ (.stop [(17,1),(18,10),(23,1)]) (.split 4 ⟨206,253,800⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 0 ⟨266,288,400⟩ (.stop [(18,1)]) (.split 3 ⟨14,61,200⟩ (.stop [(14,13),(17,1585),(18,10000),(23,1306)]) (.split 2 ⟨5414,5845,48000⟩ (.split 0 ⟨554,576,800⟩ (.stop [(18,1)]) (.split 5 ⟨121,214,400⟩ (.stop [(17,1),(18,10),(23,1)]) (.stop [(17,1),(18,10),(23,1)]))) (.stop [(17,4),(18,50),(21,3),(23,4)])))) (.stop [(17,1)])) (.stop [(17,1),(23,5)]))) (.stop [(23,1)])))) (.stop [(17,169),(18,1000),(23,193)])))) (.stop [(17,1)])) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.stop [(18,50),(21,1)]) (.stop [(22,1)])) (.split 5 ⟨7,100,100⟩ (.split 3 ⟨61,108,200⟩ (.split 0 ⟨50,72,100⟩ (.stop [(13,4),(17,3),(18,100),(22,1),(23,4)]) (.split 2 ⟨569,1000,6000⟩ (.split 4 ⟨103,150,400⟩ (.split 0 ⟨122,144,200⟩ (.stop [(13,3),(17,3),(18,100),(23,3)]) (.split 5 ⟨14,107,200⟩ (.stop [(18,100),(21,2),(23,5)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(13,1),(18,100),(23,4)]) (.stop [(13,14),(17,3),(18,1000),(21,31),(23,38)])))) (.stop [(23,1)])) (.stop [(13,2),(17,10),(21,1),(22,1),(23,2)]))) (.stop [(13,3),(18,10),(22,3),(23,3)])) (.stop [(13,10),(17,3)])))) (.split 5 ⟨7,100,100⟩ (.stop [(23,1)]) (.stop [(23,1)])))) (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨72,94,100⟩ (.split 2 ⟨138,569,6000⟩ (.stop [(23,1)]) (.split 4 ⟨103,150,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(23,1)]) (.stop [(23,1)])) (.stop [(23,1)]))) (.stop [(0,1)]))) (.stop [(0,3),(13,1),(18,10),(23,3)])) (.stop [(10,1),(13,2),(23,5)])) (.split 4 ⟨14,61,100⟩ (.split 0 ⟨72,94,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨144,166,200⟩ (.split 5 ⟨14,107,200⟩ (.stop [(21,1),(23,10)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 4 ⟨206,253,800⟩ (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2276,2707,24000⟩ (.stop [(0,137),(13,16),(18,1000),(23,161)]) (.split 3 ⟨7,54,100⟩ (.split 5 ⟨121,214,400⟩ (.split 0 ⟨576,598,800⟩ (.split 2 ⟨4983,5414,48000⟩ (.stop [(0,1),(18,10),(23,2)]) (.split 5 ⟨242,335,800⟩ (.stop [(0,2),(17,1),(18,10),(23,3)]) (.split 3 ⟨14,61,200⟩ (.stop [(0,10041),(14,72),(17,7580),(18,50000),(23,15254)]) (.stop [(0,13),(18,100),(23,16)])))) (.stop [(0,5),(23,4)])) (.split 0 ⟨576,598,800⟩ (.split 2 ⟨4983,5414,48000⟩ (.stop [(0,1),(18,10),(23,2)]) (.split 3 ⟨14,61,200⟩ (.split 5 ⟨335,428,800⟩ (.split 3 ⟨28,75,400⟩ (.stop [(0,2),(14,1),(17,1),(18,10)]) (.stop [(0,23),(17,17),(18,100),(23,34)])) (.stop [(0,206),(14,1),(17,163),(18,1000),(23,303)])) (.split 5 ⟨335,428,800⟩ (.stop [(0,13),(18,100),(23,16)]) (.stop [(0,13),(18,100),(23,15)])))) (.stop [(0,5),(23,4)]))) (.split 3 ⟨61,108,200⟩ (.split 0 ⟨576,598,800⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,9),(13,1),(18,100),(23,11)]) (.stop [(0,3),(13,1),(18,100),(21,3),(23,7)])) (.split 5 ⟨121,214,400⟩ (.stop [(0,10),(21,1),(23,8)]) (.stop [(0,10),(13,1),(21,1),(23,8)]))) (.stop [(22,1)])))) (.stop [(0,10),(19,1),(21,1),(23,8)])) (.stop [(23,1)])) (.split 3 ⟨7,54,100⟩ (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 4 ⟨206,253,800⟩ (.split 0 ⟨576,598,800⟩ (.split 5 ⟨121,214,400⟩ (.split 3 ⟨14,61,200⟩ (.stop [(0,1),(17,2),(23,2)]) (.split 2 ⟨5414,5845,48000⟩ (.split 5 ⟨242,335,800⟩ (.stop [(0,7),(17,4),(18,100),(21,3),(23,13)]) (.split 3 ⟨75,122,400⟩ (.stop [(0,103),(17,102),(18,1000),(21,24),(23,192)]) (.stop [(0,1),(18,50),(21,2),(23,3)]))) (.stop [(17,3),(21,5),(23,2)]))) (.split 3 ⟨14,61,200⟩ (.stop [(0,2317),(14,2),(17,5000),(23,4706)]) (.split 2 ⟨5414,5845,48000⟩ (.split 3 ⟨75,122,400⟩ (.split 5 ⟨335,428,800⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 3 ⟨150,197,800⟩ (.stop [(0,23),(17,24),(18,100),(23,37)]) (.split 1 ⟨722454,731227,20000000⟩ (.split 5 ⟨670,763,1600⟩ (.stop [(0,69),(17,61),(18,1000),(21,33),(23,139)]) (.stop [(0,8),(17,7),(18,100),(21,3),(23,15)])) (.stop [(0,8),(17,8),(18,100),(21,3),(23,15)]))) (.stop [(0,2),(17,2),(18,10),(23,3)])) (.stop [(0,10),(17,10),(18,100),(21,3),(23,18)])) (.stop [(0,17),(18,1000),(21,43),(23,60)])) (.stop [(17,7),(21,10),(23,4)])))) (.split 2 ⟨5414,5845,48000⟩ (.split 3 ⟨14,61,200⟩ (.split 3 ⟨28,75,400⟩ (.stop [(0,10),(14,3)]) (.split 3 ⟨103,150,800⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,10),(19,1),(21,1),(23,8)]) (.stop [(0,10),(19,1),(21,1),(23,8)])) (.stop [(21,10),(23,1)]))) (.stop [(21,1)])) (.stop [(21,1)]))) (.stop [(23,1)])) (.stop [(21,1)])) (.stop [(21,1)])) (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨61,108,200⟩ (.split 0 ⟨576,598,800⟩ (.stop [(13,152),(18,10000),(21,433),(23,353)]) (.stop [(21,1)])) (.stop [(22,1)])) (.stop [(23,1)])) (.stop [(21,1)])) (.stop [(21,1)])))) (.stop [(23,1)]))) (.stop [(0,10),(19,1),(21,1),(23,9)]))) (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 5 ⟨107,200,200⟩ (.split 4 ⟨103,150,400⟩ (.split 4 ⟨206,253,800⟩ (.split 0 ⟨144,166,200⟩ (.split 5 ⟨214,307,400⟩ (.split 3 ⟨7,54,100⟩ (.stop [(0,45),(13,4),(17,51),(18,100),(23,89)]) (.stop [(13,1)])) (.stop [(23,1)])) (.stop [(0,1)])) (.stop [(23,1)])) (.stop [(23,1)])) (.stop [(13,1)])))) (.stop [(21,1)])) (.stop [(21,1)])) (.stop [(13,53),(14,2),(19,31),(23,100)])))) (.stop [(23,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_bridge_loW_ok : Boxes.verify t3011_bridge_loWP boxLoW t3011_bridge_loWT = true := by
  decide +kernel

private def t3011_unc_QP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_nb, tp_ht, tp_oc_s, tp_nQa]
private def t3011_unc_QT : Boxes.Proof := (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨7,54,50⟩ (.split 4 ⟨14,61,100⟩ (.split 0 ⟨25,47,50⟩ (.stop [(18,1000),(23,44),(24,25)]) (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨72,94,100⟩ (.split 2 ⟨138,569,6000⟩ (.stop [(23,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(23,1)]) (.stop [(23,1)]))) (.stop [(0,1)]))) (.stop [(24,1)]))) (.stop [(10,3),(23,10),(24,2)])) (.stop [(23,1)])) (.split 4 ⟨7,54,50⟩ (.split 0 ⟨25,47,50⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.split 0 ⟨50,72,100⟩ (.stop [(17,1),(18,20),(23,1)]) (.split 2 ⟨569,1000,6000⟩ (.split 4 ⟨28,75,200⟩ (.split 4 ⟨56,103,400⟩ (.stop [(17,1)]) (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(18,1)]) (.stop [(17,1),(18,10)])))) (.split 5 ⟨14,107,200⟩ (.stop [(17,1),(23,5)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 3 ⟨14,61,200⟩ (.stop [(14,22),(18,10000),(23,480),(24,107)]) (.stop [(18,100),(23,5),(24,1)]))) (.split 3 ⟨14,61,200⟩ (.stop [(14,5),(17,191),(18,1000),(23,152),(24,34)]) (.stop [(17,7),(18,50),(23,7),(24,2)]))) (.stop [(23,1)])))) (.stop [(17,1)]))) (.split 5 ⟨14,107,200⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,11),(17,53),(18,1000),(21,5),(22,12),(23,44),(24,22)]) (.stop [(17,1),(23,5),(24,1)])) (.stop [(24,1)]))) (.stop [(23,1)])) (.stop [(24,1)])) (.split 4 ⟨14,61,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 0 ⟨72,94,100⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨144,166,200⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 5 ⟨14,107,200⟩ (.stop [(23,1)]) (.split 4 ⟨103,150,400⟩ (.split 3 ⟨7,54,100⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨14,61,200⟩ (.split 5 ⟨121,214,400⟩ (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2276,2707,24000⟩ (.stop [(23,1)]) (.split 0 ⟨576,598,800⟩ (.split 2 ⟨4983,5414,48000⟩ (.stop [(0,1),(18,10),(23,2)]) (.split 5 ⟨242,335,800⟩ (.stop [(0,3),(17,2),(18,10),(23,5)]) (.split 3 ⟨28,75,400⟩ (.stop [(0,2),(14,1),(17,1),(18,10)]) (.stop [(0,11),(17,8),(18,50),(23,17),(24,1)])))) (.stop [(0,5),(23,4)]))) (.stop [(0,5),(23,4)])) (.stop [(0,17),(14,5),(18,100),(23,3),(24,47)])) (.stop [(0,14),(18,100),(23,18),(24,5)])) (.stop [(23,1)])) (.stop [(24,1)])) (.stop [(23,1)]))) (.split 3 ⟨7,54,100⟩ (.split 4 ⟨103,150,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(0,1),(17,2),(23,10)]) (.split 4 ⟨206,253,800⟩ (.split 3 ⟨14,61,200⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,474),(14,5),(17,955),(23,1000),(24,49)]) (.stop [(0,2),(14,1),(17,3),(24,10)])) (.stop [(0,4),(17,9),(23,10),(24,3)])) (.stop [(17,1),(23,5)]))) (.stop [(23,1)])) (.stop [(0,2),(18,100),(21,4),(23,9),(24,7)]))) (.stop [(0,10),(19,1),(21,1),(23,9)]))) (.stop [(24,1)])) (.stop [(21,1)])) (.stop [(21,1)])) (.stop [(14,5),(19,20),(23,100),(24,56)]))) (.stop [(23,1)])))
set_option maxHeartbeats 1000000000 in
private theorem t3011_unc_Q_ok : Boxes.verify t3011_unc_QP boxHiW t3011_unc_QT = true := by
  decide +kernel

private def t3011_unc_2KP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_nb, tp_ht, tp_oc_s, tp_Qa, tp_n2K]
private def t3011_unc_2KT : Boxes.Proof := (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.stop [(8,2),(23,1),(25,5)]) (.split 4 ⟨7,54,50⟩ (.split 0 ⟨50,72,100⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(18,10),(25,1)]) (.stop [(13,5),(17,3),(18,100),(22,5),(23,5),(25,9)])) (.stop [(4,2),(13,14),(17,7),(18,100),(23,18),(25,15)])) (.stop [(25,1)])) (.stop [(23,1)]))) (.stop [(25,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_unc_2K_ok : Boxes.verify t3011_unc_2KP boxHiW t3011_unc_2KT = true := by
  decide +kernel

private def t3011_unc_RKP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_nb, tp_ht, tp_oc_s, tp_Qa, tp_2K, tp_nRK]
private def t3011_unc_RKT : Boxes.Proof := (.split 4 ⟨7,54,50⟩ (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.stop [(13,13),(18,1000),(23,24)]) (.split 2 ⟨138,569,6000⟩ (.stop [(8,1)]) (.split 4 ⟨28,75,200⟩ (.stop [(18,1)]) (.stop [(13,1),(18,20),(23,1)])))) (.stop [(10,1),(13,2),(23,5)])) (.split 4 ⟨14,61,100⟩ (.split 3 ⟨7,54,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 4 ⟨28,75,200⟩ (.split 4 ⟨56,103,400⟩ (.stop [(17,1)]) (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(18,1)]) (.stop [(17,1),(18,10)])))) (.split 5 ⟨14,107,200⟩ (.stop [(17,3),(18,10),(23,9)]) (.split 2 ⟨1138,1569,12000⟩ (.split 4 ⟨103,150,400⟩ (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 0 ⟨266,288,400⟩ (.stop [(18,1)]) (.split 4 ⟨206,253,800⟩ (.split 2 ⟨2276,2707,24000⟩ (.stop [(18,1)]) (.split 3 ⟨14,61,200⟩ (.split 0 ⟨554,576,800⟩ (.stop [(18,1)]) (.split 2 ⟨4983,5414,48000⟩ (.stop [(18,1)]) (.split 3 ⟨28,75,400⟩ (.stop [(14,3),(17,9),(18,100)]) (.stop [(18,20),(23,1)])))) (.stop [(18,20),(23,1)]))) (.stop [(23,1)])))) (.stop [(23,1)])) (.split 0 ⟨122,144,200⟩ (.stop [(17,1),(18,10),(23,1)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 0 ⟨266,288,400⟩ (.stop [(17,1),(18,10),(23,1)]) (.split 4 ⟨206,253,800⟩ (.split 0 ⟨554,576,800⟩ (.stop [(17,1),(18,10),(23,1)]) (.split 2 ⟨5414,5845,48000⟩ (.split 3 ⟨14,61,200⟩ (.split 5 ⟨121,214,400⟩ (.stop [(17,1),(18,5),(23,1)]) (.stop [(17,1),(18,5),(23,1)])) (.split 5 ⟨121,214,400⟩ (.stop [(18,100),(23,5),(26,4)]) (.stop [(18,100),(23,5),(26,4)]))) (.stop [(17,12),(18,100),(23,10),(26,7)]))) (.stop [(23,1)]))) (.stop [(17,5),(23,2),(26,1)])) (.stop [(23,1)]))))))) (.split 0 ⟨50,72,100⟩ (.stop [(18,1)]) (.split 4 ⟨28,75,200⟩ (.split 4 ⟨56,103,400⟩ (.stop [(17,1)]) (.split 5 ⟨107,200,200⟩ (.split 4 ⟨159,206,800⟩ (.stop [(0,1),(17,1),(18,10)]) (.split 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(18,1)]) (.stop [(17,1),(18,10)])))) (.stop [(0,2),(13,5),(17,4)]))) (.split 5 ⟨107,200,200⟩ (.split 4 ⟨103,150,400⟩ (.split 5 ⟨214,307,400⟩ (.split 4 ⟨206,253,800⟩ (.split 2 ⟨1138,1569,12000⟩ (.stop [(17,1),(18,10),(23,1)]) (.stop [(13,1),(17,10),(18,50),(23,7)])) (.stop [(23,1)])) (.stop [(13,1)])) (.stop [(23,1)])) (.stop [(13,1)]))))) (.stop [(17,1)])) (.split 4 ⟨28,75,200⟩ (.split 3 ⟨61,108,200⟩ (.stop [(0,71),(18,10000),(21,213),(22,41)]) (.stop [(22,1)])) (.split 5 ⟨7,100,100⟩ (.split 3 ⟨61,108,200⟩ (.split 0 ⟨50,72,100⟩ (.stop [(13,4),(17,3),(18,100),(22,1),(23,4)]) (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨14,107,200⟩ (.stop [(18,1000),(21,25),(22,2),(23,58)]) (.split 4 ⟨103,150,400⟩ (.split 0 ⟨122,144,200⟩ (.stop [(13,4),(17,3),(18,100),(23,4)]) (.split 2 ⟨1138,1569,12000⟩ (.stop [(13,1),(18,100),(23,4)]) (.split 0 ⟨266,288,400⟩ (.stop [(13,3),(17,5),(18,100),(23,5)]) (.split 2 ⟨2707,3138,24000⟩ (.split 4 ⟨206,253,800⟩ (.stop [(13,16),(18,1000),(23,31),(26,30)]) (.stop [(23,1)])) (.stop [(13,3),(17,4),(18,100),(21,6),(23,5)]))))) (.stop [(23,1)]))) (.stop [(13,2),(17,10),(21,1),(22,1),(23,2)]))) (.stop [(13,3),(18,10),(22,3),(23,3)])) (.stop [(13,5),(17,1)])))) (.split 5 ⟨7,100,100⟩ (.stop [(23,1)]) (.stop [(23,1)])))) (.split 2 ⟨69,500,3000⟩ (.split 4 ⟨14,61,100⟩ (.split 2 ⟨138,569,6000⟩ (.stop [(0,9),(10,2),(13,2),(18,50),(23,11)]) (.split 0 ⟨72,94,100⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 4 ⟨103,150,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(23,1)]) (.stop [(23,1)])) (.stop [(23,1)]))) (.stop [(0,3),(13,1),(18,10),(23,3)])) (.stop [(0,1)]))) (.stop [(10,1),(13,2),(23,5)])) (.split 4 ⟨14,61,100⟩ (.split 0 ⟨72,94,100⟩ (.split 2 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 0 ⟨144,166,200⟩ (.split 5 ⟨14,107,200⟩ (.stop [(23,10),(26,1)]) (.split 4 ⟨103,150,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 4 ⟨206,253,800⟩ (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2276,2707,24000⟩ (.split 3 ⟨7,54,100⟩ (.stop [(0,1),(18,10),(23,2)]) (.stop [(0,8),(13,3),(18,100),(23,10)])) (.split 3 ⟨7,54,100⟩ (.split 0 ⟨576,598,800⟩ (.split 2 ⟨4983,5414,48000⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,1),(18,10),(23,2)]) (.stop [(0,1),(18,10),(23,2)])) (.split 5 ⟨121,214,400⟩ (.split 3 ⟨14,61,200⟩ (.split 5 ⟨242,335,800⟩ (.stop [(0,2),(17,1),(18,10),(23,3)]) (.split 1 ⟨361227,370000,10000000⟩ (.split 3 ⟨28,75,400⟩ (.stop [(0,2),(14,1),(17,1),(18,10)]) (.split 5 ⟨577,670,1600⟩ (.stop [(0,11),(17,8),(18,50),(23,17)]) (.split 1 ⟨722454,731227,20000000⟩ (.split 3 ⟨103,150,800⟩ (.split 1 ⟨1444908,1453681,40000000⟩ (.split 3 ⟨206,253,1600⟩ (.split 6 ⟨3,6,1000⟩ (.stop [(0,3),(18,100),(23,8),(26,5)]) (.split 4 ⟨412,459,1600⟩ (.stop [(0,248),(14,1),(17,205),(18,1000),(23,381)]) (.stop [(23,1)]))) (.stop [(0,32),(18,1000),(23,77),(26,52)])) (.stop [(0,23),(17,17),(18,100),(23,34)])) (.stop [(0,3),(18,100),(23,8),(26,5)])) (.stop [(0,1),(17,1),(18,5),(23,2)])))) (.stop [(0,3),(17,3),(18,10),(23,5)]))) (.stop [(0,1),(18,25),(23,2),(26,1)])) (.split 3 ⟨14,61,200⟩ (.split 3 ⟨28,75,400⟩ (.stop [(0,2),(14,1),(17,1),(18,10)]) (.split 5 ⟨335,428,800⟩ (.split 3 ⟨103,150,800⟩ (.split 1 ⟨361227,370000,10000000⟩ (.split 3 ⟨206,253,1600⟩ (.split 5 ⟨670,763,1600⟩ (.split 1 ⟨722454,731227,20000000⟩ (.split 6 ⟨3,6,1000⟩ (.stop [(0,31),(18,1000),(23,75),(26,54)]) (.split 4 ⟨412,459,1600⟩ (.split 0 ⟨1152,1174,1600⟩ (.split 2 ⟨10397,10828,96000⟩ (.stop [(18,25),(23,1)]) (.split 1 ⟨1444908,1453681,40000000⟩ (.split 1 ⟨2889816,2898589,80000000⟩ (.split 5 ⟨1340,1433,3200⟩ (.split 3 ⟨412,459,3200⟩ (.split 6 ⟨9,12,2000⟩ (.stop [(17,13),(18,100),(23,12)]) (.split 4 ⟨824,871,3200⟩ (.stop [(0,25),(17,24),(18,100),(23,39)]) (.stop [(17,23),(23,100),(26,5)]))) (.stop [(0,14),(18,500),(23,36),(26,27)])) (.split 6 ⟨9,12,2000⟩ (.stop [(17,1),(18,50),(23,3),(26,2)]) (.split 4 ⟨824,871,3200⟩ (.stop [(0,251),(14,1),(17,240),(18,1000),(23,392)]) (.stop [(17,12),(23,50),(26,3)])))) (.stop [(0,23),(17,21),(18,100),(23,36)])) (.stop [(0,26),(17,27),(18,100),(23,44)]))) (.split 2 ⟨10397,10828,96000⟩ (.stop [(0,15),(18,100),(23,17)]) (.split 1 ⟨1444908,1453681,40000000⟩ (.split 1 ⟨2889816,2898589,80000000⟩ (.split 5 ⟨1340,1433,3200⟩ (.stop [(0,100),(18,58),(23,88),(26,15)]) (.stop [(0,100),(18,59),(23,87),(26,16)])) (.stop [(0,10),(17,3),(18,1),(23,10)])) (.stop [(0,10),(17,3),(18,1),(23,10)])))) (.stop [(23,1)]))) (.stop [(0,3),(17,3),(18,10),(23,5)])) (.split 1 ⟨722454,731227,20000000⟩ (.split 6 ⟨3,6,1000⟩ (.stop [(0,31),(18,1000),(23,74),(26,54)]) (.split 4 ⟨412,459,1600⟩ (.split 0 ⟨1152,1174,1600⟩ (.stop [(0,228),(14,1),(17,208),(18,1000),(23,353)]) (.stop [(0,100),(18,60),(23,87),(26,16)])) (.stop [(23,1)]))) (.stop [(0,3),(17,3),(18,10),(23,5)]))) (.split 5 ⟨670,763,1600⟩ (.stop [(0,31),(18,1000),(23,76),(26,53)]) (.stop [(0,30),(18,1000),(23,75),(26,53)]))) (.stop [(0,3),(17,3),(18,10),(23,5)])) (.stop [(0,30),(18,1000),(23,74),(26,51)])) (.stop [(0,235),(17,180),(18,1000),(23,344)]))) (.stop [(0,37),(18,1000),(23,76),(26,40)])))) (.split 5 ⟨121,214,400⟩ (.stop [(0,10),(23,8),(26,1)]) (.stop [(0,10),(23,8),(26,1)]))) (.split 3 ⟨61,108,200⟩ (.split 0 ⟨576,598,800⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,9),(13,1),(18,100),(23,11)]) (.stop [(0,3),(13,2),(18,100),(23,6),(26,3)])) (.stop [(0,50),(13,13),(18,18),(23,35),(26,7)])) (.stop [(22,1)])))) (.stop [(0,10),(23,8),(26,1)])) (.stop [(23,1)])) (.split 3 ⟨7,54,100⟩ (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 0 ⟨576,598,800⟩ (.split 4 ⟨206,253,800⟩ (.split 2 ⟨5414,5845,48000⟩ (.split 3 ⟨14,61,200⟩ (.split 3 ⟨28,75,400⟩ (.stop [(14,1),(17,5),(26,1)]) (.split 5 ⟨121,214,400⟩ (.stop [(17,4),(18,10),(23,3),(26,1)]) (.stop [(17,35),(18,100),(23,24),(26,14)]))) (.split 5 ⟨121,214,400⟩ (.stop [(18,20),(23,1),(26,1)]) (.stop [(18,100),(23,5),(26,6)]))) (.stop [(26,1)])) (.stop [(23,1)])) (.stop [(26,1)])) (.stop [(26,1)])) (.stop [(26,1)])) (.split 0 ⟨288,310,400⟩ (.split 2 ⟨2707,3138,24000⟩ (.split 4 ⟨206,253,800⟩ (.split 3 ⟨61,108,200⟩ (.split 0 ⟨576,598,800⟩ (.split 2 ⟨5414,5845,48000⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,17),(13,15),(18,1000),(23,50),(26,36)]) (.stop [(13,2),(18,100),(23,3),(26,5)])) (.stop [(26,1)])) (.stop [(26,1)])) (.stop [(22,1)])) (.stop [(23,1)])) (.stop [(26,1)])) (.stop [(26,1)])))) (.stop [(23,1)]))) (.stop [(0,10),(23,9),(26,1)]))) (.split 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.split 5 ⟨107,200,200⟩ (.split 4 ⟨103,150,400⟩ (.split 0 ⟨144,166,200⟩ (.split 4 ⟨206,253,800⟩ (.split 5 ⟨214,307,400⟩ (.split 2 ⟨1138,1569,12000⟩ (.split 0 ⟨288,310,400⟩ (.split 3 ⟨7,54,100⟩ (.stop [(0,10),(17,3),(18,50),(23,12)]) (.stop [(13,1)])) (.stop [(0,10),(23,7),(26,1)])) (.split 3 ⟨7,54,100⟩ (.stop [(0,20),(13,3),(17,23),(18,50),(23,29)]) (.stop [(13,1)]))) (.stop [(13,1)])) (.stop [(23,1)])) (.stop [(0,1)])) (.stop [(23,1)])) (.stop [(13,1)])))) (.stop [(26,1)])) (.stop [(26,1)])) (.stop [(13,27),(14,1),(23,50),(26,15)])))) (.stop [(23,1)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_unc_RK_ok : Boxes.verify t3011_unc_RKP boxHiW t3011_unc_RKT = true := by
  decide +kernel

private def t3011_unc_gapP : List (Poly 7) := [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord, tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread, tp_w_vpair, tp_w_pair, tp_R0_nn, tp_h0_fit, tp_nb, tp_ht, tp_oc_s, tp_Qa, tp_2K, tp_RK, tp_ngap]
private def t3011_unc_gapT : Boxes.Proof := (.split 0 ⟨25,47,50⟩ (.split 2 ⟨69,500,3000⟩ (.stop [(26,1)]) (.split 0 ⟨50,72,100⟩ (.split 2 ⟨569,1000,6000⟩ (.stop [(26,1)]) (.split 4 ⟨7,54,50⟩ (.split 2 ⟨1569,2000,12000⟩ (.stop [(17,40),(22,3),(26,50)]) (.stop [(13,2),(17,100),(22,10),(23,4),(26,3)])) (.stop [(23,1)]))) (.split 2 ⟨569,1000,6000⟩ (.stop [(17,29),(21,237),(22,47),(23,74),(24,75),(26,1000),(27,643)]) (.split 0 ⟨122,144,200⟩ (.split 2 ⟨1569,2000,12000⟩ (.split 4 ⟨7,54,50⟩ (.split 5 ⟨7,100,100⟩ (.stop [(1,1),(17,29),(21,46),(22,1),(23,10),(26,100),(27,40)]) (.stop [(26,10),(27,9)])) (.stop [(23,1)])) (.stop [(17,10),(21,1)])) (.stop [(17,54),(22,15),(23,36),(26,86),(27,100)]))))) (.stop [(0,11),(1,3),(22,13),(23,16),(24,17),(26,100),(27,91)]))
set_option maxHeartbeats 1000000000 in
private theorem t3011_unc_gap_ok : Boxes.verify t3011_unc_gapP boxHiW t3011_unc_gapT = true := by
  decide +kernel

private def t3011_unc_marginP : List (Poly 8) := [PairedBoxes.liftPair0 tp_K_nn, PairedBoxes.liftPair0 tp_eb, PairedBoxes.liftPair0 tp_al, PairedBoxes.liftPair0 tp_Q_nn, PairedBoxes.liftPair0 tp_V0_nn, PairedBoxes.liftPair0 tp_V_nn, PairedBoxes.liftPair0 tp_Gam_nn, PairedBoxes.liftPair0 tp_chord, PairedBoxes.liftPair0 tp_excess, PairedBoxes.liftPair0 tp_moment, PairedBoxes.liftPair0 tp_res, PairedBoxes.liftPair0 tp_oc_a, PairedBoxes.liftPair0 tp_wo, PairedBoxes.liftPair0 tp_wt, PairedBoxes.liftPair0 tp_sep, PairedBoxes.liftPair0 tp_w_base, PairedBoxes.liftPair0 tp_w_spread, PairedBoxes.liftPair0 tp_w_vpair, PairedBoxes.liftPair0 tp_w_pair, PairedBoxes.liftPair0 tp_R0_nn, PairedBoxes.liftPair0 tp_h0_fit, PairedBoxes.liftPair0 tp_nb, PairedBoxes.liftPair0 tp_ht, PairedBoxes.liftPair0 tp_oc_s, PairedBoxes.liftPair0 tp_gap, PairedBoxes.liftPair0 tp_NZ, tp8_not_unc]
private def t3011_unc_marginT : PairedBoxes.Split := (.cut 0 ⟨25,47,50⟩ (.cut 2 ⟨69,500,3000⟩ (.cut 2 ⟨138,569,6000⟩ (.stop [(24,1)]) (.cut 0 ⟨50,72,100⟩ (.stop [(24,1)]) (.cut 4 ⟨7,54,50⟩ (.cut 4 ⟨14,61,100⟩ (.stop [(13,26),(18,1000),(23,15),(24,43)]) (.stop [(13,1),(23,2)])) (.stop [(23,1)])))) (.cut 4 ⟨7,54,50⟩ (.cut 0 ⟨50,72,100⟩ (.cut 2 ⟨569,1000,6000⟩ (.cut 4 ⟨14,61,100⟩ (.stop [(13,5),(17,24),(18,50),(22,2),(23,3),(24,13)]) (.stop [(13,2),(17,8),(23,1),(24,10)])) (.cut 3 ⟨7,54,100⟩ (.stop [(10,1),(17,10),(23,1)]) (.cut 4 ⟨14,61,100⟩ (.stop [(13,2),(17,10),(22,2),(23,1),(24,3)]) (.stop [(13,5),(17,10),(23,2),(24,6)])))) (.cut 4 ⟨14,61,100⟩ (.cut 2 ⟨569,1000,6000⟩ (.cut 5 ⟨7,100,100⟩ (.cut 4 ⟨28,75,200⟩ (.cut 3 ⟨7,54,100⟩ (.cut 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.cut 4 ⟨56,103,400⟩ (.stop [(0,1)]) (.cut 2 ⟨1138,1569,12000⟩ (.stop [(18,1)]) (.stop [(17,1),(18,10)])))) (.cut 3 ⟨61,108,200⟩ (.stop [(18,50),(21,1)]) (.stop [(22,1)]))) (.cut 2 ⟨1138,1569,12000⟩ (.cut 3 ⟨7,54,100⟩ (.cut 4 ⟨103,150,400⟩ (.cut 0 ⟨122,144,200⟩ (.stop [(18,1)]) (.cut 5 ⟨14,107,200⟩ (.stop [(23,1)]) (.cut 0 ⟨266,288,400⟩ (.stop [(18,1)]) (.cut 4 ⟨206,253,800⟩ (.cut 2 ⟨2276,2707,24000⟩ (.stop [(18,1)]) (.cut 3 ⟨14,61,200⟩ (.cut 0 ⟨554,576,800⟩ (.stop [(18,1)]) (.cut 2 ⟨4983,5414,48000⟩ (.stop [(18,1)]) (.cut 3 ⟨28,75,400⟩ (.stop [(14,3),(17,9),(18,100)]) (.stop [(18,20),(23,1)])))) (.stop [(18,20),(23,1)]))) (.stop [(23,1)]))))) (.stop [(23,1)])) (.cut 5 ⟨14,107,200⟩ (.stop [(23,1)]) (.stop [(13,1),(18,50),(23,2)]))) (.cut 5 ⟨14,107,200⟩ (.cut 5 ⟨28,121,400⟩ (.stop [(23,1)]) (.cut 4 ⟨103,150,400⟩ (.cut 3 ⟨7,54,100⟩ (.stop [(17,3),(18,10),(23,8)]) (.stop [(17,22),(21,1),(22,5),(23,100)])) (.stop [(23,1)]))) (.cut 3 ⟨7,54,100⟩ (.cut 4 ⟨103,150,400⟩ (.cut 0 ⟨122,144,200⟩ (.stop [(17,1),(18,10),(23,1)]) (.cut 4 ⟨206,253,800⟩ (.cut 2 ⟨2707,3138,24000⟩ (.cut 0 ⟨266,288,400⟩ (.stop [(18,1)]) (.cut 3 ⟨14,61,200⟩ (.cut 2 ⟨5414,5845,48000⟩ (.cut 5 ⟨121,214,400⟩ (.stop [(17,1),(18,5),(23,1)]) (.stop [(17,1),(18,5),(23,1)])) (.stop [(17,1)])) (.cut 2 ⟨5414,5845,48000⟩ (.cut 0 ⟨554,576,800⟩ (.stop [(18,1)]) (.cut 5 ⟨121,214,400⟩ (.stop [(17,1),(18,10),(23,1)]) (.stop [(13,1),(17,8),(18,100),(23,7)]))) (.cut 5 ⟨121,214,400⟩ (.stop [(17,9),(18,100),(21,6),(23,9)]) (.stop [(13,1),(17,16),(18,100),(21,7),(23,11)]))))) (.stop [(17,1)])) (.stop [(17,1),(23,5)]))) (.stop [(23,1)])) (.cut 3 ⟨61,108,200⟩ (.cut 4 ⟨103,150,400⟩ (.cut 0 ⟨122,144,200⟩ (.stop [(13,3),(17,4),(18,100),(23,4)]) (.cut 0 ⟨266,288,400⟩ (.stop [(13,3),(17,5),(18,100),(23,5)]) (.cut 4 ⟨206,253,800⟩ (.cut 2 ⟨2707,3138,24000⟩ (.cut 0 ⟨554,576,800⟩ (.stop [(13,2),(17,1),(18,100),(21,2),(23,4)]) (.cut 2 ⟨5414,5845,48000⟩ (.cut 5 ⟨121,214,400⟩ (.stop [(13,1),(18,100),(21,2),(23,4)]) (.stop [(13,1),(18,100),(21,3),(23,4)])) (.stop [(13,16),(18,1000),(21,46),(23,35)]))) (.stop [(13,2),(17,1),(18,100),(21,5),(23,3)])) (.stop [(13,1),(17,2),(23,10)])))) (.stop [(23,1)])) (.stop [(13,6),(22,10),(23,9)])))))) (.cut 4 ⟨28,75,200⟩ (.cut 3 ⟨7,54,100⟩ (.stop [(13,4),(17,95),(18,1094),(23,4),(26,10000)]) (.stop [(0,2),(13,7),(17,4),(18,29),(26,100)])) (.cut 5 ⟨107,200,200⟩ (.cut 4 ⟨103,150,400⟩ (.cut 3 ⟨7,54,100⟩ (.stop [(13,25),(17,222),(18,722),(23,326),(26,10000)]) (.stop [(13,1)])) (.stop [(23,1)])) (.stop [(13,1)])))) (.cut 3 ⟨7,54,100⟩ (.stop [(17,1)]) (.cut 5 ⟨7,100,100⟩ (.stop [(13,25),(17,100),(21,17),(22,14),(23,26)]) (.stop [(13,5),(17,10),(21,2),(22,1)])))) (.cut 5 ⟨7,100,100⟩ (.stop [(23,1)]) (.stop [(23,1)])))) (.stop [(23,1)]))) (.cut 2 ⟨69,500,3000⟩ (.cut 2 ⟨138,569,6000⟩ (.stop [(0,3),(10,3),(23,7),(24,3),(26,1000)]) (.cut 0 ⟨72,94,100⟩ (.cut 4 ⟨7,54,50⟩ (.cut 5 ⟨7,100,100⟩ (.cut 4 ⟨14,61,100⟩ (.cut 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.stop [(0,7),(18,33),(23,21),(24,6),(26,1000)])) (.stop [(23,1)])) (.stop [(0,8),(13,8),(18,146),(23,23),(26,1000)])) (.stop [(23,1)])) (.stop [(0,9),(10,5),(23,10),(26,1000)]))) (.cut 4 ⟨7,54,50⟩ (.cut 0 ⟨72,94,100⟩ (.cut 4 ⟨14,61,100⟩ (.cut 2 ⟨569,1000,6000⟩ (.cut 5 ⟨7,100,100⟩ (.cut 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.cut 0 ⟨144,166,200⟩ (.cut 5 ⟨14,107,200⟩ (.stop [(17,1),(21,2),(23,23),(26,100)]) (.cut 4 ⟨103,150,400⟩ (.cut 4 ⟨206,253,800⟩ (.cut 2 ⟨1138,1569,12000⟩ (.cut 0 ⟨288,310,400⟩ (.cut 2 ⟨2276,2707,24000⟩ (.stop [(13,19),(18,1064),(23,173),(26,10000)]) (.cut 5 ⟨121,214,400⟩ (.cut 0 ⟨576,598,800⟩ (.cut 3 ⟨7,54,100⟩ (.cut 2 ⟨4983,5414,48000⟩ (.stop [(18,11),(23,2),(26,100)]) (.cut 5 ⟨242,335,800⟩ (.stop [(17,5),(18,86),(23,22),(26,1000)]) (.cut 3 ⟨14,61,200⟩ (.stop [(14,6),(17,1373),(18,6716),(23,2539),(26,100000)]) (.stop [(18,13),(23,2),(26,100)])))) (.stop [(13,3),(18,176),(23,19),(26,1000)])) (.stop [(23,1),(26,100)])) (.cut 0 ⟨576,598,800⟩ (.cut 3 ⟨7,54,100⟩ (.cut 2 ⟨4983,5414,48000⟩ (.stop [(18,11),(23,2),(26,100)]) (.cut 3 ⟨14,61,200⟩ (.cut 5 ⟨335,428,800⟩ (.cut 1 ⟨361227,370000,10000000⟩ (.cut 3 ⟨28,75,400⟩ (.stop [(14,1),(17,1),(18,9),(26,100)]) (.stop [(17,14),(18,75),(23,26),(26,1000)])) (.stop [(17,1),(18,7),(23,3),(26,100)])) (.stop [(17,15),(18,68),(23,26),(26,1000)])) (.stop [(18,7),(23,1),(26,50)]))) (.stop [(13,4),(18,183),(23,19),(26,1000)])) (.stop [(23,1),(26,100)])))) (.stop [(0,1),(23,1),(26,5)])) (.cut 3 ⟨7,54,100⟩ (.cut 0 ⟨288,310,400⟩ (.cut 2 ⟨2707,3138,24000⟩ (.cut 5 ⟨121,214,400⟩ (.cut 0 ⟨576,598,800⟩ (.cut 3 ⟨14,61,200⟩ (.stop [(17,1),(23,1),(26,25)]) (.cut 2 ⟨5414,5845,48000⟩ (.cut 5 ⟨242,335,800⟩ (.stop [(17,13),(18,194),(21,3),(23,31),(26,1000)]) (.cut 3 ⟨75,122,400⟩ (.stop [(17,16),(18,95),(23,27),(26,1000)]) (.cut 1 ⟨361227,370000,10000000⟩ (.cut 3 ⟨197,244,800⟩ (.stop [(17,73),(18,4583),(21,171),(23,397),(26,10000)]) (.stop [(18,435),(21,17),(23,27),(26,500)])) (.stop [(17,1),(18,29),(21,1),(23,3),(26,100)])))) (.stop [(17,3),(21,5),(23,2)]))) (.stop [(19,1),(21,1),(23,14),(26,1000)])) (.cut 0 ⟨576,598,800⟩ (.cut 3 ⟨14,61,200⟩ (.stop [(14,1),(17,13645),(23,12817),(26,364262)]) (.cut 2 ⟨5414,5845,48000⟩ (.cut 5 ⟨335,428,800⟩ (.cut 3 ⟨75,122,400⟩ (.cut 1 ⟨361227,370000,10000000⟩ (.cut 1 ⟨722454,731227,20000000⟩ (.cut 3 ⟨150,197,800⟩ (.stop [(17,17),(18,84),(23,27),(26,1000)]) (.cut 5 ⟨670,763,1600⟩ (.cut 1 ⟨1444908,1453681,40000000⟩ (.cut 6 ⟨3,6,1000⟩ (.stop [(17,15),(18,162),(21,3),(23,29),(26,1000)]) (.cut 4 ⟨412,459,1600⟩ (.cut 0 ⟨1152,1174,1600⟩ (.cut 2 ⟨10828,11259,96000⟩ (.stop [(17,15),(18,101),(23,26),(26,1000)]) (.stop [(17,10),(21,2),(23,5)])) (.stop [(17,62),(18,433),(21,14),(23,193),(26,10000)])) (.stop [(23,1)]))) (.stop [(17,2),(18,10),(23,3),(26,100)])) (.stop [(17,169),(18,953),(23,272),(26,10000)]))) (.stop [(17,2),(18,10),(23,3),(26,100)])) (.stop [(17,2),(18,9),(23,3),(26,100)])) (.cut 1 ⟨361227,370000,10000000⟩ (.cut 3 ⟨197,244,800⟩ (.cut 1 ⟨722454,731227,20000000⟩ (.cut 5 ⟨670,763,1600⟩ (.cut 6 ⟨3,6,1000⟩ (.stop [(18,869),(21,37),(23,55),(26,1000)]) (.cut 4 ⟨412,459,1600⟩ (.cut 0 ⟨1152,1174,1600⟩ (.cut 2 ⟨10828,11259,96000⟩ (.cut 3 ⟨394,441,1600⟩ (.cut 1 ⟨1444908,1453681,40000000⟩ (.cut 6 ⟨9,12,2000⟩ (.stop [(17,7),(18,503),(21,19),(23,41),(26,1000)]) (.cut 4 ⟨824,871,3200⟩ (.stop [(17,1),(18,13),(26,100)]) (.cut 0 ⟨2304,2326,3200⟩ (.stop [(17,3),(18,100),(23,5)]) (.cut 2 ⟨21656,22087,192000⟩ (.stop [(18,8),(23,1),(26,50)]) (.cut 1 ⟨2889816,2898589,80000000⟩ (.cut 3 ⟨788,835,3200⟩ (.cut 5 ⟨1340,1433,3200⟩ (.stop [(17,12),(18,253),(21,7),(23,32),(26,1000)]) (.stop [(17,123),(18,2555),(21,73),(23,319),(26,10000)])) (.stop [(18,79),(21,3),(23,5),(26,100)])) (.stop [(17,12),(18,280),(21,8),(23,33),(26,1000)])))))) (.stop [(17,12),(18,241),(21,6),(23,31),(26,1000)])) (.stop [(18,81),(21,3),(23,5),(26,100)])) (.stop [(17,3),(18,50),(21,3),(23,4)])) (.stop [(17,23),(18,576),(21,35),(23,179),(26,10000)])) (.stop [(23,1)]))) (.cut 6 ⟨3,6,1000⟩ (.stop [(18,45),(21,2),(23,3),(26,50)]) (.cut 4 ⟨412,459,1600⟩ (.cut 0 ⟨1152,1174,1600⟩ (.cut 2 ⟨10828,11259,96000⟩ (.cut 3 ⟨394,441,1600⟩ (.stop [(17,122),(18,2953),(21,89),(23,334),(26,10000)]) (.stop [(18,83),(21,3),(23,5),(26,100)])) (.stop [(17,3),(18,50),(21,3),(23,4)])) (.stop [(17,1),(18,30),(21,2),(23,9),(26,500)])) (.stop [(23,1)])))) (.stop [(17,12),(18,282),(21,8),(23,33),(26,1000)])) (.stop [(18,933),(21,37),(23,56),(26,1000)])) (.stop [(17,1),(18,26),(21,1),(23,3),(26,100)]))) (.cut 3 ⟨75,122,400⟩ (.stop [(17,2),(18,10),(23,3),(26,100)]) (.stop [(13,6),(17,18),(18,93),(23,24),(26,1000)]))) (.stop [(17,7),(21,10),(23,4)]))) (.stop [(19,1),(21,1),(23,14),(26,1000)]))) (.stop [(21,1)])) (.stop [(21,1)])) (.cut 0 ⟨288,310,400⟩ (.cut 2 ⟨2707,3138,24000⟩ (.cut 3 ⟨61,108,200⟩ (.cut 0 ⟨576,598,800⟩ (.cut 2 ⟨5414,5845,48000⟩ (.cut 5 ⟨121,214,400⟩ (.stop [(13,1),(18,87),(21,3),(23,5),(26,100)]) (.stop [(13,1),(18,98),(21,4),(23,5),(26,100)])) (.stop [(21,1)])) (.stop [(21,1)])) (.stop [(22,1)])) (.stop [(21,1)])) (.stop [(21,1)])))) (.stop [(19,1),(21,1),(23,10)])) (.stop [(23,1)]))) (.stop [(0,10),(19,1),(21,1),(23,9)]))) (.cut 4 ⟨28,75,200⟩ (.stop [(0,1)]) (.cut 5 ⟨107,200,200⟩ (.cut 4 ⟨103,150,400⟩ (.cut 0 ⟨144,166,200⟩ (.cut 4 ⟨206,253,800⟩ (.cut 2 ⟨1138,1569,12000⟩ (.stop [(13,1),(18,102),(23,18),(26,1000)]) (.cut 5 ⟨214,307,400⟩ (.cut 0 ⟨288,310,400⟩ (.cut 3 ⟨7,54,100⟩ (.stop [(13,2),(17,19),(18,56),(23,25),(26,1000)]) (.stop [(13,1)])) (.stop [(21,1)])) (.stop [(13,1)]))) (.stop [(23,1)])) (.stop [(0,1)])) (.stop [(23,1)])) (.stop [(13,1)])))) (.stop [(21,1)])) (.stop [(13,54),(14,2),(19,31),(23,100)])) (.stop [(19,1)])) (.stop [(23,1)]))))
set_option maxHeartbeats 1000000000 in
private theorem t3011_unc_margin_ok :
    PairedBoxes.check t3011_unc_marginP boxHiW t3011_unc_marginT = true := by
  decide +kernel

private def coord3011 (q d s X G P W : F) : Nat → F
  | 0 => q | 1 => d | 2 => s | 3 => X | 4 => G | 5 => P | 6 => W | _ => 0

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_K_nn (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_K_nn = (1 - q) * G - 2 * d := by
  dsimp only [tp_K_nn, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_eb (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_eb = P - (G - 2 * d) := by
  dsimp only [tp_eb, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_al (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_al = 2 * ((1 - W) - (X + 1/2 - d)) := by
  dsimp only [tp_al, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_Q_nn (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_Q_nn = 1 - W - P := by
  dsimp only [tp_Q_nn, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_V0_nn (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_V0_nn = (q - 3 * s) * X - d := by
  dsimp only [tp_V0_nn, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_V_nn (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_V_nn = 2 * ((q - 3 * s) * X - d - (2 * X - G) * ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) := by
  dsimp only [tp_V_nn, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_Gam_nn (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_Gam_nn = 2 * ((1/2 - (3/2 - d) * s) - q * (1/2 - d - s * G)) := by
  dsimp only [tp_Gam_nn, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_chord (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_chord = 2 * ((1 - q) * (q - 3 * s) - q * ((1/2 - (3/2 - d) * s) - q * (1/2 - d - s * G))) := by
  dsimp only [tp_chord, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_excess (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_excess = 2 * (q * (3 * s - (1 - q) + ((1/2 - (3/2 - d) * s) - q * (1/2 - d - s * G))) - (2 * q - 1) * (s * P)) := by
  dsimp only [tp_excess, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_moment (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_moment = 2 * ((d + s * (X + G)) * ((1/2 - (3/2 - d) * s) - q * (1/2 - d - s * G)) - (1 - q) * (d + s * G) + s * ((3/2 - d) - 3 * (1/2 - d - s * G))) := by
  dsimp only [tp_moment, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_res (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_res = 2 * ((3/2 - d) * s - d - s * G - s * P - s * (G - 2 * d)) := by
  dsimp only [tp_res, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_oc_a (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_oc_a = 2 * (P * ((3/2 - d) * s - d - s * G - s * P) - (G - 2 * d) * (s * (1 - W))) := by
  dsimp only [tp_oc_a, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_wo (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_wo = 2 * (P * ((3/2 - d) * s - d - s * G - s * P - s * (G - 2 * d)) - (1 - W - P) * s * (G - 2 * d)) := by
  dsimp only [tp_wo, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_wt (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_wt = 2 * (P * ((3/2 - d) * s - d - s * G - s * P - s * (G - 2 * d)) - (1 - W - P) * (s * (X + 1/2 - d) - s * (1 - W - P))) := by
  dsimp only [tp_wt, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_sep (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_sep = 2 * X - G := by
  dsimp only [tp_sep, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_w_base (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_w_base = 2 * ((1 - W) * (s * (1 - W) - s * (X + 1/2 - d)) - P * (d + s * (2 * G - X) - 2 * s * W)) := by
  dsimp only [tp_w_base, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_w_spread (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_w_spread = 2 * ((1 - W) * (s * (1/2 + d - X + W)) - P * (d + s * (2 * G - X))) := by
  dsimp only [tp_w_spread, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_w_vpair (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_w_vpair = 2 * (((q - 3 * s) * X - d - (2 * X - G) * ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (1 - W) * (d + s * (2 * G - X) - s * (1/2 + d - X + W))) := by
  dsimp only [tp_w_vpair, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_w_pair (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_w_pair = 2 * (2 * (1 - q) * ((q - 3 * s) * (s * X) - d * s - s * (2 * X - G) * ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - 2 * (2 * q - 1) * (d + s * (2 * G - X)) * (s * (1 - W - P)) + (d + s * (2 * G - X)) * (q * (3 * s - (1 - q) + ((1/2 - (3/2 - d) * s) - q * (1/2 - d - s * G))) - (2 * q - 1) * (s * P)) + (2 * q - 1) * (s * (1 - W) * (s * (1/2 + d - X + W)) - s * P * (d + s * (2 * G - X)))) := by
  dsimp only [tp_w_pair, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_nat (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_nat = 2 * (1/2 + d - X - 2 * P - W) := by
  dsimp only [tp_nat, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_R0_nn (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_R0_nn = 2 * ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) := by
  dsimp only [tp_R0_nn, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_h0_fit (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_h0_fit = 2 * ((1 - q) * (1/2 - s * X) - s * (1 - W)) := by
  dsimp only [tp_h0_fit, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_oc_s (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_oc_s = 2 * (P * ((3/2 - d) * s - d - s * G - s * P) - (G - 2 * d) * s) := by
  dsimp only [tp_oc_s, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_ni1 (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_ni1 = 2 * ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) - (1 - q) * (1 - q) * (s * (2 * X - G)) := by
  dsimp only [tp_ni1, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_ni2_Tb (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_ni2_Tb = 2 * ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) - (2 * q - 1) * (s * P) := by
  dsimp only [tp_ni2_Tb, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_ni2_AM (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_ni2_AM = 2 * ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) - (1 - q) * (1 - q) * (d + s * (X + G)) := by
  dsimp only [tp_ni2_AM, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_nht (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_nht = (3/2 - d) - 3 * (1/2 + s * (G - X)) := by
  dsimp only [tp_nht, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_ht (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_ht = 3 * (1/2 + s * (G - X)) - (3/2 - d) := by
  dsimp only [tp_ht, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_ng1 (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_ng1 = 2 * (((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) - (1 - q) * (1 - q) * (s * G)) := by
  dsimp only [tp_ng1, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_ng2 (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_ng2 = (1 - q) * (1 - 2 * (1/2 + s * (G - X))) * (1/2 - s * X) - (s * (1 - W)) * (s * (2 * X - G)) := by
  dsimp only [tp_ng2, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_ne1 (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_ne1 = q * (1 - q) - (2 * q * s * (1 - W) + (1 - q) * s * P + q * s * P) := by
  dsimp only [tp_ne1, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_t7 (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_t7 = 2 * (5 * (1 - q) * (1/2 + s * (G - X)) - 7 * (s * (1 - W))) := by
  dsimp only [tp_t7, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_br (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_br = 2 * ((1 - q) * (1 - q) * (s * (2 * X - G)) - ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) - (1 - q) * (s * ((1 - q) * G - 2 * d))) := by
  dsimp only [tp_br, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_j5 (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_j5 = 2 * ((2 * q - 1) * (s * (1 - W)) - 5 * ((1 - q) * (1 - q) * (s * (2 * X - G)) - ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))))) := by
  dsimp only [tp_j5, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_nb (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_nb = 2 * (((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) + (1 - q) * (s * ((1 - q) * G - 2 * d)) - (1 - q) * (1 - q) * (s * (2 * X - G))) := by
  dsimp only [tp_nb, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_nQa (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_nQa = 2 * (s * (1 - W - P) - s * (X + 1/2 - d)) := by
  dsimp only [tp_nQa, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_Qa (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_Qa = 2 * (s * (X + 1/2 - d) - s * (1 - W - P)) := by
  dsimp only [tp_Qa, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_n2K (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_n2K = 2 * (1 - q) * (s * ((1 - q) * G - 2 * d)) - (2 * q - 1) * (s * (1 - W)) := by
  dsimp only [tp_n2K, coord3011, value]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
set_option maxHeartbeats 600000 in
private theorem val_tp_2K (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_2K = (2 * q - 1) * (s * (1 - W)) - 2 * (1 - q) * (s * ((1 - q) * G - 2 * d)) := by
  dsimp only [tp_2K, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_nRK (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_nRK = 2 * (((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) + (1 - q) * (s * ((1 - q) * G - 2 * d))) - (1 - q) * (1 - q) * (d + s * (X + G)) := by
  dsimp only [tp_nRK, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_RK (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_RK = (1 - q) * (1 - q) * (d + s * (X + G)) - 2 * (((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) + (1 - q) * (s * ((1 - q) * G - 2 * d))) := by
  dsimp only [tp_RK, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_ngap (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_ngap = 2 * (((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W))) - (2 * q - 1) * (s * P)) := by
  dsimp only [tp_ngap, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_gap (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_gap = 2 * ((2 * q - 1) * (s * P) - ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W)))) := by
  dsimp only [tp_gap, coord3011, value]
  grind only

set_option maxHeartbeats 600000 in
private theorem val_tp_NZ (q d s X G P W : F) :
    value (coord3011 q d s X G P W) tp_NZ = 2 * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) := by
  dsimp only [tp_NZ, coord3011, value]
  grind only

set_option maxHeartbeats 1200000 in
private theorem val_tp8_not_unc (q d s X G P W : F) :
    value (coord3011 q d s X G P W ∘ project) tp8_not_unc =
      6 * (2 * (s * ((1 - q) * G - 2 * d) *
          (((2 * q - 1) * (s * P) - ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W)))) +
           (1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X)))) -
        (s * W) * (2 * q - 1) *
          ((2 * q - 1) * (s * P) - ((1 - q) * ((q - 3 * s) - ((1/2 - (3/2 - d) * s) - (1 - q) * (1/2 + s * X))) - (2 * q - 1) * (s * (1 - W)))))) := by
  dsimp only [tp8_not_unc, Function.comp_apply, coord3011, project, value]
  grind only

/-- Shared normalized-coordinate setup for all 14 `3011` certificates:
derives the 7 box bounds and nonnegativity of the 19 common `BandBills + WingPayments`
polynomial rows. -/
private structure Setup3011 (p : State F) : Prop where
  sp : 0 < p.s
  ap : 0 < 1 - p.q
  qp : 0 < p.q
  onemDp : 0 < 1 - p.D
  X_eq : p.s * (p.x / p.s) = p.x
  G_eq : p.s * (p.g / p.s) = p.g
  P_eq : p.s * (p.b / p.s) = p.b
  W_eq : p.s * (p.w / p.s) = p.w
  box : ∀ i, inside (boxAll i) (coord3011 p.q p.d p.s (p.x / p.s) (p.g / p.s) (p.b / p.s) (p.w / p.s) i)
  rawNN : ∀ r ∈ [tp_K_nn, tp_eb, tp_al, tp_Q_nn, tp_V0_nn, tp_V_nn, tp_Gam_nn, tp_chord,
      tp_excess, tp_moment, tp_res, tp_oc_a, tp_wo, tp_wt, tp_sep, tp_w_base, tp_w_spread,
      tp_w_vpair, tp_w_pair],
      0 ≤ value (coord3011 p.q p.d p.s (p.x / p.s) (p.g / p.s) (p.b / p.s) (p.w / p.s)) r

set_option maxHeartbeats 1500000 in
private theorem mkSetup3011 {p : State F}
    (db : Closed (361227/10000000) p.d (37/1000))
    (sb : 23/1000 < p.s ∧ p.s ≤ 1/6)
    (wb : Closed 0 p.w ((6/1000) * p.s))
    (bills : BandBills p) (wings : WingPayments p) : Setup3011 p := by
  have sp : 0 < p.s := by grind only
  let q := p.q; let d := p.d; let s := p.s
  let X := p.x / s; let G := p.g / s; let P := p.b / s; let W := p.w / s
  have X_eq : s * X = p.x := scaledDiv _ sp
  have G_eq : s * G = p.g := scaledDiv _ sp
  have P_eq : s * P = p.b := scaledDiv _ sp
  have W_eq : s * W = p.w := scaledDiv _ sp
  obtain ⟨ir, K, eb, al, wing, V₀, V, cheap, chord, excess, moment, res, oc, wo, wt⟩ := bills
  obtain ⟨base, spread, vpair, pair⟩ := wings
  obtain ⟨half, one, _, tD⟩ := ir
  have ap : 0 < 1 - q := by change q < 1 at one; grind only
  have qp : 0 < q := by change 1/2 ≤ q at half; grind only
  have Wlo : 0 ≤ W := unscale sp (by rw [W_eq]; exact wb.1)
  have Whi : W ≤ 3/500 := cancelPos sp (by rw [W_eq]; have := wb.2; grind only)
  have a_eq : p.a = s * (1 - W) := by dsimp [State.a]; rw [← W_eq]; grind only
  have Q_eq : p.Q = s * (1 - W - P) := by dsimp [State.Q, State.a]; rw [← W_eq, ← P_eq]; grind only
  have α_eq : p.α = s * (X + 1/2 - d) := by
    dsimp [State.α, State.D, State.c, State.β]; rw [← X_eq]; grind only
  have e_eq : p.e = s * (G - 2 * d) := by dsimp [State.e]; rw [← G_eq]; grind only
  have k_eq : p.k = s * (2 * X - G) := by dsimp [State.k, State.D, State.t]; rw [← X_eq, ← G_eq]; grind only
  have F_eq : p.F = d + s * (2 * G - X) := by dsimp [State.F, State.t, State.m]; rw [← X_eq, ← G_eq]; grind only
  have M_eq : p.M = d + s * (X + G) := by dsimp [State.M, State.D, State.m]; rw [← X_eq, ← G_eq]; grind only
  have ag : 2 * d ≤ (1 - q) * G := by
    apply cancelPos sp; dsimp [State.A] at K; rw [← G_eq] at K; grind only
  have gn : 0 ≤ G := by
    apply Std.not_lt.mp; intro neg
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Std.le_of_lt ap) (Std.le_of_lt neg)
    have := db.1; grind only
  have gl : 4 * d ≤ G := by
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 1 - q ≤ 1/2 by grind only) gn
    grind only
  have gx : G ≤ 2 * X := by
    apply cancelPos sp; dsimp [State.t, State.D] at tD; rw [← G_eq, ← X_eq] at tD; grind only
  have xhi : X + 1/2 - d ≤ 1 - W := by
    apply cancelPos sp; rw [← α_eq, ← a_eq]; exact al
  have phi : P ≤ 1 - W := by
    apply cancelPos sp; rw [P_eq]; have : 0 ≤ s * (1 - W - P) := by rw [← Q_eq]; exact wing
    grind only
  have plo : G - 2 * d ≤ P := by
    apply cancelPos sp; rw [← e_eq, P_eq]; exact eb
  have qhi : q ≤ 94/100 := by
    have Ghi : G ≤ 108/100 := by have := db.2; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left Ghi (Std.le_of_lt ap)
    have := db.1; grind only
  have onemDp : 0 < 1 - p.D := by
    dsimp [State.D]; rw [← X_eq]
    have Xhi : X ≤ 54/100 := by have := db.2; grind only
    have := OrderedRing.mul_le_mul_of_nonneg_right Xhi (Std.le_of_lt sp)
    have := sb.2; grind only
  have oca : p.e * p.a ≤ p.b * (p.m - p.c - p.b) := by
    by_cases h : MarkedToLP.high p = true
    · rw [h] at oc; simp only [ite_true] at oc
      have en : 0 ≤ p.e := by rw [e_eq]; exact OrderedRing.mul_nonneg (Std.le_of_lt sp) (by have := db.1; grind only)
      have := OrderedRing.mul_le_mul_of_nonneg_left (show p.a ≤ s by dsimp [State.a]; exact wb.1 |> fun h => by grind only) en
      grind only
    · simp only [h, Bool.false_eq_true, ite_false] at oc; exact oc
  refine ⟨sp, ap, qp, onemDp, X_eq, G_eq, P_eq, W_eq, ?_, ?_⟩
  · intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | i))))))
    all_goals simp only [boxAll, coord3011, inside]
    · have := db.1; grind only
    · have := db.1; have := db.2; grind only
    · have := sb.1; have := sb.2; grind only
    · have := db.1; have := db.2; grind only
    · have := db.1; have := db.2; grind only
    · have := db.1; grind only
    · grind only
    · grind only
  · intro r hr
    have sp2 : 0 < s * s := OrderedRing.mul_pos sp sp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [val_tp_K_nn]; grind only
    · rw [val_tp_eb]; grind only
    · rw [val_tp_al]; grind only
    · rw [val_tp_Q_nn]; grind only
    · rw [val_tp_V0_nn]
      apply unscale sp; dsimp [State.V₀, State.N] at V₀; rw [← X_eq] at V₀; grind only
    · rw [val_tp_V_nn]
      apply unscale sp
      dsimp [State.V, State.V₀, State.N, State.Z, State.c, State.β, State.A, State.D] at V
      rw [k_eq, ← X_eq] at V; grind only
    · rw [val_tp_Gam_nn]
      dsimp [State.Γ, State.c, State.β, State.m] at cheap; rw [← G_eq] at cheap; grind only
    · rw [val_tp_chord]
      dsimp [State.A, State.Γ, State.c, State.β, State.m] at chord; rw [← G_eq] at chord; grind only
    · rw [val_tp_excess]
      dsimp [State.T, State.A, State.Γ, State.c, State.β, State.m] at excess
      rw [← G_eq, ← P_eq] at excess; grind only
    · rw [val_tp_moment]
      dsimp [State.Γ, State.c, State.β, State.m, State.A] at moment
      rw [M_eq, ← G_eq] at moment; grind only
    · rw [val_tp_res]
      dsimp [State.m, State.c, State.β] at res; rw [e_eq, ← G_eq, ← P_eq] at res; grind only
    · rw [val_tp_oc_a]
      apply unscale sp
      dsimp [State.m, State.c, State.β] at oca; rw [e_eq, a_eq, ← G_eq, ← P_eq] at oca; grind only
    · rw [val_tp_wo]
      apply unscale sp
      dsimp [State.m, State.c, State.β] at wo; rw [e_eq, Q_eq, ← G_eq, ← P_eq] at wo; grind only
    · rw [val_tp_wt]
      apply unscale sp
      dsimp [State.m, State.c, State.β] at wt; rw [α_eq, Q_eq, e_eq, ← G_eq, ← P_eq] at wt; grind only
    · rw [val_tp_sep]; grind only
    · rw [val_tp_w_base]
      apply unscale sp
      rw [a_eq, α_eq, F_eq, ← P_eq, ← W_eq] at base; grind only
    · rw [val_tp_w_spread]
      apply unscale sp
      rw [a_eq, α_eq, F_eq, ← P_eq, ← W_eq] at spread; grind only
    · rw [val_tp_w_vpair]
      apply unscale sp
      dsimp [State.V, State.V₀, State.N, State.Z, State.c, State.β, State.A, State.D, State.T] at vpair
      rw [a_eq, α_eq, F_eq, k_eq, ← X_eq, ← W_eq] at vpair; grind only
    · rw [val_tp_w_pair]
      dsimp [State.V, State.V₀, State.N, State.Z, State.c, State.β, State.A, State.D, State.T, State.Γ, State.m] at pair
      rw [a_eq, α_eq, Q_eq, F_eq, k_eq, ← X_eq, ← G_eq, ← P_eq, ← W_eq] at pair; grind only

-- Helpers converting physical 3011 inequalities into the cleared polynomial rows
private theorem r0_scaled {p : State F} (st : Setup3011 p) :
    (1 - p.q) * R0 p = (1 - p.q) * ((p.q - 3 * p.s) - ((1/2 - (3/2 - p.d) * p.s) -
      (1 - p.q) * (1/2 + p.s * (p.x / p.s)))) - (2 * p.q - 1) * (p.s * (1 - p.w / p.s)) := by
  dsimp [R0, h0, State.N, State.Z, State.c, State.β, State.A, State.D, State.T, State.a]
  have cA := scaledDiv (p.s - p.w) st.ap
  have := congrArg ((2 * p.q - 1) * ·) cA
  have sw : p.s * (1 - p.w / p.s) = p.s - p.w := by have := st.W_eq; grind only
  rw [st.X_eq, sw]; grind only

private theorem h0fit_scaled {p : State F} (st : Setup3011 p) :
    (1 - p.q) * (1 - p.D - h0 p) =
      (1 - p.q) * (1/2 - p.s * (p.x / p.s)) - p.s * (1 - p.w / p.s) := by
  dsimp [h0, State.D, State.A, State.a]
  have cA := scaledDiv (p.s - p.w) st.ap
  have sw : p.s * (1 - p.w / p.s) = p.s - p.w := by have := st.W_eq; grind only
  rw [st.X_eq, sw]; grind only

private theorem gap_scaled {p : State F} (st : Setup3011 p) :
    (1 - p.q) * anchorGapVal p = (2 * p.q - 1) * (p.s * (p.b / p.s)) - (1 - p.q) * R0 p := by
  dsimp [anchorGapVal, bridge, State.T, State.A]
  have cA := scaledDiv p.b st.ap
  have := congrArg ((2 * p.q - 1) * ·) cA
  rw [st.P_eq]; grind only

private theorem ocs_val {p : State F} (st : Setup3011 p)
    (bills : BandBills p) (high : p.β < 3 * p.t) :
    0 ≤ value (coord3011 p.q p.d p.s (p.x / p.s) (p.g / p.s) (p.b / p.s) (p.w / p.s)) tp_oc_s := by
  rw [val_tp_oc_s]
  have oc := bills.occupied
  have hh : MarkedToLP.high p = true := by simp [MarkedToLP.high, high]
  rw [hh] at oc; simp only [ite_true] at oc
  apply unscale st.sp
  dsimp [State.e, State.m, State.c, State.β] at oc
  rw [← st.G_eq, ← st.P_eq] at oc; grind only

private theorem fitsNN {p : State F} (st : Setup3011 p) (fits : AllTopsFits p) :
    0 ≤ value (coord3011 p.q p.d p.s (p.x / p.s) (p.g / p.s) (p.b / p.s) (p.w / p.s)) tp_R0_nn ∧
    0 ≤ value (coord3011 p.q p.d p.s (p.x / p.s) (p.g / p.s) (p.b / p.s) (p.w / p.s)) tp_h0_fit := by
  constructor
  · rw [val_tp_R0_nn, ← r0_scaled st]
    have := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) fits.1; grind only
  · rw [val_tp_h0_fit, ← h0fit_scaled st]
    have := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ 1 - p.D - h0 p by have := fits.2; grind only)
    grind only

/-- Stage 1 of `3011` (`t3011_allTops`, 12 leaves): proves `p.s - p.α < 2*p.b + p.w`
purely from `BandBills p ∧ WingPayments p`, without assuming `AllTopsFits p`. -/
theorem allTopsForced {p : State F}
    (db : Closed (361227/10000000) p.d (37/1000))
    (sb : 23/1000 < p.s ∧ p.s ≤ 1/6)
    (wb : Closed 0 p.w ((6/1000) * p.s))
    (bills : BandBills p) (wings : WingPayments p) :
    p.s - p.α < 2 * p.b + p.w := by
  have st := mkSetup3011 db sb wb bills wings
  apply Std.not_le.mp; intro bad
  let u := coord3011 p.q p.d p.s (p.x / p.s) (p.g / p.s) (p.b / p.s) (p.w / p.s)
  apply Boxes.sound (u := u) (ps := t3011_allTopsP) ?_ boxAll st.box t3011_allTopsT t3011_allTops_ok
  intro r hr
  simp only [t3011_allTopsP, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try (apply st.rawNN; simp; done)
  rw [val_tp_nat]
  have h1 := unscale st.sp (show 0 ≤ p.s * (1/2 + p.d - p.x / p.s - 2 * (p.b / p.s) - p.w / p.s) by
    dsimp [State.α, State.D, State.c, State.β] at bad
    rw [← st.X_eq, ← st.P_eq, ← st.W_eq] at bad; grind only)
  grind only

set_option maxHeartbeats 1800000 in
/-- Stage 2 of `3011` (13 remaining certificates, 1,062 leaves): given
`BandBills p`, `WingPayments p`, and `AllTopsFits p`, unconditionally produces
either `ApexTrigger p` or `UncenteredTrigger p` (and on `p.w ≤ (3/1000)*p.s`,
unconditionally produces `ApexTrigger p`). -/
theorem scalarCover {p : State F}
    (db : Closed (361227/10000000) p.d (37/1000))
    (sb : 23/1000 < p.s ∧ p.s ≤ 1/6)
    (wb : Closed 0 p.w ((6/1000) * p.s))
    (bills : BandBills p) (wings : WingPayments p)
    (fits : AllTopsFits p) :
    ApexTrigger p ∨ UncenteredTrigger p := by
  have st := mkSetup3011 db sb wb bills wings
  have allTops := allTopsForced db sb wb bills wings
  let X := p.x / p.s; let G := p.g / p.s; let P := p.b / p.s; let W := p.w / p.s
  let u := coord3011 p.q p.d p.s X G P W
  have ⟨r0nn, h0nn⟩ := fitsNN st fits
  have r0eq := r0_scaled st
  have gapeq := gap_scaled st
  have Keq : unseen p = p.s * ((1 - p.q) * G - 2 * p.d) := by
    dsimp [unseen, State.A]; rw [← st.G_eq]; grind only
  have keq : p.k = p.s * (2 * X - G) := by
    dsimp [State.k, State.D, State.t]; rw [← st.X_eq, ← st.G_eq]; grind only
  have Meq : p.M = p.d + p.s * (X + G) := by
    dsimp [State.M, State.D, State.m]; rw [← st.X_eq, ← st.G_eq]; grind only
  have teq : p.t = 1/2 + p.s * (G - X) := by
    dsimp [State.t]; rw [← st.X_eq, ← st.G_eq]; grind only
  have αeq : p.α = p.s * (X + 1/2 - p.d) := by
    dsimp [State.α, State.D, State.c, State.β]; rw [← st.X_eq]; grind only
  have Qeq : p.Q = p.s * (1 - W - P) := by
    dsimp [State.Q, State.a]; rw [← st.W_eq, ← st.P_eq]; grind only
  -- Split on R0 + K < demand (Apex) vs demand ≤ R0 + K (Uncentered)
  by_cases br : R0 p + unseen p < demand p
  · -- APEX BRANCH
    left
    refine ⟨allTops, br, ?_, ?_, ?_⟩
    · -- indep_ok: 2*R0 < demand ∨ (2*R0 < T*bridge ∧ 2*R0 < A*M)
      by_cases d1 : 2 * R0 p < demand p
      · exact .inl d1
      · right
        have hni1 : 0 ≤ value u tp_ni1 := by
          rw [val_tp_ni1, ← r0eq]
          have := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ 2 * R0 p - demand p by grind only)
          dsimp [demand, State.A] at this; rw [keq] at this; grind only
        constructor
        · apply Std.not_le.mp; intro bad
          apply Boxes.sound (u := u) (ps := t3011_indep_TbP) ?_ boxAll st.box t3011_indep_TbT t3011_indep_Tb_ok
          intro r hr
          simp only [t3011_indep_TbP, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          all_goals try (apply st.rawNN; simp; done)
          · exact r0nn
          · exact h0nn
          · exact hni1
          · rw [val_tp_ni2_Tb, ← r0eq]
            have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ 2 * R0 p - p.T * bridge p by grind only)
            have cA := scaledDiv p.b st.ap
            dsimp [bridge, State.T, State.A] at h1
            have h1s : (1 - p.q) * (2 * R0 p - (2 * p.q - 1) * (p.b / (1 - p.q))) =
                2 * ((1 - p.q) * R0 p) - (2 * p.q - 1) * p.b := by
              have := congrArg ((2 * p.q - 1) * ·) cA; grind only
            rw [h1s, ← st.P_eq] at h1; grind only
        · apply Std.not_le.mp; intro bad
          have hni2 : 0 ≤ value u tp_ni2_AM := by
            rw [val_tp_ni2_AM, ← r0eq]
            have := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ 2 * R0 p - p.A * p.M by grind only)
            dsimp [State.A] at this; rw [Meq] at this; grind only
          by_cases high : p.β < 3 * p.t
          · have hoc := ocs_val st bills high
            apply Boxes.sound (u := u) (ps := t3011_indep_AM_hiP) ?_ boxAll st.box t3011_indep_AM_hiT t3011_indep_AM_hi_ok
            intro r hr
            simp only [t3011_indep_AM_hiP, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            all_goals try (apply st.rawNN; simp; done)
            · exact r0nn
            · exact h0nn
            · exact hni1
            · exact hni2
            · rw [val_tp_ht]; dsimp [State.β] at high; rw [teq] at high; grind only
            · exact hoc
          · apply Boxes.sound (u := u) (ps := t3011_indep_AM_loP) ?_ boxAll st.box t3011_indep_AM_loT t3011_indep_AM_lo_ok
            intro r hr
            simp only [t3011_indep_AM_loP, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            all_goals try (apply st.rawNN; simp; done)
            · exact r0nn
            · exact h0nn
            · exact hni1
            · exact hni2
            · rw [val_tp_nht]; dsimp [State.β] at high; rw [teq] at high; grind only
    · -- gamma_ok: R0 < A*g ∨ 1 < 2*t + h0*k / (1 - D)
      by_cases g1 : R0 p < p.A * p.g
      · exact .inl g1
      · right
        apply Std.not_le.mp; intro g2
        apply Boxes.sound (u := u) (ps := t3011_gammaP) ?_ boxAll st.box t3011_gammaT t3011_gamma_ok
        intro r hr
        simp only [t3011_gammaP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals try (apply st.rawNN; simp; done)
        · exact r0nn
        · exact h0nn
        · rw [val_tp_ng1, ← r0eq]
          have := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ R0 p - p.A * p.g by grind only)
          dsimp [State.A] at this; rw [← st.G_eq] at this; grind only
        · rw [val_tp_ng2]
          have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.onemDp) (show 0 ≤ 1 - 2 * p.t - h0 p * p.k / (1 - p.D) by grind only)
          have cD := scaledDiv (h0 p * p.k) st.onemDp
          have h2 : 0 ≤ (1 - 2 * p.t) * (1 - p.D) - h0 p * p.k := by grind only
          have h3 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) h2
          have cA := scaledDiv p.a st.ap
          have h3s : (1 - p.q) * ((1 - 2 * p.t) * (1 - p.D) - h0 p * p.k) =
              (1 - p.q) * ((1 - 2 * p.t) * (1 - p.D)) - p.a * p.k := by
            dsimp [h0, State.A]; have := congrArg (· * p.k) cA; grind only
          have aeq : p.a = p.s * (1 - W) := by dsimp [State.a]; rw [← st.W_eq]; grind only
          have Deq : 1 - p.D = 1/2 - p.s * X := by dsimp [State.D]; rw [← st.X_eq]; grind only
          rw [h3s, teq, Deq, aeq, keq] at h3; grind only
    · -- edge_ok: 1 < 2*h0 + ell + bridge ∨ HiddenEdgeSufficient p
      by_cases e1 : 1 < 2 * h0 p + ell p + bridge p
      · exact .inl e1
      · right
        have hne1 : 0 ≤ value u tp_ne1 := by
          rw [val_tp_ne1]
          have h1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Std.le_of_lt st.qp) (Std.le_of_lt st.ap))
            (show 0 ≤ 1 - (2 * h0 p + ell p + bridge p) by grind only)
          have cA1 := scaledDiv p.a st.ap
          have cA2 := scaledDiv p.b st.ap
          have cq := scaledDiv p.b st.qp
          have aeq : p.a = p.s * (1 - W) := by dsimp [State.a]; rw [← st.W_eq]; grind only
          dsimp [h0, ell, bridge, State.A] at h1
          have h1s : p.q * (1 - p.q) * (1 - (2 * (p.a / (1 - p.q)) + p.b / p.q + p.b / (1 - p.q))) =
              p.q * (1 - p.q) - 2 * p.q * p.a - p.b := by
            have := congrArg (2 * p.q * ·) cA1
            have := congrArg ((1 - p.q) * ·) cq
            have := congrArg (p.q * ·) cA2
            grind only
          rw [h1s, aeq, ← st.P_eq] at h1; grind only
        constructor
        · -- 5*t ≤ 7*h0
          apply Std.not_lt.mp; intro bad
          apply Boxes.sound (u := u) (ps := t3011_edge_5tP) ?_ boxAll st.box t3011_edge_5tT t3011_edge_5t_ok
          intro r hr
          simp only [t3011_edge_5tP, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          all_goals try (apply st.rawNN; simp; done)
          · exact r0nn
          · exact h0nn
          · exact hne1
          · rw [val_tp_t7]
            have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ 5 * p.t - 7 * h0 p by grind only)
            have cA := scaledDiv p.a st.ap
            have aeq : p.a = p.s * (1 - W) := by dsimp [State.a]; rw [← st.W_eq]; grind only
            dsimp [h0, State.A] at h1
            have h1s : (1 - p.q) * (5 * p.t - 7 * (p.a / (1 - p.q))) = 5 * (1 - p.q) * p.t - 7 * p.a := by
              have := congrArg (7 * ·) cA; grind only
            rw [h1s, teq, aeq] at h1; grind only
        · -- T*h0 ≤ 5*(demand - R0)
          apply Std.not_lt.mp; intro bad
          apply Boxes.sound (u := u) (ps := t3011_edge_5jP) ?_ boxAll st.box t3011_edge_5jT t3011_edge_5j_ok
          intro r hr
          simp only [t3011_edge_5jP, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          all_goals try (apply st.rawNN; simp; done)
          · exact r0nn
          · exact h0nn
          · exact hne1
          · rw [val_tp_br, ← r0eq]
            have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ demand p - R0 p - unseen p by grind only)
            dsimp [demand, State.A] at h1; rw [keq, Keq] at h1; grind only
          · rw [val_tp_j5, ← r0eq]
            have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ p.T * h0 p - 5 * (demand p - R0 p) by grind only)
            have cA := scaledDiv p.a st.ap
            have aeq : p.a = p.s * (1 - W) := by dsimp [State.a]; rw [← st.W_eq]; grind only
            dsimp [h0, demand, State.T, State.A] at h1
            have h1s : (1 - p.q) * ((2 * p.q - 1) * (p.a / (1 - p.q)) - 5 * ((1 - p.q) * p.k - R0 p)) =
                (2 * p.q - 1) * p.a - 5 * ((1 - p.q) * (1 - p.q) * p.k - (1 - p.q) * R0 p) := by
              have := congrArg ((2 * p.q - 1) * ·) cA; grind only
            rw [h1s, keq, aeq] at h1; grind only
  · -- UNCENTERED BRANCH: demand ≤ R0 + K
    have hnb : 0 ≤ value u tp_nb := by
      rw [val_tp_nb, ← r0eq]
      have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ R0 p + unseen p - demand p by grind only)
      dsimp [demand, State.A] at h1; rw [keq, Keq] at h1; grind only
    -- Step B1: prove β < 3*t (t3011_bridge_loT)
    have high : p.β < 3 * p.t := by
      apply Std.not_le.mp; intro lowT
      apply Boxes.sound (u := u) (ps := t3011_bridge_loTP) ?_ boxAll st.box t3011_bridge_loTT t3011_bridge_loT_ok
      intro r hr
      simp only [t3011_bridge_loTP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try (apply st.rawNN; simp; done)
      · exact r0nn
      · exact h0nn
      · exact hnb
      · rw [val_tp_nht]; dsimp [State.β] at lowT; rw [teq] at lowT; grind only
    have hht : 0 ≤ value u tp_ht := by
      rw [val_tp_ht]; dsimp [State.β] at high; rw [teq] at high; grind only
    have hocs := ocs_val st bills high
    -- Step B2: prove 3/1000 < W (t3011_bridge_loW)
    have hiW : 3/1000 < W := by
      apply Std.not_le.mp; intro loW
      have boxLo : ∀ i, inside (boxLoW i) (u i) := by
        intro i; rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | i))))))
        · exact st.box 0
        · exact st.box 1
        · exact st.box 2
        · exact st.box 3
        · exact st.box 4
        · exact st.box 5
        · simp only [boxLoW, u, coord3011, inside]
          have := st.box 6; simp only [boxAll, coord3011, inside] at this; grind only
        · exact st.box (i + 7)
      apply Boxes.sound (u := u) (ps := t3011_bridge_loWP) ?_ boxLoW boxLo t3011_bridge_loWT t3011_bridge_loW_ok
      intro r hr
      simp only [t3011_bridge_loWP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try (apply st.rawNN; simp; done)
      · exact r0nn
      · exact h0nn
      · exact hnb
      · exact hht
      · exact hocs
    have w_gt_lo : (3/1000) * p.s < p.w := by
      rw [← st.W_eq]
      have := OrderedRing.mul_lt_mul_of_pos_left hiW st.sp
      grind only
    have wp : 0 < p.w := by rw [← st.W_eq]; exact OrderedRing.mul_pos st.sp (by grind only)
    have boxHi : ∀ i, inside (boxHiW i) (u i) := by
      intro i; rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | i))))))
      · exact st.box 0
      · exact st.box 1
      · exact st.box 2
      · exact st.box 3
      · exact st.box 4
      · exact st.box 5
      · simp only [boxHiW, u, coord3011, inside]
        have := st.box 6; simp only [boxAll, coord3011, inside] at this; grind only
      · exact st.box (i + 7)
    -- Step B3: prove Q < α (t3011_unc_Q)
    have hQ : p.Q < p.α := by
      apply Std.not_le.mp; intro bad
      apply Boxes.sound (u := u) (ps := t3011_unc_QP) ?_ boxHiW boxHi t3011_unc_QT t3011_unc_Q_ok
      intro r hr
      simp only [t3011_unc_QP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try (apply st.rawNN; simp; done)
      · exact r0nn
      · exact h0nn
      · exact hnb
      · exact hht
      · exact hocs
      · rw [val_tp_nQa]; rw [Qeq, αeq] at bad; grind only
    have hQa : 0 ≤ value u tp_Qa := by rw [val_tp_Qa]; rw [Qeq, αeq] at hQ; grind only
    -- Step B4: prove 2*K < T*h0 (t3011_unc_2K) — which also forces 0 < T!
    have h2K : 2 * unseen p < p.T * h0 p := by
      apply Std.not_le.mp; intro bad
      apply Boxes.sound (u := u) (ps := t3011_unc_2KP) ?_ boxHiW boxHi t3011_unc_2KT t3011_unc_2K_ok
      intro r hr
      simp only [t3011_unc_2KP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try (apply st.rawNN; simp; done)
      · exact r0nn
      · exact h0nn
      · exact hnb
      · exact hht
      · exact hocs
      · exact hQa
      · rw [val_tp_n2K]
        have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ 2 * unseen p - p.T * h0 p by grind only)
        have cA := scaledDiv p.a st.ap
        have aeq : p.a = p.s * (1 - W) := by dsimp [State.a]; rw [← st.W_eq]; grind only
        dsimp [h0, State.T, State.A] at h1
        have h1s : (1 - p.q) * (2 * unseen p - (2 * p.q - 1) * (p.a / (1 - p.q))) =
            2 * (1 - p.q) * unseen p - (2 * p.q - 1) * p.a := by
          have := congrArg ((2 * p.q - 1) * ·) cA; grind only
        rw [h1s, aeq, Keq] at h1; grind only
    have h2K_row : 0 ≤ value u tp_2K := by
      rw [val_tp_2K]
      have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ p.T * h0 p - 2 * unseen p by grind only)
      have cA := scaledDiv p.a st.ap
      have aeq : p.a = p.s * (1 - W) := by dsimp [State.a]; rw [← st.W_eq]; grind only
      dsimp [h0, State.T, State.A] at h1
      have h1s : (1 - p.q) * ((2 * p.q - 1) * (p.a / (1 - p.q)) - 2 * unseen p) =
          (2 * p.q - 1) * p.a - 2 * (1 - p.q) * unseen p := by
        have := congrArg ((2 * p.q - 1) * ·) cA; grind only
      rw [h1s, aeq, Keq] at h1; grind only
    have ap_a : 0 < p.a := by
      have : p.a = p.s * (1 - W) := by dsimp [State.a]; rw [← st.W_eq]; grind only
      have bW := st.box 6; simp only [boxAll, coord3011, inside] at bW
      rw [this]; exact OrderedRing.mul_pos st.sp (by grind only)
    have h0p : 0 < h0 p := by
      dsimp [h0, State.A]; rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_pos ap_a (Field.IsOrdered.inv_pos_iff.mpr st.ap)
    have Kn : 0 ≤ unseen p := by dsimp [unseen]; have := bills.overlap; grind only
    have tp : 0 < p.T := by
      apply Std.not_le.mp; intro bad
      have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg bad (Std.le_of_lt h0p); grind only
    -- Step B5: prove 2*(R0 + K) < A*M (t3011_unc_RK)
    have hRK : 2 * (R0 p + unseen p) < p.A * p.M := by
      apply Std.not_le.mp; intro bad
      apply Boxes.sound (u := u) (ps := t3011_unc_RKP) ?_ boxHiW boxHi t3011_unc_RKT t3011_unc_RK_ok
      intro r hr
      simp only [t3011_unc_RKP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try (apply st.rawNN; simp; done)
      · exact r0nn
      · exact h0nn
      · exact hnb
      · exact hht
      · exact hocs
      · exact hQa
      · exact h2K_row
      · rw [val_tp_nRK, ← r0eq]
        have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ 2 * (R0 p + unseen p) - p.A * p.M by grind only)
        dsimp [State.A] at h1; rw [Keq, Meq] at h1; grind only
    have hRK_row : 0 ≤ value u tp_RK := by
      rw [val_tp_RK, ← r0eq]
      have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ p.A * p.M - 2 * (R0 p + unseen p) by grind only)
      dsimp [State.A] at h1; rw [Keq, Meq] at h1; grind only
    -- Step B6: prove 0 < anchorGapVal p (t3011_unc_gap)
    have hgap : 0 < anchorGapVal p := by
      apply Std.not_le.mp; intro bad
      apply Boxes.sound (u := u) (ps := t3011_unc_gapP) ?_ boxHiW boxHi t3011_unc_gapT t3011_unc_gap_ok
      intro r hr
      simp only [t3011_unc_gapP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try (apply st.rawNN; simp; done)
      · exact r0nn
      · exact h0nn
      · exact hnb
      · exact hht
      · exact hocs
      · exact hQa
      · exact h2K_row
      · exact hRK_row
      · rw [val_tp_ngap, ← r0eq]
        have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (show 0 ≤ -anchorGapVal p by grind only)
        grind only
    -- Exact identity: N - Z = R0 + T * h0 > 0!
    have hNZ : 0 < p.N - p.Z := by
      have : p.N - p.Z = R0 p + p.T * h0 p := by dsimp [R0]; grind only
      have := OrderedRing.mul_pos tp h0p
      have := fits.1; grind only
    -- Step B7: prove K*(gap + (N - Z)) < w*T*gap (t3011_unc_margin, paired Poly 8!)
    have hmargin : unseen p * (anchorGapVal p + (p.N - p.Z)) < p.w * p.T * anchorGapVal p := by
      apply Std.not_le.mp; intro bad
      have hgap_row : 0 ≤ value u tp_gap := by
        rw [val_tp_gap, ← r0eq]
        have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap) (Std.le_of_lt hgap)
        grind only
      have hNZ_row : 0 ≤ value u tp_NZ := by
        rw [val_tp_NZ]
        dsimp [State.N, State.Z, State.c, State.β, State.A, State.D] at hNZ
        rw [← st.X_eq] at hNZ; grind only
      have liftRaw (q' : Poly 7) (hq : 0 ≤ value u q') : 0 ≤ value (u ∘ project) (PairedBoxes.liftPair0 q') := by
        rw [PairedBoxes.liftPair0_value]
        exact OrderedRing.mul_nonneg (by grind only : (0 : F) ≤ 6) hq
      apply PairedBoxes.sound u t3011_unc_marginP ?_ boxHiW boxHi t3011_unc_marginT t3011_unc_margin_ok
      intro r hr
      simp only [t3011_unc_marginP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ (st.rawNN _ (by simp))
      · exact liftRaw _ r0nn
      · exact liftRaw _ h0nn
      · exact liftRaw _ hnb
      · exact liftRaw _ hht
      · exact liftRaw _ hocs
      · exact liftRaw _ hgap_row
      · exact liftRaw _ hNZ_row
      · rw [val_tp8_not_unc, ← r0eq, ← gapeq]
        have h1 := OrderedRing.mul_nonneg (Std.le_of_lt st.ap)
          (show 0 ≤ unseen p * (anchorGapVal p + (p.N - p.Z)) - p.w * p.T * anchorGapVal p by grind only)
        dsimp [State.N, State.Z, State.c, State.β, State.A, State.D, State.T] at h1
        rw [← st.X_eq, ← st.W_eq, Keq] at h1; grind only
    exact .inr ⟨w_gt_lo, wp, tp, high, hQ, h2K, hRK, hgap, hNZ, hmargin⟩

/-- Corollary on the lower half of the tiny window `p.w ≤ (3/1000) * p.s`
(in particular `p.w = 0`): `ApexTrigger p` holds unconditionally. -/
theorem apexForcedOnLowerHalf {p : State F}
    (db : Closed (361227/10000000) p.d (37/1000))
    (sb : 23/1000 < p.s ∧ p.s ≤ 1/6)
    (wb : Closed 0 p.w ((3/1000) * p.s))
    (bills : BandBills p) (wings : WingPayments p)
    (fits : AllTopsFits p) : ApexTrigger p := by
  have wb' : Closed 0 p.w ((6/1000) * p.s) :=
    ⟨wb.1, by have := sb.1; have := wb.2; grind only⟩
  rcases scalarCover db sb wb' bills wings fits with ap | unc
  · exact ap
  · exfalso; have := unc.1; have := wb.2; grind only

end Tiny3011

/-- Graphon-to-scalar interface for the `3011` tiny-mass dispatch on
`Leaf4 x`, `Numeric.tinyScoreCeiling < x.β`, `0 ≤ x.w ≤ (6/1000) * x.s`.
Every scalar/LP inequality is already discharged by `Tiny3011.scalarCover`. -/
structure Tiny3011Bridge (x : Profile F) : Prop where
  bills : BandBills (MarkedToLP.state x) ∧ WingPayments (MarkedToLP.state x)
  allTopsFits : let p := MarkedToLP.state x; p.s - p.α < 2 * p.b + p.w → AllTopsFits p
  apexFromTrigger : ApexTrigger (MarkedToLP.state x) → EnlargedApex x
  uncenteredCharge : let p := MarkedToLP.state x;
    UncenteredTrigger p →
      x.w * (p.T * (h0 p + bridge p) + p.Z - p.N) ≤
        (p.T * (h0 p + bridge p)) * unseen p / p.T

/-- Discharges `NonStripPart3.TinyAlternatives x` over `Real1033` at `realY0`
using `Tiny3011.scalarCover` and `Tiny3011Bridge x`. -/
theorem tinyDispatch3011 {x : Profile Real1033}
    (ctx : MasterContext x EndToEndBridgeV3.realY0) (leaf : Leaf4 x)
    (hi : Numeric.tinyScoreCeiling < x.β) (window : Closed 0 x.w ((6/1000) * x.s))
    (br : Tiny3011Bridge x) : TinyAlternatives x := by
  let p := MarkedToLP.state x
  have db : Closed (361227/10000000) p.d (37/1000) := by
    have hlt := ctx.below
    have enc := Real1033.decimal_enclosure.2
    dsimp [p, MarkedToLP.state, Numeric.tinyScoreCeiling] at hi ⊢
    change x.β < Real1033.rootWitness.y₀ at hlt
    exact ⟨by grind only, by grind only⟩
  have sb : 23/1000 < p.s ∧ p.s ≤ 1/6 := ⟨leaf.floor, leaf.size.2⟩
  have wb : Closed 0 p.w ((6/1000) * p.s) := window
  have allTops := Tiny3011.allTopsForced db sb wb br.bills.1 br.bills.2
  have fits := br.allTopsFits allTops
  rcases Tiny3011.scalarCover db sb wb br.bills.1 br.bills.2 fits with ap | unc
  · exact .inl (br.apexFromTrigger ap)
  · right; right
    have ⟨_, wp, tp, _, _, _, _, gp, nzp, margin⟩ := unc
    refine ⟨p.T * (h0 p + bridge p), anchorGapVal p, p.N - p.Z,
      wp, tp, ?_, gp, Std.le_of_lt nzp, ?_, Std.le_refl _, br.uncenteredCharge unc, margin⟩
    · dsimp [unseen]; have := br.bills.1.overlap; grind only
    · dsimp [anchorGapVal, R0]; grind only


/-! ## Section 4: Exhaustive Zero-Gap, Zero-Overlap Subroot Dispatch and Unified Closure -/

/-- Exact 15-way mutually exclusive partition of every subroot profile `x.β < y₀`
into the 14 non-strip leaves and the open-seam main Leaf 4 strip. Every seam
(`263/182`, `145269/100000`, `16/25`, `182/125`, `14606/10000`, `1463/1000`,
`(6/1000) * s`, `495/10000`, and `q = 1/2`) belongs to exactly one branch. -/
inductive SubrootBranch (x : Profile F) (y₀ : F) : Prop where
  | preselection (h : x.β ≤ 263/182)
  | leaf1Low (ctx : MasterContext x y₀) (leaf : Leaf1 x) (lo : x.β ≤ 145269/100000)
  | leaf1High (ctx : MasterContext x y₀) (leaf : Leaf1 x) (hi : 145269/100000 < x.β)
  | leaf2Low (ctx : MasterContext x y₀) (ep : NoCutEndpoint x) (lo : x.β ≤ 145269/100000)
  | leaf2High (ctx : MasterContext x y₀) (ep : NoCutEndpoint x)
      (hi : 145269/100000 < x.β ∧ x.β ≤ 1464/1000)
  | leaf3Early (ctx : MasterContext x y₀) (leaf : Leaf3 x) (early : 0 < x.r ∨ x.t ≤ x.β / 3)
  | leaf3Cheap (ctx : MasterContext x y₀) (leaf : Leaf3 x)
      (rz : x.r = 0) (high : x.β / 3 < x.t) (cheap : x.star.q ≤ 16/25)
  | leaf3Wing (ctx : MasterContext x y₀) (leaf : Leaf3 x)
      (rz : x.r = 0) (high : x.β / 3 < x.t) (expensive : 16/25 < x.star.q)
  | leaf4Low (ctx : MasterContext x y₀) (leaf : Leaf4 x)
      (band : Closed (263/182) x.β (182/125))
  | leaf4Middle (ctx : MasterContext x y₀) (leaf : Leaf4 x)
      (lo : 182/125 < x.β) (hi : x.β ≤ 14606/10000)
  | leaf4TinyLow (ctx : MasterContext x y₀) (leaf : Leaf4 x)
      (hi : 14606/10000 < x.β) (lo : x.β ≤ Numeric.tinyScoreCeiling)
      (window : Closed 0 x.w ((6/1000) * x.s))
  | leaf4TinyHigh (ctx : MasterContext x y₀) (leaf : Leaf4 x)
      (hi : Numeric.tinyScoreCeiling < x.β) (window : Closed 0 x.w ((6/1000) * x.s))
  | leaf4Large (ctx : MasterContext x y₀) (leaf : Leaf4 x)
      (hi : 14606/10000 < x.β) (large : 495/10000 ≤ x.w)
  | leaf4HalfStrip (ctx : MasterContext x y₀) (leaf : Leaf4 x)
      (hi : 14606/10000 < x.β) (strip : (6/1000) * x.s < x.w ∧ x.w < 495/10000)
      (half : x.star.q = 1/2)
  | leaf4MainStrip (ctx : MasterContext x y₀) (leaf : Leaf4 x)
      (hi : 14606/10000 < x.β) (strip : (6/1000) * x.s < x.w ∧ x.w < 495/10000)
      (strictQ : 1/2 < x.star.q)

/-- Branch index predicate for proving pairwise disjointness across all 15 branches. -/
def SubrootBranchAt (x : Profile F) (y₀ : F) : Fin 15 → Prop
  | ⟨0, _⟩  => x.β ≤ 263/182
  | ⟨1, _⟩  => MasterContext x y₀ ∧ Leaf1 x ∧ x.β ≤ 145269/100000
  | ⟨2, _⟩  => MasterContext x y₀ ∧ Leaf1 x ∧ 145269/100000 < x.β
  | ⟨3, _⟩  => MasterContext x y₀ ∧ NoCutEndpoint x ∧ x.β ≤ 145269/100000
  | ⟨4, _⟩  => MasterContext x y₀ ∧ NoCutEndpoint x ∧ 145269/100000 < x.β ∧ x.β ≤ 1464/1000
  | ⟨5, _⟩  => MasterContext x y₀ ∧ Leaf3 x ∧ (0 < x.r ∨ x.t ≤ x.β / 3)
  | ⟨6, _⟩  => MasterContext x y₀ ∧ Leaf3 x ∧ x.r = 0 ∧ x.β / 3 < x.t ∧ x.star.q ≤ 16/25
  | ⟨7, _⟩  => MasterContext x y₀ ∧ Leaf3 x ∧ x.r = 0 ∧ x.β / 3 < x.t ∧ 16/25 < x.star.q
  | ⟨8, _⟩  => MasterContext x y₀ ∧ Leaf4 x ∧ Closed (263/182) x.β (182/125)
  | ⟨9, _⟩  => MasterContext x y₀ ∧ Leaf4 x ∧ 182/125 < x.β ∧ x.β ≤ 14606/10000
  | ⟨10, _⟩ => MasterContext x y₀ ∧ Leaf4 x ∧ 14606/10000 < x.β ∧
                 x.β ≤ Numeric.tinyScoreCeiling ∧ Closed 0 x.w ((6/1000) * x.s)
  | ⟨11, _⟩ => MasterContext x y₀ ∧ Leaf4 x ∧ Numeric.tinyScoreCeiling < x.β ∧
                 Closed 0 x.w ((6/1000) * x.s)
  | ⟨12, _⟩ => MasterContext x y₀ ∧ Leaf4 x ∧ 14606/10000 < x.β ∧ 495/10000 ≤ x.w
  | ⟨13, _⟩ => MasterContext x y₀ ∧ Leaf4 x ∧ 14606/10000 < x.β ∧
                 (6/1000) * x.s < x.w ∧ x.w < 495/10000 ∧ x.star.q = 1/2
  | ⟨14, _⟩ => MasterContext x y₀ ∧ Leaf4 x ∧ 14606/10000 < x.β ∧
                 (6/1000) * x.s < x.w ∧ x.w < 495/10000 ∧ 1/2 < x.star.q

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Every branch `i : Fin 15` embeds into `SubrootBranch x y₀`. -/
theorem subrootBranch_of_at {x : Profile F} {y₀ : F} {i : Fin 15}
    (h : SubrootBranchAt x y₀ i) : SubrootBranch x y₀ := by
  rcases i with ⟨n, hn⟩
  match n, hn, h with
  | 0,  _, h => exact .preselection h
  | 1,  _, ⟨c, l, lo⟩ => exact .leaf1Low c l lo
  | 2,  _, ⟨c, l, hi⟩ => exact .leaf1High c l hi
  | 3,  _, ⟨c, e, lo⟩ => exact .leaf2Low c e lo
  | 4,  _, ⟨c, e, hi⟩ => exact .leaf2High c e hi
  | 5,  _, ⟨c, l, e⟩ => exact .leaf3Early c l e
  | 6,  _, ⟨c, l, r, h, q⟩ => exact .leaf3Cheap c l r h q
  | 7,  _, ⟨c, l, r, h, q⟩ => exact .leaf3Wing c l r h q
  | 8,  _, ⟨c, l, b⟩ => exact .leaf4Low c l b
  | 9,  _, ⟨c, l, lo, hi⟩ => exact .leaf4Middle c l lo hi
  | 10, _, ⟨c, l, hi, lo, w⟩ => exact .leaf4TinyLow c l hi lo w
  | 11, _, ⟨c, l, hi, w⟩ => exact .leaf4TinyHigh c l hi w
  | 12, _, ⟨c, l, hi, lg⟩ => exact .leaf4Large c l hi lg
  | 13, _, ⟨c, l, hi, s1, s2, hf⟩ => exact .leaf4HalfStrip c l hi ⟨s1, s2⟩ hf
  | 14, _, ⟨c, l, hi, s1, s2, sq⟩ => exact .leaf4MainStrip c l hi ⟨s1, s2⟩ sq

omit [Std.IsLinearOrder F] [OrderedRing F] in
/-- The 15th branch (`leaf4MainStrip`) implies `NonStrip.MainStrip x y₀`. -/
theorem mainStrip_of_branch {x : Profile F} {y₀ : F}
    (h : SubrootBranchAt x y₀ ⟨14, by decide⟩) : MainStrip x y₀ := by
  obtain ⟨ctx, leaf, hi, s1, s2, sq⟩ := h
  exact ⟨ctx, leaf, ⟨Std.le_of_lt hi, Std.le_of_lt ctx.below⟩,
    ⟨Std.le_of_lt s1, Std.le_of_lt s2⟩, sq⟩

/-- Exhaustive zero-gap routing: every subroot profile `x.β < y₀` lands in one
of the 15 branches `SubrootBranchAt x y₀ i`. -/
theorem subrootExhaustiveDispatch {x : Profile F} {y₀ : F}
    (below : x.β < y₀) (enclosure : y₀ < 1463878/1000000)
    (select : Active x y₀ → Selected x)
    (cap : MasterContext x y₀ → Leaf4 x → PriceCeiling x) :
    ∃ i : Fin 15, SubrootBranchAt x y₀ i := by
  rcases pathA_exhaustion below enclosure select with pre | ⟨ctx, l1 | l2 | l3 | l4⟩
  · exact ⟨⟨0, by decide⟩, pre⟩
  · by_cases lo : x.β ≤ 145269/100000
    · exact ⟨⟨1, by decide⟩, ctx, l1, lo⟩
    · exact ⟨⟨2, by decide⟩, ctx, l1, Std.not_le.mp lo⟩
  · obtain ⟨ep, lo | hi⟩ := l2
    · exact ⟨⟨3, by decide⟩, ctx, ep, lo⟩
    · by_cases lo2 : x.β ≤ 145269/100000
      · exact ⟨⟨3, by decide⟩, ctx, ep, lo2⟩
      · exact ⟨⟨4, by decide⟩, ctx, ep, Std.not_le.mp lo2, hi.2⟩
  · have sel := select ctx.toActive
    have ⟨_, _, rn, _, _⟩ := sel.masses l3.1
    by_cases early : 0 < x.r ∨ x.t ≤ x.β / 3
    · exact ⟨⟨5, by decide⟩, ctx, l3, early⟩
    · have rz : x.r = 0 := by grind only
      have high : x.β / 3 < x.t := by grind only
      by_cases cheap : x.star.q ≤ 16/25
      · exact ⟨⟨6, by decide⟩, ctx, l3, rz, high, cheap⟩
      · exact ⟨⟨7, by decide⟩, ctx, l3, rz, high, Std.not_le.mp cheap⟩
  · by_cases b1 : x.β ≤ 182/125
    · exact ⟨⟨8, by decide⟩, ctx, l4, Std.le_of_lt ctx.above, b1⟩
    · have gt1 : 182/125 < x.β := Std.not_le.mp b1
      by_cases b2 : x.β ≤ 14606/10000
      · exact ⟨⟨9, by decide⟩, ctx, l4, gt1, b2⟩
      · have gt2 : 14606/10000 < x.β := Std.not_le.mp b2
        by_cases tiny : x.w ≤ (6/1000) * x.s
        · by_cases loT : x.β ≤ Numeric.tinyScoreCeiling
          · exact ⟨⟨10, by decide⟩, ctx, l4, gt2, loT, l4.neither.1, tiny⟩
          · exact ⟨⟨11, by decide⟩, ctx, l4, Std.not_le.mp loT, l4.neither.1, tiny⟩
        · have gtTiny : (6/1000) * x.s < x.w := Std.not_le.mp tiny
          by_cases lg : 495/10000 ≤ x.w
          · exact ⟨⟨12, by decide⟩, ctx, l4, gt2, lg⟩
          · have ltLg : x.w < 495/10000 := Std.not_le.mp lg
            have qlo := priceFloor ctx (select ctx.toActive) l4 (cap ctx l4)
            by_cases half : x.star.q = 1/2
            · exact ⟨⟨13, by decide⟩, ctx, l4, gt2, gtTiny, ltLg, half⟩
            · exact ⟨⟨14, by decide⟩, ctx, l4, gt2, gtTiny, ltLg, Std.lt_of_le_of_ne qlo (Ne.symm half)⟩

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem branchAboveOfPos {x : Profile F} {y₀ : F} {n : Nat} {hn : n + 1 < 15}
    (h : SubrootBranchAt x y₀ ⟨n + 1, hn⟩) : 263/182 < x.β := by
  match n, hn, h with
  | 0, _, ⟨c, _⟩ | 1, _, ⟨c, _⟩ | 2, _, ⟨c, _⟩ | 3, _, ⟨c, _⟩ | 4, _, ⟨c, _⟩
  | 5, _, ⟨c, _⟩ | 6, _, ⟨c, _⟩ | 7, _, ⟨c, _⟩ | 8, _, ⟨c, _⟩ | 9, _, ⟨c, _⟩
  | 10, _, ⟨c, _⟩ | 11, _, ⟨c, _⟩ | 12, _, ⟨c, _⟩ | 13, _, ⟨c, _⟩ => exact c.above
  | _ + 14, hn, _ => omega

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem branchInteriorOfGe5 {x : Profile F} {y₀ : F} {n : Nat} {hn : n + 5 < 15}
    (h : SubrootBranchAt x y₀ ⟨n + 5, hn⟩) : x.t < x.D := by
  match n, hn, h with
  | 0, _, ⟨_, l, _⟩ | 1, _, ⟨_, l, _⟩ | 2, _, ⟨_, l, _⟩ => exact l.1.2
  | 3, _, ⟨_, l, _⟩ | 4, _, ⟨_, l, _⟩ | 5, _, ⟨_, l, _⟩ | 6, _, ⟨_, l, _⟩
  | 7, _, ⟨_, l, _⟩ | 8, _, ⟨_, l, _⟩ | 9, _, ⟨_, l, _⟩ => exact l.interior.2
  | _ + 10, hn, _ => omega

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem branchLeaf4OfGe8 {x : Profile F} {y₀ : F} {n : Nat} {hn : n + 8 < 15}
    (h : SubrootBranchAt x y₀ ⟨n + 8, hn⟩) : Leaf4 x := by
  match n, hn, h with
  | 0, _, ⟨_, l, _⟩ | 1, _, ⟨_, l, _⟩ | 2, _, ⟨_, l, _⟩ | 3, _, ⟨_, l, _⟩
  | 4, _, ⟨_, l, _⟩ | 5, _, ⟨_, l, _⟩ | 6, _, ⟨_, l, _⟩ => exact l
  | _ + 7, hn, _ => omega

private theorem branchGt182OfGe9 {x : Profile F} {y₀ : F} {n : Nat} {hn : n + 9 < 15}
    (h : SubrootBranchAt x y₀ ⟨n + 9, hn⟩) : 182/125 < x.β := by
  match n, hn, h with
  | 0, _, ⟨_, _, gt, _⟩ => exact gt
  | 1, _, ⟨_, _, gt, _⟩ | 3, _, ⟨_, _, gt, _⟩ | 4, _, ⟨_, _, gt, _⟩ | 5, _, ⟨_, _, gt, _⟩ => grind only
  | 2, _, ⟨_, _, gt, _⟩ => dsimp [Numeric.tinyScoreCeiling] at gt; grind only
  | _ + 6, hn, _ => omega

private theorem branchGt14606OfGe10 {x : Profile F} {y₀ : F} {n : Nat} {hn : n + 10 < 15}
    (h : SubrootBranchAt x y₀ ⟨n + 10, hn⟩) : 14606/10000 < x.β := by
  match n, hn, h with
  | 0, _, ⟨_, _, gt, _⟩ | 2, _, ⟨_, _, gt, _⟩ | 3, _, ⟨_, _, gt, _⟩ | 4, _, ⟨_, _, gt, _⟩ => exact gt
  | 1, _, ⟨_, _, gt, _⟩ => dsimp [Numeric.tinyScoreCeiling] at gt; grind only
  | _ + 5, hn, _ => omega

private theorem branchGtTinyOfGe12 {x : Profile F} {y₀ : F} {n : Nat} {hn : n + 12 < 15}
    (h : SubrootBranchAt x y₀ ⟨n + 12, hn⟩) : (6/1000) * x.s < x.w := by
  match n, hn, h with
  | 0, _, ⟨_, l, _, lg⟩ => have := l.size.2; grind only
  | 1, _, ⟨_, _, _, gt, _⟩ | 2, _, ⟨_, _, _, gt, _⟩ => exact gt
  | _ + 3, hn, _ => omega

/-- Pairwise disjointness (zero double-counting): no profile can belong to two
distinct branches of `SubrootBranchAt x y₀`. -/
theorem subrootBranchesDisjoint {x : Profile F} {y₀ : F} {i j : Fin 15}
    (hi : SubrootBranchAt x y₀ i) (hj : SubrootBranchAt x y₀ j) : i = j := by
  suffices ∀ {a b : Fin 15}, a.val < b.val → SubrootBranchAt x y₀ a → SubrootBranchAt x y₀ b → False by
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact False.elim (this h hi hj)
    · exact Fin.ext h
    · exact False.elim (this h hj hi)
  intro ⟨an, ah⟩ ⟨bn, bh⟩ hlt ha hb
  dsimp only at hlt
  have h1 : ∀ {k : Nat} {hk : k < 15}, k = bn → SubrootBranchAt x y₀ ⟨k, hk⟩ := fun h => h ▸ hb
  match an, ah, ha with
  | 0, _, ha =>
    have hb' : SubrootBranchAt x y₀ ⟨(bn - 1) + 1, by omega⟩ := h1 (by omega)
    have := branchAboveOfPos hb'; dsimp [SubrootBranchAt] at ha; grind only
  | 1, _, ha =>
    if h5 : 5 ≤ bn then
      have hb' : SubrootBranchAt x y₀ ⟨(bn - 5) + 5, by omega⟩ := h1 (by omega)
      have := branchInteriorOfGe5 hb'
      dsimp [SubrootBranchAt, Leaf1, Endpoint] at ha; grind only
    else match bn, bh, hlt, hb with
      | 2, _, _, hb => dsimp [SubrootBranchAt] at ha hb; grind only
      | 3, _, _, hb | 4, _, _, hb =>
        dsimp [SubrootBranchAt, Leaf1, NoCutEndpoint] at ha hb
        obtain ⟨_, ⟨_, k, hk, _⟩, _⟩ := ha; exact hb.2.1.2 ⟨k, hk⟩
      | 0, _, hlt, _ | 1, _, hlt, _ | _ + 5, _, _, _ => omega
  | 2, _, ha =>
    if h5 : 5 ≤ bn then
      have hb' : SubrootBranchAt x y₀ ⟨(bn - 5) + 5, by omega⟩ := h1 (by omega)
      have := branchInteriorOfGe5 hb'
      dsimp [SubrootBranchAt, Leaf1, Endpoint] at ha; grind only
    else match bn, bh, hlt, hb with
      | 3, _, _, hb | 4, _, _, hb =>
        dsimp [SubrootBranchAt, Leaf1, NoCutEndpoint] at ha hb
        obtain ⟨_, ⟨_, k, hk, _⟩, _⟩ := ha; exact hb.2.1.2 ⟨k, hk⟩
      | 0, _, hlt, _ | 1, _, hlt, _ | 2, _, hlt, _ | _ + 5, _, _, _ => omega
  | 3, _, ha =>
    if h5 : 5 ≤ bn then
      have hb' : SubrootBranchAt x y₀ ⟨(bn - 5) + 5, by omega⟩ := h1 (by omega)
      have := branchInteriorOfGe5 hb'
      dsimp [SubrootBranchAt, NoCutEndpoint, Endpoint] at ha; grind only
    else match bn, bh, hlt, hb with
      | 4, _, _, hb => dsimp [SubrootBranchAt] at ha hb; grind only
      | 0, _, hlt, _ | 1, _, hlt, _ | 2, _, hlt, _ | 3, _, hlt, _ | _ + 5, _, _, _ => omega
  | 4, _, ha =>
    have hb' : SubrootBranchAt x y₀ ⟨(bn - 5) + 5, by omega⟩ := h1 (by omega)
    have := branchInteriorOfGe5 hb'
    dsimp [SubrootBranchAt, NoCutEndpoint, Endpoint] at ha; grind only
  | 5, _, ha =>
    if h8 : 8 ≤ bn then
      have hb' : SubrootBranchAt x y₀ ⟨(bn - 8) + 8, by omega⟩ := h1 (by omega)
      have := (branchLeaf4OfGe8 hb').topOnly
      dsimp [SubrootBranchAt, Leaf3] at ha; grind only
    else match bn, bh, hlt, hb with
      | 6, _, _, hb | 7, _, _, hb =>
        dsimp [SubrootBranchAt] at ha hb; rcases ha.2.2 with hr | ht <;> grind only
      | 0, _, hlt, _ | 1, _, hlt, _ | 2, _, hlt, _ | 3, _, hlt, _ | 4, _, hlt, _ | 5, _, hlt, _ | _ + 8, _, _, _ => omega
  | 6, _, ha =>
    if h8 : 8 ≤ bn then
      have hb' : SubrootBranchAt x y₀ ⟨(bn - 8) + 8, by omega⟩ := h1 (by omega)
      have := (branchLeaf4OfGe8 hb').topOnly
      dsimp [SubrootBranchAt, Leaf3] at ha; grind only
    else match bn, bh, hlt, hb with
      | 7, _, _, hb => dsimp [SubrootBranchAt] at ha hb; grind only
      | 0, _, hlt, _ | 1, _, hlt, _ | 2, _, hlt, _ | 3, _, hlt, _ | 4, _, hlt, _ | 5, _, hlt, _ | 6, _, hlt, _ | _ + 8, _, _, _ => omega
  | 7, _, ha =>
    have hb' : SubrootBranchAt x y₀ ⟨(bn - 8) + 8, by omega⟩ := h1 (by omega)
    have := (branchLeaf4OfGe8 hb').topOnly
    dsimp [SubrootBranchAt, Leaf3] at ha; grind only
  | 8, _, ha =>
    have hb' : SubrootBranchAt x y₀ ⟨(bn - 9) + 9, by omega⟩ := h1 (by omega)
    have := branchGt182OfGe9 hb'; dsimp [SubrootBranchAt, Closed] at ha; grind only
  | 9, _, ha =>
    have hb' : SubrootBranchAt x y₀ ⟨(bn - 10) + 10, by omega⟩ := h1 (by omega)
    have := branchGt14606OfGe10 hb'; dsimp [SubrootBranchAt] at ha; grind only
  | 10, _, ha =>
    if h12 : 12 ≤ bn then
      have hb' : SubrootBranchAt x y₀ ⟨(bn - 12) + 12, by omega⟩ := h1 (by omega)
      have := branchGtTinyOfGe12 hb'; dsimp [SubrootBranchAt, Closed] at ha; grind only
    else
      have hb' : SubrootBranchAt x y₀ ⟨11, by decide⟩ := h1 (by omega)
      dsimp [SubrootBranchAt, Numeric.tinyScoreCeiling] at ha hb'; grind only
  | 11, _, ha =>
    have hb' : SubrootBranchAt x y₀ ⟨(bn - 12) + 12, by omega⟩ := h1 (by omega)
    have := branchGtTinyOfGe12 hb'; dsimp [SubrootBranchAt, Closed] at ha; grind only
  | 12, _, ha =>
    if h13 : bn = 13 then
      have hb' : SubrootBranchAt x y₀ ⟨13, by decide⟩ := h1 (by omega)
      dsimp [SubrootBranchAt] at ha hb'; grind only
    else
      have hb' : SubrootBranchAt x y₀ ⟨14, by decide⟩ := h1 (by omega)
      dsimp [SubrootBranchAt] at ha hb'; grind only
  | 13, _, ha =>
    have hb' : SubrootBranchAt x y₀ ⟨14, by decide⟩ := h1 (by omega)
    dsimp [SubrootBranchAt] at ha hb'; grind only
  | 14, _, _ => omega
  | _ + 15, ah, _ => omega

/-- **Unified Non-Strip Closure Theorem at `realY0`**:
Composes `NonStripPart3.NonStripLeafRefutations` with BOTH discharged algebraic
components — `wingBoxEmpty_real1033` (`2992` wing cover) and `tinyDispatch3011`
(`3011` tiny-mass scalar cover + dispatch) — over `Real1033` at `realY0`. -/
theorem unifiedNonStripClosureAtRealY0 {x : Profile Real1033}
    (select : Active x EndToEndBridgeV3.realY0 → Selected x)
    (pre : x.β ≤ 263/182 → PreselectionBills x)
    (old : MasterContext x EndToEndBridgeV3.realY0 → Endpoint x → x.β ≤ 145269/100000 → SpokePayments x)
    (fresh : MasterContext x EndToEndBridgeV3.realY0 → Endpoint x → 145269/100000 < x.β →
      ∀ k : x.Cut, x.globalCut k → Saturated x k → ∃ A ℓ h, FreshCutBills x A ℓ h ∧
        (0 < x.c - (1 - A) * x.m → MeasuredContacts x k A ℓ))
    (anchors : MasterContext x EndToEndBridgeV3.realY0 → NoCutEndpoint x →
      Closed (145269/100000) x.β (1464/1000) → AnchorPayments x)
    (early : MasterContext x EndToEndBridgeV3.realY0 → Leaf3 x → (0 < x.r ∨ x.t ≤ x.β / 3) → SlotField.EarlyRows x)
    (third : MasterContext x EndToEndBridgeV3.realY0 → Leaf3 x → x.r = 0 → x.β / 3 < x.t → HighThirdBills x)
    (topMarks : MasterContext x EndToEndBridgeV3.realY0 → Leaf3 x → x.r = 0 → x.β / 3 < x.t →
      16/25 < x.star.q → AnchorMarks x)
    (wings : MasterContext x EndToEndBridgeV3.realY0 → Leaf3 x → x.r = 0 → x.β / 3 < x.t →
      16/25 < x.star.q → IndependentBridges x → ∃ δ P,
        let p := MarkedToLP.state x
        0 ≤ δ ∧ WingOther p δ ∧ WingMeasures x δ P ∧ SpreadBills p δ P)
    (marked : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → Closed (263/182) x.β (182/125) → LowMarked x)
    (middle : Refute4 x EndToEndBridgeV3.realY0 (Closed (182/125) x.β (14606/10000)))
    (tinyRows : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → TopScore x.β →
      x.β ≤ Numeric.tinyScoreCeiling → Closed 0 x.w ((6/1000) * x.s) →
      BandBills (MarkedToLP.state x) ∧ WingPayments (MarkedToLP.state x))
    (tinyBridge : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → TopScore x.β →
      Numeric.tinyScoreCeiling < x.β → Closed 0 x.w ((6/1000) * x.s) → Tiny3011Bridge x)
    (upper : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → TopScore x.β → 495/10000 ≤ x.w → UpperBills x)
    (cap : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → PriceCeiling x)
    (half : MasterContext x EndToEndBridgeV3.realY0 → Leaf4 x → x.star.q = 1/2 → HalfBills x)
    (central : MainStrip x EndToEndBridgeV3.realY0 → False) :
    Refutations x EndToEndBridgeV3.realY0 :=
  NonStripPart3.NonStripLeafRefutations select pre old fresh anchors early third topMarks wings
    wingBoxEmpty_real1033 marked middle tinyRows
    (fun ctx leaf score hi window => tinyDispatch3011 ctx leaf hi window (tinyBridge ctx leaf score hi window))
    upper cap half central

/-- End-to-end consequence over any candidate type `C` at `EndToEndBridgeV3.realY0`:
combining `unifiedNonStripClosureAtRealY0` with `MasterGlue.erdos1033_from_leaves`
eliminates every subroot candidate `a : C` with `(data a).β < realY0`. -/
theorem erdos1033_from_nonStripClosure {C : Type} (data : C → Profile Real1033)
    (select : ∀ a, Active (data a) EndToEndBridgeV3.realY0 → Selected (data a))
    (pre : ∀ a, (data a).β ≤ 263/182 → PreselectionBills (data a))
    (old : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Endpoint (data a) →
      (data a).β ≤ 145269/100000 → SpokePayments (data a))
    (fresh : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Endpoint (data a) →
      145269/100000 < (data a).β → ∀ k : (data a).Cut, (data a).globalCut k → Saturated (data a) k →
      ∃ A ℓ h, FreshCutBills (data a) A ℓ h ∧
        (0 < (data a).c - (1 - A) * (data a).m → MeasuredContacts (data a) k A ℓ))
    (anchors : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → NoCutEndpoint (data a) →
      Closed (145269/100000) (data a).β (1464/1000) → AnchorPayments (data a))
    (early : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf3 (data a) →
      (0 < (data a).r ∨ (data a).t ≤ (data a).β / 3) → SlotField.EarlyRows (data a))
    (third : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf3 (data a) →
      (data a).r = 0 → (data a).β / 3 < (data a).t → HighThirdBills (data a))
    (topMarks : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf3 (data a) →
      (data a).r = 0 → (data a).β / 3 < (data a).t → 16/25 < (data a).star.q → AnchorMarks (data a))
    (wings : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf3 (data a) →
      (data a).r = 0 → (data a).β / 3 < (data a).t → 16/25 < (data a).star.q →
      IndependentBridges (data a) → ∃ δ P,
        let p := MarkedToLP.state (data a)
        0 ≤ δ ∧ WingOther p δ ∧ WingMeasures (data a) δ P ∧ SpreadBills p δ P)
    (marked : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf4 (data a) →
      Closed (263/182) (data a).β (182/125) → LowMarked (data a))
    (middle : ∀ a, Refute4 (data a) EndToEndBridgeV3.realY0 (Closed (182/125) (data a).β (14606/10000)))
    (tinyRows : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf4 (data a) → TopScore (data a).β →
      (data a).β ≤ Numeric.tinyScoreCeiling → Closed 0 (data a).w ((6/1000) * (data a).s) →
      BandBills (MarkedToLP.state (data a)) ∧ WingPayments (MarkedToLP.state (data a)))
    (tinyBridge : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf4 (data a) → TopScore (data a).β →
      Numeric.tinyScoreCeiling < (data a).β → Closed 0 (data a).w ((6/1000) * (data a).s) →
      Tiny3011Bridge (data a))
    (upper : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf4 (data a) → TopScore (data a).β →
      495/10000 ≤ (data a).w → UpperBills (data a))
    (cap : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf4 (data a) → PriceCeiling (data a))
    (half : ∀ a, MasterContext (data a) EndToEndBridgeV3.realY0 → Leaf4 (data a) →
      (data a).star.q = 1/2 → HalfBills (data a))
    (central : ∀ a, MainStrip (data a) EndToEndBridgeV3.realY0 → False) :
    ¬ ∃ a : C, (data a).β < EndToEndBridgeV3.realY0 :=
  erdos1033_from_leaves data EndToEndBridgeV3.realY0
    (by have := Real1033.decimal_enclosure.2; change Real1033.rootWitness.y₀ < _; grind only)
    select
    (fun a _ => unifiedNonStripClosureAtRealY0 (select a) (pre a) (old a) (fresh a) (anchors a)
      (early a) (third a) (topMarks a) (wings a) (marked a) (middle a) (tinyRows a) (tinyBridge a)
      (upper a) (cap a) (half a) (central a))

/-! ## Section 5: Non-Vacuity and Sharpness Controls -/

/-- Exact rational witness on the lower half `W = 1/500 ≤ 3/1000` demonstrating
that `BandBills`, `WingPayments`, `AllTopsFits` are jointly inhabited and that
`ApexTrigger` genuinely fires while `UncenteredTrigger` is false. -/
def apexControlState : State Rat :=
  let s : Rat := 29443/250000
  { d := 36123/1000000
    s := s
    q := 726111/1000000
    g := s * (131893/500000)
    x := s * (370459/1000000)
    b := s * (177599/500000)
    w := s * (1/500) }

/-- Exact rational witness on the upper half `W = 3/500 ∈ (3/1000, 3/500]`
demonstrating that `BandBills`, `WingPayments`, `AllTopsFits` are jointly
inhabited AND `ApexTrigger` genuinely FAILS (`demand ≤ R0 + K`) while
`UncenteredTrigger` genuinely FIRES. Thus both branches of `Tiny3011.scalarCover`
are non-vacuous and sharp. -/
def uncenteredControlState : State Rat :=
  let s : Rat := 114037/1000000
  { d := 36123/1000000
    s := s
    q := 72747/100000
    g := s * (265097/1000000)
    x := s * (243537/1000000)
    b := s * (60179/125000)
    w := s * (3/500) }

theorem tiny3011_apex_control :
    BandBills apexControlState ∧ WingPayments apexControlState ∧
    AllTopsFits apexControlState ∧ ApexTrigger apexControlState ∧
    ¬ UncenteredTrigger apexControlState := by
  have db : Closed (361227/10000000) apexControlState.d (37/1000) := by
    dsimp [Closed, apexControlState]; constructor <;> decide +kernel
  have sb : 23/1000 < apexControlState.s ∧ apexControlState.s ≤ 1/6 := by
    dsimp [apexControlState]; constructor <;> decide +kernel
  have wb : Closed 0 apexControlState.w ((3/1000) * apexControlState.s) := by
    dsimp [Closed, apexControlState]; constructor <;> decide +kernel
  have hh : MarkedToLP.high apexControlState = false := by
    simp only [MarkedToLP.high, decide_eq_false_iff_not]; decide +kernel
  have bills : BandBills apexControlState := by
    constructor
    · constructor <;> decide +kernel
    all_goals first | decide +kernel | (rw [hh]; decide +kernel)
  have wings : WingPayments apexControlState := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have fits : AllTopsFits apexControlState := by
    refine ⟨by decide +kernel, by decide +kernel⟩
  have ap := Tiny3011.apexForcedOnLowerHalf db sb wb bills wings fits
  refine ⟨bills, wings, fits, ap, fun unc => ?_⟩
  have h1 := unc.1; have h2 := wb.2; grind only

theorem tiny3011_uncentered_control :
    BandBills uncenteredControlState ∧ WingPayments uncenteredControlState ∧
    AllTopsFits uncenteredControlState ∧ ¬ ApexTrigger uncenteredControlState ∧
    UncenteredTrigger uncenteredControlState := by
  have db : Closed (361227/10000000) uncenteredControlState.d (37/1000) := by
    dsimp [Closed, uncenteredControlState]; constructor <;> decide +kernel
  have sb : 23/1000 < uncenteredControlState.s ∧ uncenteredControlState.s ≤ 1/6 := by
    dsimp [uncenteredControlState]; constructor <;> decide +kernel
  have wb : Closed 0 uncenteredControlState.w ((6/1000) * uncenteredControlState.s) := by
    dsimp [Closed, uncenteredControlState]; constructor <;> decide +kernel
  have hh : MarkedToLP.high uncenteredControlState = true := by
    simp only [MarkedToLP.high, decide_eq_true_eq]; decide +kernel
  have bills : BandBills uncenteredControlState := by
    constructor
    · constructor <;> decide +kernel
    all_goals first | decide +kernel | (rw [hh]; decide +kernel)
  have wings : WingPayments uncenteredControlState := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have fits : AllTopsFits uncenteredControlState := by
    refine ⟨by decide +kernel, by decide +kernel⟩
  have noAp : ¬ ApexTrigger uncenteredControlState := by
    intro ap
    have bad := ap.2.1
    have ge : demand uncenteredControlState ≤ R0 uncenteredControlState + unseen uncenteredControlState := by
      decide +kernel
    grind only
  rcases Tiny3011.scalarCover db sb wb bills wings fits with ap | unc
  · exact False.elim (noAp ap)
  · exact ⟨bills, wings, fits, noAp, unc⟩

/-- Non-vacuity and sharpness control for `2992` monotonicity reduction:
exhibits an explicit `Rat` state `p` with `p.b > p.α` where the reduction to
`b' = α` strictly increases `jWing` by `M * (b - α) > 0` while leaving `p.M`,
`p.d`, `p.s`, `p.q`, `p.g`, `p.x`, `unseen p`, and `p.V₀` unchanged. -/
theorem wingReduction_sharp_control :
    let p : State Rat :=
      { d := 4/100, s := 1/10, q := 7/10, g := 1/20, x := 4/100, b := 1/10, w := 0 }
    let p' : State Rat := { p with b := p.α, w := p.s - p.α }
    p.α < p.b ∧ jWing p' = jWing p + p.M * (p.b - p.α) ∧ jWing p < jWing p' := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Seam non-vacuity control for `subrootExhaustiveDispatch` at `realY0`:
using `NonStripPart2.tinyControls` and `NonStripPart2.lowControl`, genuine
`Selected + MasterContext + Leaf4` profiles exist at the exact seam
`w = (6/1000) * s` below `realY0` (landing exclusively in a tiny branch
`10` or `11`, and NOT in `leaf4MainStrip`, branch `14`), while genuine `Leaf4`
profiles also exist inside the low-score band (`branch 8`). -/
theorem dispatch_seam_controls :
    (∃ x : Profile Real1033, ∃ i : Fin 15, i.val ≠ 14 ∧
      SubrootBranchAt x EndToEndBridgeV3.realY0 i ∧
      x.w = (6/1000) * x.s ∧ ¬ SubrootBranchAt x EndToEndBridgeV3.realY0 ⟨14, by decide⟩) ∧
    (∃ x : Profile Real1033, SubrootBranchAt x EndToEndBridgeV3.realY0 ⟨8, by decide⟩ ∧
      ¬ SubrootBranchAt x EndToEndBridgeV3.realY0 ⟨14, by decide⟩) := by
  constructor
  · obtain ⟨x, _, ctx, leaf, score, hs, hw, _, _, _, _, _⟩ := NonStripPart2.tinyControls (F := Real1033)
      (y₀ := EndToEndBridgeV3.realY0) (w := (3/4000 : Real1033))
      (by have := Real1033.decimal_enclosure.1; change _ < Real1033.rootWitness.y₀; grind only)
      (by grind only) (by grind only)
    have eqw : x.w = (6/1000) * x.s := by rw [hs, hw]; grind only
    have s1 : 14606/10000 ≤ x.β := score.1
    by_cases eqb : x.β = 14606/10000
    · have b9 : SubrootBranchAt x EndToEndBridgeV3.realY0 ⟨9, by decide⟩ :=
        ⟨ctx, leaf, by grind only, by grind only⟩
      refine ⟨x, ⟨9, by decide⟩, by decide, b9, eqw, fun b14 => ?_⟩
      exact absurd (congrArg Fin.val (subrootBranchesDisjoint b9 b14)) (by decide)
    · have gt0 : 14606/10000 < x.β := Std.lt_of_le_of_ne s1 (Ne.symm eqb)
      by_cases lo : x.β ≤ Numeric.tinyScoreCeiling
      · have b10 : SubrootBranchAt x EndToEndBridgeV3.realY0 ⟨10, by decide⟩ :=
          ⟨ctx, leaf, gt0, lo, leaf.neither.1, by grind only⟩
        refine ⟨x, ⟨10, by decide⟩, by decide, b10, eqw, fun b14 => ?_⟩
        exact absurd (congrArg Fin.val (subrootBranchesDisjoint b10 b14)) (by decide)
      · have b11 : SubrootBranchAt x EndToEndBridgeV3.realY0 ⟨11, by decide⟩ :=
          ⟨ctx, leaf, Std.not_le.mp lo, leaf.neither.1, by grind only⟩
        refine ⟨x, ⟨11, by decide⟩, by decide, b11, eqw, fun b14 => ?_⟩
        exact absurd (congrArg Fin.val (subrootBranchesDisjoint b11 b14)) (by decide)
  · obtain ⟨x, _, ctx, leaf, band, _⟩ := NonStripPart2.lowControl (F := Real1033)
      (y₀ := EndToEndBridgeV3.realY0)
      (by have := Real1033.decimal_enclosure.1; change _ < Real1033.rootWitness.y₀; grind only)
    have b8 : SubrootBranchAt x EndToEndBridgeV3.realY0 ⟨8, by decide⟩ := ⟨ctx, leaf, band⟩
    refine ⟨x, b8, fun b14 => ?_⟩
    exact absurd (congrArg Fin.val (subrootBranchesDisjoint b8 b14)) (by decide)

end NonStripWingCoverAndDispatch

/-! ## Axiom Audit for Every Public Theorem -/
