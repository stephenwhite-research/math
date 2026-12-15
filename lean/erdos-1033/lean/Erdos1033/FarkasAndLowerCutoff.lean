import Std

/-! Standalone algebra for Erdős 1033. Coordinates need not be grid points:
only the box endpoints, matrix, and dual weights are integers. -/

namespace Erdos1033

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
set_option autoImplicit false

namespace FarkasEngine

abbrev IntInterval := Int × Int
def mem (x : Int) (I : IntInterval) : Prop := I.1 ≤ x ∧ x ≤ I.2
def add (I J : IntInterval) : IntInterval := (I.1 + J.1, I.2 + J.2)
def scale (k : Int) (I : IntInterval) : IntInterval :=
  if 0 ≤ k then (k * I.1, k * I.2) else (k * I.2, k * I.1)
def hull (I J : IntInterval) : IntInterval := (min I.1 J.1, max I.2 J.2)
def mul (I J : IntInterval) : IntInterval := hull (scale I.1 J) (scale I.2 J)
def outwardDiv (I : IntInterval) (d : Int) : IntInterval := (I.1 / d, -((-I.2) / d))
def fixedMul (I J : IntInterval) (d : Int) : IntInterval := outwardDiv (mul I J) d
def positiveDiv (I J : IntInterval) : IntInterval := hull (outwardDiv I J.1) (outwardDiv I J.2)
def rationalHull (l u : Rat) : IntInterval := (l.floor, u.ceil)

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def Within (x : R) (I : IntInterval) : Prop := Int.cast I.1 ≤ x ∧ x ≤ Int.cast I.2

private theorem cast_mono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at h'; grind only

private theorem cast_pos {a : Int} (h : 0 < a) : 0 < (Int.cast a : R) := by
  have h' := cast_mono (R := R) (show 1 ≤ a by omega)
  rw [Ring.intCast_ofNat] at h'; grind only

theorem rationalHull_sound {l x u : Rat} (hl : l ≤ x) (hu : x ≤ u) :
    Within x (rationalHull l u) :=
  ⟨Rat.le_trans (Rat.floor_le l) hl, Rat.le_trans hu Rat.le_ceil⟩

theorem add_sound {x y : R} {I J : IntInterval} (hx : Within x I) (hy : Within y J) :
    Within (x+y) (add I J) := by
  obtain ⟨h₁,h₂⟩ := hx; obtain ⟨h₃,h₄⟩ := hy
  simp only [Within, add, Ring.intCast_add]; constructor <;> grind only

theorem scale_sound (k : Int) {x : R} {I : IntInterval} (hx : Within x I) :
    Within (Int.cast k * x) (scale k I) := by
  obtain ⟨hl,hu⟩ := hx
  by_cases hk : 0 ≤ k
  · have h := OrderedRing.nonneg_intCast_of_nonneg (R := R) k hk
    simpa only [Within, scale, ite_eq_left hk, Ring.intCast_mul] using
      And.intro (OrderedRing.mul_le_mul_of_nonneg_left hl h)
        (OrderedRing.mul_le_mul_of_nonneg_left hu h)
  · have h := cast_mono (R := R) (show k ≤ 0 by omega)
    rw [Ring.intCast_zero] at h
    simpa only [Within, scale, ite_eq_right hk, Ring.intCast_mul] using
      And.intro (OrderedRing.mul_le_mul_of_nonpos_left hu h)
        (OrderedRing.mul_le_mul_of_nonpos_left hl h)

private theorem hull_left {I J : IntInterval} {x : R} (h : Within x I) :
    Within x (hull I J) :=
  ⟨Std.le_trans (cast_mono (Int.min_le_left ..)) h.1,
   Std.le_trans h.2 (cast_mono (Int.le_max_left ..))⟩

private theorem hull_right {I J : IntInterval} {x : R} (h : Within x J) :
    Within x (hull I J) :=
  ⟨Std.le_trans (cast_mono (Int.min_le_right ..)) h.1,
   Std.le_trans h.2 (cast_mono (Int.le_max_right ..))⟩

theorem mul_sound {x y : R} {I J : IntInterval} (hx : Within x I) (hy : Within y J) :
    Within (x*y) (mul I J) := by
  have hL : Within (Int.cast I.1*y) (mul I J) := hull_left (scale_sound _ hy)
  have hU : Within (Int.cast I.2*y) (mul I J) := hull_right (scale_sound _ hy)
  rcases Std.le_total (a := 0) (b := y) with hp|hn
  · exact ⟨Std.le_trans hL.1 (OrderedRing.mul_le_mul_of_nonneg_right hx.1 hp),
           Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right hx.2 hp) hU.2⟩
  · exact ⟨Std.le_trans hU.1 (OrderedRing.mul_le_mul_of_nonpos_right hx.2 hn),
           Std.le_trans (OrderedRing.mul_le_mul_of_nonpos_right hx.1 hn) hL.2⟩

theorem mem_add {x y : Int} {I J : IntInterval} (hx : mem x I) (hy : mem y J) :
    mem (x+y) (add I J) := add_sound (R := Int) hx hy

theorem mem_scale (k : Int) {x : Int} {I : IntInterval} (hx : mem x I) :
    mem (k*x) (scale k I) := scale_sound (R := Int) k hx

theorem mem_mul {x y : Int} {I J : IntInterval} (hx : mem x I) (hy : mem y J) :
    mem (x*y) (mul I J) := mul_sound (R := Int) hx hy

private theorem floorLower {z : R} {a d : Int} (hd : 0 < d) (ha : Int.cast a ≤ z*Int.cast d) :
    Int.cast (a/d) ≤ z := by
  have hp := cast_pos (R := R) hd
  have hl := cast_mono (R := R) (Int.ediv_mul_le a (show d ≠ 0 by omega))
  rw [Ring.intCast_mul] at hl
  by_cases h : Int.cast (a/d) ≤ z
  · exact h
  · have := OrderedRing.mul_lt_mul_of_pos_right (show z < Int.cast (a/d) by grind only) hp
    grind only

private theorem ceilUpper {z : R} {a d : Int} (hd : 0 < d) (ha : z*Int.cast d ≤ Int.cast a) :
    z ≤ Int.cast (-((-a)/d)) := by
  have h := floorLower (z := -z) (a := -a) hd (by rw [Ring.intCast_neg]; grind only)
  rw [Ring.intCast_neg]; grind only

/-- This also covers a nonintegral quotient: `z*d` is the unrounded numerator. -/
theorem outwardDiv_sound {z : R} {I : IntInterval} {d : Int} (hd : 0 < d)
    (hz : Within (z * Int.cast d) I) : Within z (outwardDiv I d) :=
  ⟨floorLower hd hz.1, ceilUpper hd hz.2⟩

theorem fixedMul_sound {x y z : R} {I J : IntInterval} {d : Int} (hd : 0 < d)
    (hx : Within x I) (hy : Within y J) (hz : z*Int.cast d = x*y) :
    Within z (fixedMul I J d) := outwardDiv_sound hd (hz ▸ mul_sound hx hy)

/-- `z*y` is in the numerator interval; `y` is in a strictly positive denominator interval. -/
theorem positiveDiv_sound {z y : R} {I J : IntInterval} (hd : 0 < J.1)
    (hy : Within y J) (hz : Within (z*y) I) : Within z (positiveDiv I J) := by
  have hJ : J.1 ≤ J.2 := OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (Std.le_trans hy.1 hy.2)
  have he : 0 < J.2 := by omega
  rcases Std.le_total (a := 0) (b := z) with hp|hn
  · have hL := floorLower he (Std.le_trans hz.1 (OrderedRing.mul_le_mul_of_nonneg_left hy.2 hp))
    have hU := ceilUpper hd (Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hy.1 hp) hz.2)
    exact ⟨Std.le_trans (cast_mono (Int.min_le_right ..)) hL,
           Std.le_trans hU (cast_mono (Int.le_max_left ..))⟩
  · have hL := floorLower hd (Std.le_trans hz.1 (OrderedRing.mul_le_mul_of_nonpos_left hy.1 hn))
    have hU := ceilUpper he (Std.le_trans (OrderedRing.mul_le_mul_of_nonpos_left hy.2 hn) hz.2)
    exact ⟨Std.le_trans (cast_mono (Int.min_le_left ..)) hL,
           Std.le_trans hU (cast_mono (Int.le_max_right ..))⟩

variable {ι κ : Type}

structure Row (ι : Type) where
  coeff : ι → Int
  rhs : Int

def dot (cols : List ι) (a : ι → Int) (x : ι → R) : R :=
  match cols with
  | [] => 0
  | j :: js => Int.cast (a j) * x j + dot js a x

def intervalDot (cols : List ι) (a : ι → Int) (B : ι → IntInterval) : IntInterval :=
  match cols with
  | [] => (0,0)
  | j :: js => add (scale (a j) (B j)) (intervalDot js a B)

def InBox (x : ι → R) (B : ι → IntInterval) : Prop := ∀ j, Within (x j) (B j)
def InBoxOn (cols : List ι) (x : ι → R) (B : ι → IntInterval) : Prop :=
  ∀ j, j ∈ cols → Within (x j) (B j)
def Feasible (cols : List ι) (A : κ → Row ι) (x : ι → R) : Prop :=
  ∀ i, dot cols (A i).coeff x ≤ Int.cast (A i).rhs

theorem intervalDotOn_sound {x : ι → R} {B : ι → IntInterval} (cols : List ι) (a : ι → Int)
    (hx : InBoxOn cols x B) : Within (dot cols a x) (intervalDot cols a B) := by
  induction cols with
  | nil => simp [dot, Within, intervalDot, Ring.intCast_zero, Std.le_refl]
  | cons j js ih =>
    exact add_sound (scale_sound (a j) (hx j (by simp))) (ih fun k h => hx k (by simp [h]))

/-- Absent row indices have multiplier zero; repeated ones are added. -/
abbrev Dual (κ : Type) := List (κ × Nat)

def combine (A : κ → Row ι) : Dual κ → Row ι
  | [] => ⟨fun _ => 0, 0⟩
  | (i,w) :: ys =>
    let tail := combine A ys
    ⟨fun j => (w : Int) * (A i).coeff j + tail.coeff j, (w : Int) * (A i).rhs + tail.rhs⟩

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dot_zero (cols : List ι) (x : ι → R) : dot cols (fun _ => 0) x = 0 := by
  induction cols with
  | nil => rfl
  | cons j js ih => simp only [dot, Ring.intCast_zero, ih]; grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dot_combine_step (cols : List ι) (x : ι → R) (w : Int) (a b : ι → Int) :
    dot cols (fun j => w * a j + b j) x = Int.cast w * dot cols a x + dot cols b x := by
  induction cols with
  | nil => simp only [dot]; grind only
  | cons j js ih => simp only [dot, Ring.intCast_add, Ring.intCast_mul, ih]; grind only

def weightedResidual (cols : List ι) (A : κ → Row ι) (x : ι → R) : Dual κ → R
  | [] => 0
  | (i,w) :: ys =>
    Int.cast (w : Int) * (dot cols (A i).coeff x - Int.cast (A i).rhs) + weightedResidual cols A x ys

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem weightedResidual_eq (cols : List ι) (A : κ → Row ι) (x : ι → R) (y : Dual κ) :
    weightedResidual cols A x y = dot cols (combine A y).coeff x - Int.cast (combine A y).rhs := by
  induction y with
  | nil => simp only [combine, weightedResidual, dot_zero, Ring.intCast_zero]; grind only
  | cons t ys ih =>
    obtain ⟨i,w⟩ := t
    simp only [combine, weightedResidual, ih, dot_combine_step, Ring.intCast_add, Ring.intCast_mul]
    grind only

theorem dual_nonpositive {x : ι → R} {cols : List ι} {A : κ → Row ι}
    (hf : Feasible cols A x) (y : Dual κ) :
    dot cols (combine A y).coeff x ≤ Int.cast (combine A y).rhs := by
  induction y with
  | nil => simp [combine, dot_zero, Ring.intCast_zero, Std.le_refl]
  | cons t ys ih =>
    obtain ⟨i,w⟩ := t
    have h := OrderedRing.mul_le_mul_of_nonneg_left (hf i)
      (OrderedRing.nonneg_intCast_of_nonneg (R := R) (w : Int) (by omega))
    simp only [combine, dot_combine_step, Ring.intCast_add, Ring.intCast_mul]; grind only

/-- Aggregate signed column coefficients *before* taking bounds, retaining cancellation. -/
def margin (cols : List ι) (A : κ → Row ι) (B : ι → IntInterval) (y : Dual κ) : Int :=
  let r := combine A y
  (intervalDot cols r.coeff B).1 - r.rhs

theorem semanticFarkasExclusion {cols : List ι} {A : κ → Row ι} {B : ι → IntInterval}
    (y : Dual κ) (positive : ∀ x : ι → R, InBox x B → 0 < weightedResidual cols A x y) :
    ¬ ∃ x : ι → R, InBox x B ∧ Feasible cols A x := by
  rintro ⟨x,hb,hf⟩
  have hp := positive x hb; rw [weightedResidual_eq] at hp
  have hn := dual_nonpositive hf y; grind only

theorem margin_lower_bound {cols : List ι} {A : κ → Row ι} {B : ι → IntInterval}
    {x : ι → R} (hb : InBoxOn cols x B) (y : Dual κ) :
    Int.cast (margin cols A B y) ≤ weightedResidual cols A x y := by
  have := (intervalDotOn_sound cols (combine A y).coeff hb).1
  rw [weightedResidual_eq]; simp only [margin, Ring.intCast_sub]; grind only

theorem projectedFarkasExclusion {cols : List ι} {A : κ → Row ι} {B : ι → IntInterval}
    (y : Dual κ) (check : 0 < margin cols A B y) :
    ¬ ∃ x : ι → R, InBoxOn cols x B ∧ Feasible cols A x := by
  rintro ⟨x,hb,hf⟩
  have h := margin_lower_bound (A := A) hb y
  have hn := dual_nonpositive hf y
  have hp := cast_pos (R := R) check
  rw [weightedResidual_eq] at h; grind only

theorem masterFarkasExclusion {cols : List ι} {A : κ → Row ι} {B : ι → IntInterval}
    (y : Dual κ) (check : 0 < margin cols A B y) :
    ¬ ∃ x : ι → R, InBox x B ∧ Feasible cols A x := by
  rintro ⟨x,hb,hf⟩
  exact projectedFarkasExclusion y check ⟨x, fun j _ => hb j, hf⟩

private def corner (a : ι → Int) (B : ι → IntInterval) (j : ι) : Int :=
  if 0 ≤ a j then (B j).1 else (B j).2

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dot_corner (cols : List ι) (a : ι → Int) (B : ι → IntInterval) :
    dot cols a (fun j => (Int.cast (corner a B j) : R)) = Int.cast (intervalDot cols a B).1 := by
  induction cols with
  | nil => exact Ring.intCast_zero.symm
  | cons j js ih =>
    simp only [dot, intervalDot, add, ih, Ring.intCast_add]
    by_cases h : 0 ≤ a j <;> simp [scale, corner, h, Ring.intCast_mul]

/-- On a nonempty independent-coordinate box the check is exact, not merely sufficient. -/
theorem margin_positive_iff {cols : List ι} {A : κ → Row ι} {B : ι → IntInterval}
    (hB : ∀ j, (B j).1 ≤ (B j).2) (y : Dual κ) :
    0 < margin cols A B y ↔ ∀ x : ι → R, InBox x B → 0 < weightedResidual cols A x y := by
  constructor
  · intro hm x hx
    exact Std.lt_of_lt_of_le (cast_pos hm) (margin_lower_bound (fun j _ => hx j) y)
  · intro hu
    let a := (combine A y).coeff
    have hb : InBox (fun j => (Int.cast (corner a B j) : R)) B := by
      intro j; have hle := cast_mono (R := R) (hB j)
      by_cases h : 0 ≤ a j
      · simpa only [Within, corner, ite_eq_left h] using And.intro (Std.le_refl _) hle
      · simpa only [Within, corner, ite_eq_right h] using And.intro hle (Std.le_refl _)
    have h := hu _ hb
    rw [weightedResidual_eq, dot_corner, ← Ring.intCast_sub] at h
    exact OrderedRing.lt_of_intCast_lt_intCast (R := R) 0 _ (by simpa only [Ring.intCast_zero, margin] using h)

/-- Alternative for externally supplied, outward-rounded enclosures of whole row residuals. -/
def rowSumBounds (I : κ → IntInterval) : Dual κ → IntInterval
  | [] => (0,0)
  | (i,w) :: ys => add (scale (w : Int) (I i)) (rowSumBounds I ys)

theorem rowBoundsFarkasExclusion {cols : List ι} {A : κ → Row ι} {B : ι → IntInterval}
    (I : κ → IntInterval) (y : Dual κ)
    (sound : ∀ (x : ι → R), InBox x B → ∀ i, Within (dot cols (A i).coeff x - Int.cast (A i).rhs) (I i))
    (check : 0 < (rowSumBounds I y).1) : ¬ ∃ x : ι → R, InBox x B ∧ Feasible cols A x := by
  apply semanticFarkasExclusion y
  intro x hb
  have bounds (w : Dual κ) : Within (weightedResidual cols A x w) (rowSumBounds I w) := by
    induction w with
    | nil => simp [weightedResidual, rowSumBounds, Within, Ring.intCast_zero, Std.le_refl]
    | cons t ys ih =>
      obtain ⟨i,k⟩ := t
      exact add_sound (scale_sound (k : Int) (sound x hb i)) ih
  exact Std.lt_of_lt_of_le (cast_pos check) (bounds y).1

def midpoint (I : IntInterval) : Int := (I.1 + I.2) / 2
def child [DecidableEq ι] (B : ι → IntInterval) (j : ι) (right : Bool) : ι → IntInterval :=
  fun k => if k = j then
    if right then (midpoint (B j), (B j).2) else ((B j).1, midpoint (B j))
    else B k

inductive Tree (ι κ : Type) where
  | leaf (weights : Dual κ)
  | split (coord : ι) (left right : Tree ι κ)

def checkTree [DecidableEq ι] (cols : List ι) (A : κ → Row ι) (B : ι → IntInterval) :
    Tree ι κ → Bool
  | .leaf y => decide (0 < margin cols A B y)
  | .split j l r => checkTree cols A (child B j false) l && checkTree cols A (child B j true) r

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem children_cover [DecidableEq ι] {x : ι → R} {B : ι → IntInterval}
    (hb : InBox x B) (j : ι) : InBox x (child B j false) ∨ InBox x (child B j true) := by
  rcases Std.le_total (a := x j) (b := Int.cast (midpoint (B j))) with hl|hr
  · left; intro k; by_cases h : k = j
    · subst k; simpa [child, Within] using And.intro (hb j).1 hl
    · simpa only [child, ite_eq_right h] using hb k
  · right; intro k; by_cases h : k = j
    · subst k; simpa [child, Within] using And.intro hr (hb j).2
    · simpa only [child, ite_eq_right h] using hb k

theorem binaryTreeSound [DecidableEq ι] {cols : List ι} {A : κ → Row ι}
    (t : Tree ι κ) (B : ι → IntInterval) (hc : checkTree cols A B t = true) :
    ¬ ∃ x : ι → R, InBox x B ∧ Feasible cols A x := by
  induction t generalizing B with
  | leaf y => exact masterFarkasExclusion y (of_decide_eq_true hc)
  | split j l r il ir =>
    obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp hc
    rintro ⟨x,hb,hf⟩
    rcases children_cover hb j with hl|hr
    · exact il _ cl ⟨x,hl,hf⟩
    · exact ir _ cr ⟨x,hr,hf⟩

namespace Leaf4Band8

/- The actual high/noncheap Band 8 root after propagation, from 3051's
   PurePythonVerifier. Only columns touched by positive dual rows are needed;
   original column/row IDs and integer weights are retained. The RHS here
   includes the final factor SCALE = 10^8 (points are in grid units). -/
def cols : List Nat := [0,1,2,3,4,5,6,11,12,13,15,16,20,21]
def box : Nat → IntInterval
  | 0 => (3612270,3940000) | 1 => (12877478,16666670) | 2 => (52484820,71374200)
  | 3 => (1918025,3160830) | 4 => (1385897,3221208) | 5 => (895299,1831695)
  | 6 => (4000000,4950000) | 11 => (465169,656667) | 12 => (29233334,48175382)
  | 13 => (924016,1522742) | 15 => (14342693,33336368) | 16 => (462008,1073834)
  | 20 => (42871387,44512168) | 21 => (22500970,31471685) | _ => (0,0)

private def sparse (rhs : Int) (terms : List (Nat × Int)) : Row Nat :=
  ⟨fun i => (terms.lookup i).getD 0, rhs⟩

def rows : Nat → Row Nat
  | 1 => sparse 10000000000000000 [(2,100000000),(12,100000000)]
  | 3 => sparse 0 [(1,300000000),(2,-100000000),(15,100000000)]
  | 8 => sparse (-5000000000000000) [(0,-100000000),(3,-100000000),(20,-100000000)]
  | 86 => sparse 0 [(11,200000000),(13,-100000000)]
  | 97 => sparse 0 [(3,100000000),(5,-100000000),(11,-200000000)]
  | 98 => sparse 5000000000000000 [(1,150000000),(11,-100000000),(21,100000000)]
  | 132 => sparse 0 [(1,-50000000),(4,100000000),(5,200000000),(6,100000000),(11,-100000000)]
  | 228 => sparse 65666700000000 [(0,16666670),(1,3940000),(11,-100000000)]
  | 233 => sparse 3177020400000000 [(2,44512168),(20,71374200),(21,-100000000)]
  | 306 => sparse (-92401500000000) [(3,-48175382),(12,-1918025),(13,100000000)]
  | 308 => sparse (-46200700000000) [(4,-33336368),(15,-1385897),(16,100000000)]
  | 385 => sparse (-46200700000000) [(4,-14342693),(15,-3221208),(16,100000000)]
  | _ => sparse 0 []

def weights : Dual Nat := [(1,85028),(3,128951),(8,70431),(86,3018233),(97,2206082),
  (98,98678),(132,1103041),(228,422584),(233,98678),(306,4433076),(308,1946860),(385,3165575)]

theorem exactMargin : margin cols rows box weights = 121204311628477999920 := by decide +kernel

theorem excluded : ¬ ∃ x : Nat → R, InBoxOn cols x box ∧ Feasible cols rows x :=
  projectedFarkasExclusion weights (by rw [exactMargin]; decide)

theorem splitSmoke : checkTree cols rows box (.split 4 (.leaf weights) (.leaf weights)) = true := by
  decide +kernel

end Leaf4Band8
end FarkasEngine

namespace LowerCutoff263

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
local notation "U" => (5/91 : R)
local notation "b₀" => (91/10 : R)
local notation "L₀" => (3/20 : R)

private theorem sq_nonneg (x : R) : 0 ≤ x*x := by
  rcases Std.le_total (a := 0) (b := x) with h|h
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos h h

private theorem cancel_right {x y d : R} (hd : 0 < d) (h : x*d ≤ y*d) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have := OrderedRing.mul_lt_mul_of_pos_right (show y < x by grind only) hd
    grind only

private theorem product_le {a b c d : R} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d)
    (hcd : c ≤ d) : a*c ≤ b*d :=
  Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hcd ha)
    (OrderedRing.mul_le_mul_of_nonneg_right hab hd)

private def quad (a b c x : R) := a*x*x+b*x+c

private theorem quadratic_endpoints (a b c s x t : R) (ha : 0 ≤ a) (hs : s ≤ x) (ht : x ≤ t) :
    quad a b c x ≤ quad a b c s ∨ quad a b c x ≤ quad a b c t := by
  by_cases h : a*(x+s)+b ≤ 0
  · left
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x-s by grind only) h
    unfold quad; grind only
  · right
    have := OrderedRing.mul_le_mul_of_nonneg_left (show x+s ≤ t+x by grind only) ha
    have := OrderedRing.mul_nonneg (show 0 ≤ t-x by grind only) (show 0 ≤ a*(t+x)+b by grind only)
    unfold quad; grind only

/-- The two normalized charge bills of 2973 with `p=l+j`. All downstream
    algebra starts from these inequalities, not from assumed region cuts. -/
def Charge (l C z : R) : Prop :=
  ∃ j r : R, 0 ≤ j ∧ 0 ≤ r ∧ r ≤ l+j ∧ l+j ≤ C ∧
    ((r ≤ j ∧ (l+j-r)*(1-z+r-l-j) ≤ (l+j)*(C-l-j)) ∨
     (j < r ∧ l*(1-z+r) ≤ (l+j)*(C-l-j)+(r-j)*j))

private theorem charge_bounds {l C z : R} (hl : 0 < l) (hc : Charge l C z)
    (d e : R) (hd : C-2*l ≤ d) (he : C-l ≤ e) :
    4*l*(1-C-z) ≤ d*d ∨ 4*l*(1-C+l-z) ≤ e*e := by
  obtain ⟨j,r,hj,hr,hrp,_,hc⟩ := hc
  rcases hc with ⟨hrj,hpay⟩ | ⟨_,hpay⟩
  · left
    have hen := quadratic_endpoints 1 (z-1) 0 l (l+j-r) (l+j)
      (by grind only) (by grind only) (by grind only)
    unfold quad at hen
    rcases hen with h|h
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hd hj
      have h₂ := sq_nonneg (d-2*j)
      grind only
    · by_cases hg : 1-C-z ≤ 0
      · have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ l by grind only) hg
        have := sq_nonneg d; grind only
      · have := OrderedRing.mul_pos (show 0 < l+j by grind only) (show 0 < 1-C-z by grind only)
        grind only
  · right
    have := OrderedRing.mul_nonneg (show 0 ≤ l by grind only) hr
    have := OrderedRing.mul_le_mul_of_nonneg_left hrp hj
    have := OrderedRing.mul_le_mul_of_nonneg_left he hj
    have := sq_nonneg (e-2*j)
    grind only

private theorem corner_bound {l C z l₀ c₀ t : R} (hl₀ : 0 < l₀)
    (hl : l₀ ≤ l) (hC : C ≤ c₀) (hc : Charge l C z) (hg : 0 ≤ 1-c₀-t)
    (h₁ : (c₀-2*l₀)*(c₀-2*l₀) ≤ 4*l₀*(1-c₀-t))
    (h₂ : (c₀-l₀)*(c₀-l₀) ≤ 4*l₀*(1-c₀+l₀-t)) : t ≤ z := by
  by_cases ht : t ≤ z
  · exact ht
  · rcases charge_bounds (by grind only) hc (c₀-2*l₀) (c₀-l₀) (by grind only) (by grind only) with h|h
    · have := OrderedRing.mul_lt_mul_of_pos_left (show 1-c₀-t < 1-C-z by grind only)
        (show 0 < 4*l₀ by grind only)
      have := OrderedRing.mul_le_mul_of_nonneg_right (show 4*l₀ ≤ 4*l by grind only)
        (show 0 ≤ 1-C-z by grind only)
      grind only
    · have := OrderedRing.mul_lt_mul_of_pos_left (show 1-c₀+l₀-t < 1-C+l-z by grind only)
        (show 0 < 4*l₀ by grind only)
      have := OrderedRing.mul_le_mul_of_nonneg_right (show 4*l₀ ≤ 4*l by grind only)
        (show 0 ≤ 1-C+l-z by grind only)
      grind only

theorem chargeRegionCuts {l C z : R} (hl : 2*U ≤ l) (hz : 0 ≤ 1-l-2*z)
    (hc : Charge l C z) :
    2/5 < C ∧ (L₀ ≤ l → 9/20 < C) ∧ (L₀ ≤ l → C ≤ 11/20 → 1/3 ≤ z) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : C ≤ 2/5
    · have := corner_bound (l₀ := 1/10) (t := 19/40) (by grind only) (by grind only)
        h hc (by grind only) (by grind only) (by grind only)
      grind only
    · grind only
  · intro hL
    by_cases h : C ≤ 9/20
    · have := corner_bound (t := 41/80) (by grind only) hL h hc (by grind only)
        (by grind only) (by grind only)
      grind only
    · grind only
  · intro hL hC
    exact corner_bound (by grind only) hL hC hc (by grind only) (by grind only) (by grind only)

def K (u l C : R) := 3/2-3*u-2*l-C
def g (l z : R) := 1-l-2*z
def tau (u z : R) := 1/2+u-z
def tailMoment (u l z h : R) := g l z * (3/2-u+h*tau u z) - 3*tau u z

/-- `2u` times the original top moment `H` in 2973; no variable division. -/
def momentNumerator (u l C z h : R) :=
  (l-h*(2*u+l))*K u l C + 2*u*tailMoment u l z h

def topMoment (u l C z h : R) :=
  (l/2-h*(u+l/2))*K u l C / u + tailMoment u l z h

theorem momentClearing {u : R} (l C z h : R) (hu : u ≠ 0) :
    2*u*topMoment u l C z h = momentNumerator u l C z h := by
  have := Field.div_mul_cancel (x := (l/2-h*(u+l/2))*K u l C) hu
  unfold topMoment momentNumerator; grind only

/-- `xF-us-(2x-γ)(c-hD)`, with `x=X-sξ`, `X=(1/2+u)s` and `γ=k+sl`. -/
def rawMoment (u l z h s : R) :=
  let x := s*tau u z
  let γ := s*(l+2*u)
  let c := 1/2-(3/2-u)*s
  x*(1-h-3*s)-u*s-(2*x-γ)*(c-h*(1/2+x))

/-- The definition `sC=m-c-γ+k`, with `m=1/2-u-γ`, gives the scale relation. -/
theorem scaleRelation {u l C s γ : R} (hγ : γ = (l+2*u)*s)
    (hC : s*C = (1/2-u-γ)-(1/2-(3/2-u)*s)-γ+2*u*s) : s*K u l C = u := by
  rw [hγ] at hC; unfold K; grind only

theorem rawMomentNormalization {u l C z h s : R} (hK : s*K u l C = u) :
    s*s*momentNumerator u l C z h = 2*u*rawMoment u l z h s := by
  calc
    _ = 2*u*rawMoment u l z h s + s*(s*K u l C-u)*(l-h*(2*u+l)) := by
      dsimp [rawMoment,momentNumerator,tailMoment,g,tau]; grind only
    _ = _ := by rw [hK]; grind only

def endpointMoment (l C z h : R) := (b₀*l-1)*K U l C + tailMoment U l z h

def minPrice (u l : R) := 2*u/(l+2*u)

private theorem price_spec {u l : R} (hd : 0 < l+2*u) :
    minPrice u l * (l+2*u) = 2*u := Field.div_mul_cancel (by grind only)

private theorem price_range {u l : R} (hu : 0 < u) (hl : 0 ≤ l) :
    0 ≤ minPrice u l ∧ minPrice u l ≤ 1 := by
  have hd : 0 < l+2*u := by grind only
  have := price_spec hd
  exact ⟨cancel_right hd (by grind only), cancel_right hd (by grind only)⟩

private theorem minimize_price {u l C z h : R} (hu : U ≤ u) (hux : u ≤ 1/10)
    (hl : 2*u ≤ l) (hz : 0 ≤ z) (hg : 0 ≤ g l z) (hk : 6*u ≤ K u l C)
    (hh : 2*u ≤ h*(l+2*u)) :
    momentNumerator u l C z h ≤ momentNumerator u l C z (minPrice u l) := by
  have hd : 0 < l+2*u := by grind only
  have hs := price_spec hd
  have hge : minPrice u l ≤ h := cancel_right hd (by grind only)
  have hgt : g l z * tau u z ≤ 3/5 :=
    by have h' := product_le hg (b := 1) (d := 3/5) (by unfold g; grind only)
           (by grind only) (show tau u z ≤ 3/5 by unfold tau; grind only)
       grind only
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (show g l z * tau u z ≤ 3*(l+2*u) by grind only)
    (show 0 ≤ 2*u by grind only)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hk (show 0 ≤ l+2*u by grind only)
  have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ h-minPrice u l by grind only)
    (show 2*u*g l z*tau u z-(l+2*u)*K u l C ≤ 0 by grind only)
  unfold momentNumerator tailMoment; grind only

private theorem tail_reduce {u l z : R} (hu : U ≤ u) (hux : u ≤ 1/10) (hl : 2*u ≤ l)
    (hz : 0 ≤ z) (hg : 0 ≤ g l z) :
    tailMoment u l z (minPrice u l) ≤ tailMoment U l z (minPrice U l) + 6*(u-U) := by
  have hdu : 0 < l+2*u := by grind only
  have hdU : 0 < l+2*U := by grind only
  have hpu := price_spec hdu
  have hpU := price_spec hdU
  obtain ⟨hp0,hp1⟩ := price_range (u := U) (l := l) (by grind only) (by grind only)
  have ht : 0 ≤ u-U := by grind only
  have hdiff : minPrice u l-minPrice U l ≤ 10*(u-U) := by
    apply cancel_right hdu
    have := OrderedRing.mul_nonneg hp0 ht
    have := OrderedRing.mul_nonneg ht (show 0 ≤ 10*(l+2*u)-2 by grind only)
    grind only
  have hτ : 0 ≤ tau u z := by unfold g at hg; unfold tau; grind only
  have hhτ := OrderedRing.mul_le_mul_of_nonneg_right hdiff hτ
  have hτu := OrderedRing.mul_le_mul_of_nonneg_left (show tau u z ≤ 3/5 by unfold tau; grind only)
    (show 0 ≤ 10*(u-U) by grind only)
  have hinc := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (show minPrice U l-1 ≤ 0 by grind only) ht
  have hins : (3/2-u+minPrice u l*tau u z) - (3/2-U+minPrice U l*tau U z) ≤ 6*(u-U) := by
    unfold tau at *; grind only
  have hscaled := product_le hg (b := 1) (by unfold g; grind only)
    (show 0 ≤ 6*(u-U) by grind only) hins
  unfold tailMoment; unfold tau at *; grind only

/-- Finite differences replace the derivative argument: the first term saves
    at least `6(u-U)` after division by `2u`, enough for the price change. -/
theorem reduceToCutoff {u l C z h : R} (hu : U ≤ u) (hux : u ≤ 1/10)
    (hl : 2*u ≤ l) (hz : 0 ≤ z) (hg : 0 ≤ g l z) (hk : 6*u ≤ K u l C)
    (hh : 2*u ≤ h*(l+2*u)) (hm : 0 ≤ momentNumerator u l C z h) :
    0 ≤ endpointMoment l C z (minPrice U l) := by
  have hmin := minimize_price hu hux hl hz hg hk hh
  have hs := price_spec (show 0 < l+2*u by grind only)
  have hclean : 0 ≤ (l-2*u)*K u l C + 2*u*tailMoment u l z (minPrice u l) := by
    unfold momentNumerator at hmin
    have hh' : minPrice u l*(2*u+l) = 2*u := by grind only
    rw [hh'] at hmin; exact Std.le_trans hm hmin
  have ht := tail_reduce (u := u) hu hux hl hz hg
  have htail := OrderedRing.mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*u by grind only)
  have hbl : 0 ≤ b₀*l-1 := by grind only
  have hw := OrderedRing.mul_nonneg hbl (show 0 ≤ u-U by grind only)
  have hdiff : 2*(u-U) ≤ 2*u*(b₀*l-1)-(l-2*u) := by grind only
  have hprod := product_le (show 0 ≤ 2*(u-U) by grind only) hdiff
    (show 0 ≤ K u l C by grind only) hk
  have hmon := OrderedRing.mul_le_mul_of_nonneg_left (show K u l C ≤ K U l C by unfold K; grind only)
    (OrderedRing.mul_nonneg (show 0 ≤ 2*u by grind only) hbl)
  apply cancel_right (show 0 < 2*u by grind only)
  unfold endpointMoment; grind only

private theorem endpoint_convex (l C s z t h : R) (hh : 0 ≤ h) (hs : s ≤ z) (ht : z ≤ t) :
    endpointMoment l C z h ≤ endpointMoment l C s h ∨
    endpointMoment l C z h ≤ endpointMoment l C t h := by
  let B := 3-2*(3/2-U)-h*(1-l)-2*h*(1/2+U)
  let D := endpointMoment l C 0 h
  have eqn (v : R) : endpointMoment l C v h = quad (2*h) B D v := by
    dsimp [B,D,quad,endpointMoment,tailMoment,g,tau]; grind only
  rw [eqn z, eqn s, eqn t]
  exact quadratic_endpoints _ _ _ _ _ _ (by grind only) hs ht

private theorem price_at_cutoff {l : R} (hl : 2*U ≤ l) :
    (1+b₀*l)*minPrice U l = 1 := by
  have := price_spec (u := U) (l := l) (by grind only)
  grind only

/-- In the short interval put `t=3/20-l`, so `0 ≤ t ≤ 1/20`. Clearing
    `1+b*l` gives a cubic with a manifestly negative grouped remainder. -/
theorem smallEndpoints {l h : R} (hl : 2*U ≤ l) (hL : l ≤ L₀)
    (hp : (1+b₀*l)*h = 1) :
    endpointMoment l (2/5) 0 h < 0 ∧ endpointMoment l (2/5) ((1-l)/2) h < 0 := by
  let t := L₀-l
  have ht : 0 ≤ t := by dsimp [t]; grind only
  have ht' : t ≤ 1/20 := by dsimp [t]; grind only
  have hs := sq_nonneg t
  have hb := OrderedRing.mul_nonneg hs (show 0 ≤ 5119/500-(8281/50)*t by grind only)
  have eqn : (1+b₀*l)*endpointMoment l (2/5) 0 h =
      -621/50000-(122159/20000)*t-t*t*(5119/500-(8281/50)*t) := by
    calc
      _ = -621/50000-(122159/20000)*t-t*t*(5119/500-(8281/50)*t) +
            ((1+b₀*l)*h-1)*(1-l)*(1/2+U) := by
              dsimp [t,endpointMoment,K,tailMoment,g,tau]; grind only
      _ = _ := by rw [hp]; grind only
  have top : endpointMoment l (2/5) ((1-l)/2) h = -79/500-(71/20)*t-(91/5)*t*t := by
    clear eqn hb hs ht ht' hp hl hL
    dsimp [t,endpointMoment,K,tailMoment,g,tau]; grind only
  constructor
  · by_cases hx : endpointMoment l (2/5) 0 h < 0
    · exact hx
    · have := OrderedRing.mul_nonneg (show 0 ≤ 1+b₀*l by grind only)
        (show 0 ≤ endpointMoment l (2/5) 0 h by grind only)
      grind only
  · grind only

theorem smallEndpointValues :
    endpointMoment (L₀ : R) (2/5) 0 (200/473) = -621/118250 ∧
    endpointMoment (L₀ : R) (2/5) ((1-L₀)/2) (200/473) = -79/500 := by
  unfold endpointMoment K tailMoment g tau; constructor <;> grind only

def disc (a b c : R) := b*b-4*a*c

theorem endpointDiscriminants :
    disc (-91/5 : R) (706217/94600) (-7287/9460) = -3104494511/8949160000 ∧
    disc (-91/5 : R) (1529/200) (-19/20) = -428559/40000 ∧
    disc (-91/5 : R) (464053/54600) (-8447/8190) = -943728399/331240000 ∧
    disc (-91/5 : R) (1711/200) (-21/20) = -130079/40000 := by
  unfold disc; exact ⟨by grind only, by grind only, by grind only, by grind only⟩

private theorem negative_quadratic {a b c : R} (ha : a < 0) (hd : disc a b c < -1/10)
    (x : R) : quad a b c x < 0 := by
  by_cases h : quad a b c x < 0
  · exact h
  · have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (show 4*a ≤ 0 by grind only)
      (show 0 ≤ quad a b c x by grind only)
    have := sq_nonneg (2*a*x+b)
    unfold disc at hd; unfold quad at *; grind only

theorem largeEndpoints (l : R) :
    endpointMoment l (11/20) 0 (200/473) < 0 ∧
    endpointMoment l (11/20) ((1-l)/2) (200/473) < 0 ∧
    endpointMoment l (9/20) (1/3) (1/2) < 0 ∧
    endpointMoment l (9/20) ((1-l)/2) (1/2) < 0 := by
  obtain ⟨d₁,d₂,d₃,d₄⟩ := endpointDiscriminants (R := R)
  have ha : (-91/5 : R) < 0 := by grind only
  have h₁ := negative_quadratic ha (show disc _ (706217/94600) (-7287/9460) < -1/10 by rw [d₁]; grind only) l
  have h₂ := negative_quadratic ha (show disc _ (1529/200) (-19/20) < -1/10 by rw [d₂]; grind only) l
  have h₃ := negative_quadratic ha (show disc _ (464053/54600) (-8447/8190) < -1/10 by rw [d₃]; grind only) l
  have h₄ := negative_quadratic ha (show disc _ (1711/200) (-21/20) < -1/10 by rw [d₄]; grind only) l
  unfold quad at h₁ h₂ h₃ h₄
  unfold endpointMoment K tailMoment g tau
  exact ⟨by grind only, by grind only, by grind only, by grind only⟩

private theorem region_neg {l C c s z h H : R} (hl : 2*U ≤ l) (hC : c ≤ C)
    (hs : s ≤ z) (hg : 0 ≤ g l z) (hh : h ≤ H) (hH : 0 ≤ H)
    (hleft : endpointMoment l c s H < 0) (hright : endpointMoment l c ((1-l)/2) H < 0) :
    endpointMoment l C z h < 0 := by
  have ht : z ≤ (1-l)/2 := by unfold g at hg; grind only
  have hc := OrderedRing.mul_le_mul_of_nonneg_left (show K U l C ≤ K U l c by unfold K; grind only)
    (show 0 ≤ b₀*l-1 by grind only)
  have hτ := OrderedRing.mul_le_mul_of_nonneg_right hh (show 0 ≤ tau U z by unfold tau; grind only)
  have hθ := OrderedRing.mul_le_mul_of_nonneg_left hτ hg
  have hcmp : endpointMoment l C z h ≤ endpointMoment l c z H := by
    unfold endpointMoment tailMoment; grind only
  rcases endpoint_convex l c s z ((1-l)/2) H hH hs ht with he|he <;> grind only

theorem cutoffEndpointNegative {l C z : R} (hl : 2*U ≤ l) (hz : 0 ≤ z)
    (hg : 0 ≤ g l z) (hc : Charge l C z) : endpointMoment l C z (minPrice U l) < 0 := by
  obtain ⟨hC,hC',hz'⟩ := chargeRegionCuts hl hg hc
  have hp := price_at_cutoff hl
  have hp₀ := (price_range (u := U) (l := l) (by grind only) (by grind only)).1
  by_cases hL : l ≤ L₀
  · obtain ⟨hleft,hright⟩ := smallEndpoints hl hL hp
    exact region_neg hl (by grind only) hz hg (Std.le_refl _) hp₀ hleft hright
  · have hLl : L₀ ≤ l := by grind only
    obtain ⟨h₁,h₂,h₃,h₄⟩ := largeEndpoints l
    have hd : 0 < 1+b₀*l := by grind only
    by_cases hCl : 11/20 ≤ C
    · have hup : minPrice U l ≤ 200/473 := cancel_right hd (by grind only)
      exact region_neg hl hCl hz hg hup (by grind only) h₁ h₂
    · have hup : minPrice U l ≤ 1/2 := cancel_right hd (by grind only)
      exact region_neg hl (by have := hC' hLl; grind only) (hz' hLl (by grind only)) hg
        hup (by grind only) h₃ h₄

/-- Algebraic exclusion in the normalized variables; `z` is `ξ`. Even
    non-strict `K ≥ 6u` and `u ≤ 1/10` suffice. -/
theorem algebraicExclusion {u l C z h : R} (hu : U ≤ u) (hux : u ≤ 1/10)
    (hl : 2*u ≤ l) (hz : 0 ≤ z) (hg : 0 ≤ g l z) (hk : 6*u ≤ K u l C)
    (hh : 2*u ≤ h*(l+2*u)) (hc : Charge l C z) (hm : 0 ≤ momentNumerator u l C z h) : False := by
  have := reduceToCutoff hu hux hl hz hg hk hh hm
  have := cutoffEndpointNegative (show 2*U ≤ l by grind only) hz hg hc
  grind only

/-- The O6 price bill rules out `β ≤ 7/5`; this does not assume a prior lower cutoff. -/
theorem o6_range {β P : R} (hp : 0 ≤ P) (hP : P < 1/2)
    (hO : 3/2-β ≤ (3*β-4)*P) : 7/5 < β := by
  by_cases hf : 0 < 3*β-4
  · have := OrderedRing.mul_lt_mul_of_pos_left hP hf; grind only
  · have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (show 3*β-4 ≤ 0 by grind only) hp
    grind only

/-- Scalar cutoff, not a graphon theorem: the graphon reduction must supply
    the O6 bill, the normalized charge on the *same* witness and its top moment. -/
theorem lowerCutoff {β P u l C z h : R} (hβ : β+u = 3/2)
    (hp : 0 ≤ P) (hP : P < 1/2) (hO : u ≤ (3*β-4)*P)
    (hl : 2*u ≤ l) (hz : 0 ≤ z) (hg : 0 ≤ g l z) (hk : 6*u ≤ K u l C)
    (hh : 2*u ≤ h*(l+2*u)) (hc : Charge l C z) (hm : 0 ≤ momentNumerator u l C z h) :
    263/182 < β := by
  by_cases hcut : 263/182 < β
  · exact hcut
  · have hr := o6_range (β := β) hp hP (by grind only)
    exact False.elim (algebraicExclusion (by grind only) (by grind only) hl hz hg hk hh hc hm)

/-- The same strict cutoff using the source's rational inequalities for `h` and `H`. -/
theorem lowerCutoffOfMoment {β P u l C z h : R} (hβ : β+u = 3/2)
    (hp : 0 ≤ P) (hP : P < 1/2) (hO : u ≤ (3*β-4)*P)
    (hl : 2*u ≤ l) (hz : 0 ≤ z) (hg : 0 ≤ g l z) (hk : 6*u ≤ K u l C)
    (hh : minPrice u l ≤ h) (hc : Charge l C z) (hm : 0 ≤ topMoment u l C z h) :
    263/182 < β := by
  by_cases hcut : 263/182 < β
  · exact hcut
  · have hu : 0 < u := by grind only
    have hd : 0 < l+2*u := by grind only
    have hp' := OrderedRing.mul_le_mul_of_nonneg_right hh (show 0 ≤ l+2*u by grind only)
    rw [price_spec hd] at hp'
    have hm' := OrderedRing.mul_nonneg (show 0 ≤ 2*u by grind only) hm
    rw [momentClearing l C z h (by grind only)] at hm'
    exact lowerCutoff hβ hp hP hO hl hz hg hk hp' hc hm'

/-- Interface from the unlifted top moment and `0<P=3s<1/2`: neither the
    normalized moment inequality nor the bound `K≥6u` is an added premise. -/
theorem lowerCutoffOfRawMoment {β u l C z h s : R} (hβ : β+u = 3/2)
    (hs : 0 < s) (hP : 3*s < 1/2) (hO : u ≤ (3*β-4)*(3*s))
    (hK : s*K u l C = u) (hl : 2*u ≤ l) (hz : 0 ≤ z) (hg : 0 ≤ g l z)
    (hh : 2*u ≤ h*(l+2*u)) (hc : Charge l C z) (hm : 0 ≤ rawMoment u l z h s) :
    263/182 < β := by
  by_cases hcut : 263/182 < β
  · exact hcut
  · have hu : 0 < u := by grind only
    have hk : 6*u ≤ K u l C := by
      apply cancel_right hs
      have := OrderedRing.mul_le_mul_of_nonneg_right (show 6*s ≤ 1 by grind only) (show 0 ≤ u by grind only)
      grind only
    have hraw := OrderedRing.mul_nonneg (show 0 ≤ 2*u by grind only) hm
    rw [← rawMomentNormalization hK] at hraw
    have hn : 0 ≤ momentNumerator u l C z h :=
      cancel_right (OrderedRing.mul_pos hs hs) (by grind only)
    exact lowerCutoff hβ (by grind only) hP hO hl hz hg hk hh hc hn

/-- The projected scalar checks *do not* exclude 2973's calibrated `u=1/24` point. -/
theorem calibration :
    Charge (1/4 : Rat) (49/80) (3/8) ∧
    topMoment (1/24 : Rat) (1/4) (49/80) (3/8) (1/4) = 1/40 ∧
    minPrice (1/24 : Rat) (1/4) = 1/4 ∧ g (1/4 : Rat) (3/8) = 0 ∧
    6*(1/24 : Rat) < K (1/24 : Rat) (1/4) (49/80) ∧
    (1/24 : Rat) < 5/91 := by
  refine ⟨⟨9/160,9/160,?_,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end LowerCutoff263


end Erdos1033
