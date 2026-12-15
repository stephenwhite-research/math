import Std

namespace Erdos1033.Box
open Lean.Grind

variable {K : Type} [Field K]
attribute [local instance] Ring.intCast

def row (p : List Int) (x : K) : K :=
  match p with
  | [] => 0
  | c :: t => (c : K) + x * row t x

def poly (p : List (List Int)) (x y : K) : K :=
  match p with
  | [] => 0
  | c :: t => row c y + x * poly t x y

def lowerRow : List Int → Int
  | [] => 0
  | c :: t => c + min 0 (lowerRow t)

def lower : List (List Int) → Int
  | [] => 0
  | c :: t => lowerRow c + min 0 (lower t)

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

private theorem boundedMul {x y : K} {k : Int} (h : (k : K) ≤ y)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : ((min 0 k : Int) : K) ≤ x*y := by
  have hxy := OrderedRing.mul_le_mul_of_nonneg_left h hx
  by_cases h0 : 0 ≤ k
  · have := OrderedRing.nonneg_intCast_of_nonneg (R := K) k h0
    rw [Int.min_eq_left h0, Ring.intCast_zero]
    exact OrderedRing.mul_nonneg hx (by grind)
  · have hk : k ≤ 0 := by omega
    rw [Int.min_eq_right hk]
    have := OrderedRing.mul_le_mul_of_nonpos_right hx'
      (OrderedRing.nonpos_intCast_of_nonpos (R := K) k hk)
    grind

private theorem rowBound (p : List Int) (x : K) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ((lowerRow p : Int) : K) ≤ row p x := by
  induction p with
  | nil => simp only [lowerRow, row, Ring.intCast_zero]; grind
  | cons c t ih =>
    have := boundedMul ih h0 h1
    simp only [lowerRow, row, Ring.intCast_add]; grind

theorem positive (p : List (List Int)) (x y : K)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hc : 0 < lower p) :
    0 < poly p x y := by
  have bound (q : List (List Int)) : ((lower q : Int) : K) ≤ poly q x y := by
    induction q with
    | nil => simp only [lower, poly, Ring.intCast_zero]; grind
    | cons c t ih =>
      have h := boundedMul ih hx hx'
      have hr := rowBound c y hy hy'
      simp only [lower, poly, Ring.intCast_add]; grind
  exact Preorder.lt_of_lt_of_le (OrderedRing.pos_intCast_of_pos _ hc) (bound p)

end Erdos1033.Box
