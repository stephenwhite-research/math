import band0_high.Quadratic

/-! A structurally recursive evaluation of precisely the `List.mergeSort` in
`Quad.reject`. No change to the jobs, their order on ties, or the interval test. -/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.Band0High.Quad.KernelSort

private def mergeFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if le x y then x :: mergeFuel le n xs (y::ys)
    else y :: mergeFuel le n (x::xs) ys

private theorem mergeFuel_eq {α : Type} (le : α → α → Bool) (n : Nat) (xs ys : List α)
    (h : xs.length + ys.length ≤ n) : mergeFuel le n xs ys = xs.merge ys le := by
  induction n generalizing xs ys with
  | zero =>
    have hx : xs.length = 0 := by omega
    have hy : ys.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp hx
    obtain rfl := List.length_eq_zero_iff.mp hy
    rw [List.merge.eq_1]; rfl
  | succ n ih =>
    cases xs with
    | nil => rw [List.merge.eq_1]; rfl
    | cons x xs =>
      cases ys with
      | nil => rw [List.merge.eq_2 _ _ (by simp)]; rfl
      | cons y ys =>
        rw [mergeFuel, List.merge.eq_3]
        simp only [List.length_cons] at h
        split <;> congr 1 <;> apply ih <;> simp only [List.length_cons] <;> omega

private def sortFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, a::b::xs =>
    let ps := List.MergeSort.Internal.splitInTwo ⟨a::b::xs, rfl⟩
    mergeFuel le (xs.length+2) (sortFuel le n ps.1.val) (sortFuel le n ps.2.val)

private theorem sortFuel_eq {α : Type} (le : α → α → Bool) (n : Nat) (xs : List α)
    (h : xs.length ≤ n) : sortFuel le n xs = xs.mergeSort le := by
  induction n generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    rw [List.mergeSort.eq_1]; rfl
  | succ n ih =>
    cases xs with
    | nil => rw [List.mergeSort.eq_1]; rfl
    | cons a xs =>
      cases xs with
      | nil => rw [List.mergeSort.eq_2]; rfl
      | cons b xs =>
        let ps := List.MergeSort.Internal.splitInTwo ⟨a::b::xs, rfl⟩
        have h₁ := ps.1.property
        have h₂ := ps.2.property
        simp only [List.length_cons] at h h₁ h₂
        rw [List.mergeSort.eq_3]
        change mergeFuel le (xs.length+2) (sortFuel le n ps.1.val) (sortFuel le n ps.2.val) =
          (ps.1.val.mergeSort le).merge (ps.2.val.mergeSort le) le
        rw [ih _ (by omega), ih _ (by omega), mergeFuel_eq]
        have ha := (List.mergeSort_perm ps.1.val le).length_eq
        have hb := (List.mergeSort_perm ps.2.val le).length_eq
        omega

def cmp (a b : Key × Int) : Bool := 512*a.1.1 + a.1.2 ≤ 512*b.1.1 + b.1.2

def sort (p : Poly) : Poly := sortFuel cmp p.length p

theorem sort_eq (p : Poly) : sort p = p.mergeSort cmp :=
  sortFuel_eq _ _ _ (Nat.le_refl _)

/-- Rewrite only the sort inside the original check, then check the exact
integer residual using kernel reduction. -/
macro "band0_quad_decide" : tactic => `(tactic|
  (unfold reject
   conv =>
     lhs
     pattern Option.bind _ _
     arg 2
     ext p
     arg 4
     change (scaled (-1) p).mergeSort cmp
     rw [← sort_eq]
   decide +kernel))

end Erdos1033.Band0High.Quad.KernelSort
