import band0_low.Noncheap
import band0_low.Noforkcheap
import band0_low.SmallH

/-! The three low nonfork split trees still close after deleting every unneeded
late physical inequality. The trees, boxes, factors and numeric weights are unchanged. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace Erdos1033.Band0SparseLow
open Band0Low Band0Low.Kernel Lean.Grind

def remove {α : Type} (t : OctTree α) (is : List Nat) : OctTree α :=
  is.foldr (fun i a => OctTree.modify a i (fun _ => none)) t

theorem read_remove {α : Type} (t : OctTree α) (is : List Nat)
    (small : ∀ i∈is, i<512) (j : Nat) :
    OctTree.get (remove t is) j = if j∈is then none else OctTree.get t j := by
  induction is with
  | nil => simp [remove]
  | cons i is ih =>
    change OctTree.get (OctTree.modify (remove t is) i (fun _ => none)) j=_
    rw [OctTree.get_modify _ _ (small i (by simp)),ih (fun a h => small a (by simp [h]))]
    by_cases q : j=i <;> simp [q]

def cuts : Fin 3 → List Nat
  | 0 => [138,139,140,141,144,147,148,153]
  | 1 => [180,181,182,183,186,200,201,202,203,204,209,212]
  | 2 => [168,169,170,171,186,187,188,189,190,195,198]

def reduced (m : Model) (r : Fin 3) : Model := {m with rows := remove m.rows (cuts r)}

theorem read_reduced (m : Model) (r : Fin 3) (j : Nat) :
    OctTree.get (reduced m r).rows j = if j∈cuts r then none else OctTree.get m.rows j :=
  read_remove _ _ (by match r with | 0 | 1 | 2 => decide +kernel) _

def original : Fin 3 → Model
  | 0 => Noncheap.model | 1 => Noforkcheap.model | 2 => SmallH.model
def root : Fin 3 → Box
  | 0 => Noncheap.rootBox | 1 => Noforkcheap.rootBox | 2 => SmallH.rootBox
def start : Fin 3 → Box
  | 0 => Noncheap.startBox | 1 => Noforkcheap.startBox | 2 => SmallH.startBox
def cols : Fin 3 → Nat
  | 0 => Noncheap.nCols | 1 => Noforkcheap.nCols | 2 => SmallH.nCols
noncomputable def tree : Fin 3 → SplitTree
  | 0 => Noncheap.tree | 1 => Noforkcheap.tree | 2 => SmallH.tree

theorem layout (r : Fin 3) : layoutOK (reduced (original r) r) (cols r)=true := by
  match r with | 0 | 1 | 2 => decide +kernel
theorem primitive (r : Fin 3) : rootPrimOnly (reduced (original r) r) (root r)=true := by
  match r with | 0 | 1 | 2 => decide +kernel
theorem envelope (r : Fin 3) : rootEnvRun (reduced (original r) r) (root r) (cols r)=some (start r) := by
  match r with | 0 | 1 | 2 => decide +kernel
theorem replay (r : Fin 3) : verifySplitTree (reduced (original r) r) (start r) (tree r)=true := by
  match r with | 0 | 1 | 2 => decide +kernel

private theorem dot_congr {F : Type} [Field F] {k : Nat}
    (f g : (i : Nat) → i<k → F) (e : ∀ i h, f i h=g i h) (ts : List (Nat × Int)) :
    dotListBelow k f ts=dotListBelow k g ts := by
  have : f=g := by funext i h; exact e i h
  rw [this]

theorem lift_eq {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] (m : Model) (r : Fin 3) (u : Nat → F) (k : Nat) :
    liftScaled (reduced m r) u k=liftScaled m u k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    unfold liftScaled
    simp only [reduced] at ih ⊢
    cases h : OctTree.get m.ops k with
    | none => rfl
    | some op =>
      cases op with
      | prim => rfl
      | lin c d ts =>
        dsimp only
        rw [dot_congr _ _ (fun i hi => ih i hi) ts]
      | mul i j | div i j =>
        dsimp only; split <;> rename_i hh
        · rw [ih i hh.1,ih j hh.2]
        · rfl
      | pos i =>
        dsimp only; split <;> rename_i hh
        · exact congrArg (fun x : F => @ite F (0≤x) (Classical.propDecidable _) x 0) (ih i hh)
        · rfl

end Erdos1033.Band0SparseLow
