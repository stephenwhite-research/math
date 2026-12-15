import band1_low.Primitive
import band1_low.L_noncheapPart00
import band1_low.L_noforkcheapPart00
import band1_low.L_smallHPart00
import band1_low.L_emptyPart03
import band1_low.L_oncePart01
import band1_low.L_centerPart02

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1Low

inductive Role where | noncheap | noforkcheap | smallH | empty | once | center
def branch : Role → Model
  | .noncheap => L_noncheap.model
  | .noforkcheap => L_noforkcheap.model
  | .smallH => L_smallH.model
  | .empty => L_empty.model
  | .once => L_once.model
  | .center => L_center.model
def tree : Role → Shape
  | .noncheap => L_noncheap.sourceTree
  | .noforkcheap => L_noforkcheap.sourceTree
  | .smallH => L_smallH.sourceTree
  | .empty => L_empty.sourceTree
  | .once => L_once.sourceTree
  | .center => L_center.sourceTree
theorem everyTree (r : Role) : Cover (branch r) (tree r) (branch r).root := by
  cases r
  · exact L_noncheap.checked
  · exact L_noforkcheap.checked
  · exact L_smallH.checked
  · exact L_empty.checked
  · exact L_once.checked
  · exact L_center.checked
theorem physicalData (r : Role) : ∃ e, envelopeOK (branch r) (branch r).root e = true ∧ layout (branch r) e = true := by
  cases r
  · exact L_noncheap.physicalData
  · exact L_noforkcheap.physicalData
  · exact L_smallH.physicalData
  · exact L_empty.physicalData
  · exact L_once.physicalData
  · exact L_center.physicalData
theorem ratioBill (r : Role) : ∃ j, (branch r).rows.at? j = some ⟨[(6,-100000000),(1,1000000)],0⟩ := by
  cases r
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
  · exact ⟨20,rfl⟩
theorem lowOrderBill (r : Role) : ∃ j, (branch r).rows.at? j = some ⟨[(0,100000000),(3,300000000),(4,-300000000)],0⟩ := by
  cases r
  · exact ⟨95,rfl⟩
  · exact ⟨95,rfl⟩
  · exact ⟨95,rfl⟩
  · exact ⟨95,rfl⟩
  · exact ⟨95,rfl⟩
  · exact ⟨95,rfl⟩
def roles : List Role := [.noncheap,.noforkcheap,.smallH,.empty,.once,.center]
theorem inventory : (roles.length,(roles.map fun r => (tree r).count.1).sum,(roles.map fun r => (tree r).count.2).sum) = (6,3742,1874) := by decide +kernel
theorem massInterval (r : Role) : (branch r).root.read 6 = some (23000,300000) := by
  cases r <;> decide +kernel
theorem supportInterval (r : Role) : (branch r).root.read 1 = some (2300000,16666670) := by
  cases r <;> decide +kernel
section
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
theorem primitiveExcluded (r : Role) (u : Nat → F) (box : C.InBox (branch r).root.read u)
    (bills : C.Feasible S (branch r).rows.at? (lift (branch r) u)) : False := by
  exact primitive_of_tree (everyTree r) (physicalData r) u box bills
/-- Physical units. The role selects the original low-order static bills; derived
coordinates are evaluated, not bounded or supplied by the caller. -/
def Band1LowFeasible (r : Role) (u : Nat → F) : Prop :=
  23/100000 ≤ u 6 ∧ u 6 ≤ 3/1000 ∧ u 1 / 100 ≤ u 6 ∧
  (∀ j, j ≠ 6 → ∀ i, (branch r).root.read j = some i → Within (100000000*u j) i) ∧
  C.Feasible S (branch r).rows.at? (lift (branch r) (fun j => 100000000*u j))
theorem band1_low_no_feasible_leaf4 (r : Role) (u : Nat → F) (h : Band1LowFeasible r u) : False := by
  obtain ⟨lo,hi,_,other,bills⟩ := h
  apply primitiveExcluded r (fun j => 100000000*u j) ?_ bills
  intro j i hj; by_cases eq : j = 6
  · subst j; rw [massInterval] at hj; cases hj
    change Int.cast (23000:Int) ≤ 100000000*u 6 ∧ 100000000*u 6 ≤ Int.cast (300000:Int)
    constructor <;> grind only
  · exact other j eq i hj
theorem noPhysicalPoint : ¬∃ (r : Role) (u : Nat → F), Band1LowFeasible r u := by
  rintro ⟨r,u,h⟩; exact band1_low_no_feasible_leaf4 r u h
theorem ratioForm {s w r : F} (hs : 0 < s) (hr : w = s*r) :
    (1/100 ≤ r) ↔ (s/100 ≤ w) := by
  rw [hr]; constructor
  · intro h; have h' := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hs)
    grind only
  · intro h; apply Classical.byContradiction; intro hn
    have lt : r < 1/100 := by grind only
    have h' := OrderedRing.mul_lt_mul_of_pos_left lt hs
    grind only
/-- On the full primitive support interval the common r = 1/100 endpoint
lies in both Band 0's mass enclosure and Band 1's mass interval. -/
theorem ratioSeam (s : F) (lo : 23/1000 ≤ s) (hi : s ≤ 1666667/10000000) :
    (13/100000 ≤ s/100 ∧ s/100 ≤ 167/100000) ∧ (23/100000 ≤ s/100 ∧ s/100 ≤ 3/1000) := by
  constructor <;> constructor <;> grind only
theorem massSeam : (23/100000 : F) ≤ 3/1000 ∧ (3/1000 : F) ≤ 6/1000 := by
  constructor <;> grind only
end
end Erdos1033.Band1Low
