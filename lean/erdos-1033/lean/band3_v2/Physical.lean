import band3_v2.Core
import band3.SourceInventory

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band3Replay

private theorem physical (o : Bool) (r : Role) :
    ∃ e, envelopeOK (branch o r) (branch o r).root e = true ∧ layout (branch o r) e = true := by
  cases o <;> cases r
  · exact L_noncheap.physicalData
  · exact L_noforkcheap.physicalData
  · exact L_smallH.physicalData
  · exact L_empty.physicalData
  · exact L_once.physicalData
  · exact L_center.physicalData
  · exact H_noncheap.physicalData
  · exact H_noforkcheap.physicalData
  · exact H_smallH.physicalData
  · exact H_empty.physicalData
  · exact H_once.physicalData
  · exact H_center.physicalData

theorem band3OriginalIntervals (o : Bool) (r : Role) :
    (branch o r).root.read 2 = some (50000000,94000000) ∧
    (branch o r).root.read 6 = some (600000,1000000) := by
  refine ⟨?_,sourceMassInterval o r⟩
  cases o <;> cases r <;> decide +kernel

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Physical coordinates. Only the original primitive intervals and static inequalities
are inputs. The lift computes the derived columns; no solver bound appears here. -/
def Band3Feasible (o : Bool) (r : Role) (u : Nat → F) : Prop :=
  6/1000 ≤ u 6 ∧ u 6 ≤ 10/1000 ∧
  (∀ j, j ≠ 6 → ∀ i, (branch o r).root.read j = some i → Within (100000000*u j) i) ∧
  C.Feasible S (branch o r).rows.at? (lift (branch o r) (fun j => 100000000*u j))

theorem Band3Feasible.excludedByRoot (o : Bool) (r : Role) (u : Nat → F)
    (rootExcluded : OctV2.Excludes (branch o r) (branch o r).root)
    (h : Band3Feasible o r u) : False := by
  obtain ⟨lo,hi,other,bills⟩ := h
  have root : C.InBox (branch o r).root.read (fun j => 100000000*u j) := by
    intro j i hj
    by_cases hj6 : j = 6
    · subst j
      rw [sourceMassInterval] at hj; cases hj
      change Int.cast (600000 : Int) ≤ 100000000*u 6 ∧ 100000000*u 6 ≤ Int.cast (1000000 : Int)
      constructor <;> grind only
    · exact other j hj6 i hj
  obtain ⟨e,he,hl⟩ := physical o r
  obtain ⟨ops,hb⟩ := lift_sound he hl root
  exact rootExcluded _ ⟨ops,bills⟩ hb

omit [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- The two neighboring numerical bands share Band 3's endpoints. This is not
a statement that the neighboring bands have themselves been proved empty. -/
theorem band3_closed_seams (w : F) (lo : 3/1000 ≤ w) (hi : w ≤ 18/1000) :
    (3/1000 ≤ w ∧ w ≤ 6/1000) ∨ (6/1000 ≤ w ∧ w ≤ 10/1000) ∨
    (10/1000 ≤ w ∧ w ≤ 18/1000) := by
  rcases Std.le_total (a := w) (b := 6/1000) with l|l
  · exact Or.inl ⟨lo,l⟩
  · rcases Std.le_total (a := w) (b := 10/1000) with r|r
    · exact Or.inr (Or.inl ⟨l,r⟩)
    · exact Or.inr (Or.inr ⟨r,hi⟩)

end Erdos1033.Band3Replay
