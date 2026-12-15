import band0_high.FirstFour
import band0_high_v2.Replays

/-! Band 0, high order. All six covers start at their original root; no
intermediate box, quadratic row, or value of a derived variable is assumed. -/

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band0High

section Ring
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem fullRootExcluded (r : Role) (z : Nat → R) (a : Algebra (branch r) z)
    (box : C.InBox (branch r).root.read z) : False :=
  (allSourcesCovered r).excludes a box

end Ring

section Physical
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

theorem primitiveBandExcluded (r : Role) (u : Nat → F)
    (box : C.InBox (branch r).root.read u)
    (bills : C.Feasible S (branch r).rows.at? (lift (branch r) u)) : False := by
  obtain ⟨_,he,hl⟩ := allPhysicalData r
  obtain ⟨ops,hb⟩ := lift_sound he hl box
  exact fullRootExcluded r (lift (branch r) u) ⟨ops,bills⟩ hb

def Band0HighFeasible (r : Role) (u : Nat → F) : Prop :=
  PrimitiveFeasible (branch r) u

/-- In physical units `u 1 = s` and `u 6 = w`. Both endpoints of each
mass and ratio inequality are included. -/
theorem band0_high_no_feasible_leaf4 (r : Role) (u : Nat → F)
    (h : Band0HighFeasible r u) : False := by
  cases r with
  | noncheap => exact FirstFour.noncheap_excluded u h
  | noforkcheap => exact FirstFour.noforkcheap_excluded u h
  | smallH => exact FirstFour.smallH_excluded u h
  | empty => exact FirstFour.empty_excluded u h
  | once =>
    exact physicalModelExcluded (allSourcesCovered .once) (allPhysicalData .once)
      (massInterval .once) u h
  | center =>
    exact physicalModelExcluded (allSourcesCovered .center) (allPhysicalData .center)
      (massInterval .center) u h

theorem band0_high_no_witness : ¬ ∃ (r : Role) (u : Nat → F), Band0HighFeasible r u := by
  rintro ⟨r,u,h⟩
  exact band0_high_no_feasible_leaf4 r u h

end Physical
end Erdos1033.Band0High
