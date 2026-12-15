import band0_high.H_noncheapModel
import band0_high.H_noforkcheapModel
import band0_high.H_smallHModel
import band0_high.H_emptyModel
import band0_high.H_onceModel
import band0_high.H_centerModel

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band0High
inductive Role where | noncheap | noforkcheap | smallH | empty | once | center
def branch : Role → Model
  | .noncheap => H_noncheap.model
  | .noforkcheap => H_noforkcheap.model
  | .smallH => H_smallH.model
  | .empty => H_empty.model
  | .once => H_once.model
  | .center => H_center.model
def original : Role → Shape
  | .noncheap => H_noncheap.sourceTree
  | .noforkcheap => H_noforkcheap.sourceTree
  | .smallH => H_smallH.sourceTree
  | .empty => H_empty.sourceTree
  | .once => H_once.sourceTree
  | .center => H_center.sourceTree
theorem allPhysicalData (r : Role) : ∃ e, envelopeOK (branch r) (branch r).root e = true ∧ layout (branch r) e = true := by
  cases r
  · exact H_noncheap.physicalData
  · exact H_noforkcheap.physicalData
  · exact H_smallH.physicalData
  · exact H_empty.physicalData
  · exact H_once.physicalData
  · exact H_center.physicalData
theorem massInterval (r : Role) : (branch r).root.read 6 = some (13000,167000) := by cases r <;> rfl
theorem sizeInterval (r : Role) : (branch r).root.read 1 = some (2300000,16666670) := by cases r <;> rfl
def loRow : C.Row Nat := ⟨[(6,-100000000),(1,600000)],0⟩
def hiRow : C.Row Nat := ⟨[(1,-1000000),(6,100000000)],0⟩
def ratioIndices : Role → Nat × Nat
  | .noncheap => (20,21)
  | .noforkcheap => (20,21)
  | .smallH => (20,21)
  | .empty => (20,21)
  | .once => (20,21)
  | .center => (20,21)
theorem ratioRows (r : Role) : (branch r).rows.at? (ratioIndices r).1 = some loRow ∧
    (branch r).rows.at? (ratioIndices r).2 = some hiRow := by cases r <;> constructor <;> rfl
def roles : List Role := [.noncheap,.noforkcheap,.smallH,.empty,.once,.center]
def inventory (t : Role → Shape) := (roles.length,(roles.map (fun r => (t r).count.1)).sum,
    (roles.map (fun r => (t r).count.2)).sum)
theorem sourceInventory : inventory original = (6,3870,1938) := by decide +kernel

section Ring
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
theorem originalRatioRows (r : Role) (z : Nat → R)
    (bills : C.Feasible S (branch r).rows.at? z) :
    3*z 1 ≤ 500*z 6 ∧ 100*z 6 ≤ z 1 := by
  have hl := bills _ _ (ratioRows r).1
  have hu := bills _ _ (ratioRows r).2
  simp only [Leaf4Cert.Satisfies,loRow,hiRow,C.dot,Int.zero_mul,Ring.intCast_zero,
    Ring.intCast_neg] at hl hu
  constructor <;> grind only
end Ring
end Erdos1033.Band0High
