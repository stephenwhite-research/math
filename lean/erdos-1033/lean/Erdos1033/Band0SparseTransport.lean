import Leaf4EmittedToNativeFeasible
import Erdos1033.Band0SparseLow

/-! Physical transport for the reduced Band 0 models. Deleted inequalities are never
assumed. All unmarked rows are proved by the original helper-row theorem. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
noncomputable section
namespace Erdos1033.Band0SparseTransport
open Lean.Grind Leaf4RawBills MarkedToLP MarkedBranch MainStripBandAssembler
open AllNineBandsUnifiedStripRefutation Leaf4OctTreeKernel
open Leaf4Bands1To8 (middle role)
open Leaf4Band0Emitted (assignment active occurrence gridLift row PhysicalBox rootBox_of_physical)
attribute [local instance] Ring.intCast Semiring.natCast

def idx (r : Fin 3) : BranchIdx := ⟨r.val,by omega⟩
def prefixCount (r : Fin 3) : Nat := match r with | 0 => 52 | 1 => 64 | 2 => 58
def late : HalfIdx → Fin 3 → List Nat
  | .low, 0 | .high, 0 => []
  | .low, 1 => [69]
  | .high, 1 => [64]
  | .low, 2 => [62,63]
  | .high, 2 => [58,67,70]

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def Needed (p : State F) (v : Inputs F) (h : HalfIdx) (r : Fin 3) : Prop :=
  let es := emitted p .b0 (middle h) (role (idx r)) v
  (∀ t∈es.take (prefixCount r), 0≤t.2) ∧
    ∀ k∈late h r, ∀ t, es[k]?=some t → 0≤t.2

theorem physicalRow (p : State F) (v : Inputs F) (h : HalfIdx) (r : Fin 3)
    {j : Nat} {s : Row} (hit : row h (idx r) j=some s)
    (needed : Needed p v h r)
    (retained : active h (idx r) j=true →
      occurrence h (idx r) j<prefixCount r ∨ occurrence h (idx r) j∈late h r) :
    RowSatisfied (gridLift h (idx r) (assignment p v h (idx r))) s := by
  cases on : active h (idx r) j with
  | false => exact Leaf4Band0Emitted.Wire.everyHelper h (idx r) (Leaf4Bands1To8.assignment p v h (idx r)) hit on
  | true =>
    obtain ⟨t,mem,eq⟩ := Leaf4Band0Emitted.agreement p v h (idx r) j s hit on
    have nn : 0≤t.2 := by
      rcases retained on with small|last
      · apply needed.1 t
        apply List.mem_of_getElem? (i := occurrence h (idx r) j)
        rw [List.getElem?_take,ite_eq_left small]; exact mem
      · exact needed.2 _ last t mem
    unfold RowSatisfied; grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dotPhysical (z : Nat → F) (ts : List (Nat × Int)) :
    Band0Low.Kernel.dotList (fun i => z i / 100000000) ts = dotList z ts / 100000000 := by
  induction ts with
  | nil => simp only [Band0Low.Kernel.dotList,dotList]; grind only
  | cons t ts ih => cases t; simp only [Band0Low.Kernel.dotList,dotList,ih]; grind only

private theorem lowLayout (r : Fin 3) : ∀ j : Fin 512, j.val ∉ Band0SparseLow.cuts r →
    active .low (idx r) j.val=true →
    occurrence .low (idx r) j.val<prefixCount r ∨ occurrence .low (idx r) j.val∈late .low r := by
  match r with | 0 | 1 | 2 => decide +kernel

open Band0Low.Kernel in
theorem lowExcluded (p : State F) (v : Inputs F) (r : Fin 3)
    (box : PhysicalBox p v .low (idx r)) (needed : Needed p v .low r) : False := by
  let m := Band0SparseLow.original r
  let u := assignment p v .low (idx r)
  let z := gridLift .low (idx r) u
  have root := rootBox_of_physical p v .low (idx r) box
  apply refutes_primitive_physical_from_env (Band0SparseLow.layout r) (Band0SparseLow.primitive r)
    (Band0SparseLow.envelope r) (refutes_of_verifySplitTree (Band0SparseLow.replay r)) (u := u)
  · intro j iv hit
    have orig : primitiveInterval (nativeRoot 0 .low (idx r)) j=some (iv.lo,iv.hi) := by
      have eq : primitiveInterval (nativeRoot 0 .low (idx r)) j=
          (OctTree.get (Band0SparseLow.root r) j).map (fun i => (i.lo,i.hi)) := by
        match r with | 0 | 1 | 2 => rfl
      rw [eq,hit]; rfl
    have bound := root j _ orig
    change (iv.lo : F)/Int.cast (100000000:Int)≤u j ∧ u j≤(iv.hi : F)/Int.cast (100000000:Int)
    rw [Ring.intCast_ofNat]
    change (iv.lo : F)≤100000000*u j ∧ 100000000*u j≤(iv.hi : F) at bound
    grind only
  · intro j s hit
    rw [Band0SparseLow.read_reduced] at hit
    split at hit
    · contradiction
    · rename_i keep
      have small : j<512 := by
        apply Classical.byContradiction; intro hn
        rw [Band0Low.Kernel.OctTree.get_of_ge _ (by omega)] at hit
        contradiction
      have old : row .low (idx r) j=some ⟨s.terms,s.rhs⟩ := by
        have eq : row .low (idx r) j=(OctTree.get (Band0SparseLow.original r).rows j).map
            (fun t => (⟨t.terms,t.rhs⟩ : Leaf4OctTreeKernel.Row)) := by
          match r with | 0 | 1 | 2 => rfl
        rw [eq,hit]; rfl
      have val := physicalRow p v .low r old needed (lowLayout r ⟨j,small⟩ keep)
      change Leaf4OctTreeKernel.dotList z s.terms ≤ Int.cast s.rhs at val
      have eq : liftPhysical (Band0SparseLow.reduced m r) u = fun j => z j / (100000000:F) := by
        funext k
        unfold liftPhysical
        rw [Band0SparseLow.lift_eq]
        change liftScaled m u k / (Int.cast (100000000 : Int))=z k/100000000
        rw [Ring.intCast_ofNat]
        congr 1
        change liftScaled (Band0SparseLow.original r) u k=gridLift .low (idx r) u k
        match r with | 0 | 1 | 2 => rfl
      change Band0Low.Kernel.dotList (liftPhysical (Band0SparseLow.reduced m r) u) s.terms ≤
        Int.cast s.rhs / Int.cast (100000000 : Int)
      rw [eq,Ring.intCast_ofNat,dotPhysical]; grind only

end Erdos1033.Band0SparseTransport
