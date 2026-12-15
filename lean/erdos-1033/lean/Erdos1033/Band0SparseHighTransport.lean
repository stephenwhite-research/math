import Erdos1033.Band0SparseTransport
import Erdos1033.Band0SparseHighNoncheap
import Erdos1033.Band0SparseHighNoforkcheap
import Erdos1033.Band0SparseHighSmallH

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
noncomputable section
namespace Erdos1033.Band0SparseTransport
open Lean.Grind Leaf4RawBills MarkedToLP MarkedBranch MainStripBandAssembler
open AllNineBandsUnifiedStripRefutation Leaf4OctTreeKernel Band0High
open Leaf4Band0Emitted (assignment active occurrence gridLift row PhysicalBox rootBox_of_physical)
attribute [local instance] Ring.intCast Semiring.natCast

private def highRole : Fin 3 → Band0High.Role
  | 0 => .noncheap | 1 => .noforkcheap | 2 => .smallH
private def sparse : Fin 3 → Band0High.Model
  | 0 => Band0SparseHighNoncheap.model | 1 => Band0SparseHighNoforkcheap.model
  | 2 => Band0SparseHighSmallH.model
private def highCuts : Fin 3 → List Nat
  | 0 => Band0SparseHighNoncheap.cuts | 1 => Band0SparseHighNoforkcheap.cuts
  | 2 => Band0SparseHighSmallH.cuts
private theorem highRead (r : Fin 3) : ∀ j : Fin 512, (sparse r).rows.at? j.val =
    if j.val∈highCuts r then some ⟨[],0⟩ else (branch (highRole r)).rows.at? j.val := by
  match r with
  | 0 => exact Band0SparseHighNoncheap.reads
  | 1 => exact Band0SparseHighNoforkcheap.reads
  | 2 => exact Band0SparseHighSmallH.reads
private theorem highLayout (r : Fin 3) : ∀ j : Fin 512, j.val ∉ highCuts r →
    active .high (idx r) j.val=true →
    occurrence .high (idx r) j.val<prefixCount r ∨ occurrence .high (idx r) j.val∈late .high r := by
  match r with | 0 | 1 | 2 => decide +kernel
private theorem cover (r : Fin 3) : ∃ t, Cover (sparse r) t (sparse r).root := by
  match r with
  | 0 => exact ⟨Band0SparseHighNoncheap.t0,Band0SparseHighNoncheap.checked⟩
  | 1 => exact ⟨Band0SparseHighNoforkcheap.t0,Band0SparseHighNoforkcheap.checked⟩
  | 2 => exact ⟨Band0SparseHighSmallH.t0,Band0SparseHighSmallH.checked⟩

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dotHigh (z : Nat → F) (ts : List (Nat × Int)) :
    dotList z ts=Band0High.C.dot z ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t; simp only [dotList,Band0High.C.dot,ih]

theorem highExcluded (p : State F) (v : Inputs F) (r : Fin 3)
    (box : PhysicalBox p v .high (idx r)) (needed : Needed p v .high r) : False := by
  let m := branch (highRole r)
  let u := assignment p v .high (idx r)
  let z := lift m (fun j => 100000000*u j)
  have root := rootBox_of_physical p v .high (idx r) box
  have box' : C.InBox m.root.read (fun j => 100000000*u j) := by
    intro j i hit
    apply root
    have eq : primitiveInterval (nativeRoot 0 .high (idx r)) j=m.root.read j := by
      change _=(branch (highRole r)).root.read j
      match r with | 0 | 1 | 2 => rfl
    rwa [eq]
  obtain ⟨_,he,hl⟩ := allPhysicalData (highRole r)
  obtain ⟨ops,bounds⟩ := lift_sound he hl box'
  obtain ⟨t,cov⟩ := cover r
  have sameOps : (sparse r).ops=m.ops := by dsimp only [m]; match r with | 0 | 1 | 2 => rfl
  have sameRoot : (sparse r).root=m.root := by dsimp only [m]; match r with | 0 | 1 | 2 => rfl
  apply cov.excludes (z := z) _ (by rw [sameRoot]; exact bounds)
  refine ⟨by rw [sameOps]; exact ops,?_⟩
  intro j s hit
  have lim : (sparse r).rows.cap≤512 := by match r with | 0 | 1 | 2 => decide +kernel
  have lt := Nat.lt_of_lt_of_le (Table.index_lt _ hit) lim
  rw [highRead r ⟨j,lt⟩] at hit
  split at hit
  · cases hit
    change (0:F)≤Int.cast (0:Int)
    rw [Ring.intCast_zero]; exact Std.le_refl _
  · rename_i keep
    have old : row .high (idx r) j=some ⟨s.terms,s.rhs*100000000⟩ := by
      have eq : row .high (idx r) j=((branch (highRole r)).rows.at? j).map
          (fun v => (⟨v.terms,v.rhs*100000000⟩ : Leaf4OctTreeKernel.Row)) := by
        match r with | 0 | 1 | 2 => rfl
      rw [eq,hit]; rfl
    have a := physicalRow p v .high r old needed (highLayout r ⟨j,lt⟩ keep)
    have eq : gridLift .high (idx r) u=z := by dsimp only [z,m]; match r with | 0 | 1 | 2 => rfl
    change dotList (gridLift .high (idx r) u) s.terms ≤ Int.cast (s.rhs*100000000) at a
    rwa [eq,dotHigh] at a

end Erdos1033.Band0SparseTransport
