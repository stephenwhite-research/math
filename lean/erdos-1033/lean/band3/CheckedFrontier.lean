import band3.SourceInventory
import band3.H_noncheapProof00
import band3.H_noforkcheapProof01
import band3.H_smallHProof00
import band3.H_emptyProof08
import band3.H_onceProof00
import band3.L_noncheapProof00
import band3.L_noforkcheapProof00
import band3.L_smallHProof00

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band3Replay

namespace Verified
inductive Branch where | H_noncheap | H_noforkcheap | H_smallH | H_empty | H_once | L_noncheap | L_noforkcheap | L_smallH
def selection : Branch → Bool × Role
  | .H_noncheap => (true,.noncheap)
  | .H_noforkcheap => (true,.noforkcheap)
  | .H_smallH => (true,.smallH)
  | .H_empty => (true,.empty)
  | .H_once => (true,.once)
  | .L_noncheap => (false,.noncheap)
  | .L_noforkcheap => (false,.noforkcheap)
  | .L_smallH => (false,.smallH)
def model (b : Branch) : Model := branch (selection b).1 (selection b).2
theorem physicalData (b : Branch) : ∃ e, envelopeOK (model b) (model b).root e = true ∧ layout (model b) e = true := by
  cases b
  · exact H_noncheap.physicalData
  · exact H_noforkcheap.physicalData
  · exact H_smallH.physicalData
  · exact H_empty.physicalData
  · exact H_once.physicalData
  · exact L_noncheap.physicalData
  · exact L_noforkcheap.physicalData
  · exact L_smallH.physicalData
theorem exclusions (b : Branch) : ∃ s, Quad.Cover (model b) s (model b).root := by
  cases b
  · exact ⟨_, H_noncheap.checked⟩
  · exact ⟨_, H_noforkcheap.checked⟩
  · exact ⟨_, H_smallH.checked⟩
  · exact ⟨_, H_empty.checked⟩
  · exact ⟨_, H_once.checked⟩
  · exact ⟨_, L_noncheap.checked⟩
  · exact ⟨_, L_noforkcheap.checked⟩
  · exact ⟨_, L_smallH.checked⟩
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- This theorem quantifies only over the explicitly enumerated checked branches. -/
theorem closedBand (b : Branch) (u : Nat → F) (lo : 6/1000 ≤ u 6) (hi : u 6 ≤ 10/1000)
    (other : ∀ j, j ≠ 6 → ∀ i, (model b).root.read j = some i → Within (100000000*u j) i)
    (bills : C.Feasible S (model b).rows.at? (lift (model b) (fun j => 100000000*u j))) : False := by
  have root : C.InBox (model b).root.read (fun j => 100000000*u j) := by
    intro j i h
    by_cases hj : j = 6
    · subst j
      change (branch (selection b).1 (selection b).2).root.read 6 = some i at h
      rw [sourceMassInterval] at h; cases h
      change Int.cast (600000:Int) ≤ 100000000*u 6 ∧ 100000000*u 6 ≤ Int.cast (1000000:Int)
      constructor <;> grind only
    · exact other j hj i h
  obtain ⟨_,he,hl⟩ := physicalData b
  obtain ⟨op,hb⟩ := lift_sound he hl root
  obtain ⟨_,hc⟩ := exclusions b
  exact hc.excludes ⟨op,bills⟩ hb
end Verified
end Erdos1033.Band3Replay
