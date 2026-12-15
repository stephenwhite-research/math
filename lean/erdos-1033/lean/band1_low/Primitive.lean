import band1_low.L_noncheapPart00
import band1_low.L_noforkcheapPart00
import band1_low.L_smallHPart00

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1Low
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Convert a checked numerical tree to a contradiction on original primitive
inputs. Its hypotheses contain neither narrowed boxes nor constraints on derived inputs. -/
theorem primitive_of_tree {m : Model} {t : Shape} (tree : Cover m t m.root)
    (data : ∃ e, envelopeOK m m.root e = true ∧ layout m e = true) (u : Nat → F)
    (box : C.InBox m.root.read u) (bills : C.Feasible S m.rows.at? (lift m u)) : False := by
  obtain ⟨_,he,hl⟩ := data
  obtain ⟨ho,hb⟩ := lift_sound he hl box
  exact tree.excludes ⟨ho,bills⟩ hb

theorem noncheap_no_feasible_primitive (u : Nat → F) (box : C.InBox L_noncheap.model.root.read u)
    (bills : C.Feasible S L_noncheap.model.rows.at? (lift L_noncheap.model u)) : False :=
  primitive_of_tree L_noncheap.checked L_noncheap.physicalData u box bills

theorem noforkcheap_no_feasible_primitive (u : Nat → F) (box : C.InBox L_noforkcheap.model.root.read u)
    (bills : C.Feasible S L_noforkcheap.model.rows.at? (lift L_noforkcheap.model u)) : False :=
  primitive_of_tree L_noforkcheap.checked L_noforkcheap.physicalData u box bills

theorem smallH_no_feasible_primitive (u : Nat → F) (box : C.InBox L_smallH.model.root.read u)
    (bills : C.Feasible S L_smallH.model.rows.at? (lift L_smallH.model u)) : False :=
  primitive_of_tree L_smallH.checked L_smallH.physicalData u box bills

end Erdos1033.Band1Low
