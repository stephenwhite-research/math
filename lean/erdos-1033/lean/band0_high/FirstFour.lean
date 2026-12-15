import band0_high.Physical
import band0_high.H_noncheapPart00
import band0_high.H_noforkcheapPart00
import band0_high.H_smallHPart00
import band0_high.H_emptyPart00

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band0High

namespace FirstFour
theorem noncheap_excluded {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] (u : Nat → F) (h : PrimitiveFeasible H_noncheap.model u) : False := by
  exact physicalModelExcluded (link H_noncheap.checked (by decide +kernel : agrees H_noncheap.sourceTree H_noncheap.t0 = true))
    H_noncheap.physicalData (by decide +kernel) u h
theorem noforkcheap_excluded {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] (u : Nat → F) (h : PrimitiveFeasible H_noforkcheap.model u) : False := by
  exact physicalModelExcluded (link H_noforkcheap.checked (by decide +kernel : agrees H_noforkcheap.sourceTree H_noforkcheap.t0 = true))
    H_noforkcheap.physicalData (by decide +kernel) u h
theorem smallH_excluded {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] (u : Nat → F) (h : PrimitiveFeasible H_smallH.model u) : False := by
  exact physicalModelExcluded (link H_smallH.checked (by decide +kernel : agrees H_smallH.sourceTree H_smallH.t0 = true))
    H_smallH.physicalData (by decide +kernel) u h
theorem empty_excluded {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] (u : Nat → F) (h : PrimitiveFeasible H_empty.model u) : False := by
  exact physicalModelExcluded (link H_empty.checked (by decide +kernel : agrees H_empty.sourceTree H_empty.t0 = true))
    H_empty.physicalData (by decide +kernel) u h
end FirstFour
end Erdos1033.Band0High
