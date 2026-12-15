import Erdos1033.Box

namespace Erdos1033.QHalf
open Lean.Grind
variable {K : Type} [Field K]

def den (b : K) := 6*(2-b)
def ss (b u : K) := b-1-den b*u
def ee (b u : K) := (b-1)*den b-(9-4*b)*ss b u
def gg (b u : K) := (b-1)*den b-2*(3-b)*ss b u
def mc (b u : K) := (6-b)*ss b u-den b/2
def zz (b u : K) := den b/2-3*ss b u
def ln (b u : K) := den b*(3/2-b)*ss b u
def gap (b u : K) := ss b u-ee b u
def fc (b u : K) := ss b u*((2-b)*ss b u)-
  ee b u*((3-b)*ss b u+ee b u-mc b u)
def zd (b u : K) := den b/4-b*ss b u
def v1 (b u : K) := zz b u-2*zd b u-gg b u/2
def v0 (b u : K) := gg b u*zd b u-ln b u

/-- Numerators for feasibility of the two x-endpoints, strict separation at
    the lower endpoint, and the convex quadratic at the upper endpoint. -/
def hh (b u : K) := zz b u*fc b u-gap b u*ln b u
def jj (b u : K) := 2*ln b u-gg b u*zz b u
def pp (b u : K) := fc b u^2+gap b u*v1 b u*fc b u+gap b u^2*v0 b u

end Erdos1033.QHalf
