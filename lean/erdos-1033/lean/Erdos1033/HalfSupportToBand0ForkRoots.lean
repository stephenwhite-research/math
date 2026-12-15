import Erdos1033.HalfSupportToBand0Complete
import Erdos1033.HalfSupportToMasterProfileGlue
import NonStripLeafRefutationsPart2

/-! Band zero: a scalar separation of the two non-once fork roles.  The integer
weights in each terminal box combine only inequalities proved on the same
finite face. The order and the comparison of the two projected slot masses
determine which of three covers is used. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
noncomputable section
namespace Erdos1033.HalfSupportToBand0ForkRoots

open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula MarkedBranch.Remaining
open MainStripBandAssembler AllNineBandsUnifiedStripRefutation
open SlotBounds.Check NonStrip.SlotField NonStripPart2.Boxes
attribute [local instance] Ring.intCast Semiring.natCast
local notation "R" => Real1033

private def raw (d s q G X P U : R) : State R := ⟨d,s,q,s*G,s*X,s*P,s*U⟩
private def coord (d s q G X P U : R) : Nat → R
  | 0 => d | 1 => s | 2 => q | 3 => G | 4 => X | 5 => P | 6 => U | _ => 0

private theorem cancelNN {x y : R} (hx : 0<x) (h : 0≤x*y) : 0≤y := by
  apply Std.not_lt.mp; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_left bad hx; grind only

private def wing (p : State R) := p.a*(p.s-p.α+p.w)-p.b*p.F

private def domain : Nat → SlotBounds.Check.I
  | 0 => ⟨361227,394000,10000000⟩
  | 1 => ⟨69,500,3000⟩
  | 2 => ⟨25,47,50⟩
  | 3 => ⟨7,111,100⟩
  | 4 => ⟨7,111,200⟩
  | 5 => ⟨7,100,100⟩
  | 6 => ⟨3,5,500⟩
  | _ => ⟨0,0,1⟩

private def billK (p : State R) : R := p.A*p.g-2*p.d*p.s

private def pK : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.c 1) (.c (-1)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validK (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billK (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) pK := by
  have eq : s*value (coord d s q G X P U) pK=
      1*billK (raw d s q G X P U) := by
    clear h hs
    dsimp only [pK,billK,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billlow (p : State R) : R := p.β-3*p.t

private def plow : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validlow (d s q G X P U : R) 
    (h : 0≤billlow (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) plow := by
  have eq : value (coord d s q G X P U) plow=
      1*billlow (raw d s q G X P U) := by
    clear h
    dsimp only [plow,billlow,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billwo (p : State R) : R := p.b*(p.m-p.c-p.b-p.e)-p.Q*p.e

private def pwo : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem validwo (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billwo (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) pwo := by
  have eq : s*value (coord d s q G X P U) pwo=
      2*billwo (raw d s q G X P U) := by
    clear h hs
    dsimp only [pwo,billwo,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billwt (p : State R) : R := p.b*(p.m-p.c-p.b-p.e)-p.Q*(p.α-p.Q)

private def pwt : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validwt (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billwt (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) pwt := by
  have eq : s*value (coord d s q G X P U) pwt=
      2*billwt (raw d s q G X P U) := by
    clear h hs
    dsimp only [pwt,billwt,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billfull (p : State R) : R := 2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w)

private def pfull : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c 2) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c (-2)) (.c (-8)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c 1) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validfull (d s q G X P U : R) 
    (h : 0≤billfull (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) pfull := by
  have eq : value (coord d s q G X P U) pfull=
      2*billfull (raw d s q G X P U) := by
    clear h
    dsimp only [pfull,billfull,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billnotonce (p : State R) : R := p.A*p.A*(p.D+p.m)-2*p.A*(p.c-p.N-K p)-2*p.T*p.a

private def pnotonce : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c (-1)) (.c (-6)) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.x (.c (-1)) (.c 6) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 1) (.c 0))) (.c 0)) (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 1) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem validnotonce (d s q G X P U : R) 
    (h : 0≤billnotonce (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) pnotonce := by
  have eq : value (coord d s q G X P U) pnotonce=
      1*billnotonce (raw d s q G X P U) := by
    clear h
    dsimp only [pnotonce,billnotonce,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billdeficit (p : State R) : R := p.V-p.T*(p.F*p.Q-wing p)

private def pdeficit : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 2) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 1) (.c (-8)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validdeficit (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billdeficit (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) pdeficit := by
  have eq : s*value (coord d s q G X P U) pdeficit=
      2*billdeficit (raw d s q G X P U) := by
    clear h hs
    dsimp only [pdeficit,billdeficit,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billtop (p : State R) : R := p.a-p.α

private def ptop : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0))
private theorem validtop (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billtop (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) ptop := by
  have eq : s*value (coord d s q G X P U) ptop=
      2*billtop (raw d s q G X P U) := by
    clear h hs
    dsimp only [ptop,billtop,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billmoment (p : State R) : R := p.M*p.Γ-p.A*(1/2-p.m)+p.s*(p.β-3*p.m)

private def pmoment : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0))) (.x (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validmoment (d s q G X P U : R) 
    (h : 0≤billmoment (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) pmoment := by
  have eq : value (coord d s q G X P U) pmoment=
      2*billmoment (raw d s q G X P U) := by
    clear h
    dsimp only [pmoment,billmoment,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billhigh (p : State R) : R := 3*p.t-p.β

private def phigh : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validhigh (d s q G X P U : R) 
    (h : 0≤billhigh (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) phigh := by
  have eq : value (coord d s q G X P U) phigh=
      1*billhigh (raw d s q G X P U) := by
    clear h
    dsimp only [phigh,billhigh,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billhighoc (p : State R) : R := p.b*(p.m-p.c-p.b)-p.s*p.e

private def phighoc : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
private theorem validhighoc (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billhighoc (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) phighoc := by
  have eq : s*value (coord d s q G X P U) phighoc=
      2*billhighoc (raw d s q G X P U) := by
    clear h hs
    dsimp only [phighoc,billhighoc,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billhstrong (p : State R) : R := p.b*(p.m-p.c-p.b-p.e)-p.Q*p.e-p.w*p.b

private def phstrong : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0))
private theorem validhstrong (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billhstrong (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) phstrong := by
  have eq : s*value (coord d s q G X P U) phstrong=
      2*billhstrong (raw d s q G X P U) := by
    clear h hs
    dsimp only [phstrong,billhstrong,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billhtight (p : State R) : R := p.b*(p.m-p.c-p.b-p.e)-(p.Q-p.w)*(p.α-p.Q)-p.w*(p.b+p.e)

private def phtight : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validhtight (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billhtight (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) phtight := by
  have eq : s*value (coord d s q G X P U) phtight=
      2*billhtight (raw d s q G X P U) := by
    clear h hs
    dsimp only [phtight,billhtight,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billdt (p : State R) : R := p.k

private def pdt : Poly 7 := (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validdt (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billdt (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) pdt := by
  have eq : s*value (coord d s q G X P U) pdt=
      1*billdt (raw d s q G X P U) := by
    clear h hs
    dsimp only [pdt,billdt,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billsmallQ (p : State R) : R := p.w-p.Q

private def psmallQ : Poly 7 := (.x (.x (.c (-1)) (.c 1) (.c 0)) (.c 2) (.c 0))
private theorem validsmallQ (d s q G X P U : R) (hs : 0<s) 
    (h : 0≤billsmallQ (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) psmallQ := by
  have eq : s*value (coord d s q G X P U) psmallQ=
      1*billsmallQ (raw d s q G X P U) := by
    clear h hs
    dsimp only [psmallQ,billsmallQ,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def lowRows : List (Poly 7) := [pK, plow, pwo, pwt, pfull, pnotonce, pdeficit, ptop, pmoment]
private def lowTree : NonStripPart2.Boxes.Proof :=
  (.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 4 ⟨7,111,200⟩ (.split 2 ⟨25,47,50⟩ (.stop [(0,2),(1,8),(4,200),(5,7),(6,1),(8,14)])
(.stop [(0,2),(1,1),(4,2)]))
(.split 2 ⟨25,47,50⟩ (.split 1 ⟨69,500,3000⟩ (.split 3 ⟨28,132,400⟩ (.stop [(4,1)])
(.stop [(2,1),(3,2),(4,100)]))
(.split 3 ⟨28,132,400⟩ (.split 4 ⟨118,222,400⟩ (.stop [(0,1),(4,10),(6,1)])
(.split 3 ⟨56,160,800⟩ (.stop [(0,1)])
(.split 4 ⟨340,444,800⟩ (.stop [(0,1),(4,20),(6,2)])
(.split 3 ⟨216,320,1600⟩ (.split 2 ⟨50,72,100⟩ (.split 4 ⟨784,888,1600⟩ (.stop [(0,1),(3,1),(4,20),(6,6)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,1),(3,3),(4,100),(7,1)])
(.stop [(0,1),(4,50),(6,8),(7,2)])))
(.stop [(0,1)]))
(.split 4 ⟨784,888,1600⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,1),(3,2),(4,100)])
(.stop [(0,2),(3,3),(4,500),(5,2)]))
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,7),(2,4),(3,73),(4,200)])
(.stop [(0,2),(2,1),(3,50),(4,32),(6,21),(7,1)])))))))
(.split 5 ⟨7,100,100⟩ (.split 4 ⟨118,222,400⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(4,1)])
(.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(4,1)])
(.stop [(0,1),(2,4),(4,100),(5,2)]))
(.stop [(2,1)]))
(.split 2 ⟨122,144,200⟩ (.stop [(2,1),(3,2),(4,50),(6,2)])
(.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1),(4,10)])
(.split 4 ⟨236,340,800⟩ (.stop [(1,3),(4,100),(5,3)])
(.stop [(2,5),(3,4),(4,250),(5,6)])))
(.split 4 ⟨236,340,800⟩ (.stop [(1,5),(6,1)])
(.stop [(2,7),(3,5),(4,200),(5,5)]))))))
(.stop [(2,1),(3,2),(5,1),(6,10)]))
(.split 4 ⟨340,444,800⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(4,1)])
(.split 2 ⟨122,144,200⟩ (.stop [(2,1),(3,1),(4,50)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,1),(2,1),(3,1),(4,20)])
(.stop [(2,165),(3,143),(4,10000),(5,142)]))))
(.stop [(2,1),(3,2),(4,50),(5,1),(6,3)]))
(.stop [(2,10),(3,3),(6,3)]))
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,1),(3,10),(4,100),(5,2),(6,1)])
(.stop [(3,1),(6,2)])))
(.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(2,1),(3,5),(4,50)])
(.stop [(0,4),(2,5),(3,18),(4,200),(5,1)]))
(.split 1 ⟨1569,2000,12000⟩ (.split 1 ⟨3138,3569,24000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(2,1),(3,4),(6,5)])
(.stop [(2,3),(3,17),(4,200),(5,3)]))
(.stop [(2,3),(3,18),(5,1),(6,20)]))
(.stop [(2,1),(3,5),(6,5)])))
(.stop [(2,1),(3,2),(4,10)]))
(.stop [(3,2),(4,5),(6,1)]))))
(.stop [(3,5),(6,4)]))))
(.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 1 ⟨69,500,3000⟩ (.split 5 ⟨7,100,100⟩ (.stop [(0,25),(1,5),(2,22),(3,19),(4,200)])
(.stop [(3,1)]))
(.split 5 ⟨7,100,100⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨72,94,100⟩ (.split 5 ⟨14,107,200⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,1),(2,1)])
(.stop [(0,20),(2,19),(5,4)]))
(.split 2 ⟨144,166,200⟩ (.split 4 ⟨118,222,400⟩ (.split 2 ⟨288,310,400⟩ (.split 3 ⟨160,264,800⟩ (.split 5 ⟨121,214,400⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 2 ⟨576,598,800⟩ (.split 4 ⟨236,340,800⟩ (.stop [(0,5),(1,7),(4,100),(5,3)])
(.stop [(0,9),(2,19),(3,11),(4,500),(5,14)]))
(.stop [(0,1)]))))
(.stop [(0,10),(1,3),(3,8),(5,1)]))
(.stop [(1,36),(2,145),(3,94),(4,500),(5,46)]))
(.stop [(0,10),(1,2),(2,5),(3,5),(5,3)]))
(.stop [(0,4),(3,10),(5,1)]))
(.stop [(0,2),(2,2),(5,1)])))
(.stop [(5,1)]))
(.stop [(5,1)]))
(.stop [(0,3),(1,1),(3,5),(5,2)]))))))
(.split 4 ⟨7,111,200⟩ (.stop [(1,1)])
(.stop [(1,13),(2,37),(3,50),(4,9),(5,1),(6,4)])))
(.stop [(1,1)]))
private theorem lowChecked : NonStripPart2.Boxes.verify lowRows domain lowTree=true := by decide +kernel

private theorem lowCover (d s q G X P U : R) (hs : 0<s)
    (box : ∀ i, inside (domain i) (coord d s q G X P U i))
    (hK : 0≤billK (raw d s q G X P U))
    (hlow : 0≤billlow (raw d s q G X P U))
    (hwo : 0≤billwo (raw d s q G X P U))
    (hwt : 0≤billwt (raw d s q G X P U))
    (hfull : 0≤billfull (raw d s q G X P U))
    (hnotonce : 0≤billnotonce (raw d s q G X P U))
    (hdeficit : 0≤billdeficit (raw d s q G X P U))
    (htop : 0≤billtop (raw d s q G X P U))
    (hmoment : 0≤billmoment (raw d s q G X P U))
    : False := by
  apply NonStripPart2.Boxes.sound (u:=coord d s q G X P U) ?_ domain box lowTree lowChecked
  intro p hp
  simp only [lowRows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validK d s q G X P U hs hK
  · exact validlow d s q G X P U hlow
  · exact validwo d s q G X P U hs hwo
  · exact validwt d s q G X P U hs hwt
  · exact validfull d s q G X P U hfull
  · exact validnotonce d s q G X P U hnotonce
  · exact validdeficit d s q G X P U hs hdeficit
  · exact validtop d s q G X P U hs htop
  · exact validmoment d s q G X P U hmoment

private def highRows : List (Poly 7) := [pK, phigh, phighoc, phstrong, phtight, pfull, pnotonce, pdeficit, pdt]
private def highTree : NonStripPart2.Boxes.Proof :=
  (.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 1 ⟨69,500,3000⟩ (.split 2 ⟨25,47,50⟩ (.split 4 ⟨7,111,200⟩ (.stop [(5,1)])
(.stop [(1,4),(3,8),(4,7),(5,500)]))
(.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.stop [(0,1),(3,1),(5,2)])
(.stop [(0,30),(3,31),(4,2),(5,50)]))
(.stop [(0,1),(3,1),(5,1)])))
(.split 2 ⟨25,47,50⟩ (.split 3 ⟨28,132,400⟩ (.split 2 ⟨50,72,100⟩ (.stop [(1,1),(5,10),(7,2)])
(.stop [(0,7),(1,2),(5,20),(7,6)]))
(.split 4 ⟨7,111,200⟩ (.split 1 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 2 ⟨50,72,100⟩ (.stop [(5,1)])
(.split 2 ⟨122,144,200⟩ (.stop [(3,1),(5,20),(7,1)])
(.split 5 ⟨14,107,200⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,2),(3,3),(5,20)])
(.stop [(0,2),(3,5),(5,10),(7,4)]))
(.split 4 ⟨14,118,400⟩ (.split 4 ⟨28,132,800⟩ (.stop [(5,5),(7,2),(8,1)])
(.split 3 ⟨160,264,800⟩ (.stop [(5,10),(7,1)])
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.stop [(3,10),(7,3)])
(.stop [(3,5),(7,2)]))
(.stop [(3,1)]))))
(.split 2 ⟨266,288,400⟩ (.stop [(3,1),(5,20),(7,1)])
(.split 3 ⟨160,264,800⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(5,1)])
(.stop [(5,20),(6,1)]))
(.split 3 ⟨424,528,1600⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(3,1),(5,20)])
(.split 5 ⟨121,214,400⟩ (.stop [(3,1),(5,20),(6,1)])
(.stop [(3,1),(5,20),(6,1)])))
(.stop [(3,1)]))))))))
(.split 3 ⟨160,264,800⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(3,1),(5,25)])
(.stop [(3,1),(5,10),(7,2)]))
(.stop [(3,2),(7,1)])))
(.stop [(7,1)]))
(.split 4 ⟨118,222,400⟩ (.split 5 ⟨7,100,100⟩ (.split 1 ⟨569,1000,6000⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.stop [(3,3),(5,100),(6,2)])
(.stop [(3,1)]))
(.split 2 ⟨50,72,100⟩ (.stop [(5,1)])
(.split 3 ⟨160,264,800⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(5,1)])
(.stop [(1,1),(5,200),(6,5)]))
(.split 3 ⟨424,528,1600⟩ (.split 4 ⟨236,340,800⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(3,1),(5,20)])
(.stop [(3,21),(4,10),(5,500),(6,19)]))
(.stop [(3,7),(4,5),(5,200),(6,5)]))
(.stop [(3,1)])))))
(.stop [(3,2),(4,2),(6,1),(7,10)]))
(.stop [(1,2),(4,20),(6,2),(7,13)]))
(.stop [(1,2),(3,1),(4,1)]))))
(.split 1 ⟨569,1000,6000⟩ (.split 5 ⟨7,100,100⟩ (.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 5 ⟨14,107,200⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,1),(3,1)])
(.stop [(0,5),(3,5),(6,1)]))
(.split 2 ⟨72,94,100⟩ (.split 2 ⟨144,166,200⟩ (.split 2 ⟨288,310,400⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨1138,1569,12000⟩ (.split 5 ⟨121,214,400⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 2 ⟨576,598,800⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 0 ⟨361227,394000,10000000⟩ (.split 1 ⟨2276,2707,24000⟩ (.stop [(5,1)])
(.split 4 ⟨14,118,400⟩ (.split 4 ⟨28,132,800⟩ (.stop [(8,1)])
(.stop [(0,258),(3,393),(5,1000),(7,218),(8,1)]))
(.stop [(0,3),(3,4),(5,50),(6,2)])))
(.stop [(0,1)])))
(.stop [(0,1)])))
(.stop [(3,1)]))
(.split 3 ⟨160,264,800⟩ (.split 2 ⟨576,598,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 0 ⟨361227,394000,10000000⟩ (.split 1 ⟨2276,2707,24000⟩ (.stop [(5,1)])
(.split 4 ⟨14,118,400⟩ (.split 4 ⟨28,132,800⟩ (.stop [(8,1)])
(.split 3 ⟨1592,1696,6400⟩ (.stop [(0,1)])
(.split 1 ⟨4983,5414,48000⟩ (.stop [(0,1),(3,1),(5,5)])
(.split 3 ⟨3288,3392,12800⟩ (.stop [(0,2),(5,10),(7,1)])
(.split 5 ⟨335,428,800⟩ (.split 2 ⟨1152,1174,1600⟩ (.split 3 ⟨6680,6784,25600⟩ (.stop [(0,177),(5,1000),(7,87),(8,1)])
(.split 1 ⟨10397,10828,96000⟩ (.stop [(3,1)])
(.split 4 ⟨160,264,1600⟩ (.stop [(0,139),(3,222),(5,500),(7,133),(8,1)])
(.stop [(0,5),(3,9),(5,20),(7,5)]))))
(.stop [(0,17),(3,14),(5,20),(6,3)]))
(.stop [(0,3),(3,5),(5,10),(7,3)]))))))
(.stop [(0,9),(3,15),(5,200),(6,8)])))
(.stop [(0,1)]))))
(.stop [(0,1)]))
(.split 1 ⟨2276,2707,24000⟩ (.stop [(3,1)])
(.split 3 ⟨424,528,1600⟩ (.split 3 ⟨848,952,3200⟩ (.split 3 ⟨1696,1800,6400⟩ (.split 1 ⟨4983,5414,48000⟩ (.stop [(3,1)])
(.split 2 ⟨576,598,800⟩ (.split 3 ⟨3392,3496,12800⟩ (.split 1 ⟨10397,10828,96000⟩ (.stop [(3,1)])
(.split 3 ⟨6784,6888,25600⟩ (.split 4 ⟨14,118,400⟩ (.stop [(3,1000),(5,349),(6,81),(7,255),(8,1)])
(.stop [(3,7),(5,50),(6,3)]))
(.stop [(3,1)])))
(.stop [(3,1)]))
(.stop [(0,1),(3,1)])))
(.stop [(3,1)]))
(.stop [(3,1)]))
(.stop [(3,1)])))))
(.split 1 ⟨2707,3138,24000⟩ (.split 1 ⟨5414,5845,48000⟩ (.split 2 ⟨576,598,800⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 4 ⟨14,118,400⟩ (.stop [(6,239),(7,1000),(8,3)])
(.stop [(5,50),(6,3)]))))
(.split 3 ⟨424,528,1600⟩ (.split 3 ⟨848,952,3200⟩ (.split 5 ⟨121,214,400⟩ (.stop [(3,30),(5,50),(6,7),(7,1)])
(.split 3 ⟨1696,1800,6400⟩ (.split 3 ⟨3392,3496,12800⟩ (.split 4 ⟨14,118,400⟩ (.stop [(3,500),(6,49),(7,211),(8,1)])
(.stop [(3,5),(5,50),(6,3)]))
(.stop [(3,5),(6,1)]))
(.stop [(3,1)])))
(.stop [(3,1)]))
(.stop [(3,1)])))
(.stop [(6,1)]))
(.stop [(6,1)]))
(.stop [(6,1)])))
(.split 4 ⟨118,222,400⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 2 ⟨576,598,800⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 0 ⟨361227,394000,10000000⟩ (.split 1 ⟨1138,1569,12000⟩ (.split 1 ⟨2276,2707,24000⟩ (.stop [(5,1)])
(.split 1 ⟨4983,5414,48000⟩ (.stop [(0,5),(3,3),(4,1),(5,50)])
(.split 1 ⟨10397,10828,96000⟩ (.stop [(0,4),(3,3),(4,1),(5,50)])
(.split 2 ⟨1152,1174,1600⟩ (.stop [(3,7),(4,4),(5,500)])
(.stop [(0,10),(3,2),(4,1),(5,100)])))))
(.split 1 ⟨2707,3138,24000⟩ (.split 1 ⟨5414,5845,48000⟩ (.split 2 ⟨1152,1174,1600⟩ (.stop [(3,11),(4,6),(5,500),(6,16)])
(.stop [(0,4),(3,7),(4,3),(5,250),(6,10)]))
(.stop [(6,1)]))
(.stop [(6,1)])))
(.stop [(0,1)])))
(.stop [(0,1)])))
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(3,1)])
(.stop [(3,8),(4,1),(5,50),(6,3)]))
(.stop [(3,29),(4,8),(5,200),(6,11)]))
(.stop [(3,1)])))
(.stop [(1,1),(4,2)])))
(.stop [(0,5),(3,4),(6,1)]))
(.stop [(0,2),(3,2),(6,1)]))
(.stop [(6,1)]))))
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,100),(3,81)])
(.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 4 ⟨7,111,200⟩ (.split 3 ⟨160,264,800⟩ (.stop [(0,63),(3,95),(4,5),(5,200),(6,15),(7,79)])
(.stop [(3,5),(6,1)]))
(.stop [(0,1),(4,1)])))))
(.stop [(6,1)]))))
(.split 5 ⟨7,100,100⟩ (.stop [(3,1)])
(.stop [(3,1)])))
(.stop [(2,1)]))
private theorem highChecked : NonStripPart2.Boxes.verify highRows domain highTree=true := by decide +kernel

private theorem highCover (d s q G X P U : R) (hs : 0<s)
    (box : ∀ i, inside (domain i) (coord d s q G X P U i))
    (hK : 0≤billK (raw d s q G X P U))
    (hhigh : 0≤billhigh (raw d s q G X P U))
    (hhighoc : 0≤billhighoc (raw d s q G X P U))
    (hhstrong : 0≤billhstrong (raw d s q G X P U))
    (hhtight : 0≤billhtight (raw d s q G X P U))
    (hfull : 0≤billfull (raw d s q G X P U))
    (hnotonce : 0≤billnotonce (raw d s q G X P U))
    (hdeficit : 0≤billdeficit (raw d s q G X P U))
    (hdt : 0≤billdt (raw d s q G X P U))
    : False := by
  apply NonStripPart2.Boxes.sound (u:=coord d s q G X P U) ?_ domain box highTree highChecked
  intro p hp
  simp only [highRows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validK d s q G X P U hs hK
  · exact validhigh d s q G X P U hhigh
  · exact validhighoc d s q G X P U hs hhighoc
  · exact validhstrong d s q G X P U hs hhstrong
  · exact validhtight d s q G X P U hs hhtight
  · exact validfull d s q G X P U hfull
  · exact validnotonce d s q G X P U hnotonce
  · exact validdeficit d s q G X P U hs hdeficit
  · exact validdt d s q G X P U hs hdt

private def smallRows : List (Poly 7) := [pK, psmallQ, pwt, pwo, pfull, pnotonce, ptop]
private def smallTree : NonStripPart2.Boxes.Proof :=
  (.split 5 ⟨7,100,100⟩ (.stop [(1,1)])
(.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 3 ⟨28,132,400⟩ (.split 4 ⟨7,111,200⟩ (.stop [(0,27),(1,4),(2,20),(3,1),(4,50),(5,2)])
(.split 3 ⟨56,160,800⟩ (.stop [(0,1)])
(.split 4 ⟨118,222,400⟩ (.stop [(0,12),(1,1),(2,16),(4,100),(5,3)])
(.split 4 ⟨340,444,800⟩ (.stop [(0,12),(1,1),(2,8),(3,2),(4,100)])
(.split 1 ⟨69,500,3000⟩ (.stop [(2,1)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,20),(1,1),(2,19)])
(.split 2 ⟨25,47,50⟩ (.split 2 ⟨50,72,100⟩ (.split 4 ⟨784,888,1600⟩ (.stop [(4,1)])
(.stop [(0,28),(1,1),(2,28),(4,1000),(6,21)]))
(.stop [(0,50),(1,1),(2,23)]))
(.stop [(5,1)]))))))))
(.stop [(1,1),(2,2)]))
(.stop [(3,1)]))
(.stop [(3,1)])))
private theorem smallChecked : NonStripPart2.Boxes.verify smallRows domain smallTree=true := by decide +kernel

private theorem smallCover (d s q G X P U : R) (hs : 0<s)
    (box : ∀ i, inside (domain i) (coord d s q G X P U i))
    (hK : 0≤billK (raw d s q G X P U))
    (hsmallQ : 0≤billsmallQ (raw d s q G X P U))
    (hwt : 0≤billwt (raw d s q G X P U))
    (hwo : 0≤billwo (raw d s q G X P U))
    (hfull : 0≤billfull (raw d s q G X P U))
    (hnotonce : 0≤billnotonce (raw d s q G X P U))
    (htop : 0≤billtop (raw d s q G X P U))
    : False := by
  apply NonStripPart2.Boxes.sound (u:=coord d s q G X P U) ?_ domain box smallTree smallChecked
  intro p hp
  simp only [smallRows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validK d s q G X P U hs hK
  · exact validsmallQ d s q G X P U hs hsmallQ
  · exact validwt d s q G X P U hs hwt
  · exact validwo d s q G X P U hs hwo
  · exact validfull d s q G X P U hfull
  · exact validnotonce d s q G X P U hnotonce
  · exact validtop d s q G X P U hs htop

private theorem scaleDiv (v : R) {s : R} (sp : 0<s) : s*(v/s)=v := by
  rw [CommSemiring.mul_comm, Field.div_mul_cancel (Ne.symm (Std.ne_of_lt sp))]

private theorem ratioBounds {l h s v : R} (sp : 0<s) (lo : l*s≤v) (hi : v≤h*s) :
    l≤v/s ∧ v/s≤h := by
  have val := scaleDiv v sp
  constructor <;> apply Std.not_lt.mp <;> intro opp
  all_goals have := OrderedRing.mul_lt_mul_of_pos_left opp sp; grind only

private theorem normEq (p : State R) (sp : 0<p.s) :
    raw p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s)=p := by
  cases p
  simp only [raw,scaleDiv _ sp]

private theorem spokeBig {b Q w h j e y c : R} (bn : 0≤b) (wn : 0≤w) (sw : w≤Q)
    (ju : j≤1) (pay : e≤b*(h+j-1)) (top : y≤b*h)
    (budget : b+e+Q*h+w*j≤c) :
    0≤b*(c-b-e)-Q*e-w*b ∧
      0≤b*(c-b-e)-(Q-w)*y-w*(b+e) := by
  have bbud := OrderedRing.mul_le_mul_of_nonneg_left budget bn
  have both := OrderedRing.mul_le_mul_of_nonneg_left pay wn
  have dif : 0≤Q-w := by grind only
  have hfloor : e≤b*h := by
    have := OrderedRing.mul_le_mul_of_nonneg_left ju bn; grind only
  have f1 := OrderedRing.mul_le_mul_of_nonneg_left hfloor dif
  have f2 := OrderedRing.mul_le_mul_of_nonneg_left top dif
  constructor <;> grind only

private theorem normBox {p : State R} (bx : HalfSupportToBand0.StateBox p)
    (su : p.s≤1/6) (sp : 0<p.s) (wedge : HalfSupportToBand0.Slopes p)
    (gl : (7/100)*p.s≤p.g) (gu : p.g≤(111/100)*p.s)
    (xl : (35/1000)*p.s≤p.x) (xu : p.x≤(555/1000)*p.s)
    (bl : (7/100)*p.s≤p.b) (qn : 0≤p.Q) :
    ∀ i, inside (domain i) (coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s) i) := by
  have ⟨ds,du⟩ := bx.score; have ss := bx.mass.1; have ⟨qs,qu⟩ := bx.price
  have ⟨gr,gt⟩ := ratioBounds sp gl gu
  have ⟨xr,xt⟩ := ratioBounds sp xl xu
  have ⟨wr,wt⟩ := ratioBounds sp wedge.1 wedge.2
  have wn := bx.neither.1
  have ⟨br,bt⟩ := ratioBounds (h:=1) sp bl (by dsimp only [State.Q] at qn; grind only)
  intro i
  rcases i with _|(_|(_|(_|(_|(_|(_|i))))))
  all_goals simp only [domain,inside,coord] <;> grind only

private theorem scalarExcluded {p : State R} (bx : HalfSupportToBand0.StateBox p)
    (su : p.s≤1/6) (wedge : HalfSupportToBand0.Slopes p)
    {ch : Bool} {ah aj pq low : R} (uv : UniversalRows p ch ah aj pq low) (ju : aj≤1)
    (guard : 2*floorH p≤p.A*(p.D+p.m)) : False := by
  obtain ⟨_,gl,gu,xl,xu,bl,qn,kn,_,dn,_,_,_,_,_,_,_,top,_,_,_,_,mom,_,oc,ow,ot,
      pay,topb,budget,_,_,_,_,_,_,spread,defi,_,_,_,_,full⟩ := uv
  have sp : 0<p.s := by have := bx.mass.1; grind only
  have box := normBox bx su sp wedge gl gu xl xu bl qn
  have eq := normEq p sp
  have ap : 0<p.A := by have := bx.price.2; dsimp only [State.A]; grind only
  have tn : 0≤p.T := by have := bx.price.1; dsimp only [State.T]; grind only
  have branch : 0≤billnotonce p := by
    have m := OrderedRing.mul_le_mul_of_nonneg_right guard (Std.le_of_lt ap)
    have x : p.T*p.a/p.A*p.A=p.T*p.a := Field.div_mul_cancel (Ne.symm (Std.ne_of_lt ap))
    dsimp only [floorH,H₀] at m
    dsimp only [billnotonce]; grind only
  have stronger : 0≤billdeficit p := by
    have x := OrderedRing.mul_le_mul_of_nonneg_left spread tn
    dsimp only [billdeficit,wing]; grind only
  have wsign : 0≤billwo p := by dsimp only [billwo]; grind only
  have tsign : 0≤billwt p := by dsimp only [billwt]; grind only
  have atop : 0≤billtop p := by dsimp only [billtop]; grind only
  by_cases order : p.β<3*p.t
  · by_cases size : p.w≤p.Q
    · have h : high p=true := decide_eq_true order
      rw [h] at oc; simp only [ite_true] at oc
      dsimp only [charged] at budget
      rw [h] at budget; simp only [ite_true] at budget
      have bn : 0≤p.b := by have := bx.mixed.1; grind only
      have wn : 0≤p.w := by have := bx.neither.1; grind only
      obtain ⟨big,tight⟩ := spokeBig bn wn size ju pay topb budget
      apply highCover _ _ _ _ _ _ _ sp box
      all_goals rw [eq]
      · exact kn
      · dsimp only [billhigh]; grind only
      · dsimp only [billhighoc]; grind only
      · exact big
      · exact tight
      · exact full
      · exact branch
      · exact stronger
      · exact dn
    · apply smallCover _ _ _ _ _ _ _ sp box
      all_goals rw [eq]
      · exact kn
      · dsimp only [billsmallQ]; grind only
      · exact tsign
      · exact wsign
      · exact full
      · exact branch
      · exact atop
  · apply lowCover _ _ _ _ _ _ _ sp box
    all_goals rw [eq]
    · exact kn
    · dsimp only [billlow]; grind only
    · exact wsign
    · exact tsign
    · exact full
    · exact branch
    · exact stronger
    · exact atop
    · exact mom

variable {n : Nat} {μ : Fin n → R} {one : fsum μ=1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
  (T : EqualRowCostFaceKKT μ one W β A₀ w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "q₀" => price μ w (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0

/-- This strict sign comes from the positive top-only class in the selected finite profile. -/
theorem band0_Q_pos (leaf : Leaf) : 0<(S).Q := by
  have qcoord := (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.1
  change 0<(MarkedToLP.state _).Q
  rw [qcoord]; exact leaf.2.1.topOnly

/-- The strict floor comparison is forced even before one knows the actual role. -/
theorem physical_floor_gap (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) : (S).A*((S).D+(S).m)<2*floorH S := by
  apply Std.not_le.mp
  intro neg
  obtain ⟨_,r,_,guard,_⟩ := finiteMeasuredDispatch T leaf sat
  obtain ⟨a⟩ := probes_exist T leaf
  obtain ⟨be,bp⟩ := bottomMass_leaf T leaf
  exact scalarExcluded (HalfSupportToBand0.state_and_prefix T leaf q wedge sat).1 leaf.2.1.size.2
    wedge (finiteUniversalRows T leaf sat q a r guard) (spoke_le_one T (be ▸ bp) a.j) neg

/-- Both order roots of each of the empty and centered forks are impossible.
No centering-mass assumption is used other than the strict role's shared floor guard. -/
theorem nononce_excluded (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (r : MainRole) (role : r=.empty ∨ r=.center)
    (guard : StrictRole S (blindMass T) (centerMass T) r) : False := by
  have gap := Std.not_le.mpr (physical_floor_gap T leaf sat q wedge)
  rcases role with rfl | rfl <;> exact gap guard.2.2.2.1

/-- Native Band 0 branch indices 3 and 5, in either half. -/
theorem empty_center_roots_excluded (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (h : HalfIdx) (br : BranchIdx)
    (which : br.val=3 ∨ br.val=5) :
    ¬(StrictOrder S (Leaf4Bands1To8.middle h) ∧
      StrictRole S (blindMass T) (centerMass T) (Leaf4Bands1To8.role br)) := by
  intro hrs
  apply nononce_excluded T leaf sat q wedge _ _ hrs.2
  match br with
  | 0 | 1 | 2 | 4 => exfalso; revert which; decide
  | 3 => exact Or.inl rfl
  | 5 => exact Or.inr rfl

/-- If the finite role is a fork, the only remaining possibility is `once`. -/
theorem fork_forces_once (leaf : Leaf) (sat : BottomSaturated T) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (r : MainRole) (fr : fork r=true)
    (guard : StrictRole S (blindMass T) (centerMass T) r) : r=.once := by
  cases r
  all_goals first | rfl | contradiction |
    exact False.elim (nononce_excluded T leaf sat q wedge _ (Or.inl rfl) guard) |
    exact False.elim (nononce_excluded T leaf sat q wedge _ (Or.inr rfl) guard)

def ForkRemainder : Prop :=
  Leaf → BottomSaturated T → 1/2<q₀ → HalfSupportToBand0.Slopes S →
    ∀ r : MainRole, fork r=true → StrictRole S (blindMass T) (centerMass T) r → r=.once

theorem halfSupportFace_fork_remainder (F : HalfSupportToMasterProfileGlue.HalfSupportFace) :
    ForkRemainder F.equalRowCost := fork_forces_once F.equalRowCost

/-- Pull back on the actual positive support, retaining its injective cell map. -/
theorem halfSupport_fork_remainder {n : Nat} {β B : R} {Y : Step n}
    (half : HalfDensityMaximizerBridge.HalfSupport β B Y) :
    ∃ (size : Nat) (e : Fin size → Fin n), (∀ a b, e a=e b → a=b) ∧
      (∀ i, 0<Y.1 i ↔ ∃ a, e a=i) ∧
      let μ := fun a => Y.1 (e a)
      let W := fun a b => Y.2 (e a) (e b)
      ∃ (best : JointMax β (μ,W)) (w : List (R × Triple size))
        (T : EqualRowCostFaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w
          (1/2-β*totalMarkedMass w)), density μ W=1/2 ∧ ForkRemainder T := by
  obtain ⟨size,e,inj,sur,best,w,den,_,table,_⟩ := halfSupport_table half
  exact ⟨size,e,inj,sur,best,w,table,den,fork_forces_once table⟩

end Erdos1033.HalfSupportToBand0ForkRoots
