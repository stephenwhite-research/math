import Erdos1033.HalfSupportToBands1To8Closure
import Erdos1033.HalfSupportToBands1To8StructuralSections
import Erdos1033.HalfSupportToBands1To8TailRows143To170
import Erdos1033.EndToEndMasterAssembly
import NonStripLeafRefutationsPart2

/-! Physical probe budgets and exact upper-strip exclusions. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
noncomputable section
namespace Erdos1033.HalfSupportToBands1To8All96Closure

open Lean.Grind Classical
open FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula MarkedBranch.Remaining
open MainStripBandAssembler AllNineBandsUnifiedStripRefutation Leaf4Bands1To8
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
private def rough (p : State R) := p.a*p.w+2*p.b*p.w+3*p.Q*p.w
private def domain : Nat → SlotBounds.Check.I
  | 0 => ⟨361227,394000,10000000⟩
  | 1 => ⟨69,500,3000⟩
  | 2 => ⟨25,47,50⟩
  | 3 => ⟨7,111,100⟩
  | 4 => ⟨7,111,200⟩
  | 5 => ⟨7,100,100⟩
  | 6 => ⟨1,50,100⟩
  | _ => ⟨0,0,1⟩

private def billK (p : State R) : R := K p
private def polyK : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.c 1) (.c (-1)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validK (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billK (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyK := by
  have eq : s*value (coord d s q G X P U) polyK=1*billK (raw d s q G X P U) := by
    clear h hs
    dsimp only [polyK,billK,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billball (p : State R) : R := p.b-p.Q
private def polyball : Poly 7 := (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 1) (.c 0))
private theorem validball (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billball (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyball := by
  have eq : s*value (coord d s q G X P U) polyball=1*billball (raw d s q G X P U) := by
    clear h hs
    dsimp only [polyball,billball,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billdeficit (p : State R) : R := p.V-p.T*(p.F*p.Q-wing p)
private def polydeficit : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 2) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 1) (.c (-8)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validdeficit (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billdeficit (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polydeficit := by
  have eq : s*value (coord d s q G X P U) polydeficit=2*billdeficit (raw d s q G X P U) := by
    clear h hs
    dsimp only [polydeficit,billdeficit,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billdt (p : State R) : R := p.k
private def polydt : Poly 7 := (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validdt (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billdt (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polydt := by
  have eq : s*value (coord d s q G X P U) polydt=1*billdt (raw d s q G X P U) := by
    clear h hs
    dsimp only [polydt,billdt,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billfull (p : State R) : R := 2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w)
private def polyfull : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c 2) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c (-2)) (.c (-8)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c 1) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validfull (d s q G X P U : R) 
    (h : 0≤billfull (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyfull := by
  have eq : value (coord d s q G X P U) polyfull=2*billfull (raw d s q G X P U) := by
    clear h
    dsimp only [polyfull,billfull,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billhigh (p : State R) : R := 3*p.t-p.β
private def polyhigh : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validhigh (d s q G X P U : R) 
    (h : 0≤billhigh (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyhigh := by
  have eq : value (coord d s q G X P U) polyhigh=1*billhigh (raw d s q G X P U) := by
    clear h
    dsimp only [polyhigh,billhigh,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billhighoc (p : State R) : R := p.b*(p.m-p.c-p.b)-p.s*p.e
private def polyhighoc : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
private theorem validhighoc (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billhighoc (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyhighoc := by
  have eq : s*value (coord d s q G X P U) polyhighoc=2*billhighoc (raw d s q G X P U) := by
    clear h hs
    dsimp only [polyhighoc,billhighoc,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billlow (p : State R) : R := p.β-3*p.t
private def polylow : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validlow (d s q G X P U : R) 
    (h : 0≤billlow (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polylow := by
  have eq : value (coord d s q G X P U) polylow=1*billlow (raw d s q G X P U) := by
    clear h
    dsimp only [polylow,billlow,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billmom (p : State R) : R := p.M*p.Γ-p.A*(1/2-p.m)+p.s*(p.β-3*p.m)
private def polymom : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0))) (.x (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem validmom (d s q G X P U : R) 
    (h : 0≤billmom (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polymom := by
  have eq : value (coord d s q G X P U) polymom=2*billmom (raw d s q G X P U) := by
    clear h
    dsimp only [polymom,billmom,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billnotonce (p : State R) : R := p.A*p.A*(p.D+p.m)-2*p.A*(p.c-p.N-K p)-2*p.T*p.a
private def polynotonce : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c (-1)) (.c (-6)) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.x (.c (-1)) (.c 6) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 1) (.c 0))) (.c 0)) (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 1) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem validnotonce (d s q G X P U : R) 
    (h : 0≤billnotonce (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polynotonce := by
  have eq : value (coord d s q G X P U) polynotonce=1*billnotonce (raw d s q G X P U) := by
    clear h
    dsimp only [polynotonce,billnotonce,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billpt (p : State R) : R := p.b*(p.m-p.c-p.b-p.e-p.w)-p.Q*(p.α-p.Q)
private def polypt : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validpt (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billpt (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polypt := by
  have eq : s*value (coord d s q G X P U) polypt=2*billpt (raw d s q G X P U) := by
    clear h hs
    dsimp only [polypt,billpt,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billptPay (p : State R) : R := 3*p.T*p.F*(p.b*(p.m-p.c-p.b-p.e-p.w)-p.Q*(p.α-p.Q))+p.b*(p.V-p.T*(p.F*p.Q-wing p))
private def polyptPay : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-3)) (.c (-6))) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 6) (.c 12)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c (-6)) (.c (-12)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 12) (.c 24) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.x (.c 3) (.c 6) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-12)) (.c 0)) (.x (.c (-6)) (.c (-12)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 12)) (.x (.c 0) (.c 0) (.c (-24))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-6))) (.x (.c 0) (.c 0) (.c 12)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 6)) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-12))) (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 2) (.c 4) (.c 0))) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 24) (.c 0)) (.x (.c 1) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c (-48)) (.c 0)) (.c (-8))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 24)) (.x (.c 0) (.c 0) (.c (-48))) (.c 0))) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-12)) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 24) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-26))) (.x (.c 0) (.c 0) (.c 50)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 10)) (.x (.c 0) (.c 0) (.c (-16))) (.c 0)) (.c 0) (.c 0))) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 9) (.c 6)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c (-18)) (.c (-12))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 18) (.c 12) (.c 0))) (.x (.c 0) (.c 0) (.x (.c (-36)) (.c (-24)) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c (-9)) (.c (-6)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 12) (.c 0)) (.x (.c 18) (.c 12) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-12))) (.x (.c 0) (.c 0) (.c 24)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 6)) (.x (.c 0) (.c 0) (.c (-12))) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 16) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 32)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 6)) (.x (.c 0) (.c 0) (.c (-12))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-6)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 12) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-12))) (.x (.c 0) (.c 0) (.c 24)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 6)) (.x (.c 0) (.c 0) (.c (-12))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)))
private theorem validptPay (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billptPay (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyptPay := by
  have eq : s*value (coord d s q G X P U) polyptPay=2*billptPay (raw d s q G X P U) := by
    clear h hs
    dsimp only [polyptPay,billptPay,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billptPay2 (p : State R) : R := 2*p.T*p.F*(p.b*(p.m-p.c-p.b-p.e-p.w)-p.Q*(p.α-p.Q))+p.b*(2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w))
private def polyptPay2 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-2)) (.c (-4))) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 4) (.c 8)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c (-4)) (.c (-8)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 8) (.c 16) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c 4) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c (-4)) (.c (-8)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c (-8))) (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.x (.c 0) (.c 16) (.c 0)) (.x (.c 2) (.c 4) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-32)) (.c 0)) (.c (-4))) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 16)) (.x (.c 0) (.c 0) (.c (-32))) (.x (.c 0) (.c 0) (.c 4)))) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c (-2)) (.c (-8)) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 16) (.c 0)) (.x (.c 1) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-20))) (.x (.c 0) (.c 0) (.c 40)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 12)) (.x (.c 0) (.c 0) (.c (-24))) (.x (.c 0) (.c 0) (.c 8))) (.c 0) (.c 0))) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 6) (.c 4)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c (-12)) (.c (-8))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 12) (.c 8) (.c 0))) (.x (.c 0) (.c 0) (.x (.c (-24)) (.c (-16)) (.c 0))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c (-6)) (.c (-4)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 8) (.c 0)) (.x (.c 12) (.c 8) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 16)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 0) (.c (-8))) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 12) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-12))) (.x (.c 0) (.c 0) (.c 24)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 0) (.c (-8))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 16)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 0) (.c (-8))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)))
private theorem validptPay2 (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billptPay2 (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyptPay2 := by
  have eq : s*value (coord d s q G X P U) polyptPay2=2*billptPay2 (raw d s q G X P U) := by
    clear h hs
    dsimp only [polyptPay2,billptPay2,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billqall (p : State R) : R := p.Q-p.b
private def polyqall : Poly 7 := (.x (.x (.c 1) (.c (-2)) (.c 0)) (.c (-1)) (.c 0))
private theorem validqall (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billqall (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyqall := by
  have eq : s*value (coord d s q G X P U) polyqall=1*billqall (raw d s q G X P U) := by
    clear h hs
    dsimp only [polyqall,billqall,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billsp (p : State R) : R := p.b*(p.m-p.c-p.b-p.e-p.w)-p.Q*(p.e+p.w)
private def polysp : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-2)) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validsp (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billsp (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polysp := by
  have eq : s*value (coord d s q G X P U) polysp=2*billsp (raw d s q G X P U) := by
    clear h hs
    dsimp only [polysp,billsp,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billspPay (p : State R) : R := 3*p.T*p.F*(p.b*(p.m-p.c-p.b-p.e-p.w)-p.Q*(p.e+p.w))+p.s*(p.V-p.T*(p.F*p.Q-wing p))
private def polyspPay : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c (-12))) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 24)) (.x (.c 2) (.c 4) (.c 0))) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.x (.c 1) (.c (-22)) (.c 0))) (.x (.c 0) (.x (.c 1) (.c (-12)) (.c 0)) (.x (.c (-8)) (.c 48) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 12)) (.x (.c 0) (.c 0) (.c (-24))) (.c 0))) (.x (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 8) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 0) (.c (-24)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 14)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 6)) (.x (.c 0) (.c (-9)) (.c 6)) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-12))) (.x (.c 0) (.c 18) (.c (-12))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 18) (.c 0)) (.x (.c (-18)) (.c 12) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-36)) (.c 0)) (.x (.c 36) (.c (-24)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 12)) (.x (.c 0) (.c 0) (.c (-24))) (.c 0))) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 9) (.c (-6)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 12) (.c 0)) (.x (.c (-18)) (.c 12) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-6))) (.x (.c 0) (.c 0) (.c 12)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c (-12)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 12)) (.x (.c 0) (.c 0) (.c (-24))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-6))) (.x (.c 0) (.c 0) (.c 12)) (.c 0)) (.c 0) (.c 0)) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 12)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-8)) (.c (-24))) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 8) (.c 24) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 12) (.c 0)) (.x (.c (-16)) (.c (-48)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-12))) (.x (.c 0) (.c 0) (.c 24)) (.c 0))) (.x (.x (.x (.c 0) (.c 0) (.x (.c (-6)) (.c (-12)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 12) (.c 24) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 6)) (.x (.c 0) (.c 0) (.c (-12))) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-6)) (.c 0)) (.c 2)) (.x (.c 0) (.x (.c 0) (.c 12) (.c 0)) (.c (-4))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-12))) (.x (.c 0) (.c 0) (.c 24)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 6)) (.x (.c 0) (.c 0) (.c (-12))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)))
private theorem validspPay (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billspPay (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyspPay := by
  have eq : s*value (coord d s q G X P U) polyspPay=2*billspPay (raw d s q G X P U) := by
    clear h hs
    dsimp only [polyspPay,billspPay,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billspPay2 (p : State R) : R := 2*p.T*p.F*(p.b*(p.m-p.c-p.b-p.e-p.w)-p.Q*(p.e+p.w))+p.s*(2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w))
private def polyspPay2 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c (-8))) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c (-1)) (.c 18)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-12)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c (-4)) (.c 32) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 4)))) (.x (.x (.x (.c 0) (.c 0) (.c (-2))) (.x (.c 0) (.c 1) (.x (.c 1) (.c (-10)) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 16)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8))) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c (-6)) (.c 4)) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 12) (.c (-8))) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 12) (.c 0)) (.x (.c (-12)) (.c 8) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-24)) (.c 0)) (.x (.c 24) (.c (-16)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.c 0))) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 6) (.c (-4)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 8) (.c 0)) (.x (.c (-12)) (.c 8) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c (-8)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.c 0)) (.c 0) (.c 0)) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c 8)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-4)) (.c (-16))) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 4) (.c 16) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 8) (.c 0)) (.x (.c (-8)) (.c (-32)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 16)) (.c 0))) (.x (.x (.x (.c 0) (.c 0) (.x (.c (-4)) (.c (-8)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 8) (.c 16) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 0) (.c (-8))) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 2)) (.x (.c 0) (.x (.c 0) (.c 8) (.c 0)) (.c (-4))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-8))) (.x (.c 0) (.c 0) (.c 16)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 4)) (.x (.c 0) (.c 0) (.c (-8))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)))
private theorem validspPay2 (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billspPay2 (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polyspPay2 := by
  have eq : s*value (coord d s q G X P U) polyspPay2=2*billspPay2 (raw d s q G X P U) := by
    clear h hs
    dsimp only [polyspPay2,billspPay2,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billtop (p : State R) : R := p.a-p.α
private def polytop : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0))
private theorem validtop (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billtop (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polytop := by
  have eq : s*value (coord d s q G X P U) polytop=2*billtop (raw d s q G X P U) := by
    clear h hs
    dsimp only [polytop,billtop,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billwidth (p : State R) : R := p.w-3/1000
private def polywidth : Poly 7 := (.x (.c (-3)) (.x (.x (.x (.x (.x (.c 0) (.c 1000) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem validwidth (d s q G X P U : R) 
    (h : 0≤billwidth (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polywidth := by
  have eq : value (coord d s q G X P U) polywidth=1000*billwidth (raw d s q G X P U) := by
    clear h
    dsimp only [polywidth,billwidth,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billwo (p : State R) : R := p.b*(p.m-p.c-p.b-p.e)-p.Q*p.e
private def polywo : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem validwo (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billwo (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polywo := by
  have eq : s*value (coord d s q G X P U) polywo=2*billwo (raw d s q G X P U) := by
    clear h hs
    dsimp only [polywo,billwo,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def billwt (p : State R) : R := p.b*(p.m-p.c-p.b-p.e)-p.Q*(p.α-p.Q)
private def polywt : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem validwt (d s q G X P U : R) (hs : 0<s)
    (h : 0≤billwt (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) polywt := by
  have eq : s*value (coord d s q G X P U) polywt=2*billwt (raw d s q G X P U) := by
    clear h hs
    dsimp only [polywt,billwt,value,coord,raw,wing,rough,basePQ,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def NormalBox (p : State R) : Prop :=
  ∀ i, inside (domain i) (coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s) i)

private theorem sub_nonneg {v u : R} : 0≤v-u ↔ u≤v := by grind only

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

private def onceWideRows : List (Poly 7) := [polyK, polydeficit, polyfull, polysp, polypt, polywidth, polytop, polydt, polymom]
private def onceWideTree : NonStripPart2.Boxes.Proof :=
  (.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 2 ⟨25,47,50⟩ (.split 1 ⟨69,500,3000⟩ (.split 5 ⟨7,100,100⟩ (.split 6 ⟨1,50,100⟩ (.split 3 ⟨28,132,400⟩ (.stop [(0,2),(2,100),(3,2),(4,3)])
(.stop [(0,1),(2,500),(3,24),(4,14)]))
(.stop [(0,2),(3,3),(4,3),(8,10)]))
(.stop [(0,5),(2,50),(3,4),(4,7),(8,30)]))
(.split 3 ⟨28,132,400⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,15),(1,6),(8,40)])
(.stop [(0,200),(1,181),(4,11),(6,1)]))
(.split 6 ⟨1,50,100⟩ (.split 2 ⟨50,72,100⟩ (.split 3 ⟨56,160,800⟩ (.stop [(0,1)])
(.split 4 ⟨118,222,400⟩ (.stop [(1,1),(2,10)])
(.split 6 ⟨2,51,200⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(2,100000),(3,19),(4,939),(5,8),(6,802)])
(.split 4 ⟨340,444,800⟩ (.stop [(1,100),(3,2),(4,16),(6,1)])
(.stop [(1,425),(2,10000),(5,1),(6,156)])))
(.stop [(6,1)]))))
(.split 2 ⟨122,144,200⟩ (.split 3 ⟨56,160,800⟩ (.stop [(0,1)])
(.split 3 ⟨216,320,1600⟩ (.stop [(0,1)])
(.split 4 ⟨118,222,400⟩ (.stop [(0,80),(1,75),(2,500),(4,37),(6,1)])
(.split 6 ⟨2,51,200⟩ (.split 5 ⟨7,100,100⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,4),(2,100),(3,1),(4,6)])
(.split 1 ⟨1569,2000,12000⟩ (.stop [(0,7991),(1,10131),(2,100000),(3,1706),(4,12996),(5,2)])
(.stop [(0,4),(1,20),(4,5),(6,1)])))
(.stop [(0,17),(1,20),(4,23),(6,1),(8,50)]))
(.stop [(6,1)])))))
(.stop [(0,1)])))
(.stop [(6,1)])))
(.split 5 ⟨7,100,100⟩ (.split 6 ⟨1,50,100⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(1,1),(2,20),(3,1)])
(.split 5 ⟨14,107,200⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,2),(2,20),(3,3)])
(.stop [(0,2),(1,4),(2,10),(3,5)]))
(.split 3 ⟨160,264,800⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,1),(2,10),(3,1)])
(.split 6 ⟨2,51,200⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 1 ⟨1138,1569,12000⟩ (.split 1 ⟨2276,2707,24000⟩ (.stop [(0,1),(2,10),(3,1)])
(.split 5 ⟨121,214,400⟩ (.stop [(0,936),(2,10000),(3,1141),(7,7)])
(.stop [(0,9357),(2,100000),(3,10954),(5,3),(7,69)])))
(.split 5 ⟨121,214,400⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 1 ⟨5414,5845,48000⟩ (.stop [(0,17226),(1,19393),(2,100000),(3,27547),(5,5)])
(.stop [(0,2),(1,5),(3,4)]))
(.stop [(0,2),(1,5),(3,3)]))
(.split 1 ⟨2707,3138,24000⟩ (.split 2 ⟨266,288,400⟩ (.stop [(1,10),(2,50),(3,7),(4,1)])
(.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 4 ⟨14,118,400⟩ (.stop [(0,47),(1,50),(2,200),(3,66),(7,1)])
(.stop [(0,15906),(1,15733),(2,100000),(3,21030),(4,2271),(5,3)]))))
(.stop [(0,4),(1,10),(3,7),(4,1)]))))
(.stop [(0,4),(1,5),(2,25),(3,6)]))
(.stop [(0,1),(1,1),(3,2)])))
(.split 5 ⟨121,214,400⟩ (.stop [(1,3),(3,10)])
(.stop [(1,2),(3,5)])))))
(.split 5 ⟨14,107,200⟩ (.stop [(1,5),(3,4)])
(.stop [(0,4),(1,10),(3,7),(4,1)])))
(.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨50,72,100⟩ (.split 3 ⟨160,264,800⟩ (.stop [(2,10000),(3,62),(4,502),(6,5)])
(.stop [(2,25),(3,2),(4,2)]))
(.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.split 6 ⟨2,51,200⟩ (.split 4 ⟨118,222,400⟩ (.split 5 ⟨28,121,400⟩ (.stop [(0,1),(1,1),(2,10),(3,2)])
(.split 2 ⟨122,144,200⟩ (.stop [(1,1),(2,20),(3,1),(4,1)])
(.split 6 ⟨4,53,400⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,4),(1,5),(2,50),(3,5),(4,2)])
(.split 5 ⟨149,242,800⟩ (.stop [(1,167),(3,1000),(5,1)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,8),(2,100),(3,13),(4,3)])
(.split 1 ⟨2707,3138,24000⟩ (.stop [(0,6),(2,100),(3,9)])
(.stop [(0,11131),(1,18305),(2,100000),(3,17750),(4,7654),(5,6)])))))
(.stop [(0,2),(1,1),(2,10),(3,2),(4,1)]))))
(.split 6 ⟨4,53,400⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,3),(2,100),(3,2),(4,7)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,1),(2,20),(3,1),(4,1)])
(.split 3 ⟨320,424,1600⟩ (.stop [(0,918),(1,987),(2,10000),(3,769),(4,1177),(5,1)])
(.stop [(0,1328),(1,2506),(2,10000),(3,2751),(4,2455),(5,4)]))))
(.stop [(3,1),(4,2)])))
(.stop [(3,1)]))
(.stop [(3,1)]))
(.split 6 ⟨2,51,200⟩ (.split 3 ⟨160,264,800⟩ (.split 4 ⟨118,222,400⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,1),(2,10),(4,1)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,6),(2,100),(3,7),(4,3)])
(.split 6 ⟨4,53,400⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,25),(1,26),(2,200),(3,13),(4,13)])
(.split 2 ⟨266,288,400⟩ (.stop [(1,4),(2,50),(3,3),(4,3)])
(.split 0 ⟨722454,755227,20000000⟩ (.split 5 ⟨121,214,400⟩ (.split 4 ⟨236,340,800⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 6 ⟨8,57,800⟩ (.split 5 ⟨242,335,800⟩ (.stop [(0,12740),(1,10690),(2,100000),(3,17156),(4,3813),(5,9)])
(.split 0 ⟨1444908,1477681,40000000⟩ (.split 2 ⟨554,576,800⟩ (.stop [(1,2),(2,20),(3,1),(4,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,3),(1,2),(2,20),(3,2),(4,1)])
(.split 1 ⟨5414,5845,48000⟩ (.stop [(0,9334),(2,100000),(3,11717),(4,967),(5,7)])
(.split 1 ⟨11259,11690,96000⟩ (.stop [(0,153668),(1,170286),(2,1000000),(3,216351),(4,70929),(5,139)])
(.stop [(0,3544),(1,10000),(3,6107),(4,3567),(5,5)])))))
(.stop [(0,1845),(1,1703),(2,10000),(3,2436),(4,753),(5,2)])))
(.stop [(0,7),(1,5),(2,50),(3,9),(4,2)]))
(.stop [(0,7),(1,20),(3,10),(4,6)]))
(.split 1 ⟨2707,3138,24000⟩ (.split 5 ⟨242,335,800⟩ (.split 1 ⟨5414,5845,48000⟩ (.stop [(0,2),(2,25),(3,2),(4,1)])
(.split 2 ⟨554,576,800⟩ (.stop [(0,8),(1,14),(2,200),(3,15),(4,10)])
(.split 2 ⟨1130,1152,1600⟩ (.stop [(0,113851),(1,104852),(2,1000000),(3,140347),(4,72369),(5,81)])
(.stop [(0,10000),(1,3389),(3,8361),(4,3104),(5,13)]))))
(.stop [(0,1260),(1,2275),(2,10000),(4,4813),(5,3)]))
(.stop [(0,3390),(1,10000),(3,4804),(4,4783),(5,4)])))
(.split 1 ⟨2707,3138,24000⟩ (.stop [(0,1583),(1,1554),(2,10000),(3,1590),(4,1107),(5,1)])
(.stop [(1,2),(4,1)])))
(.stop [(0,62),(1,70),(2,500),(3,67),(4,39)]))))
(.stop [(0,11),(1,14),(2,100),(3,14),(4,8)]))
(.stop [(0,61),(1,94),(2,100),(3,79),(4,56)]))))
(.stop [(0,1),(1,1),(2,20),(4,3)]))
(.split 1 ⟨1138,1569,12000⟩ (.stop [(2,10),(3,2),(4,1)])
(.stop [(1,57043),(3,100000),(4,50181),(5,142)])))
(.stop [(0,2),(1,4),(3,5),(4,4)]))))
(.split 4 ⟨118,222,400⟩ (.split 5 ⟨14,107,200⟩ (.stop [(0,1),(1,5),(3,2),(4,2)])
(.stop [(0,3),(1,10),(3,4),(4,4)]))
(.split 6 ⟨2,51,200⟩ (.split 5 ⟨14,107,200⟩ (.split 4 ⟨340,444,800⟩ (.stop [(0,7),(1,50),(3,13),(4,23)])
(.stop [(0,114),(1,561),(3,208),(4,1000),(5,1)]))
(.stop [(1,1),(4,1)]))
(.stop [(6,1)])))))
(.stop [(3,1)]))
(.split 6 ⟨1,50,100⟩ (.split 4 ⟨7,111,200⟩ (.split 3 ⟨160,264,800⟩ (.split 1 ⟨569,1000,6000⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,4),(2,50),(3,5)])
(.stop [(0,4),(1,10),(3,8),(4,1)]))
(.stop [(0,2),(1,5),(3,4)]))
(.stop [(1,1),(3,2)]))
(.stop [(0,3),(1,8),(3,2),(4,10)]))
(.stop [(3,1)])))))
(.split 5 ⟨7,100,100⟩ (.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 6 ⟨1,50,100⟩ (.split 2 ⟨72,94,100⟩ (.split 2 ⟨144,166,200⟩ (.split 1 ⟨69,500,3000⟩ (.split 2 ⟨288,310,400⟩ (.split 1 ⟨138,569,6000⟩ (.stop [(2,5),(3,1)])
(.split 1 ⟨707,1138,12000⟩ (.stop [(0,2),(2,20),(3,3),(4,1)])
(.split 3 ⟨160,264,800⟩ (.stop [(0,1428),(2,10000),(3,1775),(4,228),(5,1)])
(.stop [(3,1000),(5,1)]))))
(.stop [(0,1),(3,1)]))
(.split 6 ⟨2,51,200⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.stop [(0,10000),(1,1531),(3,5916),(4,410),(5,7)])
(.stop [(0,361),(1,213),(3,1000),(5,1)]))
(.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 2 ⟨288,310,400⟩ (.split 2 ⟨576,598,800⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 0 ⟨361227,394000,10000000⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨569,1000,6000⟩ (.split 6 ⟨4,53,400⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,10000),(1,2827),(3,8274),(5,9)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,1000),(3,846),(5,1)])
(.stop [(0,8785),(1,5395),(3,10000),(4,431),(5,9)])))
(.stop [(0,1),(3,1)]))
(.stop [(1,5),(3,4)]))
(.split 4 ⟨118,222,400⟩ (.split 1 ⟨569,1000,6000⟩ (.split 5 ⟨121,214,400⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,1000),(3,881),(5,1)])
(.split 1 ⟨2707,3138,24000⟩ (.stop [(0,1000),(1,346),(3,900),(4,137),(5,1)])
(.stop [(0,1000),(1,469),(3,934),(4,195),(5,1)])))
(.stop [(0,100000),(1,31935),(3,73416),(4,17157),(5,86)]))
(.stop [(0,1),(1,2),(3,1),(4,1)]))
(.stop [(1,3),(4,10)])))
(.stop [(0,1)])))
(.stop [(0,1)]))
(.stop [(0,1)])))
(.split 4 ⟨7,111,200⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,6),(1,7),(3,20)])
(.stop [(0,2286),(1,3761),(3,10000),(5,9)]))
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,110),(1,400),(3,1000),(4,231),(5,1)])
(.stop [(0,398),(1,545),(3,1000),(4,404),(5,1)]))
(.stop [(1,2),(3,5),(4,2)])))))
(.stop [(0,5),(3,4)])))
(.stop [(0,2),(3,1)]))
(.stop [(0,1)]))
(.stop [(3,1)])))
(.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 6 ⟨1,50,100⟩ (.split 3 ⟨160,264,800⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨69,500,3000⟩ (.stop [(0,1),(3,1)])
(.stop [(0,10000),(1,2163),(3,5015),(4,182),(5,3)]))
(.stop [(0,5),(1,1),(4,4)]))
(.split 1 ⟨69,500,3000⟩ (.stop [(3,1)])
(.stop [(0,20),(1,27),(3,50),(4,11)])))
(.stop [(3,1)])))))
(.split 5 ⟨7,100,100⟩ (.stop [(3,1)])
(.stop [(3,1)])))
(.stop [(3,1)]))
private theorem onceWideChecked : NonStripPart2.Boxes.verify onceWideRows domain onceWideTree=true := by decide +kernel

private theorem onceWideCover (p : State R) (hs : 0<p.s) (box : NormalBox p)
    (hK : 0≤billK p)
    (hdeficit : 0≤billdeficit p)
    (hfull : 0≤billfull p)
    (hsp : 0≤billsp p)
    (hpt : 0≤billpt p)
    (hwidth : 0≤billwidth p)
    (htop : 0≤billtop p)
    (hdt : 0≤billdt p)
    (hmom : 0≤billmom p)
    : False := by
  let u := coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s)
  have eq := normEq p hs
  apply NonStripPart2.Boxes.sound (u:=u) ?_ domain box onceWideTree onceWideChecked
  intro v hv
  simp only [onceWideRows,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validK _ _ _ _ _ _ _ hs (eq.symm ▸ hK)
  · exact validdeficit _ _ _ _ _ _ _ hs (eq.symm ▸ hdeficit)
  · exact validfull _ _ _ _ _ _ _ (eq.symm ▸ hfull)
  · exact validsp _ _ _ _ _ _ _ hs (eq.symm ▸ hsp)
  · exact validpt _ _ _ _ _ _ _ hs (eq.symm ▸ hpt)
  · exact validwidth _ _ _ _ _ _ _ (eq.symm ▸ hwidth)
  · exact validtop _ _ _ _ _ _ _ hs (eq.symm ▸ htop)
  · exact validdt _ _ _ _ _ _ _ hs (eq.symm ▸ hdt)
  · exact validmom _ _ _ _ _ _ _ (eq.symm ▸ hmom)

private def highEmptyRows : List (Poly 7) := [polyK, polydeficit, polyfull, polysp, polypt, polyhigh, polynotonce, polyhighoc, polytop, polydt, polymom]
private def highEmptyTree : NonStripPart2.Boxes.Proof :=
  (.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 2 ⟨25,47,50⟩ (.split 1 ⟨69,500,3000⟩ (.split 5 ⟨7,100,100⟩ (.split 6 ⟨1,50,100⟩ (.split 3 ⟨28,132,400⟩ (.stop [(0,7),(5,3),(10,100)])
(.stop [(0,1),(2,500),(3,24),(4,14)]))
(.stop [(0,10),(3,22),(8,1),(10,100)]))
(.stop [(0,5),(2,50),(3,4),(4,7),(10,26)]))
(.split 3 ⟨28,132,400⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,15),(1,6),(10,40)])
(.stop [(0,200),(1,181),(4,11),(8,1)]))
(.stop [(0,2577),(1,705),(4,15),(5,1661),(8,6),(10,10000)]))
(.split 5 ⟨7,100,100⟩ (.split 6 ⟨1,50,100⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(1,1),(2,20),(3,1)])
(.split 5 ⟨14,107,200⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,2),(2,20),(3,3)])
(.stop [(0,2),(1,4),(2,10),(3,5)]))
(.split 3 ⟨160,264,800⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,1),(2,10),(3,1)])
(.split 6 ⟨2,51,200⟩ (.split 1 ⟨1138,1569,12000⟩ (.split 1 ⟨2276,2707,24000⟩ (.stop [(0,1),(2,10),(3,1)])
(.split 5 ⟨121,214,400⟩ (.stop [(0,634),(2,10000),(3,875),(9,7)])
(.stop [(0,675),(2,10000),(3,875),(9,7)])))
(.split 5 ⟨121,214,400⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 1 ⟨5414,5845,48000⟩ (.split 1 ⟨10828,11259,96000⟩ (.stop [(0,23),(1,35),(2,200),(3,45)])
(.stop [(0,3),(1,4),(2,20),(3,5)]))
(.stop [(0,2),(1,5),(3,4)]))
(.stop [(0,2),(1,5),(3,3)]))
(.stop [(0,1),(1,2),(3,2)]))
(.split 0 ⟨361227,394000,10000000⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 2 ⟨266,288,400⟩ (.stop [(1,10),(2,50),(3,7),(4,1)])
(.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 4 ⟨14,118,400⟩ (.stop [(0,47),(1,50),(2,200),(3,66),(9,1)])
(.stop [(0,118),(1,117),(2,1000),(3,170),(4,18),(6,13)]))))
(.stop [(0,4),(1,10),(3,7),(4,1)]))
(.stop [(0,1),(1,1),(2,2),(3,1)]))))
(.stop [(0,1),(1,1),(3,2)])))
(.split 5 ⟨121,214,400⟩ (.stop [(1,4),(3,20),(6,1)])
(.stop [(1,5),(3,20),(6,1)])))))
(.split 5 ⟨14,107,200⟩ (.stop [(1,5),(3,4),(6,1)])
(.stop [(0,3),(1,10),(3,7),(6,1)])))
(.split 4 ⟨118,222,400⟩ (.split 2 ⟨50,72,100⟩ (.stop [(1,1),(2,20),(3,1),(4,1)])
(.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.split 1 ⟨569,1000,6000⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,1),(2,20),(3,2)])
(.stop [(0,20),(1,40),(2,200),(3,53),(5,7)]))
(.stop [(1,5),(3,4),(5,2),(6,2)]))
(.stop [(1,1),(3,5)]))
(.split 1 ⟨569,1000,6000⟩ (.split 6 ⟨2,51,200⟩ (.split 3 ⟨160,264,800⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,1),(2,20),(3,1),(4,1)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,26),(2,500),(3,31),(4,11)])
(.split 4 ⟨236,340,800⟩ (.split 6 ⟨4,53,400⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,2),(1,2),(2,10),(3,1),(4,1)])
(.split 2 ⟨266,288,400⟩ (.stop [(1,3),(2,20),(3,2),(4,1)])
(.split 0 ⟨361227,394000,10000000⟩ (.split 5 ⟨121,214,400⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 0 ⟨722454,755227,20000000⟩ (.split 6 ⟨8,57,800⟩ (.split 5 ⟨242,335,800⟩ (.stop [(0,13),(1,7),(2,200),(3,22),(5,1),(6,3)])
(.split 2 ⟨554,576,800⟩ (.stop [(1,2),(2,20),(3,1),(4,1)])
(.split 1 ⟨5414,5845,48000⟩ (.stop [(0,6),(2,100),(3,8),(4,1),(6,1)])
(.stop [(0,33),(1,25),(2,500),(3,50),(4,14),(6,12)]))))
(.stop [(0,15),(1,11),(2,100),(3,19),(4,5)]))
(.stop [(0,2),(1,2),(2,20),(3,3),(4,1)]))
(.stop [(0,2),(1,20),(3,10),(4,5),(5,1),(6,3)]))
(.stop [(0,30),(1,32),(2,500),(3,45),(4,30),(6,16)]))
(.stop [(0,2),(1,3),(2,20),(3,3),(4,1)]))))
(.stop [(0,11),(1,20),(3,16),(4,10)]))
(.stop [(0,3),(2,200),(3,15),(4,9),(5,11),(6,6)]))))
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.stop [(1,5),(2,12),(3,20),(4,3),(6,1)])
(.stop [(1,5),(2,20),(3,16),(4,2),(6,1)]))
(.stop [(3,1)])))
(.stop [(0,1),(1,2),(3,2),(4,5)]))
(.stop [(1,50),(3,23),(4,16),(5,5),(6,10)]))))
(.stop [(3,1),(5,1)])))
(.stop [(3,1)]))
(.split 6 ⟨1,50,100⟩ (.split 4 ⟨7,111,200⟩ (.split 3 ⟨160,264,800⟩ (.split 1 ⟨569,1000,6000⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,4),(2,50),(3,5)])
(.stop [(0,4),(1,10),(3,8),(4,1)]))
(.stop [(1,5),(3,3),(4,1),(6,1)]))
(.stop [(1,1),(3,2)]))
(.stop [(1,3),(4,5),(5,1)]))
(.stop [(3,1)])))))
(.split 5 ⟨7,100,100⟩ (.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 1 ⟨69,500,3000⟩ (.split 2 ⟨72,94,100⟩ (.split 2 ⟨144,166,200⟩ (.split 2 ⟨288,310,400⟩ (.split 1 ⟨138,569,6000⟩ (.stop [(2,5),(3,1),(10,1)])
(.split 1 ⟨707,1138,12000⟩ (.stop [(0,1),(2,20),(3,2),(4,1)])
(.split 4 ⟨7,111,200⟩ (.stop [(0,5),(2,50),(3,9)])
(.stop [(0,2),(2,25),(3,3),(4,1)]))))
(.stop [(0,1),(3,1)]))
(.stop [(0,1),(3,1)]))
(.stop [(0,1)]))
(.split 5 ⟨14,107,200⟩ (.stop [(0,87),(3,100),(6,18)])
(.split 6 ⟨1,50,100⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨72,94,100⟩ (.split 2 ⟨144,166,200⟩ (.split 6 ⟨2,51,200⟩ (.split 6 ⟨4,53,400⟩ (.split 2 ⟨288,310,400⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨1138,1569,12000⟩ (.split 6 ⟨8,57,800⟩ (.split 5 ⟨121,214,400⟩ (.split 3 ⟨160,264,800⟩ (.stop [(0,1619),(2,10000),(3,1743),(9,7)])
(.stop [(3,1)]))
(.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 2 ⟨576,598,800⟩ (.split 1 ⟨2276,2707,24000⟩ (.stop [(0,1),(2,5),(3,1)])
(.split 2 ⟨1152,1174,1600⟩ (.split 4 ⟨14,118,400⟩ (.stop [(0,124),(1,118),(2,500),(3,200),(9,1)])
(.stop [(0,1),(2,10),(3,1)]))
(.stop [(0,1),(3,1)])))
(.stop [(0,1)]))))
(.stop [(3,1)])))
(.stop [(0,1),(3,1)]))
(.split 1 ⟨2707,3138,24000⟩ (.split 2 ⟨576,598,800⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 1 ⟨5414,5845,48000⟩ (.split 5 ⟨121,214,400⟩ (.split 6 ⟨8,57,800⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 2 ⟨1152,1174,1600⟩ (.split 3 ⟨1592,1696,6400⟩ (.stop [(0,1)])
(.split 4 ⟨14,118,400⟩ (.stop [(1,100),(3,73),(9,1)])
(.stop [(0,1),(2,20),(3,2),(6,1)])))
(.stop [(0,2),(3,1),(6,1)]))))
(.stop [(3,1)]))
(.stop [(0,1),(3,1)]))
(.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 4 ⟨14,118,400⟩ (.stop [(0,1),(1,2),(3,2)])
(.stop [(0,11),(1,6),(2,100),(3,15),(4,1),(6,4)]))))
(.stop [(3,5),(6,1)])))
(.stop [(0,1),(3,1),(6,2)]))
(.stop [(0,1),(1,2),(3,2)]))
(.stop [(0,1),(3,1),(6,1)]))
(.stop [(6,1)])))
(.split 4 ⟨118,222,400⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 2 ⟨576,598,800⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 6 ⟨8,57,800⟩ (.split 3 ⟨1592,1696,6400⟩ (.stop [(0,1)])
(.split 5 ⟨121,214,400⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,1),(2,10),(3,1)])
(.stop [(0,8),(2,200),(3,18),(4,3),(6,9)]))
(.stop [(0,10),(2,200),(3,14),(4,8),(6,9)])))
(.stop [(0,10),(3,6),(4,2),(6,1)]))
(.stop [(0,1)]))
(.stop [(0,1)]))))
(.split 5 ⟨121,214,400⟩ (.stop [(3,20),(6,3)])
(.stop [(3,5),(4,1),(6,1)])))
(.stop [(4,2),(5,1)])))
(.stop [(0,5),(3,4),(6,1)]))
(.stop [(0,5),(3,4)]))
(.stop [(0,1),(3,1)]))
(.stop [(0,2),(3,2),(6,1)]))
(.stop [(0,1)]))
(.stop [(3,1),(6,2)]))
(.stop [(3,1)])))))
(.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 3 ⟨160,264,800⟩ (.split 6 ⟨1,50,100⟩ (.split 5 ⟨107,200,200⟩ (.split 2 ⟨72,94,100⟩ (.split 6 ⟨2,51,200⟩ (.split 4 ⟨7,111,200⟩ (.split 2 ⟨144,166,200⟩ (.split 2 ⟨288,310,400⟩ (.split 2 ⟨576,598,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 1 ⟨69,500,3000⟩ (.stop [(3,1)])
(.stop [(0,11),(1,11),(2,1),(3,20),(4,1)]))))
(.stop [(0,1)]))
(.stop [(0,1)]))
(.stop [(0,1)]))
(.stop [(0,10),(4,8),(6,1)]))
(.stop [(0,2),(3,1)]))
(.stop [(0,1)]))
(.stop [(0,2),(4,1)]))
(.stop [(3,1)]))
(.stop [(3,50),(6,9)])))))
(.split 5 ⟨7,100,100⟩ (.stop [(3,1)])
(.stop [(3,1)])))
(.stop [(7,1)]))
private theorem highEmptyChecked : NonStripPart2.Boxes.verify highEmptyRows domain highEmptyTree=true := by decide +kernel

private theorem highEmptyCover (p : State R) (hs : 0<p.s) (box : NormalBox p)
    (hK : 0≤billK p)
    (hdeficit : 0≤billdeficit p)
    (hfull : 0≤billfull p)
    (hsp : 0≤billsp p)
    (hpt : 0≤billpt p)
    (hhigh : 0≤billhigh p)
    (hnotonce : 0≤billnotonce p)
    (hhighoc : 0≤billhighoc p)
    (htop : 0≤billtop p)
    (hdt : 0≤billdt p)
    (hmom : 0≤billmom p)
    : False := by
  let u := coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s)
  have eq := normEq p hs
  apply NonStripPart2.Boxes.sound (u:=u) ?_ domain box highEmptyTree highEmptyChecked
  intro v hv
  simp only [highEmptyRows,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validK _ _ _ _ _ _ _ hs (eq.symm ▸ hK)
  · exact validdeficit _ _ _ _ _ _ _ hs (eq.symm ▸ hdeficit)
  · exact validfull _ _ _ _ _ _ _ (eq.symm ▸ hfull)
  · exact validsp _ _ _ _ _ _ _ hs (eq.symm ▸ hsp)
  · exact validpt _ _ _ _ _ _ _ hs (eq.symm ▸ hpt)
  · exact validhigh _ _ _ _ _ _ _ (eq.symm ▸ hhigh)
  · exact validnotonce _ _ _ _ _ _ _ (eq.symm ▸ hnotonce)
  · exact validhighoc _ _ _ _ _ _ _ hs (eq.symm ▸ hhighoc)
  · exact validtop _ _ _ _ _ _ _ hs (eq.symm ▸ htop)
  · exact validdt _ _ _ _ _ _ _ hs (eq.symm ▸ hdt)
  · exact validmom _ _ _ _ _ _ _ (eq.symm ▸ hmom)

private def priceBRows : List (Poly 7) := [polyK, polydeficit, polyfull, polyspPay, polyptPay, polyspPay2, polyptPay2, polynotonce, polylow, polywo, polywt, polytop, polymom, polyball]
private def priceBTree : NonStripPart2.Boxes.Proof :=
  (.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 4 ⟨7,111,200⟩ (.split 2 ⟨25,47,50⟩ (.split 1 ⟨69,500,3000⟩ (.stop [(0,4),(8,5),(12,20)])
(.split 3 ⟨28,132,400⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,185),(1,136),(8,200),(11,1),(12,164)])
(.stop [(0,200),(1,153),(6,129),(8,1),(10,1),(11,1)]))
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,229),(1,200),(8,500),(11,2)])
(.stop [(0,121),(1,162),(4,500),(7,2),(8,188),(11,6)]))))
(.stop [(0,5),(5,2),(8,3)]))
(.split 6 ⟨1,50,100⟩ (.split 3 ⟨28,132,400⟩ (.split 2 ⟨25,47,50⟩ (.split 3 ⟨56,160,800⟩ (.stop [(0,1)])
(.split 1 ⟨69,500,3000⟩ (.stop [(0,13),(2,500),(5,123),(10,8),(11,2)])
(.split 4 ⟨118,222,400⟩ (.split 2 ⟨50,72,100⟩ (.stop [(1,1),(2,10)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,103),(1,21),(2,500),(4,191),(11,2)])
(.stop [(0,35),(1,50),(11,2)])))
(.split 6 ⟨2,51,200⟩ (.split 4 ⟨340,444,800⟩ (.split 3 ⟨216,320,1600⟩ (.stop [(0,1),(1,1),(2,5)])
(.split 2 ⟨50,72,100⟩ (.stop [(1,12),(2,200),(10,3),(11,1)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,9354),(2,100000),(4,40035),(5,4303),(10,679),(11,567),(13,25)])
(.stop [(0,183),(1,274),(2,500),(5,281),(10,60),(11,17),(13,1)]))))
(.split 6 ⟨4,53,400⟩ (.split 4 ⟨784,888,1600⟩ (.split 5 ⟨7,100,100⟩ (.stop [(0,128),(1,293),(2,1000),(10,293),(11,22),(12,759),(13,5)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,3),(1,6),(2,50),(10,6),(11,1)])
(.stop [(0,23),(1,40),(4,500),(10,44),(11,7),(12,274)])))
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,115),(1,73),(2,10000),(10,152),(11,184),(13,3)])
(.stop [(0,148),(1,300),(2,10000),(7,6),(9,2),(10,84),(11,225),(13,1)])))
(.stop [(11,1)])))
(.stop [(11,1)])))))
(.stop [(0,1)]))
(.split 1 ⟨69,500,3000⟩ (.split 1 ⟨138,569,6000⟩ (.stop [(0,7),(8,4),(9,13),(10,39),(12,50),(13,1)])
(.split 5 ⟨7,100,100⟩ (.split 2 ⟨25,47,50⟩ (.stop [(0,235),(2,822),(5,10000),(10,478),(11,27),(13,21)])
(.stop [(0,75),(5,500),(8,8),(10,83),(11,1),(13,4)]))
(.stop [(0,552),(6,10000),(9,274),(10,1161),(11,33)])))
(.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.stop [(13,1)])
(.split 2 ⟨25,47,50⟩ (.split 4 ⟨118,222,400⟩ (.split 5 ⟨121,214,400⟩ (.split 6 ⟨2,51,200⟩ (.stop [(13,1)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(4,10000),(10,310),(11,1),(13,28)])
(.stop [(0,2),(4,500),(13,1)])))
(.split 2 ⟨50,72,100⟩ (.stop [(6,1)])
(.split 3 ⟨160,264,800⟩ (.split 6 ⟨2,51,200⟩ (.split 1 ⟨569,1000,6000⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,54),(2,69),(6,1000),(10,45),(13,3)])
(.stop [(0,19),(1,29),(4,500),(10,41),(13,2)]))
(.stop [(0,1),(1,1),(4,20),(10,1)]))
(.stop [(0,6),(4,1000),(10,3),(11,1)]))
(.stop [(1,2),(4,50),(7,1),(8,3),(10,14)]))))
(.split 6 ⟨2,51,200⟩ (.stop [(0,14),(4,1000),(7,2),(10,92),(11,2),(13,3)])
(.stop [(11,1)])))
(.split 1 ⟨569,1000,6000⟩ (.split 4 ⟨118,222,400⟩ (.split 2 ⟨72,94,100⟩ (.split 2 ⟨144,166,200⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,50),(7,2),(8,14),(10,40),(11,1),(13,3)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,5),(8,1),(10,5)])
(.stop [(0,4),(4,40),(8,1),(10,1)])))
(.stop [(0,5),(8,1),(10,3)]))
(.stop [(0,1)]))
(.stop [(0,3),(10,5)]))
(.stop [(0,7),(7,20),(8,5),(11,1)]))))
(.split 2 ⟨25,47,50⟩ (.split 4 ⟨118,222,400⟩ (.split 2 ⟨50,72,100⟩ (.stop [(1,8),(5,200),(6,115),(11,1)])
(.split 6 ⟨2,51,200⟩ (.stop [(4,1)])
(.split 3 ⟨160,264,800⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,172),(3,719),(4,10000),(5,1921),(11,33)])
(.stop [(0,9),(3,49),(4,200),(11,1)]))
(.stop [(4,100),(7,1),(9,2),(10,11)]))))
(.split 6 ⟨2,51,200⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(10,50),(11,1)])
(.stop [(0,14),(1,100),(3,27),(7,6),(10,50),(11,7)]))
(.stop [(11,1)])))
(.split 6 ⟨2,51,200⟩ (.stop [(0,4),(7,1),(10,5)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,138),(4,500),(9,35),(10,68),(11,4)])
(.stop [(0,7),(7,20),(8,5),(11,1)])))))))
(.stop [(11,1)])))
(.split 5 ⟨7,100,100⟩ (.split 4 ⟨7,111,200⟩ (.stop [(8,1)])
(.stop [(3,67),(7,1),(8,47),(9,200),(10,7),(11,13),(13,7)]))
(.stop [(8,4),(9,20),(10,2),(11,1)])))
(.stop [(8,1)]))
private theorem priceBChecked : NonStripPart2.Boxes.verify priceBRows domain priceBTree=true := by decide +kernel

private theorem priceBCover (p : State R) (hs : 0<p.s) (box : NormalBox p)
    (hK : 0≤billK p)
    (hdeficit : 0≤billdeficit p)
    (hfull : 0≤billfull p)
    (hspPay : 0≤billspPay p)
    (hptPay : 0≤billptPay p)
    (hspPay2 : 0≤billspPay2 p)
    (hptPay2 : 0≤billptPay2 p)
    (hnotonce : 0≤billnotonce p)
    (hlow : 0≤billlow p)
    (hwo : 0≤billwo p)
    (hwt : 0≤billwt p)
    (htop : 0≤billtop p)
    (hmom : 0≤billmom p)
    (hball : 0≤billball p)
    : False := by
  let u := coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s)
  have eq := normEq p hs
  apply NonStripPart2.Boxes.sound (u:=u) ?_ domain box priceBTree priceBChecked
  intro v hv
  simp only [priceBRows,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validK _ _ _ _ _ _ _ hs (eq.symm ▸ hK)
  · exact validdeficit _ _ _ _ _ _ _ hs (eq.symm ▸ hdeficit)
  · exact validfull _ _ _ _ _ _ _ (eq.symm ▸ hfull)
  · exact validspPay _ _ _ _ _ _ _ hs (eq.symm ▸ hspPay)
  · exact validptPay _ _ _ _ _ _ _ hs (eq.symm ▸ hptPay)
  · exact validspPay2 _ _ _ _ _ _ _ hs (eq.symm ▸ hspPay2)
  · exact validptPay2 _ _ _ _ _ _ _ hs (eq.symm ▸ hptPay2)
  · exact validnotonce _ _ _ _ _ _ _ (eq.symm ▸ hnotonce)
  · exact validlow _ _ _ _ _ _ _ (eq.symm ▸ hlow)
  · exact validwo _ _ _ _ _ _ _ hs (eq.symm ▸ hwo)
  · exact validwt _ _ _ _ _ _ _ hs (eq.symm ▸ hwt)
  · exact validtop _ _ _ _ _ _ _ hs (eq.symm ▸ htop)
  · exact validmom _ _ _ _ _ _ _ (eq.symm ▸ hmom)
  · exact validball _ _ _ _ _ _ _ hs (eq.symm ▸ hball)

private def priceQRows : List (Poly 7) := [polyK, polydeficit, polyfull, polyspPay, polyspPay2, polypt, polynotonce, polylow, polywo, polytop, polymom, polyqall]
private def priceQTree : NonStripPart2.Boxes.Proof :=
  (.split 5 ⟨7,100,100⟩ (.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 1 ⟨69,500,3000⟩ (.split 2 ⟨25,47,50⟩ (.split 4 ⟨7,111,200⟩ (.stop [(0,2),(7,3),(10,10)])
(.split 4 ⟨118,222,400⟩ (.stop [(0,286),(2,5300),(4,10000),(5,801),(7,282),(9,17)])
(.stop [(2,116),(4,200),(5,10),(9,1)])))
(.split 4 ⟨7,111,200⟩ (.stop [(0,1),(7,1)])
(.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 2 ⟨72,94,100⟩ (.split 2 ⟨144,166,200⟩ (.split 1 ⟨138,569,6000⟩ (.stop [(0,15),(2,200),(7,7),(8,41),(9,1)])
(.split 2 ⟨288,310,400⟩ (.split 1 ⟨707,1138,12000⟩ (.stop [(0,3),(2,20),(4,16),(5,6),(7,2),(8,2)])
(.split 2 ⟨576,598,800⟩ (.stop [(0,545),(4,10000),(5,633),(7,284),(9,18)])
(.stop [(0,42),(4,500),(5,41),(7,21),(8,6),(9,1)])))
(.stop [(0,5),(5,3),(7,1),(8,3)])))
(.stop [(0,5),(5,3),(7,2),(8,2)]))
(.stop [(0,1)])))))
(.split 2 ⟨25,47,50⟩ (.split 4 ⟨7,111,200⟩ (.split 3 ⟨28,132,400⟩ (.stop [(0,2109),(1,462),(3,10000),(5,91),(7,386),(9,27),(10,5805)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,3),(3,20),(7,7)])
(.stop [(0,37),(1,58),(3,200),(5,25),(7,62),(9,1)])))
(.split 6 ⟨1,50,100⟩ (.split 3 ⟨28,132,400⟩ (.split 3 ⟨56,160,800⟩ (.stop [(0,1)])
(.split 2 ⟨50,72,100⟩ (.split 4 ⟨118,222,400⟩ (.stop [(1,1),(2,10)])
(.split 6 ⟨2,51,200⟩ (.split 6 ⟨4,53,400⟩ (.split 4 ⟨340,444,800⟩ (.stop [(1,1),(2,10),(5,1)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,1),(4,200),(5,10),(9,1)])
(.split 3 ⟨216,320,1600⟩ (.stop [(0,6),(1,81),(2,250),(9,11)])
(.stop [(1,3),(2,1),(4,20),(5,4)]))))
(.stop [(1,7),(2,50),(4,29),(5,2),(9,1)]))
(.stop [(9,1)])))
(.split 2 ⟨122,144,200⟩ (.split 3 ⟨216,320,1600⟩ (.stop [(0,1)])
(.split 6 ⟨2,51,200⟩ (.split 4 ⟨118,222,400⟩ (.stop [(0,1),(1,1),(2,5),(4,1)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,1),(2,6),(4,25),(5,2)])
(.stop [(0,2),(1,1),(3,20),(4,20),(5,4)])))
(.stop [(0,2),(1,1),(3,3),(4,10),(5,2)])))
(.stop [(0,1)]))))
(.split 2 ⟨50,72,100⟩ (.split 4 ⟨118,222,400⟩ (.stop [(1,1),(4,20),(5,1)])
(.split 1 ⟨569,1000,6000⟩ (.stop [(1,2),(2,20),(4,20),(5,5),(8,1)])
(.stop [(1,13),(4,50),(5,14),(8,2)])))
(.split 5 ⟨14,107,200⟩ (.split 6 ⟨2,51,200⟩ (.split 3 ⟨160,264,800⟩ (.split 4 ⟨118,222,400⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,1),(4,20),(5,1)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,5),(4,100),(5,4),(7,1),(8,1)])
(.split 0 ⟨361227,394000,10000000⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,27),(3,148),(4,200),(5,10)])
(.split 5 ⟨28,121,400⟩ (.stop [(3,10),(5,1),(8,7)])
(.split 4 ⟨236,340,800⟩ (.split 4 ⟨472,576,1600⟩ (.stop [(0,1),(3,5),(7,1)])
(.split 1 ⟨2707,3138,24000⟩ (.split 2 ⟨266,288,400⟩ (.stop [(3,1),(4,1)])
(.split 4 ⟨1048,1152,3200⟩ (.stop [(0,6),(3,50),(4,25),(5,1),(7,5)])
(.split 2 ⟨554,576,800⟩ (.stop [(0,1),(3,13),(4,20),(5,1)])
(.split 6 ⟨4,53,400⟩ (.stop [(0,65),(3,535),(4,1000),(5,47),(6,11),(7,5)])
(.stop [(0,3),(3,50),(4,30),(5,4)])))))
(.stop [(0,2),(3,50),(5,1)])))
(.split 6 ⟨4,53,400⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 0 ⟨722454,755227,20000000⟩ (.split 2 ⟨266,288,400⟩ (.stop [(0,3),(4,100),(5,3)])
(.split 4 ⟨576,680,1600⟩ (.stop [(0,519),(3,5221),(4,10000),(5,494),(6,110)])
(.stop [(0,8),(3,80),(4,200),(5,11),(6,2)])))
(.stop [(0,1),(3,9),(4,20),(5,1)]))
(.stop [(0,8),(3,133),(4,200),(5,12),(6,5)]))
(.stop [(0,1),(3,20),(4,16),(5,2)])))))
(.stop [(0,1),(3,20),(4,15),(5,1)]))))
(.stop [(1,1),(3,20),(5,1),(6,1)]))
(.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,3),(2,42),(4,100),(5,9)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,2),(2,5),(4,50),(5,3)])
(.split 4 ⟨340,444,800⟩ (.split 5 ⟨28,121,400⟩ (.stop [(0,4),(3,7),(4,50),(5,3),(8,3)])
(.stop [(0,159),(3,688),(4,5000),(5,327),(6,69)]))
(.stop [(0,1),(4,50),(5,3)]))))
(.split 1 ⟨1569,2000,12000⟩ (.split 1 ⟨3138,3569,24000⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,11),(4,100),(5,12),(8,1)])
(.stop [(0,2),(1,6),(3,50),(4,49),(5,10),(6,2)]))
(.stop [(1,10),(5,7),(6,1),(8,1)]))
(.stop [(1,1),(5,1),(6,2)]))))
(.split 1 ⟨569,1000,6000⟩ (.stop [(3,200),(5,27),(6,3),(7,2),(8,97)])
(.stop [(1,4),(3,20),(5,5),(6,1),(8,6)])))
(.split 4 ⟨118,222,400⟩ (.split 3 ⟨160,264,800⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,4),(3,100),(4,49),(5,9)])
(.stop [(0,1),(3,20),(5,1)]))
(.stop [(3,5),(5,2),(7,1),(8,1)]))
(.stop [(9,1)])))
(.split 6 ⟨2,51,200⟩ (.split 4 ⟨118,222,400⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,3),(2,21),(4,50),(5,4)])
(.split 3 ⟨160,264,800⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,10),(4,200),(5,9),(7,3)])
(.split 5 ⟨121,214,400⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,21),(1,7),(2,62),(3,100),(4,79),(5,12)])
(.split 4 ⟨236,340,800⟩ (.split 4 ⟨472,576,1600⟩ (.stop [(0,3),(1,4),(5,2),(7,5)])
(.split 2 ⟨266,288,400⟩ (.stop [(3,20),(4,16),(5,1)])
(.split 6 ⟨4,53,400⟩ (.split 0 ⟨722454,755227,20000000⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 1 ⟨5414,5845,48000⟩ (.stop [(0,15),(4,200),(5,7),(7,7)])
(.split 5 ⟨242,335,800⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(0,13),(3,95),(4,100),(5,5)])
(.split 2 ⟨554,576,800⟩ (.stop [(3,17),(4,20),(5,1)])
(.stop [(0,617),(3,5676),(4,10000),(5,535),(6,186),(7,93)])))
(.stop [(0,536),(3,4485),(4,10000),(5,505),(6,251),(7,37)])))
(.stop [(0,1),(1,1),(3,20),(5,1)]))
(.stop [(0,5),(3,46),(4,50),(5,3),(7,1)]))
(.stop [(0,2),(3,20),(4,10),(5,3),(7,1)]))))
(.split 6 ⟨4,53,400⟩ (.split 2 ⟨266,288,400⟩ (.stop [(1,1),(4,10),(5,1)])
(.split 5 ⟨242,335,800⟩ (.split 4 ⟨576,680,1600⟩ (.split 0 ⟨722454,755227,20000000⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 1 ⟨5414,5845,48000⟩ (.stop [(0,8),(4,200),(5,7),(7,1)])
(.stop [(0,475),(3,4224),(4,10000),(5,533),(6,215)]))
(.stop [(0,2),(1,1),(3,50),(4,40),(5,4),(6,2)]))
(.stop [(0,1),(3,10),(4,10),(5,1)]))
(.stop [(0,6),(2,54),(4,200),(5,16),(6,7)]))
(.stop [(0,2),(1,1),(2,100),(5,11),(6,3)])))
(.stop [(0,1),(1,2),(5,5)]))))
(.stop [(0,5),(1,2),(3,26),(4,50),(5,4)]))
(.stop [(0,2),(1,5),(5,5),(7,1)])))
(.split 3 ⟨424,528,1600⟩ (.split 3 ⟨848,952,3200⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(5,5),(7,2),(8,10)])
(.split 1 ⟨2707,3138,24000⟩ (.stop [(3,324),(4,500),(5,73),(6,16),(7,24),(8,55)])
(.stop [(3,20),(5,1)])))
(.stop [(1,1),(5,2),(7,1),(8,2)]))
(.stop [(5,1),(8,2)]))))
(.stop [(1,20),(5,13),(6,5)]))
(.stop [(0,25),(1,22),(2,1000),(5,131),(6,17)]))
(.stop [(0,5),(3,50),(5,13),(7,2)])))))
(.stop [(9,1)])))
(.split 1 ⟨569,1000,6000⟩ (.split 4 ⟨7,111,200⟩ (.stop [(0,1),(7,1)])
(.split 6 ⟨1,50,100⟩ (.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 2 ⟨72,94,100⟩ (.split 2 ⟨144,166,200⟩ (.split 5 ⟨14,107,200⟩ (.split 6 ⟨2,51,200⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 2 ⟨288,310,400⟩ (.split 2 ⟨576,598,800⟩ (.split 5 ⟨28,121,400⟩ (.stop [(8,1)])
(.split 0 ⟨361227,394000,10000000⟩ (.split 5 ⟨149,242,800⟩ (.stop [(0,50),(5,9),(6,4),(7,4),(8,35)])
(.split 4 ⟨118,222,400⟩ (.split 3 ⟨1592,1696,6400⟩ (.stop [(0,1)])
(.split 2 ⟨1152,1174,1600⟩ (.split 6 ⟨4,53,400⟩ (.split 0 ⟨722454,755227,20000000⟩ (.split 3 ⟨3288,3392,12800⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(0,13),(4,100),(5,3),(7,1),(8,1)])
(.split 1 ⟨2707,3138,24000⟩ (.split 4 ⟨236,340,800⟩ (.stop [(0,74),(3,100),(5,5),(6,7),(7,57)])
(.stop [(0,13),(3,80),(4,200),(5,11),(6,4),(8,4)]))
(.stop [(6,1)])))
(.stop [(5,15),(6,8),(7,6),(8,50)]))
(.stop [(0,20),(5,6),(6,3),(7,3),(8,18)]))
(.stop [(0,20),(5,14),(6,3),(7,6),(8,11)]))
(.stop [(0,20),(5,6),(6,3),(7,3),(8,17)])))
(.stop [(0,5),(5,3),(6,1),(8,5)])))
(.stop [(0,1)])))
(.stop [(0,1)]))
(.stop [(0,1)]))))
(.stop [(5,7),(6,3),(7,2),(8,20)]))
(.stop [(0,100),(5,51),(7,19),(8,51)]))
(.split 4 ⟨118,222,400⟩ (.split 6 ⟨2,51,200⟩ (.split 5 ⟨121,214,400⟩ (.split 2 ⟨288,310,400⟩ (.split 6 ⟨4,53,400⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 2 ⟨576,598,800⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 3 ⟨1592,1696,6400⟩ (.stop [(0,1)])
(.split 4 ⟨236,340,800⟩ (.stop [(0,50),(5,5),(6,9),(7,47)])
(.stop [(0,21),(4,500),(5,25),(6,17),(7,2)])))
(.stop [(0,1)]))
(.stop [(0,1)]))))
(.stop [(4,100),(5,27),(6,13),(7,10),(8,45)]))
(.stop [(0,20),(5,17),(6,1),(7,7)]))
(.stop [(0,5),(5,2),(6,1),(7,1),(8,3)]))
(.stop [(0,5),(5,5),(6,1),(7,2)]))
(.stop [(0,2),(5,2),(7,1)]))
(.stop [(0,1),(5,2)])))
(.stop [(0,10),(5,3),(6,2),(7,1),(8,5)]))
(.stop [(0,1)])))
(.stop [(9,1)])))
(.stop [(0,17),(6,50),(7,13),(9,3)]))))
(.stop [(5,42),(7,22),(8,50),(9,1)]))
(.stop [(7,1)]))
(.stop [(11,1)]))
private theorem priceQChecked : NonStripPart2.Boxes.verify priceQRows domain priceQTree=true := by decide +kernel

private theorem priceQCover (p : State R) (hs : 0<p.s) (box : NormalBox p)
    (hK : 0≤billK p)
    (hdeficit : 0≤billdeficit p)
    (hfull : 0≤billfull p)
    (hspPay : 0≤billspPay p)
    (hspPay2 : 0≤billspPay2 p)
    (hpt : 0≤billpt p)
    (hnotonce : 0≤billnotonce p)
    (hlow : 0≤billlow p)
    (hwo : 0≤billwo p)
    (htop : 0≤billtop p)
    (hmom : 0≤billmom p)
    (hqall : 0≤billqall p)
    : False := by
  let u := coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s)
  have eq := normEq p hs
  apply NonStripPart2.Boxes.sound (u:=u) ?_ domain box priceQTree priceQChecked
  intro v hv
  simp only [priceQRows,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validK _ _ _ _ _ _ _ hs (eq.symm ▸ hK)
  · exact validdeficit _ _ _ _ _ _ _ hs (eq.symm ▸ hdeficit)
  · exact validfull _ _ _ _ _ _ _ (eq.symm ▸ hfull)
  · exact validspPay _ _ _ _ _ _ _ hs (eq.symm ▸ hspPay)
  · exact validspPay2 _ _ _ _ _ _ _ hs (eq.symm ▸ hspPay2)
  · exact validpt _ _ _ _ _ _ _ hs (eq.symm ▸ hpt)
  · exact validnotonce _ _ _ _ _ _ _ (eq.symm ▸ hnotonce)
  · exact validlow _ _ _ _ _ _ _ (eq.symm ▸ hlow)
  · exact validwo _ _ _ _ _ _ _ hs (eq.symm ▸ hwo)
  · exact validtop _ _ _ _ _ _ _ hs (eq.symm ▸ htop)
  · exact validmom _ _ _ _ _ _ _ (eq.symm ▸ hmom)
  · exact validqall _ _ _ _ _ _ _ hs (eq.symm ▸ hqall)

variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
variable (T : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "D₀" => maxDeg k μ W
local notation "m₀" => minDeg k μ W
local notation "t₀" => (β-m₀-D₀)
local notation "q₀" => price μ w (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0
local notation "Sat" => BottomSaturated T
local notation "ν" => SupportIndexedMarkLawsAndMoments.posSuppMoment w
local notation "Z" => mark5 (w := w) k μ W t₀

private structure Base (p : State R) : Prop where
  sp : 0<p.s
  box : NormalBox p
  kpos : 0≤K p
  top : 0≤p.a-p.α
  dt : 0≤p.k
  vzero : 0≤p.V₀
  moment : 0≤p.M*p.Γ-p.A*(1/2-p.m)+p.s*(p.β-3*p.m)
  deficit : 0≤p.V-p.T*(p.F*p.Q-wing p)
  full : 0≤2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w)
  clip : 0≤p.A*p.V+p.F*(p.q*p.Eall-p.T*p.s)
  wo : 0≤p.b*(p.m-p.c-p.b-p.e)-p.Q*p.e
  wt : 0≤p.b*(p.m-p.c-p.b-p.e)-p.Q*(p.α-p.Q)
  highoc : p.β<3*p.t → 0≤p.b*(p.m-p.c-p.b)-p.s*p.e

private theorem makeBase (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r) : Base S := by
  let p := S
  obtain ⟨wub,gl,gu,xl,xu,bl,qn,kn,_,dt,_,_,_,_,_,v0,_,top,_,_,_,_,mom,_,price,wo,wt,
    _,_,_,_,_,_,_,_,_,spread,defi,_,_,clip,_,full⟩ := finiteUniversalRows T leaf sat q a r guard
  obtain ⟨⟨dl,du⟩,⟨sl,_⟩,_,slope⟩ := score_mass_band T leaf b band
  have su : p.s≤1/6 := leaf.2.1.size.2
  have sp : 0<p.s := by change 23/1000≤p.s at sl; grind only
  have ⟨K0,pay⟩ := HalfSupportToBand0.anchor_payments T leaf q sat
  have ⟨⟨ql,qu⟩,_⟩ := rootBoxes (finiteGraphonTests T leaf sat a.top) (finitePaidMarginal T a.h)
    (show 35/1000≤p.d by change 361227/10000000≤p.d at dl; grind only) du sl su
    (by change 0≤p.A*p.g-2*p.d*p.s at K0; grind only) pay
  have wn : 0≤p.w := (faceKKT_mass_partition k T.face).2.2.2.1
  have ⟨glo,ghi⟩ := ratioBounds sp gl gu
  have ⟨xlo,xhi⟩ := ratioBounds sp xl xu
  have ⟨plo,phi⟩ := ratioBounds (h:=1) sp bl (by dsimp only [State.Q] at qn; grind only)
  have ⟨ulo,uhi⟩ := ratioBounds (v:=p.w) (l:=1/100) (h:=1/2) sp (by grind only) (by grind only)
  have bx : NormalBox p := by
    intro i
    rcases i with _|(_|(_|(_|(_|(_|(_|i))))))
    all_goals simp only [domain,inside,coord] <;> grind only
  have tn : 0≤p.T := (finiteGraphonTests T leaf sat a.top).vertex.interior.signs.2.2.1
  have spr := OrderedRing.mul_le_mul_of_nonneg_left spread tn
  exact ⟨sp,bx,kn,sub_nonneg.mpr top,dt,v0,mom,by dsimp only [wing]; grind only,full,clip,
    sub_nonneg.mpr wo,sub_nonneg.mpr wt,fun hi => by
      have he : high p=true := by unfold high; exact decide_eq_true hi
      rw [he] at price; simp only [ite_true] at price; grind only⟩

/-- Eliminate the two spoke minima only after deriving both bounds on the same pair. -/
private theorem fullMiss (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (r : MainRole) (fr : fork r=true) (guard : StrictRole S (blindMass T) (centerMass T) r)
    (nz : centerMass T=0) (fz : r=.once ∨ flatMass T=0) :
    0≤(S).b*((S).m-(S).c-(S).b-(S).e-(S).w)-(S).Q*((S).e+(S).w) ∧
    0≤(S).b*((S).m-(S).c-(S).b-(S).e-(S).w)-(S).Q*((S).α-(S).Q) := by
  let f := spoke μ W w m₀
  have br : Bridge dg W D₀ t₀ a.j := ⟨a.mid,a.h,a.top,a.hit⟩
  obtain ⟨left,right⟩ := a.booked _ (physicalOnceFlat T leaf sat q br guard)
  have miss : roleMass w (Missed k μ W t₀ (r==.once))=(S).w := by
    rw [missed_mass T]
    change (S).w-centerMass T-(if r==.once then 0 else flatMass T)=(S).w
    rw [nz]; rcases fz with h|h
    · subst r; simp; grind only
    · rw [h]; split <;> grind only
  rw [miss] at left right
  change (0≤r121 ((S).m-(S).c) (S).b (S).e (S).w (S).Q (f a.hmin) (centerMass T) (f a.jmin)) at right
  rw [nz] at right
  have zero : blindMass T=0 := by cases r <;> first | contradiction | exact guard.2.1
  obtain ⟨j,bj,hj⟩ := zeroBlind_neighbors T zero a.topMin
  have pair := a.sumMin _ _ a.topMin bj.1 hj
  obtain ⟨bm,bp⟩ := bottomMass_leaf T leaf
  have ju := spoke_le_one T (bm ▸ bp) j
  have ls : f a.h+f a.j-1≤f a.hmin := by dsimp only [f]; grind only
  let g := finiteGraphonTests T leaf sat a.top
  have bn : 0≤(S).b := Std.le_of_lt (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.2
  have qn := (wingRows g).1
  have ph : 0≤flatMass T := (finiteRoleMasses T leaf).2 ▸ (markedAuxiliaryBounds g).2.1
  have l := OrderedRing.mul_le_mul_of_nonneg_left ls bn
  have top := a.topBill
  have one : (S).e+(S).w≤(S).b*f a.hmin := by dsimp only [r101,f] at left l ⊢; grind only
  have two : (S).α-(S).Q≤(S).b*f a.hmin := by dsimp only [r106,f] at top ⊢; grind only
  have a1 := OrderedRing.mul_le_mul_of_nonneg_left one qn
  have a2 := OrderedRing.mul_le_mul_of_nonneg_left two qn
  dsimp only [r121] at right
  have cost := OrderedRing.mul_nonneg bn right
  constructor <;> grind only

private theorem bandWidth (b : Fin 8) (mem : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (above : 1≤b.val) : 3/1000≤(S).w := by
  have lo := mem.1.1
  match b with
  | 0 => contradiction
  | 1 => change (300000:R)≤100000000*(S).w at lo; grind only
  | 2 => change (600000:R)≤100000000*(S).w at lo; grind only
  | 3 => change (1000000:R)≤100000000*(S).w at lo; grind only
  | 4 => change (1800000:R)≤100000000*(S).w at lo; grind only
  | 5 => change (2700000:R)≤100000000*(S).w at lo; grind only
  | 6 => change (3400000:R)≤100000000*(S).w at lo; grind only
  | 7 => change (4000000:R)≤100000000*(S).w at lo; grind only

/-- Both once orders in physical bands 2 through 8, including the shared lower endpoint. -/
theorem onceWideExcluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (above : 1≤b.val) (o : MiddleOrder) (_ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) .once) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  have f := makeBase T leaf sat q a b band .once guard
  have nz := once_no_centers T leaf sat q guard.1 guard.2.2.2
  have extra := fullMiss T leaf sat q a .once rfl guard nz (.inl rfl)
  have width := bandWidth T b band above
  apply onceWideCover S f.sp f.box
  · exact f.kpos
  · exact f.deficit
  · exact f.full
  · exact extra.1
  · exact extra.2
  · exact sub_nonneg.mpr width
  · exact f.top
  · exact f.dt
  · exact f.moment

/-- In the high order no flat mark can hide any of the missed mass. -/
theorem highEmptyExcluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (ord : StrictOrder S .high)
    (guard : StrictRole S (blindMass T) (centerMass T) .empty) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  have f := makeBase T leaf sat q a b band .empty guard
  have nz := guard.2.2.2.2
  let g := finiteGraphonTests T leaf sat a.top
  have fz := high_means_no_flat g ord
  rw [(finiteRoleMasses T leaf).2] at fz
  have extra := fullMiss T leaf sat q a .empty rfl guard nz (.inr fz)
  have mx := HalfSupportToBands1To8Closure.physicalMixedRow T leaf sat q .high .empty ord guard
  change 0≤(S).b*((S).a+2*(S).w-(S).F)-(S).a*((S).α-(S).Q) at mx
  have oc := f.highoc ord
  have ns : 0≤(S).A*(S).A*((S).D+(S).m)-2*(S).A*((S).c-(S).N-K S)-2*(S).T*(S).a := by
    have ap := g.vertex.interior.signs.1
    have eq := scaleDiv ((S).T*(S).a) ap
    have ineq := OrderedRing.mul_le_mul_of_nonneg_left guard.2.2.2.1 (Std.le_of_lt ap)
    dsimp only [floorH,H₀] at ineq; grind only
  apply highEmptyCover S f.sp f.box
  · exact f.kpos
  · exact f.deficit
  · exact f.full
  · exact extra.1
  · exact extra.2
  · exact sub_nonneg.mpr (Std.le_of_lt ord)
  · exact ns
  · exact oc
  · exact f.top
  · exact f.dt
  · exact f.moment

private def actualN (p : State R) (v : Inputs R) (r : MainRole) := if r=.center then v.n else 0*p.w
private def actualPhi (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :=
  if fork r && !o.toBool then v.phi else 0*p.w

/-- Ten entries of the native list, with the original minimizing probes. -/
def structuralSlice (rows : List (Nat × R)) (r : MainRole) :=
  let first := offset101 r
  (rows.drop 75).take 3 ++ (rows.drop 84).take 1 ++ (rows.drop (first+8)).take 1 ++
  (rows.drop (first+16)).take 3 ++ (rows.drop (first+21)).take 2

private def structuralBills (p : State R) (v : Inputs R) (r : MainRole) (n φ : R) :=
  let once := r==.once
  let B := p.b+n
  let miss := keptMass p n φ once
  let ψ := v.ah+v.aj-1
  let pf := (p.e+miss)/p.b
  let U := upperW p.a p.b p.Q p.w φ (p.w-n) (eta p)
  [(88,r088 p.N (p.c-p.A*p.t) (p.T*B/p.A) p.T p.Q (if once then 2*p.T*p.w else 0)),
   (89,r089 p.t B p.A (p.b/p.q) v.aj p.Q (eta p) miss p.q),
   (90,r090 p.s p.t p.c B p.Q (eta p) miss),
   (97,r097 once (floorH p) p.A p.D p.m),
   (109,r109 (p.m-p.c) p.b p.e p.Q v.ah p.w φ v.aj),
   (117,r117 p.b pf p.e miss),(118,r118 p.e miss p.b pf),(119,r119 ψ pf),
   (122,r122 (basePQ p) U p.b n v.lj v.pq),
   (123,r123 (basePQ p) U p.w p.β p.c n φ v.pq)]

private theorem structuralLayout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    structuralSlice (emitted p (physicalBand b) o r v) r =
      structuralBills p v r (actualN p v r) (actualPhi p v o r) := by
  rw [sameEmitted]; cases r <;> cases o <;> first | contradiction | rfl

private theorem physicalWingColumn (a : ProbePair T) :
    HalfSupportToBands1To8StructuralSections.wingSpread T=(physicalInputs T a).pq := by
  let Z₁ := HalfSupportToBands1To8StructuralSections.mark5Pos k μ W t₀ w
  change (ν).val (fun u => (Z₁ u).kind.Q*(Z₁ u).Δ dg) =
    (ν).val (fun u => (Z u).kind.Q*(Z u).Δ dg)
  apply congrArg (ν).val
  funext u
  have pair (x y : Fin n) :
      dg (HalfSupportToBands1To8StructuralSections.sortPair dg x y).1-
        dg (HalfSupportToBands1To8StructuralSections.sortPair dg x y).2=
      dg (sortPair dg x y).1-dg (sortPair dg x y).2 := by
    dsimp only [sortPair,HalfSupportToBands1To8StructuralSections.sortPair]
    split <;> split <;> grind only
  dsimp only [Z₁,HalfSupportToBands1To8StructuralSections.mark5Pos,
    HalfSupportToBands1To8StructuralSections.mark5,mark5,Mark.Δ]
  repeat' split
  all_goals first | rfl | (dsimp only [Kind.Q]; rw [pair]) | (dsimp only [Kind.Q]; grind only)

/-- R088–090, R097, R109, R117–119 and R122–123 on the same physical assignment. -/
theorem emittedStructuralRows (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z∈structuralSlice (emitted S (physicalBand b) o r (physicalInputs T a)) r, 0≤z.2 := by
  let v := physicalInputs T a
  have ch : (S).Q<(S).α+(S).b := by cases r <;> first | contradiction | exact guard.1
  have fk : 2*(S).A*K S<(S).T*(S).a := by cases r <;> first | contradiction | exact guard.2.2.1
  have zb : blindMass T=0 := by cases r <;> first | contradiction | exact guard.2.1
  have oc : (r==.once)=true → (S).A*((S).D+(S).m)<2*floorH S := by
    intro hit; have eq : r=.once := eq_of_beq hit; subst r; exact guard.2.2.2
  have br : Bridge dg W D₀ t₀ a.j := ⟨a.mid,a.h,a.top,a.hit⟩
  have contact (h) (hd : dg h=D₀) : ∃ j, dg j=t₀ ∧ 0<W h j := by
    obtain ⟨j,bj,hj⟩ := zeroBlind_neighbors T zb hd; exact ⟨j,bj.1,hj⟩
  have ne : actualN S v r=centerMass T := by
    by_cases e : r=.center
    · simp only [actualN,e,ite_true]; rfl
    · have z : centerMass T=0 := by
        cases r <;> first | contradiction | exact guard.2.2.2.2 | exact once_no_centers T leaf sat q guard.1 guard.2.2.2
      simp only [actualN,e,ite_false,Semiring.zero_mul,z]
  have fe : actualPhi S v o r=flatMass T := by
    cases o with
    | low => simp only [actualPhi,fr,MiddleOrder.toBool]; rfl
    | high =>
      have h := high_means_no_flat (finiteGraphonTests T leaf sat a.top) ord
      rw [(finiteRoleMasses T leaf).2] at h
      simp only [actualPhi,fr,MiddleOrder.toBool,h,Semiring.zero_mul]; rfl
  have c88 := HalfSupportToBands1To8StructuralSections.physical_row088 T leaf sat ch fk (r==.once) oc
  have c89 := HalfSupportToBands1To8StructuralSections.physical_row089 T leaf sat ch fk (r==.once) oc br
  have c90 := HalfSupportToBands1To8StructuralSections.physical_row090 T leaf sat ch fk (r==.once) oc
  have c97 : 0≤r097 (r==.once) (floorH S) (S).A (S).D (S).m := by
    cases r <;> first | contradiction | (dsimp only [r097]; have := guard.2.2.2; grind only)
  have c109 := HalfSupportToBands1To8StructuralSections.physical_row109 T leaf sat ch fk a.top a.mid a.hit a.sumMin
  have c122 := HalfSupportToBands1To8StructuralSections.physical_row122 T leaf sat ch contact fk a.top a.leastJ
  have c123 := HalfSupportToBands1To8StructuralSections.physical_row123 T leaf sat ch contact fk
  rw [physicalWingColumn T a] at c122 c123
  let miss := keptMass S (centerMass T) (flatMass T) (r==.once)
  have eq : roleMass w (Missed k μ W t₀ (r==.once))=miss := by
    rw [missed_mass T]
    change (S).w-centerMass T-(if r==.once then 0 else flatMass T)=
      (if r==.once then (S).w-centerMass T else (S).w-centerMass T-flatMass T)
    split <;> grind only
  have bp := (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.2
  have non : 0≤(S).e := (finiteUniversalRows T leaf sat q a r guard).2.2.2.2.2.2.2.2.1
  have mn : 0≤miss := by
    have s := markedAuxiliaryBounds (finiteGraphonTests T leaf sat a.top)
    obtain ⟨c,f⟩ := finiteRoleMasses T leaf
    rw [c,f] at s
    dsimp only [miss,keptMass]; split <;> grind only
  have pair := (a.booked _ (physicalOnceFlat T leaf sat q br guard)).1
  rw [eq] at pair
  have x := shared_fraction bp (show 0≤(S).e from non) mn
    (show (S).e+miss≤(S).b*(v.ah+v.aj-1) from by
      change (S).e+miss≤(S).b*(spoke μ W w m₀ a.h+spoke μ W w m₀ a.j-1)
      dsimp only [r101] at pair; grind only)
  intro z hz
  rw [structuralLayout S v b o r fr,ne,fe] at hz
  simp only [structuralBills,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh]
  · exact c88
  · exact c89
  · exact c90
  · exact c97
  · exact c109
  · exact x.2.1
  · exact x.2.2.1
  · exact x.2.2.2
  · exact c122
  · exact c123

/-- On low empty forks the flat mass may be positive. R129 pays for precisely
the mass omitted by R101/R121, while R106 retains the same flat mass. -/
theorem lowEmptyExcluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (ord : StrictOrder S .low)
    (guard : StrictRole S (blindMass T) (centerMass T) .empty) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  let g := finiteGraphonTests T leaf sat a.top
  have f := makeBase T leaf sat q a b band .empty guard
  have ap := g.vertex.interior.signs.1
  have qp := g.vertex.interior.signs.2.1
  have tn := g.vertex.interior.signs.2.2.1
  have nz := guard.2.2.2.2
  obtain ⟨ce,fe⟩ := finiteRoleMasses T leaf
  have bounds := markedAuxiliaryBounds g
  rw [ce,fe,nz] at bounds
  have fn : 0≤flatMass T := bounds.2.1
  have cap : flatMass T≤(S).w := by grind only
  have wp : 0<(S).w := by
    have sl := (score_mass_band T leaf b band).2.2.2
    have sp := f.sp
    grind only
  have ns : 0≤(S).A*(S).A*((S).D+(S).m)-2*(S).A*((S).c-(S).N-K S)-2*(S).T*(S).a := by
    have eq := scaleDiv ((S).T*(S).a) ap
    have ineq := OrderedRing.mul_le_mul_of_nonneg_left guard.2.2.2.1 (Std.le_of_lt ap)
    dsimp only [floorH,H₀] at ineq; grind only
  have probe :
      0≤(S).b*((S).m-(S).c-(S).b-(S).e-(S).w+flatMass T)-(S).Q*((S).e+(S).w-flatMass T) ∧
      0≤(S).b*((S).m-(S).c-(S).b-(S).e-(S).w+flatMass T)-(S).Q*((S).α-(S).Q+flatMass T) := by
    let fm := flatMass T
    let sp := spoke μ W w m₀
    have br : Bridge dg W D₀ t₀ a.j := ⟨a.mid,a.h,a.top,a.hit⟩
    obtain ⟨left,right⟩ := a.booked _ (physicalOnceFlat T leaf sat q br guard)
    have eq : roleMass w (Missed k μ W t₀ (.empty==MainRole.once))=(S).w-fm := by
      rw [missed_mass T]
      change (S).w-centerMass T-fm=(S).w-fm
      rw [nz]; grind only
    rw [eq] at left right
    change 0≤r121 ((S).m-(S).c) (S).b (S).e ((S).w-fm) (S).Q (sp a.hmin) (centerMass T) (sp a.jmin) at right
    rw [nz] at right
    obtain ⟨j,bj,hj⟩ := zeroBlind_neighbors T guard.2.1 a.topMin
    have near := a.sumMin _ _ a.topMin bj.1 hj
    obtain ⟨bm,bp⟩ := bottomMass_leaf T leaf
    have ju := spoke_le_one T (bm ▸ bp) j
    have h : sp a.h+sp a.j-1≤sp a.hmin := by dsimp only [sp]; grind only
    have bn : 0≤(S).b := Std.le_of_lt (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.2
    have qn := (wingRows g).1
    have ls := OrderedRing.mul_le_mul_of_nonneg_left h bn
    have top := a.topBill
    have one : (S).e+(S).w-fm≤(S).b*sp a.hmin := by dsimp only [r101,sp] at left ls ⊢; grind only
    have two : (S).α-(S).Q+fm≤(S).b*sp a.hmin := by dsimp only [fm,r106,sp] at top ⊢; grind only
    have a1 := OrderedRing.mul_le_mul_of_nonneg_left one qn
    have a2 := OrderedRing.mul_le_mul_of_nonneg_left two qn
    dsimp only [r121] at right
    have cost := OrderedRing.mul_nonneg bn right
    change 0≤(S).b*((S).m-(S).c-(S).b-(S).e-(S).w+fm)-(S).Q*((S).e+(S).w-fm) ∧
      0≤(S).b*((S).m-(S).c-(S).b-(S).e-(S).w+fm)-(S).Q*((S).α-(S).Q+fm)
    constructor <;> grind only
  have p129 := (inherited_branch_rows g).2.2.2.1
  have p130 := (inherited_branch_rows g).2.2.2.2.1
  rw [fe] at p129 p130
  have spre := physical_product_spread T leaf sat
  have spr := OrderedRing.mul_le_mul_of_nonneg_left spre tn
  have ec : (S).q*(S).E=(S).q*(S).Eall-(S).T*(S).b := by
    have id := scaleDiv (S).b qp
    dsimp only [State.E,State.Eall]; grind only
  have ecf := congrArg ((S).F*·) ec
  have pay : 0≤2*(S).A*(S).V+(S).F*((S).q*(S).Eall-(S).T*((S).s+(S).a))+
      (S).T*(S).a*((S).s-(S).α+(S).w)-2*(S).T*(S).F*flatMass T := by
    dsimp only [r129,State.Q,State.a] at p129 spr ⊢; grind only
  have centerIsBridge (u : SupportIndexedMarkLawsAndMoments.PosSupp w) : (Z u).kind=.center → Bridge dg W D₀ t₀ (Z u).i := by
    dsimp only [mark5,sortPair]
    repeat' split
    all_goals dsimp only; grind only [hasTop,hasBot,AnySlot]
  have cheapCenter (u : SupportIndexedMarkLawsAndMoments.PosSupp w) (hc : (Z u).kind=.center) : (observations T a.h).price (Z u).i≤(S).A :=
    physical_bridge_cheap T leaf sat (centerIsBridge u hc)
  have p128 := row128 g (finitePairPrices T a.h) cheapCenter
  have pn : (sample T).Pn dg=0 := by
    have v := markedAuxiliaryBounds g
    rw [ce,nz] at v; grind only
  rw [ce,fe,nz,pn] at p128
  have ddef : 0≤(S).V-(S).T*((S).F*(S).Q-wing S)-3*(S).T*(S).F*flatMass T := by
    dsimp only [r128,wing] at p128 ⊢; grind only
  let o1 := (S).b*((S).m-(S).c-(S).b-(S).e-(S).w)-(S).Q*((S).e+(S).w)
  let o2 := (S).b*((S).m-(S).c-(S).b-(S).e-(S).w)-(S).Q*((S).α-(S).Q)
  let vv := (S).V-(S).T*((S).F*(S).Q-wing S)
  let ff := 2*(S).A*(S).V+(S).F*((S).q*(S).Eall-(S).T*((S).s+(S).a))+
      (S).T*(S).a*((S).s-(S).α+(S).w)
  have tf := OrderedRing.mul_nonneg tn (Std.le_of_lt g.vertex.interior.signs.2.2.2.1)
  have xn := OrderedRing.mul_nonneg (Std.le_of_lt wp) fn
  have qphi := OrderedRing.mul_nonneg (wingRows g).1 fn
  have bn : 0≤(S).b := Std.le_of_lt (selectedCoordinates (HalfSupportToBands1To8.selected T leaf) leaf.2.1).2.2.2.2.2.2
  have h1 : 0≤o1+(S).s*flatMass T := by
    have h := probe.1; dsimp only [o1,State.Q,State.a] at h ⊢; grind only
  have h2 : 0≤o2+(S).b*flatMass T := by
    have h := probe.2; dsimp only [o2]; grind only
  have eq2 : 0≤o2+((S).b-(S).Q)*flatMass T := by dsimp only [o2]; grind only
  have merge {v x v0 m : R} (mul : 0≤m) (x0 : 0≤x)
      (s1 : 0≤v+x*flatMass T) (s2 : 0≤v0-m*flatMass T) : 0≤m*v+x*v0 := by
    have p1 := OrderedRing.mul_nonneg mul s1
    have p2 := OrderedRing.mul_nonneg x0 s2
    grind only
  have s3 : 0≤3*(S).T*(S).F := by grind only
  have s2 : 0≤2*(S).T*(S).F := by grind only
  have spPay := merge s3 (Std.le_of_lt f.sp) h1 (show 0≤vv-3*(S).T*(S).F*flatMass T from ddef)
  have ptPay := merge s3 bn h2 (show 0≤vv-3*(S).T*(S).F*flatMass T from ddef)
  have spPay2 := merge s2 (Std.le_of_lt f.sp) h1 (show 0≤ff-2*(S).T*(S).F*flatMass T from pay)
  have ptPay2 := merge s2 bn h2 (show 0≤ff-2*(S).T*(S).F*flatMass T from pay)
  by_cases order : (S).Q≤(S).b
  · apply priceBCover S f.sp f.box
    · exact f.kpos
    · exact f.deficit
    · exact f.full
    · exact spPay
    · exact ptPay
    · exact spPay2
    · exact ptPay2
    · exact ns
    · exact sub_nonneg.mpr ord
    · exact f.wo
    · exact f.wt
    · exact f.top
    · exact f.moment
    · exact sub_nonneg.mpr order
  · have opp := Std.le_of_lt (Std.not_le.mp order)
    have price := OrderedRing.mul_le_mul_of_nonneg_right opp fn
    have hpt : 0≤o2 := by grind only
    apply priceQCover S f.sp f.box
    · exact f.kpos
    · exact f.deficit
    · exact f.full
    · exact spPay
    · exact spPay2
    · exact hpt
    · exact ns
    · exact sub_nonneg.mpr ord
    · exact f.wo
    · exact f.top
    · exact f.moment
    · exact sub_nonneg.mpr opp

open HalfSupportToBands1To8TailRows143To170 (tailSlice emittedTailRows)

/-- Structural and tail payments hold concurrently on every minimizing pair, not just
on separately chosen witnesses. -/
theorem emittedCombinedRows (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let rows := emitted S (physicalBand b) o r (physicalInputs T a)
    ∀ z∈structuralSlice rows r++tailSlice rows r, 0≤z.2 := by
  dsimp only
  intro z hz; rcases List.mem_append.mp hz with h|h
  · exact emittedStructuralRows T leaf sat q a b o r fr ord guard z h
  · exact emittedTailRows T leaf sat a b o r fr ord guard z h

def Covered (b : Fin 8) (h : HalfIdx) (br : BranchIdx) : Prop :=
  (br.val<3 ∨ (h=.low ∧ 6≤b.val)) ∨ (br=4 ∧ 1≤b.val) ∨ br=3

instance (b : Fin 8) (h : HalfIdx) (br : BranchIdx) : Decidable (Covered b h br) := by
  unfold Covered; infer_instance

/-- Enumerate each native index exactly once, including overlaps between the exclusions. -/
theorem coveredCount :
    ((List.finRange 8).flatMap fun b =>
      ([HalfIdx.low,HalfIdx.high].flatMap fun h =>
        (List.finRange 6).filter (fun br => decide (Covered b h br)))).length=80 := by decide +kernel

/-- Native union; the low cut includes equality, and physical band numbers start at one. -/
theorem excluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (b : Fin 8) (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (S).s (S).w)
    (h : HalfIdx) (br : BranchIdx) (covered : Covered b h br)
    (ord : StrictOrder S (middle h)) (guard : StrictRole S (blindMass T) (centerMass T) (role br)) : False := by
  rcases covered with prior|⟨rfl,upper⟩|rfl
  · exact HalfSupportToBands1To8Closure.excluded54 T leaf sat q b band h br prior ord guard
  · exact onceWideExcluded T leaf sat q b band upper (middle h) ord guard
  · cases h with
    | low => exact lowEmptyExcluded T leaf sat q b band ord guard
    | high => exact highEmptyExcluded T leaf sat q b band ord guard

open EndToEndMasterAssembly HalfSupportToMasterProfileGlue LexSelectedToCutRemainderAndSelected
open WeaklySafeCarrierAndMomentSelection (LexSelected)
open EndToEndBridgeV2 (Leaf4Top)

/-- A remaining-root hypothesis is needed only on the actual dispatcher's uncovered
band, order, and strict role; no covered root, row, or box is an assumption. -/
abbrev RemainingRoots : Prop :=
  ∀ (F : HalfSupportFace), UniqueBottom F → LexSelected F.β (F.μ,F.W) →
    263/182<F.β → Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0 →
    ∀ b : Fin 8, dispatchBand F.profile.s F.profile.w=b.succ →
      AllNineBandsUnifiedStripRefutation.InBand b.succ F.profile.s F.profile.w →
      F.profile.w<495/10000 → 1/2<F.profile.star.q →
      ∀ (h : HalfIdx) (br : BranchIdx), ¬Covered b h br →
        StrictOrder (MarkedToLP.state F.profile) (middle h) →
        StrictRole (MarkedToLP.state F.profile) (blindMass F.equalRowCost) (centerMass F.equalRowCost) (role br) → False

theorem bands1To8Residual_of_remaining (rest : RemainingRoots) : EndToEndMasterAssembly.Bands1To8Residual := by
  intro F uniq lex active
  apply bands1To8StripFeasible_of_refutation F
  intro nz _ top lo hi q
  obtain ⟨b,be⟩ : ∃ b : Fin 8, dispatchBand F.profile.s F.profile.w=b.succ :=
    Fin.cases (motive:=fun i : Fin 9 => i≠0 → ∃ b : Fin 8, i=b.succ)
      (fun z => (z rfl).elim) (fun b _ => ⟨b,rfl⟩) _ nz
  have box := MarkedToLP.selectedScoreMassBox top.1 top.2.1 top.2.2 (Std.le_of_lt Real1033.decimal_enclosure.2)
  have mem : AllNineBandsUnifiedStripRefutation.InBand
      (dispatchBand F.profile.s F.profile.w) F.profile.s F.profile.w :=
    dispatch_mem box.2.1 box.2.2 lo (Std.le_of_lt hi)
  rw [be] at mem
  have sat := HalfSupportToBands1To8Closure.selectedBottomSat F uniq lex top
  obtain ⟨_,h,br,ord,guard,_⟩ := face_bands1To8_upper_band_progress F top sat q b mem
  by_cases done : Covered b h br
  · exact excluded F.equalRowCost top sat q b mem h br done ord guard
  · exact rest F uniq lex active top b be mem hi q h br done ord guard

end Erdos1033.HalfSupportToBands1To8All96Closure
