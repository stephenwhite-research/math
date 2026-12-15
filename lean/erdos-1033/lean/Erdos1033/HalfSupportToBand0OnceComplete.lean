import Erdos1033.HalfSupportToBand0OnceClosure
import Erdos1033.HalfSupportToBands1To8All96Closure
import Erdos1033.HalfSupportToBands1To8MidRows088To140

/-! Band zero, both once orders: the neutral anchor's coupled Jensen bill or its
small numerator separates the same seven physical coordinates. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
noncomputable section
namespace Erdos1033.HalfSupportToBand0OnceComplete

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

private def bill_K (p : State R) : R := K p
private def bill_deficit (p : State R) : R := p.V-p.T*(p.F*p.Q-wing p)
private def bill_full (p : State R) : R := 2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w)
private def bill_sp (p : State R) : R := p.b*(p.m-p.c-p.b-p.e-p.w)-p.Q*(p.e+p.w)
private def bill_pt (p : State R) : R := p.b*(p.m-p.c-p.b-p.e-p.w)-p.Q*(p.α-p.Q)
private def bill_mixed (p : State R) : R := p.b*(p.a+p.w-p.F)-p.a*(p.α-p.Q)
private def bill_cap (p : State R) : R := p.T*p.b-p.q*(p.q*p.t-p.c)
private def bill_dt (p : State R) : R := p.k
private def bill_mom (p : State R) : R := p.M*p.Γ-p.A*(1/2-p.m)+p.s*(p.β-3*p.m)
private def bill_top (p : State R) : R := p.a-p.α
private def bill_den (p : State R) : R := (p.A+2*p.T)*(p.A*p.w+K p)-p.q*p.q*p.w
private def bill_neutral (p : State R) : R := 4*(1-3*p.s)*K p-2*p.T*p.w*(4*(p.c-1+3*p.s)+(49*p.q-25)*(p.a+p.b))-8*p.A*(p.w*p.Eall-p.c*K p)

private structure Common (p : State R) : Prop where
  row_K : 0≤bill_K p
  row_deficit : 0≤bill_deficit p
  row_full : 0≤bill_full p
  row_sp : 0≤bill_sp p
  row_pt : 0≤bill_pt p
  row_mixed : 0≤bill_mixed p
  row_cap : 0≤bill_cap p
  row_dt : 0≤bill_dt p
  row_mom : 0≤bill_mom p
  row_top : 0≤bill_top p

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

private def poly_K : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.c 1) (.c (-1)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem valid_K (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_K (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_K := by
  have eq : s*value (coord d s q G X P U) poly_K=1*bill_K (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_K,bill_K,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_deficit : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 2) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.c 1) (.c (-8)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem valid_deficit (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_deficit (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_deficit := by
  have eq : s*value (coord d s q G X P U) poly_deficit=2*bill_deficit (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_deficit,bill_deficit,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_full : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0))) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 2) (.c 4) (.c 0))) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c 2) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c (-2)) (.c (-8)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c 1) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-1)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c 2) (.c (-4)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem valid_full (d s q G X P U : R)
    (h : 0≤bill_full (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_full := by
  have eq : value (coord d s q G X P U) poly_full=2*bill_full (raw d s q G X P U) := by
    clear h
    dsimp only [poly_full,bill_full,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_sp : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-2)) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem valid_sp (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_sp (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_sp := by
  have eq : s*value (coord d s q G X P U) poly_sp=2*bill_sp (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_sp,bill_sp,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_pt : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem valid_pt (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_pt (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_pt := by
  have eq : s*value (coord d s q G X P U) poly_pt=2*bill_pt (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_pt,bill_pt,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_mixed : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem valid_mixed (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_mixed (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_mixed := by
  have eq : s*value (coord d s q G X P U) poly_mixed=2*bill_mixed (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_mixed,bill_mixed,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_cap : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c (-1))) (.x (.c 0) (.c 0) (.x (.c 0) (.c (-2)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 2) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
private theorem valid_cap (d s q G X P U : R)
    (h : 0≤bill_cap (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_cap := by
  have eq : value (coord d s q G X P U) poly_cap=2*bill_cap (raw d s q G X P U) := by
    clear h
    dsimp only [poly_cap,bill_cap,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_dt : Poly 7 := (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem valid_dt (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_dt (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_dt := by
  have eq : s*value (coord d s q G X P U) poly_dt=1*bill_dt (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_dt,bill_dt,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_mom : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0))) (.x (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem valid_mom (d s q G X P U : R)
    (h : 0≤bill_mom (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_mom := by
  have eq : value (coord d s q G X P U) poly_mom=2*bill_mom (raw d s q G X P U) := by
    clear h
    dsimp only [poly_mom,bill_mom,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_top : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0))
private theorem valid_top (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_top (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_top := by
  have eq : s*value (coord d s q G X P U) poly_top=2*bill_top (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_top,bill_top,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_den : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-6)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.c (-1)) (.c 4) (.c (-3))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c (-1)) (.c 4) (.c (-4))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem valid_den (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_den (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_den := by
  have eq : s*value (coord d s q G X P U) poly_den=1*bill_den (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_den,bill_den,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN hs
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def poly_neutral : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 24) (.c (-8))) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-12)) (.c 8)) (.c 0)) (.c 0)) (.x (.x (.c 4) (.x (.c (-12)) (.c 4) (.c 0)) (.c 0)) (.x (.c (-6)) (.x (.c 18) (.c (-8)) (.c 0)) (.c 0)) (.x (.c 2) (.x (.c (-6)) (.c 4) (.c 0)) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-25)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 93) (.c (-4)) (.c 0)) (.c 0)) (.x (.x (.c 2) (.c 4) (.c 0)) (.c (-98)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 0) (.c 4) (.c 0))) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-25)) (.c 0)) (.x (.c 0) (.c 99) (.c 0)) (.x (.c 0) (.c (-98)) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 25) (.c 0)) (.x (.c 0) (.c (-99)) (.c 0)) (.x (.c 0) (.c 98) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem valid_neutral (d s q G X P U : R) (hs : 0<s)
    (h : 0≤bill_neutral (raw d s q G X P U)) :
    0≤value (coord d s q G X P U) poly_neutral := by
  have eq : 2*s*value (coord d s q G X P U) poly_neutral=1*bill_neutral (raw d s q G X P U) := by
    clear h hs
    dsimp only [poly_neutral,bill_neutral,value,coord,raw,wing,K,State.V,State.V₀,State.F,State.M,State.k,State.Eall,State.Γ,State.Z,State.α,State.a,State.e,State.Q,State.N,State.c,State.t,State.D,State.m,State.β,State.A,State.T]; grind only
  apply cancelNN (show 0<2*s by grind only)
  rw [eq]; exact OrderedRing.mul_nonneg (by grind only) h

private def rows_den : List (Poly 7) := [poly_K, poly_deficit, poly_full, poly_sp, poly_pt, poly_mixed, poly_cap, poly_dt, poly_mom, poly_top, poly_den]
private def tree_den : NonStripPart2.Boxes.Proof :=
  (.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 1 ⟨69,500,3000⟩ (.split 2 ⟨25,47,50⟩ (.split 5 ⟨7,100,100⟩ (.stop [(2,1000),(3,13),(4,13)])
(.stop [(2,20),(4,1)]))
(.split 5 ⟨7,100,100⟩ (.split 3 ⟨28,132,400⟩ (.stop [(10,1)])
(.split 5 ⟨14,107,200⟩ (.stop [(2,5),(3,2),(10,1)])
(.stop [(2,50),(3,9),(4,2),(10,6)])))
(.stop [(3,1),(10,1)])))
(.split 2 ⟨25,47,50⟩ (.split 4 ⟨7,111,200⟩ (.split 1 ⟨569,1000,6000⟩ (.split 3 ⟨28,132,400⟩ (.stop [(1,1)])
(.split 2 ⟨50,72,100⟩ (.stop [(2,1)])
(.split 5 ⟨7,100,100⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,1),(2,20),(3,1)])
(.split 5 ⟨14,107,200⟩ (.stop [(1,1),(2,100),(3,7),(6,3),(10,2)])
(.split 1 ⟨1138,1569,12000⟩ (.split 3 ⟨160,264,800⟩ (.stop [(2,100),(3,3),(6,1)])
(.stop [(2,50),(3,3),(6,1)]))
(.split 4 ⟨14,118,400⟩ (.stop [(1,8),(3,4),(6,1)])
(.split 3 ⟨160,264,800⟩ (.stop [(1,1),(2,10)])
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.stop [(1,1),(3,2)])
(.stop [(1,1),(2,4),(3,2)]))
(.stop [(3,1)])))))))
(.split 3 ⟨160,264,800⟩ (.stop [(1,88),(2,500),(3,99),(10,66)])
(.stop [(1,1),(3,2)])))))
(.stop [(1,1)]))
(.split 3 ⟨28,132,400⟩ (.split 3 ⟨56,160,800⟩ (.stop [(0,1)])
(.split 4 ⟨118,222,400⟩ (.stop [(1,1),(2,8),(10,1)])
(.split 4 ⟨340,444,800⟩ (.stop [(0,1),(1,2),(2,20)])
(.split 1 ⟨569,1000,6000⟩ (.split 4 ⟨784,888,1600⟩ (.stop [(2,200),(4,3),(10,3)])
(.stop [(0,1),(2,50),(4,19)]))
(.split 4 ⟨784,888,1600⟩ (.stop [(1,29),(2,500),(4,8),(10,7)])
(.split 3 ⟨216,320,1600⟩ (.stop [(0,2),(1,8),(2,100),(4,1),(9,3)])
(.stop [(0,1),(1,4),(2,50),(4,19)])))))))
(.split 5 ⟨7,100,100⟩ (.split 4 ⟨118,222,400⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(2,1)])
(.split 2 ⟨122,144,200⟩ (.stop [(1,4),(2,100),(3,3),(4,3)])
(.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.stop [(1,65),(2,2000),(3,132),(4,20),(6,11),(10,81)])
(.stop [(3,1)]))
(.split 1 ⟨1138,1569,12000⟩ (.stop [(2,500),(3,21),(4,7),(10,7)])
(.split 3 ⟨160,264,800⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(2,8),(10,1)])
(.split 5 ⟨121,214,400⟩ (.split 4 ⟨236,340,800⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(1,1),(2,10),(10,1)])
(.split 1 ⟨2707,3138,24000⟩ (.split 5 ⟨242,335,800⟩ (.stop [(1,4),(2,50),(3,7),(10,4)])
(.stop [(1,41),(2,500),(3,40),(4,14),(10,16)]))
(.stop [(1,1)])))
(.split 0 ⟨722454,755227,20000000⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(1,1),(2,20),(10,1)])
(.split 4 ⟨576,680,1600⟩ (.split 5 ⟨242,335,800⟩ (.stop [(1,128),(2,5000),(3,216),(4,161),(6,88),(10,141)])
(.stop [(1,25),(2,1000),(3,38),(4,42),(6,21),(10,23)]))
(.stop [(1,3),(2,200),(3,6),(4,10),(6,4),(10,4)])))
(.stop [(1,1),(2,10),(3,1),(4,1),(10,1)])))
(.stop [(1,1),(2,10),(4,1)])))
(.stop [(1,5),(2,50),(3,4),(4,3),(10,3)]))
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.split 3 ⟨848,952,3200⟩ (.split 5 ⟨242,335,800⟩ (.stop [(1,2),(3,5),(4,1)])
(.split 3 ⟨1696,1800,6400⟩ (.split 5 ⟨577,670,1600⟩ (.stop [(1,15),(2,10),(3,50),(4,8),(6,2)])
(.stop [(1,28),(2,100),(3,55),(4,13)]))
(.stop [(1,1),(3,3)])))
(.stop [(3,1)]))
(.stop [(1,21),(3,50),(4,11)]))
(.stop [(3,1)])))))))
(.stop [(1,8),(3,1),(4,2),(6,1)]))
(.split 4 ⟨340,444,800⟩ (.split 1 ⟨569,1000,6000⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.split 4 ⟨680,784,1600⟩ (.stop [(1,48),(2,1000),(3,58),(4,41),(10,42)])
(.stop [(0,2),(1,15),(2,500),(3,20),(4,19),(10,12)]))
(.stop [(3,1)]))
(.stop [(1,8),(2,200),(4,41),(10,11)]))
(.split 3 ⟨160,264,800⟩ (.stop [(0,14),(1,200),(2,57),(3,31),(4,80),(10,13)])
(.stop [(1,3),(3,1),(4,2)])))
(.split 1 ⟨569,1000,6000⟩ (.split 3 ⟨160,264,800⟩ (.stop [(2,1000),(3,29),(4,124),(10,23)])
(.stop [(3,1),(4,2)]))
(.split 5 ⟨14,107,200⟩ (.stop [(1,28),(2,50),(3,9),(4,30),(10,4)])
(.stop [(1,1),(4,1)])))))
(.stop [(1,4),(4,5)]))))
(.split 3 ⟨28,132,400⟩ (.stop [(10,1)])
(.split 2 ⟨72,94,100⟩ (.split 2 ⟨144,166,200⟩ (.split 5 ⟨7,100,100⟩ (.split 1 ⟨569,1000,6000⟩ (.split 5 ⟨14,107,200⟩ (.stop [(3,1),(10,1)])
(.split 2 ⟨288,310,400⟩ (.split 4 ⟨7,111,200⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(10,1)])
(.split 4 ⟨14,118,400⟩ (.stop [(1,1),(2,100),(3,8),(6,5),(10,7)])
(.split 3 ⟨744,848,3200⟩ (.stop [(10,1)])
(.split 4 ⟨132,236,800⟩ (.stop [(1,2),(2,25),(10,4)])
(.stop [(1,3),(2,50),(10,7)])))))
(.split 5 ⟨121,214,400⟩ (.stop [(1,5),(2,20),(3,17),(6,1),(10,2)])
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨335,428,800⟩ (.stop [(1,196),(2,213),(3,500),(10,85)])
(.stop [(1,2),(3,5),(10,1)]))
(.stop [(3,1)]))))
(.split 4 ⟨118,222,400⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(10,1)])
(.split 3 ⟨744,848,3200⟩ (.stop [(10,1)])
(.split 2 ⟨576,598,800⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(2,25),(10,2)])
(.split 3 ⟨1592,1696,6400⟩ (.stop [(10,1)])
(.split 2 ⟨1152,1174,1600⟩ (.split 0 ⟨722454,755227,20000000⟩ (.split 5 ⟨121,214,400⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 4 ⟨236,340,800⟩ (.split 4 ⟨472,576,1600⟩ (.stop [(1,35),(2,500),(3,21),(4,2),(10,47)])
(.split 3 ⟨3288,3392,12800⟩ (.stop [(10,1)])
(.split 1 ⟨5414,5845,48000⟩ (.stop [(2,100),(3,10),(4,1),(10,8)])
(.split 5 ⟨242,335,800⟩ (.stop [(2,100),(3,5),(6,3),(10,3)])
(.split 0 ⟨1444908,1477681,40000000⟩ (.split 5 ⟨577,670,1600⟩ (.split 4 ⟨1048,1152,3200⟩ (.stop [(1,23),(2,200),(3,32),(4,7),(10,21)])
(.stop [(1,4),(2,500),(3,17),(4,17),(6,14),(10,12)]))
(.stop [(1,25),(2,200),(3,33),(4,11),(10,23)]))
(.stop [(1,1),(2,5),(3,1),(10,1)]))))))
(.split 3 ⟨3288,3392,12800⟩ (.stop [(10,1)])
(.split 5 ⟨242,335,800⟩ (.stop [(2,100),(3,3),(4,4),(6,3),(10,2)])
(.stop [(2,500),(3,10),(4,19),(6,14),(10,7)]))))
(.stop [(4,5),(6,6),(10,8)]))
(.stop [(1,68),(2,500),(3,70),(4,37),(10,63)]))
(.stop [(10,1)]))
(.stop [(10,1)]))))
(.stop [(10,1)]))
(.stop [(10,1)]))))
(.split 5 ⟨121,214,400⟩ (.split 3 ⟨424,528,1600⟩ (.split 3 ⟨848,952,3200⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(3,1)])
(.split 1 ⟨2707,3138,24000⟩ (.split 3 ⟨1696,1800,6400⟩ (.split 2 ⟨576,598,800⟩ (.split 5 ⟨242,335,800⟩ (.stop [(3,1)])
(.split 4 ⟨236,340,800⟩ (.split 5 ⟨577,670,1600⟩ (.stop [(1,5),(3,20),(4,3),(6,1)])
(.stop [(1,19),(3,50),(4,7),(10,6)]))
(.stop [(3,2),(4,1)])))
(.stop [(10,1)]))
(.stop [(3,1)]))
(.stop [(4,1),(6,1)])))
(.stop [(3,1)]))
(.stop [(3,1)]))
(.stop [(1,427),(2,207),(3,1000),(4,198),(10,150)])))
(.stop [(4,2),(10,1)])))
(.stop [(3,4),(10,5)])))
(.stop [(3,2),(4,4),(6,5),(10,8)]))
(.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(10,1)])
(.split 5 ⟨107,200,200⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(10,1)])
(.split 4 ⟨7,111,200⟩ (.stop [(1,5),(3,12),(10,20)])
(.stop [(1,1),(4,2)])))
(.stop [(4,10),(6,1)])))
(.stop [(3,4),(4,1),(6,1)])))
(.stop [(3,5),(4,5),(6,4),(10,10)]))
(.stop [(10,1)])))))
(.split 5 ⟨7,100,100⟩ (.stop [(3,1)])
(.stop [(3,1)])))
(.stop [(3,1)]))
private theorem checked_den : NonStripPart2.Boxes.verify rows_den domain tree_den=true := by decide +kernel

private theorem exclude_den (p : State R) (hs : 0<p.s)
    (box : ∀ i, inside (domain i) (coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s) i))
    (f : Common p) (last : 0≤bill_den p) : False := by
  let u := coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s)
  have eq := normEq p hs
  apply NonStripPart2.Boxes.sound (u:=u) ?_ domain box tree_den checked_den
  intro v hv
  simp only [rows_den,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid_K _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_K)
  · exact valid_deficit _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_deficit)
  · exact valid_full _ _ _ _ _ _ _ (eq.symm ▸ f.row_full)
  · exact valid_sp _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_sp)
  · exact valid_pt _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_pt)
  · exact valid_mixed _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_mixed)
  · exact valid_cap _ _ _ _ _ _ _ (eq.symm ▸ f.row_cap)
  · exact valid_dt _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_dt)
  · exact valid_mom _ _ _ _ _ _ _ (eq.symm ▸ f.row_mom)
  · exact valid_top _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_top)
  · exact valid_den _ _ _ _ _ _ _ hs (eq.symm ▸ last)

private def rows_neutral : List (Poly 7) := [poly_K, poly_deficit, poly_full, poly_sp, poly_pt, poly_mixed, poly_cap, poly_dt, poly_mom, poly_top, poly_neutral]
private def tree_neutral : NonStripPart2.Boxes.Proof :=
  (.split 3 ⟨7,111,100⟩ (.split 3 ⟨14,118,200⟩ (.split 2 ⟨25,47,50⟩ (.split 1 ⟨69,500,3000⟩ (.split 5 ⟨7,100,100⟩ (.stop [(2,1000),(3,13),(4,13)])
(.stop [(2,20),(4,1)]))
(.split 4 ⟨7,111,200⟩ (.split 1 ⟨569,1000,6000⟩ (.split 3 ⟨28,132,400⟩ (.stop [(1,1)])
(.split 2 ⟨50,72,100⟩ (.stop [(2,1)])
(.split 5 ⟨7,100,100⟩ (.split 2 ⟨122,144,200⟩ (.stop [(1,1),(2,20),(3,1)])
(.split 5 ⟨14,107,200⟩ (.stop [(0,2),(2,200),(3,8),(6,7)])
(.split 1 ⟨1138,1569,12000⟩ (.split 3 ⟨160,264,800⟩ (.stop [(2,100),(3,3),(6,1)])
(.stop [(2,50),(3,3),(6,1)]))
(.split 4 ⟨14,118,400⟩ (.stop [(1,8),(3,4),(6,1)])
(.split 3 ⟨160,264,800⟩ (.stop [(1,1),(2,10)])
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.stop [(1,1),(3,2)])
(.stop [(1,1),(2,4),(3,2)]))
(.stop [(3,1)])))))))
(.split 1 ⟨1138,1569,12000⟩ (.stop [(1,1),(2,50),(3,6),(10,2)])
(.stop [(1,20),(2,1),(3,15),(4,2),(10,4)])))))
(.stop [(1,1)]))
(.split 3 ⟨28,132,400⟩ (.split 3 ⟨56,160,800⟩ (.stop [(0,1)])
(.split 4 ⟨118,222,400⟩ (.stop [(1,1),(2,8)])
(.split 4 ⟨340,444,800⟩ (.stop [(0,1),(1,2),(2,20),(4,1)])
(.split 4 ⟨784,888,1600⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,6),(2,500),(3,1),(4,18)])
(.stop [(0,3),(1,6),(2,200),(4,2)]))
(.split 1 ⟨569,1000,6000⟩ (.stop [(0,1),(2,50),(4,15)])
(.split 3 ⟨216,320,1600⟩ (.stop [(0,2),(1,7),(2,100),(4,1),(9,3)])
(.stop [(0,1),(1,3),(2,50),(4,18)])))))))
(.split 5 ⟨7,100,100⟩ (.split 4 ⟨118,222,400⟩ (.split 1 ⟨569,1000,6000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(2,1)])
(.split 2 ⟨122,144,200⟩ (.stop [(1,4),(2,100),(3,3),(4,3)])
(.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1),(2,8)])
(.stop [(1,39),(2,2000),(3,109),(4,15),(6,17),(10,41)]))
(.stop [(3,1)]))
(.split 1 ⟨1138,1569,12000⟩ (.stop [(2,1000),(3,44),(4,13),(10,11)])
(.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1),(2,8)])
(.split 5 ⟨121,214,400⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 4 ⟨236,340,800⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(1,1),(2,20),(10,1)])
(.split 1 ⟨2707,3138,24000⟩ (.split 5 ⟨242,335,800⟩ (.stop [(1,1),(2,50),(3,3),(6,1),(10,1)])
(.stop [(1,39),(2,500),(3,40),(4,14),(10,12)]))
(.stop [(1,1)])))
(.split 0 ⟨722454,755227,20000000⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 2 ⟨266,288,400⟩ (.stop [(2,1)])
(.split 5 ⟨242,335,800⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(2,20),(10,1)])
(.stop [(1,218),(2,10000),(3,448),(4,308),(6,143),(10,169)]))
(.stop [(1,13),(2,500),(3,18),(4,19),(6,8),(10,7)])))
(.stop [(1,875),(2,10000),(3,545),(4,584),(6,183),(10,221)]))
(.stop [(1,1),(2,20),(3,1),(4,1),(10,1)])))
(.stop [(1,2),(2,20),(3,2),(4,1),(10,1)]))
(.stop [(1,8),(2,100),(3,2),(4,5)])))
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.split 3 ⟨848,952,3200⟩ (.split 5 ⟨242,335,800⟩ (.stop [(1,2),(3,5),(4,1)])
(.split 3 ⟨1696,1800,6400⟩ (.split 5 ⟨577,670,1600⟩ (.stop [(1,15),(2,10),(3,50),(4,8),(6,2)])
(.stop [(1,28),(2,100),(3,55),(4,13)]))
(.stop [(1,1),(3,3)])))
(.stop [(3,1)]))
(.stop [(1,21),(3,50),(4,11)]))
(.stop [(3,1)])))))))
(.stop [(1,8),(3,1),(4,2),(6,1)]))
(.split 4 ⟨340,444,800⟩ (.split 1 ⟨569,1000,6000⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.split 2 ⟨50,72,100⟩ (.stop [(2,1)])
(.split 1 ⟨1138,1569,12000⟩ (.stop [(0,2),(2,50),(3,3),(4,2)])
(.split 4 ⟨680,784,1600⟩ (.stop [(1,47),(2,2000),(3,67),(4,67),(6,15),(10,31)])
(.split 3 ⟨320,424,1600⟩ (.stop [(1,2),(2,50),(3,2),(4,2),(10,1)])
(.stop [(1,8),(2,500),(3,15),(4,27),(6,5),(10,4)])))))
(.stop [(3,1)]))
(.split 3 ⟨160,264,800⟩ (.stop [(0,3),(1,3),(2,50),(4,9)])
(.stop [(4,1)])))
(.split 3 ⟨160,264,800⟩ (.stop [(1,250),(2,500),(3,38),(4,105),(6,7),(10,19)])
(.stop [(1,3),(3,1),(4,2)])))
(.split 1 ⟨569,1000,6000⟩ (.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,149),(2,5000),(3,180),(4,848)])
(.stop [(3,1),(4,3)]))
(.stop [(3,1),(4,2)]))
(.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.stop [(0,34),(1,150),(2,500),(3,51),(4,222)])
(.stop [(3,1),(4,1)]))
(.stop [(1,1),(4,1)])))))
(.stop [(1,2),(4,3)])))))
(.split 2 ⟨72,94,100⟩ (.split 3 ⟨28,132,400⟩ (.stop [(0,1)])
(.split 1 ⟨69,500,3000⟩ (.split 5 ⟨7,100,100⟩ (.split 5 ⟨14,107,200⟩ (.stop [(0,1),(2,2),(3,1)])
(.stop [(0,4),(2,20),(3,5),(4,1)]))
(.stop [(0,1),(2,3),(3,1)]))
(.split 2 ⟨144,166,200⟩ (.split 5 ⟨7,100,100⟩ (.split 1 ⟨569,1000,6000⟩ (.split 5 ⟨14,107,200⟩ (.split 3 ⟨160,264,800⟩ (.stop [(3,1),(10,1)])
(.stop [(3,1)]))
(.split 3 ⟨160,264,800⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 2 ⟨288,310,400⟩ (.split 3 ⟨744,848,3200⟩ (.stop [(0,1)])
(.split 2 ⟨576,598,800⟩ (.split 0 ⟨361227,394000,10000000⟩ (.split 3 ⟨1592,1696,6400⟩ (.stop [(0,1)])
(.split 2 ⟨1152,1174,1600⟩ (.split 0 ⟨722454,755227,20000000⟩ (.split 3 ⟨3288,3392,12800⟩ (.split 5 ⟨121,214,400⟩ (.split 4 ⟨7,111,200⟩ (.stop [(2,100000),(3,7580),(6,3674),(10,5619)])
(.split 5 ⟨242,335,800⟩ (.stop [(3,1),(10,3)])
(.stop [(2,359),(3,66),(4,13),(10,500)])))
(.split 1 ⟨1138,1569,12000⟩ (.split 4 ⟨7,111,200⟩ (.stop [(2,8),(10,1)])
(.stop [(2,50),(4,1)]))
(.stop [(10,1)])))
(.split 2 ⟨2304,2326,3200⟩ (.split 5 ⟨121,214,400⟩ (.split 4 ⟨7,111,200⟩ (.split 4 ⟨14,118,400⟩ (.stop [(2,20),(3,3),(6,1)])
(.stop [(1,8),(2,500),(3,20),(6,13)]))
(.split 4 ⟨118,222,400⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(2,20),(3,1)])
(.split 1 ⟨2707,3138,24000⟩ (.split 4 ⟨236,340,800⟩ (.split 4 ⟨472,576,1600⟩ (.stop [(1,13),(2,200),(3,11),(4,1),(10,12)])
(.split 1 ⟨5414,5845,48000⟩ (.stop [(2,50),(3,3),(10,1)])
(.split 5 ⟨242,335,800⟩ (.stop [(2,50),(3,3),(6,1),(10,1)])
(.split 0 ⟨1444908,1477681,40000000⟩ (.split 5 ⟨577,670,1600⟩ (.split 4 ⟨1048,1152,3200⟩ (.stop [(1,13),(2,200),(3,20),(4,6),(6,2),(10,9)])
(.stop [(1,4),(2,500),(3,18),(4,18),(6,14),(10,9)]))
(.stop [(1,21),(2,200),(3,28),(4,9),(10,13)]))
(.stop [(1,1),(2,8),(3,1),(10,1)])))))
(.split 5 ⟨242,335,800⟩ (.stop [(2,500),(3,16),(4,20),(6,15),(10,8)])
(.stop [(2,500),(3,13),(4,20),(6,14),(10,7)])))
(.stop [(4,4),(6,5)])))
(.stop [(4,1)])))
(.split 4 ⟨7,111,200⟩ (.split 4 ⟨14,118,400⟩ (.stop [(1,1),(2,100),(3,8),(6,5)])
(.split 5 ⟨335,428,800⟩ (.stop [(1,57),(2,500),(3,76),(10,34)])
(.stop [(1,7),(2,50),(3,11),(10,4)])))
(.split 4 ⟨118,222,400⟩ (.split 4 ⟨236,340,800⟩ (.stop [(1,53),(2,500),(3,44),(4,31),(10,26)])
(.stop [(4,1)]))
(.stop [(4,1)]))))
(.split 5 ⟨121,214,400⟩ (.split 5 ⟨242,335,800⟩ (.stop [(2,5),(3,50),(4,4),(6,5),(10,41)])
(.stop [(3,3),(10,10)]))
(.split 3 ⟨6680,6784,25600⟩ (.stop [(3,1),(10,3)])
(.split 5 ⟨335,428,800⟩ (.stop [(3,57),(10,200)])
(.stop [(3,1),(10,3)]))))))
(.stop [(3,1),(10,5)]))
(.stop [(3,1),(10,3)])))
(.stop [(0,1)]))
(.stop [(0,1)])))
(.stop [(0,1)])))
(.split 3 ⟨424,528,1600⟩ (.split 5 ⟨121,214,400⟩ (.split 4 ⟨7,111,200⟩ (.stop [(1,17),(2,7),(3,50),(10,4)])
(.split 4 ⟨118,222,400⟩ (.split 2 ⟨288,310,400⟩ (.split 3 ⟨848,952,3200⟩ (.split 1 ⟨1138,1569,12000⟩ (.stop [(3,1)])
(.split 1 ⟨2707,3138,24000⟩ (.split 3 ⟨1696,1800,6400⟩ (.split 5 ⟨242,335,800⟩ (.stop [(3,1)])
(.split 0 ⟨361227,394000,10000000⟩ (.split 4 ⟨236,340,800⟩ (.split 5 ⟨577,670,1600⟩ (.stop [(1,5),(3,20),(4,3),(6,1)])
(.stop [(1,74),(3,200),(4,28),(10,17)]))
(.stop [(3,2),(4,1)]))
(.stop [(1,1),(2,8),(3,2),(4,1),(10,1)])))
(.stop [(3,1)]))
(.stop [(4,1),(6,1)])))
(.stop [(3,1)]))
(.stop [(0,1),(3,1)]))
(.stop [(4,1)])))
(.split 4 ⟨7,111,200⟩ (.split 5 ⟨335,428,800⟩ (.split 3 ⟨848,952,3200⟩ (.split 3 ⟨1696,1800,6400⟩ (.split 3 ⟨3392,3496,12800⟩ (.split 5 ⟨670,763,1600⟩ (.stop [(1,7),(2,3),(3,20),(10,2)])
(.stop [(1,18),(3,50),(4,1),(10,5)]))
(.stop [(1,5),(3,20),(4,1),(6,1)]))
(.stop [(1,1),(3,3)]))
(.stop [(3,1)]))
(.stop [(1,3),(3,8),(10,1)]))
(.split 4 ⟨118,222,400⟩ (.stop [(1,207),(2,119),(3,500),(4,96),(10,57)])
(.stop [(4,1)]))))
(.stop [(3,1)]))))
(.stop [(3,2),(4,3),(6,4),(10,5)]))
(.split 3 ⟨160,264,800⟩ (.split 5 ⟨107,200,200⟩ (.split 3 ⟨320,424,1600⟩ (.stop [(0,1)])
(.split 4 ⟨7,111,200⟩ (.stop [(1,9),(3,34),(4,1),(10,50)])
(.stop [(0,1),(1,1),(4,2)])))
(.stop [(0,2),(4,1)]))
(.stop [(3,4),(4,1),(6,1)])))
(.stop [(3,5),(4,6),(6,5),(10,8)]))))
(.stop [(0,1)])))
(.split 5 ⟨7,100,100⟩ (.stop [(3,1)])
(.stop [(3,1)])))
(.stop [(3,1)]))
private theorem checked_neutral : NonStripPart2.Boxes.verify rows_neutral domain tree_neutral=true := by decide +kernel

private theorem exclude_neutral (p : State R) (hs : 0<p.s)
    (box : ∀ i, inside (domain i) (coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s) i))
    (f : Common p) (last : 0≤bill_neutral p) : False := by
  let u := coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s)
  have eq := normEq p hs
  apply NonStripPart2.Boxes.sound (u:=u) ?_ domain box tree_neutral checked_neutral
  intro v hv
  simp only [rows_neutral,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid_K _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_K)
  · exact valid_deficit _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_deficit)
  · exact valid_full _ _ _ _ _ _ _ (eq.symm ▸ f.row_full)
  · exact valid_sp _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_sp)
  · exact valid_pt _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_pt)
  · exact valid_mixed _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_mixed)
  · exact valid_cap _ _ _ _ _ _ _ (eq.symm ▸ f.row_cap)
  · exact valid_dt _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_dt)
  · exact valid_mom _ _ _ _ _ _ _ (eq.symm ▸ f.row_mom)
  · exact valid_top _ _ _ _ _ _ _ hs (eq.symm ▸ f.row_top)
  · exact valid_neutral _ _ _ _ _ _ _ hs (eq.symm ▸ last)

open HalfSupportToBand0OnceClosure
open HalfSupportToBands1To8MidRows088To140 (midSlice)

private theorem picked {L : List (Nat × R)} (signed : ∀ z∈L, 0≤z.2)
    {i : Nat} {z : Nat × R} (hit : L[i]?=some z) : 0≤z.2 :=
  signed z (List.mem_of_getElem? hit)

private def num (p : State R) (u : R) :=
  larger (p.T*(p.A*u+K p)) (p.q*p.q*u-p.A*(p.A*u+K p))

private def target (p : State R) (v : Inputs R) (u : R) :=
  p.T*u*(p.c-1+3*p.s+(v.O_act-v.R_act))+p.A*(u*p.Eall-p.c*K p)

private theorem fourReads (p : State R) (v : Inputs R) (o : MiddleOrder) :
    let rows := onceTail (emitted p .b0 o .once v)
    let u := p.w-0*p.w
    rows[6]?=some (149,r149 v.R_act p.a (p.b+0*p.w)) ∧
    rows[9]?=some (152,r152 p.A v.O_act v.R_act) ∧
    rows[11]?=some (154,r154 p.s (v.O_act-v.R_act)) ∧
    rows[20]?=some (161,r161 p.T (K p) (v.O_act-v.R_act) (p.A*u+K p)
      (num p u) (pos (target p v u))) := by
  cases o <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem fourSigns (p : State R) (v : Inputs R) (o : MiddleOrder)
    (signed : ∀ z∈onceTail (emitted p .b0 o .once v), 0≤z.2) :
    p.a+p.b≤v.R_act ∧ v.R_act≤p.A*v.O_act ∧ v.O_act-v.R_act≤1-3*p.s ∧
      num p p.w*pos (target p v p.w)≤p.T*K p*(v.O_act-v.R_act)*(p.A*p.w+K p) := by
  obtain ⟨i,j,k,l⟩ := fourReads p v o
  have f := picked signed i; have g := picked signed j
  have h := picked signed k; have t := picked signed l
  simp only [r149,r152,r154,r161,Semiring.zero_mul,Semiring.add_zero,
    show p.w-0=p.w by grind only] at f g h t
  grind only

/-- Ignore only the extra leading wedge row when selecting the shared mid positions. -/
def onceMid (ls : List (Nat × R)) := midSlice (ls.drop 1) .once

private theorem midLayout (p : State R) (v : Inputs R) (o : MiddleOrder) :
    onceMid (emitted p .b0 o .once v)=
      midSlice (emitted p (Leaf4Bands1To8.physicalBand 0) o .once v) .once := by
  cases o <;> rfl

private theorem mid119 (p : State R) (v : Inputs R) (o : MiddleOrder)
    (signed : ∀ z∈onceMid (emitted p .b0 o .once v), 0≤z.2) :
    (p.e+p.w)/p.b≤v.ah+v.aj-1 := by
  have read : (onceMid (emitted p .b0 o .once v))[23]?=
      some (119,r119 (v.ah+v.aj-1) ((p.e+(p.w-0*p.w))/p.b)) := by cases o <;> rfl
  have s := picked signed read
  simp only [r119,Semiring.zero_mul,show p.w-0=p.w by grind only] at s
  grind only

private theorem doubleFee {T den ν z k t a q w : R} (tp : 0<T) (dp : 0<den)
    (lower : q*q*w-a*den≤ν) (bound : ν*pos t≤T*k*z*den) :
    0≤(a+2*T)*den-q*q*w ∨ 2*t≤k*z := by
  by_cases small : q*q*w≤(a+2*T)*den
  · left; grind only
  right
  have floor : 2*T*den≤ν := by grind only
  have rate : 0≤pos t ∧ t≤pos t := by unfold pos; split <;> constructor <;> grind only
  have step := OrderedRing.mul_le_mul_of_nonneg_right floor rate.1
  have recover := cancelNN (OrderedRing.mul_pos tp dp)
    (show 0≤(T*den)*(k*z-2*pos t) by grind only)
  grind only

private theorem neutralLower {q h r o : R} (ap : 0<1-q) (qn : 0≤q)
    (hn : 0≤h) (low : h≤r) (high : r≤(1-q)*o) :
    (49*q-25)*h≤4*(o-r) := by
  have sq : 0≤(7*q-5)*(7*q-5) := by
    by_cases h : 0≤7*q-5
    · exact OrderedRing.mul_nonneg h h
    · have nn : 0≤5-7*q := by grind only
      have := OrderedRing.mul_nonneg nn nn; grind only
  have tan := OrderedRing.mul_nonneg sq hn
  have pay := OrderedRing.mul_le_mul_of_nonneg_left low qn
  apply Std.not_lt.mp; intro bad
  have impossible := OrderedRing.mul_lt_mul_of_pos_left bad ap
  grind only

/-- If the coupled neutral fee is at least twice the baseline, the true
neutral anchor must pay twice its target. The affine tangent removes the
remaining ordinary-anchor variable without dividing by the price gap. -/
private theorem splitBills (p : State R) (v : Inputs R) (o : MiddleOrder)
    (signed : ∀ z∈onceTail (emitted p .b0 o .once v), 0≤z.2)
    (ap : 0<p.A) (qn : 0≤p.q) (tp : 0<p.T) (wp : 0<p.w)
    (kn : 0≤K p) (hn : 0≤p.a+p.b) : 0≤bill_den p ∨ 0≤bill_neutral p := by
  obtain ⟨r149,r152,r154,jensen⟩ := fourSigns p v o signed
  have dn : 0<p.A*p.w+K p := by have := OrderedRing.mul_pos ap wp; grind only
  have lower : p.q*p.q*p.w-p.A*(p.A*p.w+K p)≤num p p.w := by
    unfold num larger; split <;> grind only
  rcases doubleFee tp dn lower jensen with small|twice
  · exact .inl small
  right
  have floor := neutralLower ap qn hn r149 r152
  have tnn := Std.le_of_lt (OrderedRing.mul_pos tp wp)
  have weighted := OrderedRing.mul_le_mul_of_nonneg_left floor tnn
  have capped := OrderedRing.mul_le_mul_of_nonneg_left r154 kn
  dsimp only [target] at twice
  dsimp only [bill_neutral]
  grind only

variable {n : Nat} {μ : Fin n → R} {one : fsum μ=1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)}
  (T : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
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

/-- All 33 common mid occurrences on the same Band 0 probe, before exclusion. -/
theorem onceMid_signed (leaf : Leaf) (sat : Sat) (a : ProbePair T) (o : MiddleOrder)
    (ord : StrictOrder S o) (guard : StrictRole S (blindMass T) (centerMass T) .once) :
    ∀ z∈onceMid (emitted S .b0 o .once (physicalInputs T a)), 0≤z.2 := by
  rw [midLayout]
  exact HalfSupportToBands1To8MidRows088To140.emittedMidRows T leaf sat a 0 o .once rfl ord guard

/-- The noncenter R126 is one row later in the Band 0 table. -/
theorem once126_signed (leaf : Leaf) (sat : Sat) (a : ProbePair T) (o : MiddleOrder)
    (ord : StrictOrder S o) (guard : StrictRole S (blindMass T) (centerMass T) .once) :
    ∃ c : R, (emitted S .b0 o .once (physicalInputs T a))[111]?=some (126,c) ∧ 0≤c := by
  have eq (p : State R) (v : Inputs R) (half : MiddleOrder) :
      (emitted p .b0 half .once v)[111]?=
      (emitted p (Leaf4Bands1To8.physicalBand 0) half .once v)[110]? := by cases half <;> rfl
  rw [eq]
  exact HalfSupportToBands1To8MidRows088To140.emittedNoncenter126 T leaf sat a 0 o .once
    (.inr rfl) ord guard

private theorem strongCuts (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (o : MiddleOrder) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) .once) :
    0≤bill_sp S ∧ 0≤bill_pt S := by
  let f := spoke μ W w m₀
  have br : Bridge dg W D₀ t₀ a.j := ⟨a.mid,a.h,a.top,a.hit⟩
  have budget := (a.booked _ (physicalOnceFlat T leaf sat q br guard)).2
  have nz := once_no_centers T leaf sat q guard.1 guard.2.2.2
  have miss : roleMass w (Missed k μ W t₀ (MainRole.once==MainRole.once))=(S).w := by
    rw [missed_mass T]
    change (S).w-centerMass T-0=(S).w
    rw [nz]; grind only
  rw [miss] at budget
  change 0≤r121 ((S).m-(S).c) (S).b (S).e (S).w (S).Q (f a.hmin) (centerMass T) (f a.jmin) at budget
  rw [nz] at budget
  obtain ⟨j,bj,hj⟩ := zeroBlind_neighbors T guard.2.1 a.topMin
  have pair := a.sumMin _ _ a.topMin bj.1 hj
  obtain ⟨bm,bp⟩ := bottomMass_leaf T leaf
  have ju := spoke_le_one T (bm ▸ bp) j
  have ls : f a.h+f a.j-1≤f a.hmin := by dsimp only [f]; grind only
  have mid := mid119 S (physicalInputs T a) o (onceMid_signed T leaf sat a o ord guard)
  change ((S).e+(S).w)/(S).b≤f a.h+f a.j-1 at mid
  have positive : 0<(S).b := bp
  have bn := Std.le_of_lt positive
  have one := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans mid ls) bn
  rw [Field.div_mul_cancel (Ne.symm (Std.ne_of_lt positive))] at one
  have g := finiteGraphonTests T leaf sat a.top
  have qn := (wingRows g).1
  have ph : 0≤flatMass T := (finiteRoleMasses T leaf).2 ▸ (markedAuxiliaryBounds g).2.1
  have top := a.topBill
  have two : (S).α-(S).Q≤(S).b*f a.hmin := by dsimp only [r106,f] at top ⊢; grind only
  have a1 := OrderedRing.mul_le_mul_of_nonneg_left one qn
  have a2 := OrderedRing.mul_le_mul_of_nonneg_left two qn
  dsimp only [r121] at budget
  have cost := OrderedRing.mul_nonneg bn budget
  constructor <;> dsimp only [bill_sp,bill_pt] <;> grind only

private theorem onFace (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (o : MiddleOrder) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) .once) :
    let p := S
    0<p.s ∧ (∀ i, inside (domain i) (coord p.d p.s p.q (p.g/p.s) (p.x/p.s) (p.b/p.s) (p.w/p.s) i)) ∧
    Common p ∧ (0≤bill_den p ∨ 0≤bill_neutral p) := by
  let p := S
  obtain ⟨a⟩ := probes_exist T leaf
  have bx := (HalfSupportToBand0.state_and_prefix T leaf q wedge sat).1
  have uv := finiteUniversalRows T leaf sat q a .once guard
  obtain ⟨_,gl,gu,xl,xu,bl,qn,kn,_,dn,_,_,_,_,_,_,_,top,_,_,_,_,mom,_,_,_,_,
      _,_,_,_,_,_,_,_,_,spread,defi,_,_,_,_,full⟩ := uv
  have sp : 0<p.s := by have := bx.mass.1; grind only
  have ap : 0<p.A := by have := bx.price.2; dsimp only [State.A]; grind only
  have tp : 0<p.T := by change 0<2*q₀-1; grind only
  have wp : 0<p.w := by have := bx.neither.1; grind only
  have hn : 0≤p.a+p.b := by
    have := bx.mixed.1; have := wedge.2
    dsimp only [State.a]; grind only
  obtain ⟨hs,ht⟩ := strongCuts T leaf sat q a o ord guard
  have mx := HalfSupportToBands1To8Closure.physicalMixedRow T leaf sat q o .once ord guard
  have mul := OrderedRing.mul_le_mul_of_nonneg_left spread (Std.le_of_lt tp)
  have cap := once_bridge_price_cap T leaf sat q guard
  refine ⟨sp,normBox bx leaf.2.1.size.2 sp wedge gl gu xl xu bl qn,?_,?_⟩
  · refine ⟨kn,?_,full,hs,ht,?_,?_,dn,mom,?_⟩
    · dsimp only [bill_deficit,wing]; grind only
    · change 0≤p.b*(p.a+p.w-p.F)-p.a*(p.α-p.Q)
      change 0≤p.b*(p.a+1*p.w-p.F)-p.a*(p.α-p.Q) at mx
      simpa only [Semiring.one_mul] using mx
    · dsimp only [bill_cap]; grind only
    · dsimp only [bill_top]; grind only
  · apply splitBills p (physicalInputs T a) o (onceTail_signed T leaf sat a o ord guard) ap _ tp wp kn hn
    change 0≤q₀; grind only

/-- Both order roots are excluded by the same two alternatives on the original finite face. -/
theorem once_excluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (o : MiddleOrder) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) .once) : False := by
  obtain ⟨sp,bx,common,small|doubled⟩ := onFace T leaf sat q wedge o ord guard
  · exact exclude_den S sp bx common small
  · exact exclude_neutral S sp bx common doubled

open HalfSupportToMasterProfileGlue EndToEndMasterAssemblyV2

theorem once2Residual : Once2Residual := by
  intro F unique lex _active leaf strip h ord guard
  have sat := HalfSupportToBands1To8Closure.selectedBottomSat F unique lex leaf
  have wedge := HalfSupportToBand0NonforkAll6.slopes_of_inBand0
    (p:=MarkedToLP.state F.profile) strip.2.1
  exact once_excluded F.equalRowCost leaf sat strip.2.2.2 wedge (Leaf4Bands1To8.middle h) ord guard

theorem hBand0 : EndToEndMasterAssembly.Band0Residual := band0_of_once2 once2Residual

end Erdos1033.HalfSupportToBand0OnceComplete

namespace Erdos1033.HalfSupportToBand0Complete

theorem once2Residual : HalfSupportToBand0OnceClosure.Once2Residual :=
  HalfSupportToBand0OnceComplete.once2Residual

theorem hBand0 : EndToEndMasterAssembly.Band0Residual :=
  HalfSupportToBand0OnceComplete.hBand0

end Erdos1033.HalfSupportToBand0Complete
