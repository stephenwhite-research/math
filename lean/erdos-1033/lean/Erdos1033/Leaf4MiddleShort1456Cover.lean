import Erdos1033.HalfSupportToMiddleShortBridge

/-! Continuous rational boxes for the middle-short score window. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section
namespace Erdos1033.Leaf4MiddleShort1456Cover
open Lean.Grind MasterGlue Leaf4RawBills StepKKTToLeaf4MiddleShort
open HalfSupportToMiddleShortBridge
open SlotBounds.Check NonStrip.SlotField NonStripPart2.Boxes
attribute [local instance] Ring.intCast Semiring.natCast

private def coords (d s q X G P U : R) : Nat → R
  | 0 => d | 1 => s | 2 => q | 3 => X | 4 => G | 5 => P | 6 => U | _ => 0

private def raw (d s q X G P U : R) : State R :=
  ⟨d,s,q,s*G,s*X,s*P,s*(1-U)⟩

private theorem cancelNN {s z : R} (sp : 0<s) (h : 0≤s*z) : 0≤z := by
  apply Std.not_lt.mp; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_left bad sp; grind only

private theorem scaleDiv (v : R) {s : R} (sp : 0<s) : s*(v/s)=v := by
  rw [CommSemiring.mul_comm, Field.div_mul_cancel (Ne.symm (Std.ne_of_lt sp))]

private def Y (d X : R) := X+1/2-d
private def e (d G : R) := G-2*d
private def C (d s G : R) := (3/2-d)*s-d-s*G
private def V (d s q X : R) := X*(q-3*s)-d
private def Z (d s q X : R) := q/2-s*((3/2-d)+(1-q)*X)
private def L (d s q X G : R) := V d s q X-(2*X-G)*Z d s q X
private def ga (d s q G : R) := 1/2-(3/2-d)*s-q*(1/2-d-s*G)
private def E (d s q G : R) := 3*s-(1-q)+ga d s q G
private def N (d s X G : R) := d+s*(2*G-X)
private def l0 (d s X : R) := d+3*s*X
private def tangent (q : R) := 3-2*q-20/7+(100/49)*q

private theorem simpleTangent {q l s v ex : R} (qp : 0<q)
    (ln : 0≤l) (sn : 0≤s)
    (h : q*(1-q)*l*ex≤(2*q-1)*(1-q)*l*s+2*q*q*s*v) :
    0≤tangent q*s*l+2*q*s*v-(1-q)*l*ex := by
  have sq : 0≤(10*q-7)*(10*q-7) := by
    rcases Std.le_total (a:=0) (b:=10*q-7) with p|p
    · exact OrderedRing.mul_nonneg p p
    · have := OrderedRing.mul_nonneg_of_nonpos_of_nonpos p p; grind only
  have hsq := OrderedRing.mul_nonneg sq (OrderedRing.mul_nonneg ln sn)
  apply cancelNN qp; dsimp only [tangent]; grind only

private theorem spokeBig {b Q w h j e y c : R} (bn : 0≤b) (wn : 0≤w) (sw : w≤Q)
    (ju : j≤1) (pay : e≤b*(h+j-1)) (top : y≤b*h)
    (budget : b+e+Q*h+w*j≤c) :
    0≤b*(c-b-e)-(w*b+Q*e) ∧
      0≤b*(c-b-e)-(w*(b+e)+(Q-w)*y) := by
  have bbud := OrderedRing.mul_le_mul_of_nonneg_left budget bn
  have both := OrderedRing.mul_le_mul_of_nonneg_left pay wn
  have dif : 0≤Q-w := by grind only
  have hfloor : e≤b*h := by
    have := OrderedRing.mul_le_mul_of_nonneg_left ju bn; grind only
  have f1 := OrderedRing.mul_le_mul_of_nonneg_left hfloor dif
  have f2 := OrderedRing.mul_le_mul_of_nonneg_left top dif
  constructor <;> grind only

private theorem spokeSmall {b Q w h j e c : R} (bn : 0≤b) (qn : 0≤Q) (sw : Q≤w)
    (hu : h≤1) (pay : e≤b*(h+j-1)) (budget : b+e+Q*h+w*j≤c) :
    0≤b*(c-b-e)-(Q*b+w*e) := by
  have bbud := OrderedRing.mul_le_mul_of_nonneg_left budget bn
  have both := OrderedRing.mul_le_mul_of_nonneg_left pay qn
  have hfloor : e≤b*j := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hu bn; grind only
  have f := OrderedRing.mul_le_mul_of_nonneg_left hfloor (show 0≤w-Q by grind only)
  grind only

private theorem spokeMixed {b Q w h j e y c : R} (bn : 0≤b) (qn : 0≤Q) (wn : 0≤w)
    (hu : h≤1) (pay : e≤b*(h+j-1)) (top : y≤b*h) (budget : b+e+Q*h+w*j≤c) :
    0≤b*(c-b-e)-(Q*y+w*e) := by
  have bbud := OrderedRing.mul_le_mul_of_nonneg_left budget bn
  have hfloor : e≤b*j := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hu bn; grind only
  have := OrderedRing.mul_le_mul_of_nonneg_left top qn
  have := OrderedRing.mul_le_mul_of_nonneg_left hfloor wn
  grind only

private def row0 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row0Valid (d s q X G P U : R) (h : 0≤(1-q)*G-2*d) :
    0≤value (coords d s q X G P U) row0 := by
  dsimp only [row0,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row1 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 2) (.c 0))
private theorem row1Valid (d s q X G P U : R) (h : 0≤U-(Y d X)) :
    0≤value (coords d s q X G P U) row1 := by
  dsimp only [row1,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row2 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 1) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row2Valid (d s q X G P U : R) (h : 0≤(L d s q X G)) :
    0≤value (coords d s q X G P U) row2 := by
  dsimp only [row2,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row3 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 1) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row3Valid (d s q X G P U : R) (h : 0≤(ga d s q G)) :
    0≤value (coords d s q X G P U) row3 := by
  dsimp only [row3,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row4 : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 2) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))
private theorem row4Valid (d s q X G P U : R) (h : 0≤q*(E d s q G)-s*(2*q-1)*P) :
    0≤value (coords d s q X G P U) row4 := by
  dsimp only [row4,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row5 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row5Valid (d s q X G P U : R) (h : 0≤(d+s*(G+X))*(ga d s q G)-(1-q)*(d+s*G)+s*(2*d+3*s*G)) :
    0≤value (coords d s q X G P U) row5 := by
  dsimp only [row5,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row6 : Poly 7 := (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem row6Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*P)-s*(e d G)*U) :
    0≤value (coords d s q X G P U) row6 := by
  dsimp only [row6,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row7 : Poly 7 := (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row7Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*(P+(e d G)))-s*(U-P)*((Y d X)-(U-P))) :
    0≤value (coords d s q X G P U) row7 := by
  dsimp only [row7,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row8 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row8Valid (d s q X G P U : R) (h : 0≤(3*s*(X-G)-d)) :
    0≤value (coords d s q X G P U) row8 := by
  dsimp only [row8,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row9 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 1) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 6) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row9Valid (d s q X G P U : R) (h : 0≤(L d s q X G)-(2*q-1)*U*(d+s*(2*G-3/2-d+U))) :
    0≤value (coords d s q X G P U) row9 := by
  dsimp only [row9,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row10 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 7) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c (-8)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c (-6)) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.c 12)) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c (-3)) (.c (-2)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 6) (.c 4) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-2))) (.x (.c 0) (.c 0) (.c 4)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row10Valid (d s q X G P U : R) (h : 0≤2*s*(1-q)*(L d s q X G)+(2*q-1)*s*s*U*(2-(Y d X)-U)-(2*(2*q-1)*s*U-q*(E d s q G))*(N d s X G)) :
    0≤value (coords d s q X G P U) row10 := by
  dsimp only [row10,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row11 : Poly 7 := (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row11Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*(e d G))-s*U*((Y d X)-U+P)) :
    0≤value (coords d s q X G P U) row11 := by
  dsimp only [row11,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row12 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
private theorem row12Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*P)-s*(e d G)*1) :
    0≤value (coords d s q X G P U) row12 := by
  dsimp only [row12,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row13 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row13Valid (d s q X G P U : R) (h : 0≤(d-3*s*(X-G))) :
    0≤value (coords d s q X G P U) row13 := by
  dsimp only [row13,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row14 : Poly 7 := (.x (.x (.c (-1)) (.c (-1)) (.c 0)) (.c 2) (.c 0))
private theorem row14Valid (d s q X G P U : R) (h : 0≤(U-P)-(1-U)) :
    0≤value (coords d s q X G P U) row14 := by
  dsimp only [row14,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row15 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row15Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*(P+(e d G)))-s*((U-P)*((Y d X)-(U-P))+(1-U)*(e d G))) :
    0≤value (coords d s q X G P U) row15 := by
  dsimp only [row15,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row16 : Poly 7 := (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 1) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0))
private theorem row16Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*(P+(e d G)))-s*((1-U)*P+(U-P)*(e d G))) :
    0≤value (coords d s q X G P U) row16 := by
  dsimp only [row16,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row17 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row17Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*(P+(e d G)))-s*((1-U)*(P+(e d G))+((U-P)-(1-U))*((Y d X)-(U-P)))) :
    0≤value (coords d s q X G P U) row17 := by
  dsimp only [row17,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row18 : Poly 7 := (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row18Valid (d s q X G P U : R) (h : 0≤2*X-G) :
    0≤value (coords d s q X G P U) row18 := by
  dsimp only [row18,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row19 : Poly 7 := (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 1) (.c 0))
private theorem row19Valid (d s q X G P U : R) (h : 0≤U-P) :
    0≤value (coords d s q X G P U) row19 := by
  dsimp only [row19,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row20 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row20Valid (d s q X G P U : R) (h : 0≤(V d s q X)) :
    0≤value (coords d s q X G P U) row20 := by
  dsimp only [row20,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row21 : Poly 7 := (.x (.x (.c 1) (.c 1) (.c 0)) (.c (-2)) (.c 0))
private theorem row21Valid (d s q X G P U : R) (h : 0≤(1-U)-(U-P)) :
    0≤value (coords d s q X G P U) row21 := by
  dsimp only [row21,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row22 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0))
private theorem row22Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*(P+(e d G)))-s*((U-P)*P+(1-U)*(e d G))) :
    0≤value (coords d s q X G P U) row22 := by
  dsimp only [row22,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row23 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 49) (.c 0)) (.x (.c 0) (.c (-133)) (.c (-98))) (.c 0)) (.x (.x (.c 0) (.c (-98)) (.c (-98))) (.x (.c 0) (.c (-45)) (.c 98)) (.c 0)) (.x (.x (.c 0) (.c 49) (.c 98)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 147) (.x (.c (-399)) (.c (-294)) (.c 0))) (.x (.c 0) (.x (.c (-294)) (.c (-294)) (.c 0)) (.x (.c (-135)) (.c 294) (.c 0))) (.x (.c 0) (.x (.c 343) (.c 294) (.c 0)) (.c 0))) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.x (.c 0) (.c (-98)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 98) (.c 0)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c 0) (.c (-294))) (.x (.c 0) (.c 0) (.c 294))) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row23Valid (d s q X G P U : R) (h : 0≤tangent q*s*(l0 d s X)+2*q*s*(V d s q X)-(1-q)*(l0 d s X)*(E d s q G)) :
    0≤value (coords d s q X G P U) row23 := by
  dsimp only [row23,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row24 : Poly 7 := (.x (.x (.x (.x (.x (.c 0) (.x (.c 1) (.x (.c (-9)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 12) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c (-2)) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 8) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem row24Valid (d s q X G P U : R) (h : 0≤q*((2*q-1)*s*(3-U)-(E d s q G))-(2*q-1)*(2*q-1)*s*P) :
    0≤value (coords d s q X G P U) row24 := by
  dsimp only [row24,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row25 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 1) (.c (-8)) (.c 0)) (.x (.c (-1)) (.c 8) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 6) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem row25Valid (d s q X G P U : R) (h : 0≤(1-q)*(1/2-s*X-4*s*(1-U))-s*U) :
    0≤value (coords d s q X G P U) row25 := by
  dsimp only [row25,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def lowBox : Nat → SlotBounds.Check.I
  | 0 => ⟨197,220,5000⟩
  | 1 => ⟨9,50,300⟩
  | 2 => ⟨25,42,50⟩
  | 3 => ⟨35,272,500⟩
  | 4 => ⟨78,235,500⟩
  | 5 => ⟨39,500,500⟩
  | 6 => ⟨1,2,2⟩
  | _ => ⟨0,0,1⟩
private def lowRows : List (Poly 7) := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11]
private def lowTree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.split 4 ⟨78,235,500⟩ (.split 3 ⟨35,272,500⟩ (.stop [(0,2),(5,7),(8,3),(10,3)])
    (.split 2 ⟨25,42,50⟩ (.stop [(1,44),(6,61),(8,202),(10,10000),(11,262)])
    (.split 1 ⟨18,59,600⟩ (.stop [(0,2),(6,1),(8,1),(10,20),(11,2)])
    (.split 6 ⟨1,2,2⟩ (.stop [(1,1)])
    (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.split 6 ⟨3,4,4⟩ (.stop [(0,3),(6,2),(7,2),(8,2),(10,20),(11,4)])
    (.stop [(0,142),(6,148),(7,146),(8,31),(10,1000)])))
    (.stop [(0,5),(8,2),(10,20),(11,4)]))))))
    (.stop [(6,2),(8,2),(11,3)]))
    (.split 6 ⟨1,2,2⟩ (.split 3 ⟨35,272,500⟩ (.stop [(0,3),(1,1),(2,3),(8,7),(9,1)])
    (.stop [(1,1)]))
    (.split 4 ⟨78,235,500⟩ (.split 3 ⟨35,272,500⟩ (.stop [(0,11),(2,9),(8,20),(9,3)])
    (.split 2 ⟨25,42,50⟩ (.split 3 ⟨307,544,1000⟩ (.split 6 ⟨3,4,4⟩ (.split 4 ⟨156,313,1000⟩ (.split 2 ⟨50,67,100⟩ (.stop [(10,1)])
    (.split 4 ⟨312,469,2000⟩ (.stop [(0,88),(1,2),(2,100),(4,12),(6,3),(7,19)])
    (.split 1 ⟨59,100,600⟩ (.split 2 ⟨117,134,200⟩ (.stop [(1,1),(9,10),(10,100)])
    (.split 4 ⟨781,938,4000⟩ (.stop [(0,27),(1,1),(2,5),(9,9),(10,100)])
    (.split 1 ⟨118,159,1200⟩ (.split 5 ⟨39,500,500⟩ (.split 6 ⟨6,7,8⟩ (.stop [(0,3),(8,3),(9,3),(10,2),(11,7)])
    (.split 3 ⟨614,851,2000⟩ (.stop [(0,19),(6,1),(8,3),(9,15),(10,100),(11,13)])
    (.stop [(0,9),(6,1),(7,7),(9,6),(10,50)])))
    (.stop [(0,1),(9,1),(10,1),(11,1)]))
    (.stop [(0,4),(9,7),(11,3)]))))
    (.stop [(1,1),(9,50),(11,8)]))))
    (.split 1 ⟨59,100,600⟩ (.split 5 ⟨39,500,500⟩ (.split 3 ⟨614,851,2000⟩ (.split 5 ⟨78,539,1000⟩ (.split 4 ⟨469,626,2000⟩ (.split 1 ⟨118,159,1200⟩ (.split 2 ⟨50,67,100⟩ (.stop [(10,1)])
    (.split 6 ⟨6,7,8⟩ (.stop [(6,1),(7,3),(8,1)])
    (.split 5 ⟨156,617,2000⟩ (.stop [(0,1),(6,3),(7,3),(8,1),(9,2),(10,2)])
    (.stop [(6,2),(7,12),(8,3),(9,8),(10,50)]))))
    (.split 2 ⟨50,67,100⟩ (.stop [(9,1)])
    (.split 6 ⟨6,7,8⟩ (.stop [(6,1),(7,7),(8,2),(9,4)])
    (.stop [(6,2),(7,6),(8,2),(9,7)]))))
    (.stop [(8,1)]))
    (.stop [(7,3),(8,2),(9,3),(11,2)]))
    (.split 5 ⟨78,539,1000⟩ (.split 5 ⟨156,617,2000⟩ (.stop [(6,2),(7,3),(9,2),(10,7)])
    (.stop [(6,4),(7,17),(9,8),(10,20)]))
    (.stop [(7,1)])))
    (.stop [(8,1),(9,3),(11,3)]))
    (.stop [(8,1),(9,7),(11,4)])))
    (.split 5 ⟨39,500,500⟩ (.split 2 ⟨50,67,100⟩ (.stop [(10,1)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,12),(6,1),(7,10),(9,13),(10,100)])
    (.split 5 ⟨78,539,1000⟩ (.split 1 ⟨59,100,600⟩ (.split 5 ⟨156,617,2000⟩ (.stop [(6,11),(7,6),(9,9),(10,50)])
    (.split 1 ⟨118,159,1200⟩ (.stop [(6,3),(7,7),(8,1),(9,5),(10,50)])
    (.stop [(6,3),(7,4),(9,7)])))
    (.stop [(6,1),(7,4),(9,7)]))
    (.stop [(7,7),(8,2),(9,5),(10,20)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,1),(7,1),(9,1),(10,3)])
    (.stop [(2,2),(7,5)]))))
    (.split 6 ⟨3,4,4⟩ (.stop [(1,1)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,16),(1,5),(6,6),(9,104),(10,1000),(11,49)])
    (.split 5 ⟨39,500,500⟩ (.split 1 ⟨59,100,600⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(6,1),(7,2),(9,1),(10,7)])
    (.stop [(7,3),(9,1),(10,3)]))
    (.stop [(1,1),(6,3),(7,25),(9,50)]))
    (.stop [(7,1)])))))
    (.split 3 ⟨307,544,1000⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.split 6 ⟨3,4,4⟩ (.split 1 ⟨59,100,600⟩ (.split 5 ⟨39,500,500⟩ (.split 4 ⟨469,626,2000⟩ (.split 2 ⟨67,84,100⟩ (.split 3 ⟨614,851,2000⟩ (.split 4 ⟨938,1095,4000⟩ (.split 5 ⟨78,539,1000⟩ (.split 6 ⟨6,7,8⟩ (.stop [(0,3),(6,1),(7,7),(8,4),(9,3),(11,3)])
    (.split 5 ⟨156,617,2000⟩ (.stop [(0,9),(6,20),(7,15),(8,4),(9,12)])
    (.split 1 ⟨118,159,1200⟩ (.stop [(0,23),(6,16),(7,40),(8,13),(9,23),(10,50)])
    (.stop [(0,13),(6,9),(7,25),(8,8),(9,18)]))))
    (.stop [(0,2),(7,3),(8,1),(9,2),(11,1)]))
    (.split 5 ⟨78,539,1000⟩ (.split 6 ⟨6,7,8⟩ (.stop [(6,1),(7,3),(8,1)])
    (.stop [(0,7),(6,11),(7,20),(8,7),(9,10)]))
    (.stop [(0,1),(7,3),(8,1),(9,1)])))
    (.split 5 ⟨78,539,1000⟩ (.split 5 ⟨156,617,2000⟩ (.stop [(0,1),(6,3),(7,2),(9,1)])
    (.stop [(0,4),(6,6),(7,20),(9,7)]))
    (.stop [(7,1)])))
    (.stop [(0,1)]))
    (.stop [(6,3),(7,7),(8,3)]))
    (.stop [(0,2),(8,1),(9,2),(11,3)]))
    (.split 5 ⟨39,500,500⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(0,78),(6,39),(7,21),(8,33),(9,100),(11,76)])
    (.stop [(0,2),(8,1),(9,3),(11,3)]))
    (.stop [(0,15),(1,1),(8,7),(9,20),(11,11)])))
    (.split 5 ⟨39,500,500⟩ (.split 5 ⟨78,539,1000⟩ (.split 1 ⟨59,100,600⟩ (.split 5 ⟨156,617,2000⟩ (.stop [(0,1),(6,3),(9,1)])
    (.split 4 ⟨469,626,2000⟩ (.split 2 ⟨67,84,100⟩ (.split 6 ⟨7,8,8⟩ (.split 3 ⟨614,851,2000⟩ (.split 1 ⟨118,159,1200⟩ (.split 4 ⟨938,1095,4000⟩ (.split 2 ⟨134,151,200⟩ (.split 1 ⟨236,277,2400⟩ (.stop [(0,2),(6,2),(7,3),(8,1),(10,20)])
    (.split 5 ⟨773,1234,4000⟩ (.stop [(0,34),(6,33),(7,45),(8,14),(9,36),(10,100)])
    (.stop [(0,7),(6,5),(7,11),(8,3),(9,8),(10,20)])))
    (.stop [(0,1)]))
    (.stop [(8,1)]))
    (.stop [(0,4),(6,4),(7,6),(8,2),(9,7)]))
    (.split 1 ⟨118,159,1200⟩ (.split 4 ⟨938,1095,4000⟩ (.stop [(0,257),(6,312),(7,420),(9,227),(10,1000)])
    (.stop [(0,7),(6,20),(7,19),(8,4),(9,14)]))
    (.stop [(0,5),(6,8),(7,10),(9,9)])))
    (.split 1 ⟨118,159,1200⟩ (.stop [(0,10),(6,12),(7,8),(8,1),(9,7),(10,50)])
    (.stop [(0,1),(6,2),(7,1),(9,3)])))
    (.stop [(0,1)]))
    (.stop [(0,4),(6,20),(7,14),(8,4),(9,7)])))
    (.stop [(0,12),(6,11),(7,14),(8,1),(9,20)]))
    (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 2 ⟨67,84,100⟩ (.stop [(0,6),(7,16),(8,5),(9,10),(10,20)])
    (.stop [(0,1)]))
    (.stop [(0,1),(6,2),(7,3),(8,1),(9,2)]))
    (.stop [(0,2),(7,3),(8,1),(9,3)])))
    (.stop [(0,2),(2,2),(7,5),(8,1)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.split 6 ⟨3,4,4⟩ (.stop [(1,1)])
    (.split 5 ⟨39,500,500⟩ (.split 5 ⟨78,539,1000⟩ (.split 5 ⟨156,617,2000⟩ (.stop [(0,1),(6,2),(7,1),(9,1),(10,3)])
    (.stop [(0,7),(6,17),(7,20),(9,14)]))
    (.stop [(0,1),(7,3),(9,1),(10,3)]))
    (.stop [(7,1)])))))))
    (.split 5 ⟨39,500,500⟩ (.split 3 ⟨35,272,500⟩ (.stop [(8,1)])
    (.stop [(3,1),(6,20),(7,14),(8,7),(9,6),(11,6)]))
    (.stop [(8,2),(9,1),(11,3)])))))
private theorem lowChecked : NonStripPart2.Boxes.verify lowRows lowBox lowTree=true := by decide +kernel
private theorem lowEmpty (d s q X G P U : R)
    (b0 : (197/5000)≤d ∧ d≤(11/250))
    (b1 : (3/100)≤s ∧ s≤(1/6))
    (b2 : (1/2)≤q ∧ q≤(21/25))
    (b3 : (7/100)≤X ∧ X≤(68/125))
    (b4 : (39/250)≤G ∧ G≤(47/100))
    (b5 : (39/500)≤P ∧ P≤1)
    (b6 : (1/2)≤U ∧ U≤1)
    (h0 : 0≤(1-q)*G-2*d)
    (h3 : 0≤U-(Y d X))
    (h7 : 0≤(L d s q X G))
    (h8 : 0≤(ga d s q G))
    (h10 : 0≤q*(E d s q G)-s*(2*q-1)*P)
    (h11 : 0≤(d+s*(G+X))*(ga d s q G)-(1-q)*(d+s*G)+s*(2*d+3*s*G))
    (h13 : 0≤P*((C d s G)-s*P)-s*(e d G)*U)
    (h15 : 0≤P*((C d s G)-s*(P+(e d G)))-s*(U-P)*((Y d X)-(U-P)))
    (h16 : 0≤(3*s*(X-G)-d))
    (h17 : 0≤(L d s q X G)-(2*q-1)*U*(d+s*(2*G-3/2-d+U)))
    (h18 : 0≤2*s*(1-q)*(L d s q X G)+(2*q-1)*s*s*U*(2-(Y d X)-U)-(2*(2*q-1)*s*U-q*(E d s q G))*(N d s X G))
    (h20 : 0≤P*((C d s G)-s*(e d G))-s*U*((Y d X)-U+P)) : False := by
  apply NonStripPart2.Boxes.sound (u:=coords d s q X G P U) ?_ lowBox ?_ lowTree lowChecked
  · intro p hp
    simp only [lowRows,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row0Valid d s q X G P U h0
    · exact row1Valid d s q X G P U h3
    · exact row2Valid d s q X G P U h7
    · exact row3Valid d s q X G P U h8
    · exact row4Valid d s q X G P U h10
    · exact row5Valid d s q X G P U h11
    · exact row6Valid d s q X G P U h13
    · exact row7Valid d s q X G P U h15
    · exact row8Valid d s q X G P U h16
    · exact row9Valid d s q X G P U h17
    · exact row10Valid d s q X G P U h18
    · exact row11Valid d s q X G P U h20
  · intro i
    rcases i with _|(_|(_|(_|(_|(_|(_|i))))))
    all_goals simp only [lowBox,inside,coords] <;> grind only

private def bigBox : Nat → SlotBounds.Check.I
  | 0 => ⟨197,220,5000⟩
  | 1 => ⟨9,50,300⟩
  | 2 => ⟨25,42,50⟩
  | 3 => ⟨35,272,500⟩
  | 4 => ⟨78,235,500⟩
  | 5 => ⟨39,500,500⟩
  | 6 => ⟨1,2,2⟩
  | _ => ⟨0,0,1⟩
private def bigRows : List (Poly 7) := [row0, row1, row2, row3, row4, row5, row12, row13, row9, row10, row14, row15, row16, row17]
private def bigTree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.split 5 ⟨39,500,500⟩ (.split 4 ⟨78,235,500⟩ (.split 6 ⟨1,2,2⟩ (.split 2 ⟨25,42,50⟩ (.stop [(0,2),(5,25),(11,3),(12,3)])
    (.stop [(0,7),(5,20),(11,4),(12,8),(13,2)]))
    (.split 2 ⟨25,42,50⟩ (.stop [(0,294),(1,3),(5,2579),(7,20),(9,10000),(11,641),(12,856)])
    (.split 1 ⟨18,59,600⟩ (.stop [(0,3),(4,1),(6,5)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.split 2 ⟨67,84,100⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(0,4),(9,20),(12,6),(13,1)])
    (.stop [(0,3),(9,20),(12,5),(13,1)]))
    (.stop [(0,1)]))))))
    (.stop [(6,1)]))
    (.split 4 ⟨78,235,500⟩ (.split 6 ⟨1,2,2⟩ (.stop [(10,1)])
    (.stop [(0,19),(5,50),(8,12),(9,26),(11,30),(12,8)]))
    (.stop [(12,1)])))
    (.split 4 ⟨78,235,500⟩ (.split 3 ⟨35,272,500⟩ (.split 2 ⟨25,42,50⟩ (.split 5 ⟨39,500,500⟩ (.split 6 ⟨1,2,2⟩ (.split 4 ⟨156,313,1000⟩ (.split 4 ⟨312,469,2000⟩ (.stop [(2,1)])
    (.split 2 ⟨50,67,100⟩ (.stop [(2,1)])
    (.split 1 ⟨59,100,600⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(0,4),(2,3),(5,6),(12,7),(13,2)])
    (.stop [(0,2),(5,2),(8,2),(12,3)]))
    (.stop [(2,1)]))))
    (.split 6 ⟨2,3,4⟩ (.stop [(2,14),(10,1),(11,12),(12,20),(13,12)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(2,1),(12,3)])
    (.stop [(2,3),(12,7),(13,4)]))))
    (.split 4 ⟨156,313,1000⟩ (.split 6 ⟨3,4,4⟩ (.split 2 ⟨50,67,100⟩ (.stop [(8,1)])
    (.split 1 ⟨59,100,600⟩ (.split 4 ⟨312,469,2000⟩ (.stop [(8,1)])
    (.split 2 ⟨117,134,200⟩ (.stop [(2,1),(5,5)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(0,3),(8,2),(9,7),(12,3),(13,1)])
    (.stop [(0,2),(8,3),(9,3),(12,3),(13,1)]))))
    (.stop [(2,1)])))
    (.stop [(8,1),(9,7)]))
    (.split 5 ⟨78,539,1000⟩ (.stop [(8,3),(9,1),(12,7)])
    (.stop [(0,2),(8,15),(9,2),(11,2),(12,20)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(10,1)])
    (.split 5 ⟨539,1000,1000⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(0,1),(5,1),(8,1),(9,3),(12,1)])
    (.stop [(8,1),(9,1),(12,1)]))
    (.stop [(8,20),(10,1),(11,10),(12,3),(13,1)]))))
    (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.split 5 ⟨78,539,1000⟩ (.split 6 ⟨1,2,2⟩ (.stop [(0,4),(2,5),(12,20),(13,1)])
    (.stop [(0,27),(3,1),(8,37),(12,100)]))
    (.split 6 ⟨1,2,2⟩ (.stop [(0,1),(2,1),(12,3),(13,1)])
    (.split 6 ⟨3,4,4⟩ (.split 4 ⟨469,626,2000⟩ (.stop [(0,53),(8,59),(12,100),(13,16)])
    (.stop [(3,1),(8,4),(12,20)]))
    (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.stop [(0,9),(8,14),(12,20),(13,2)])
    (.stop [(0,1),(8,1),(12,3)]))
    (.stop [(0,1),(8,1),(12,1)]))))))
    (.split 6 ⟨1,2,2⟩ (.stop [(10,1)])
    (.split 5 ⟨539,1000,1000⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.stop [(0,2),(8,2),(12,3)]))
    (.stop [(0,1),(8,1),(12,1)])))))
    (.split 6 ⟨1,2,2⟩ (.stop [(1,1)])
    (.split 4 ⟨156,313,1000⟩ (.split 2 ⟨25,42,50⟩ (.split 3 ⟨307,544,1000⟩ (.split 6 ⟨3,4,4⟩ (.split 2 ⟨50,67,100⟩ (.stop [(9,1)])
    (.split 1 ⟨59,100,600⟩ (.split 4 ⟨312,469,2000⟩ (.stop [(0,3),(5,10),(7,1)])
    (.split 2 ⟨117,134,200⟩ (.stop [(1,9),(2,67),(7,4),(9,1000),(11,27)])
    (.split 5 ⟨39,500,500⟩ (.stop [(0,7),(8,7),(9,20),(11,4),(12,5),(13,4)])
    (.stop [(0,2),(2,1),(9,3),(11,2),(12,1)]))))
    (.stop [(0,53),(2,100),(7,22)])))
    (.stop [(0,2),(7,1),(8,2),(9,20)]))
    (.stop [(7,1)]))
    (.stop [(0,1)]))
    (.split 5 ⟨39,500,500⟩ (.split 2 ⟨25,42,50⟩ (.split 6 ⟨3,4,4⟩ (.stop [(8,50),(11,32),(12,42),(13,39)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(7,1),(8,5),(9,20),(12,7),(13,3)])
    (.stop [(8,4),(9,20),(11,4),(12,3)])))
    (.split 5 ⟨78,539,1000⟩ (.split 5 ⟨156,617,2000⟩ (.stop [(0,1),(6,1)])
    (.stop [(0,141),(3,1),(7,42),(8,201),(11,27),(12,500)]))
    (.split 6 ⟨3,4,4⟩ (.stop [(0,1),(8,2),(11,3),(13,2)])
    (.split 1 ⟨59,100,600⟩ (.stop [(0,21),(8,42),(9,19),(12,50),(13,32)])
    (.stop [(0,2),(8,3),(11,2),(12,2)])))))
    (.stop [(0,2),(2,2),(7,1),(8,2),(11,7),(12,2)])))))
    (.split 5 ⟨39,500,500⟩ (.stop [(8,1),(12,10)])
    (.stop [(12,1)]))))
private theorem bigChecked : NonStripPart2.Boxes.verify bigRows bigBox bigTree=true := by decide +kernel
private theorem bigEmpty (d s q X G P U : R)
    (b0 : (197/5000)≤d ∧ d≤(11/250))
    (b1 : (3/100)≤s ∧ s≤(1/6))
    (b2 : (1/2)≤q ∧ q≤(21/25))
    (b3 : (7/100)≤X ∧ X≤(68/125))
    (b4 : (39/250)≤G ∧ G≤(47/100))
    (b5 : (39/500)≤P ∧ P≤1)
    (b6 : (1/2)≤U ∧ U≤1)
    (h0 : 0≤(1-q)*G-2*d)
    (h3 : 0≤U-(Y d X))
    (h7 : 0≤(L d s q X G))
    (h8 : 0≤(ga d s q G))
    (h10 : 0≤q*(E d s q G)-s*(2*q-1)*P)
    (h11 : 0≤(d+s*(G+X))*(ga d s q G)-(1-q)*(d+s*G)+s*(2*d+3*s*G))
    (h13 : 0≤P*((C d s G)-s*P)-s*(e d G)*1)
    (h16 : 0≤(d-3*s*(X-G)))
    (h17 : 0≤(L d s q X G)-(2*q-1)*U*(d+s*(2*G-3/2-d+U)))
    (h18 : 0≤2*s*(1-q)*(L d s q X G)+(2*q-1)*s*s*U*(2-(Y d X)-U)-(2*(2*q-1)*s*U-q*(E d s q G))*(N d s X G))
    (h21 : 0≤(U-P)-(1-U))
    (h22 : 0≤P*((C d s G)-s*(P+(e d G)))-s*((U-P)*((Y d X)-(U-P))+(1-U)*(e d G)))
    (h23 : 0≤P*((C d s G)-s*(P+(e d G)))-s*((1-U)*P+(U-P)*(e d G)))
    (h24 : 0≤P*((C d s G)-s*(P+(e d G)))-s*((1-U)*(P+(e d G))+((U-P)-(1-U))*((Y d X)-(U-P)))) : False := by
  apply NonStripPart2.Boxes.sound (u:=coords d s q X G P U) ?_ bigBox ?_ bigTree bigChecked
  · intro p hp
    simp only [bigRows,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row0Valid d s q X G P U h0
    · exact row1Valid d s q X G P U h3
    · exact row2Valid d s q X G P U h7
    · exact row3Valid d s q X G P U h8
    · exact row4Valid d s q X G P U h10
    · exact row5Valid d s q X G P U h11
    · exact row12Valid d s q X G P U h13
    · exact row13Valid d s q X G P U h16
    · exact row9Valid d s q X G P U h17
    · exact row10Valid d s q X G P U h18
    · exact row14Valid d s q X G P U h21
    · exact row15Valid d s q X G P U h22
    · exact row16Valid d s q X G P U h23
    · exact row17Valid d s q X G P U h24
  · intro i
    rcases i with _|(_|(_|(_|(_|(_|(_|i))))))
    all_goals simp only [bigBox,inside,coords] <;> grind only

private def smallBox : Nat → SlotBounds.Check.I
  | 0 => ⟨81,88,2000⟩
  | 1 => ⟨9,50,300⟩
  | 2 => ⟨25,42,50⟩
  | 3 => ⟨35,272,500⟩
  | 4 => ⟨78,235,500⟩
  | 5 => ⟨39,500,500⟩
  | 6 => ⟨1,2,2⟩
  | _ => ⟨0,0,1⟩
private def smallRows : List (Poly 7) := [row0, row18, row1, row19, row20, row2, row5, row12, row13, row9, row10, row21, row15, row22, row23, row24, row25]
private def smallTree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.stop [(2,76685),(6,10000000),(7,303680),(10,6249834),(11,25261),(12,73471),(13,616303)])
    (.split 1 ⟨18,59,600⟩ (.stop [(0,8),(6,50),(7,3),(13,11)])
    (.split 5 ⟨39,500,500⟩ (.stop [(0,359),(2,7),(6,1000),(7,197),(11,5),(13,278)])
    (.stop [(0,1),(7,1)]))))
    (.stop [(13,1)]))
    (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 3 ⟨35,272,500⟩ (.split 6 ⟨1,2,2⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(0,350),(2,5),(5,183),(6,1000),(13,41)])
    (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨50,67,100⟩ (.stop [(6,1)])
    (.split 5 ⟨39,500,500⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(5,1),(6,1),(13,3)])
    (.split 4 ⟨469,626,2000⟩ (.split 1 ⟨118,159,1200⟩ (.split 2 ⟨117,134,200⟩ (.stop [(6,1)])
    (.split 6 ⟨2,3,4⟩ (.stop [(2,3),(4,11),(5,51),(6,250),(13,69)])
    (.stop [(13,1)])))
    (.stop [(2,128),(4,748),(5,5000),(13,4499)]))
    (.stop [(2,1),(4,9),(5,22),(6,37),(7,1),(12,29),(13,50)])))
    (.split 4 ⟨469,626,2000⟩ (.split 6 ⟨2,3,4⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(2,8),(4,16),(5,307),(6,1000),(7,190),(13,176)])
    (.stop [(2,1),(4,6),(5,50),(7,25),(13,23)]))
    (.stop [(0,7),(3,1),(5,13),(13,25)]))
    (.stop [(7,1)]))))
    (.split 5 ⟨39,500,500⟩ (.split 6 ⟨2,3,4⟩ (.stop [(2,1)])
    (.stop [(2,1),(5,34),(13,100)]))
    (.stop [(0,433),(2,30),(5,851),(7,1000),(13,597)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(5,1)])
    (.stop [(2,19),(3,2),(5,1000),(7,114),(13,496),(14,5)])))
    (.split 5 ⟨39,500,500⟩ (.stop [(0,8),(5,12),(11,1),(13,20)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,4),(5,2),(6,7),(9,1),(12,1),(13,2)])
    (.stop [(5,5),(12,2),(13,10)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(2,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(0,42),(2,7),(5,61),(11,7),(13,100)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,27),(2,1),(5,18),(6,50),(7,2),(8,7),(9,3),(10,2),(13,24)])
    (.stop [(2,2),(9,17),(12,12),(13,20)])))))
    (.split 3 ⟨35,272,500⟩ (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(0,571),(2,10),(5,562),(7,783),(11,9),(13,1000),(14,1)])
    (.split 6 ⟨1,2,2⟩ (.split 2 ⟨67,84,100⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 6 ⟨2,3,4⟩ (.split 3 ⟨70,307,1000⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(0,13),(2,1),(4,5),(5,5),(6,20),(13,19)])
    (.stop [(0,61),(2,5),(5,35),(13,100),(14,2)]))
    (.stop [(2,1)]))
    (.stop [(0,1),(5,1),(13,3)]))
    (.stop [(7,1),(13,1)]))
    (.stop [(0,7068705),(1,64547),(2,234326),(5,6932718),(13,10000000),(14,38531)]))
    (.stop [(0,1)]))
    (.stop [(0,1),(9,1),(13,3)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.split 6 ⟨1,2,2⟩ (.split 2 ⟨67,84,100⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 5 ⟨539,1000,1000⟩ (.split 6 ⟨2,3,4⟩ (.split 1 ⟨118,159,1200⟩ (.split 3 ⟨70,307,1000⟩ (.split 4 ⟨938,1095,4000⟩ (.split 2 ⟨134,151,200⟩ (.split 5 ⟨1078,1539,2000⟩ (.stop [(0,96),(2,5),(4,29),(5,57),(6,68),(7,51),(13,100)])
    (.stop [(3,1)]))
    (.stop [(0,1)]))
    (.stop [(7,1)]))
    (.stop [(2,1)]))
    (.split 4 ⟨938,1095,4000⟩ (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨134,151,200⟩ (.split 5 ⟨1078,1539,2000⟩ (.stop [(0,993),(2,47),(5,825),(7,399),(13,1000),(14,19)])
    (.stop [(3,1)]))
    (.stop [(0,1)]))
    (.stop [(2,1)]))
    (.split 3 ⟨70,307,1000⟩ (.stop [(0,672),(2,64),(5,384),(7,457),(13,1000),(14,26)])
    (.stop [(2,1)]))))
    (.stop [(0,641),(2,8),(5,636),(7,227),(13,1000)]))
    (.stop [(3,1)]))
    (.stop [(7,1)]))
    (.stop [(0,929),(2,21),(5,1000),(7,913),(13,525),(14,5),(16,43)]))
    (.stop [(0,1)]))
    (.stop [(0,3),(5,3),(7,1),(12,1),(13,7)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(2,1)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(0,1)])
    (.stop [(0,15),(2,1),(7,9),(8,2),(9,19),(11,1),(13,100),(15,18)])))))
    (.stop [(7,1),(13,7),(15,1)])))
private theorem smallChecked : NonStripPart2.Boxes.verify smallRows smallBox smallTree=true := by decide +kernel
private theorem smallEmpty (d s q X G P U : R)
    (b0 : (81/2000)≤d ∧ d≤(11/250))
    (b1 : (3/100)≤s ∧ s≤(1/6))
    (b2 : (1/2)≤q ∧ q≤(21/25))
    (b3 : (7/100)≤X ∧ X≤(68/125))
    (b4 : (39/250)≤G ∧ G≤(47/100))
    (b5 : (39/500)≤P ∧ P≤1)
    (b6 : (1/2)≤U ∧ U≤1)
    (h0 : 0≤(1-q)*G-2*d)
    (h1 : 0≤2*X-G)
    (h3 : 0≤U-(Y d X))
    (h5 : 0≤U-P)
    (h6 : 0≤(V d s q X))
    (h7 : 0≤(L d s q X G))
    (h11 : 0≤(d+s*(G+X))*(ga d s q G)-(1-q)*(d+s*G)+s*(2*d+3*s*G))
    (h13 : 0≤P*((C d s G)-s*P)-s*(e d G)*1)
    (h16 : 0≤(d-3*s*(X-G)))
    (h17 : 0≤(L d s q X G)-(2*q-1)*U*(d+s*(2*G-3/2-d+U)))
    (h18 : 0≤2*s*(1-q)*(L d s q X G)+(2*q-1)*s*s*U*(2-(Y d X)-U)-(2*(2*q-1)*s*U-q*(E d s q G))*(N d s X G))
    (h21 : 0≤(1-U)-(U-P))
    (h22 : 0≤P*((C d s G)-s*(P+(e d G)))-s*((U-P)*((Y d X)-(U-P))+(1-U)*(e d G)))
    (h23 : 0≤P*((C d s G)-s*(P+(e d G)))-s*((U-P)*P+(1-U)*(e d G)))
    (h24 : 0≤tangent q*s*(l0 d s X)+2*q*s*(V d s q X)-(1-q)*(l0 d s X)*(E d s q G))
    (h27 : 0≤q*((2*q-1)*s*(3-U)-(E d s q G))-(2*q-1)*(2*q-1)*s*P)
    (h28 : 0≤(1-q)*(1/2-s*X-4*s*(1-U))-s*U) : False := by
  apply NonStripPart2.Boxes.sound (u:=coords d s q X G P U) ?_ smallBox ?_ smallTree smallChecked
  · intro p hp
    simp only [smallRows,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row0Valid d s q X G P U h0
    · exact row18Valid d s q X G P U h1
    · exact row1Valid d s q X G P U h3
    · exact row19Valid d s q X G P U h5
    · exact row20Valid d s q X G P U h6
    · exact row2Valid d s q X G P U h7
    · exact row5Valid d s q X G P U h11
    · exact row12Valid d s q X G P U h13
    · exact row13Valid d s q X G P U h16
    · exact row9Valid d s q X G P U h17
    · exact row10Valid d s q X G P U h18
    · exact row21Valid d s q X G P U h21
    · exact row15Valid d s q X G P U h22
    · exact row22Valid d s q X G P U h23
    · exact row23Valid d s q X G P U h24
    · exact row24Valid d s q X G P U h27
    · exact row25Valid d s q X G P U h28
  · intro i
    rcases i with _|(_|(_|(_|(_|(_|(_|i))))))
    all_goals simp only [smallBox,inside,coords] <;> grind only


private theorem lowerNorm {d s q X G P U : R} (db : 197/5000≤d ∧ d≤11/250)
    (sp : 0<s) (sc : s≤1/6) (wn : 0≤s*(1-U))
    (keep : 81/2000≤d ∨ d≤3*s*(X-G) ∨ 1-U≤U-P)
    (bills : NonStripPart2.BandBills (raw d s q X G P U))
    (spokes : SpokeRows (raw d s q X G P U))
    (h17 : 0≤L d s q X G-(2*q-1)*U*(d+s*(2*G-3/2-d+U)))
    (h18 : 0≤2*s*(1-q)*L d s q X G+(2*q-1)*s*s*U*(2-Y d X-U)-
      (2*(2*q-1)*s*U-q*E d s q G)*N d s X G)
    (h20 : 0≤P*(C d s G-s*e d G)-s*U*(Y d X-U+P))
    (topOr : (0≤q*((2*q-1)*s*(3-U)-E d s q G)-(2*q-1)*(2*q-1)*s*P ∧
      0≤(1-q)*(1/2-s*X-4*s*(1-U))-s*U) ∨ (0<e d G → Y d X+2*P≤U))
    (hsimple : 0≤tangent q*s*l0 d s X+2*q*s*V d s q X-(1-q)*l0 d s X*E d s q G) :
    False := by
  let p := raw d s q X G P U
  obtain ⟨ir,K,eb,al,wing,v0,lv,cheap,_,excess,moment,res,oc,_,wt⟩ := bills
  obtain ⟨half,one,_,tD⟩ := ir
  change 1/2≤q at half; change q<1 at one
  change p.e*(if MarkedToLP.high p then p.s else p.a)≤p.b*(p.m-p.c-p.b) at oc
  dsimp only [raw,State.A,State.e,State.α,State.β,State.a,State.Q,State.V,State.V₀,
    State.N,State.Z,State.k,State.D,State.t,State.T,State.Γ,State.c,State.m,State.M]
    at tD K eb al wing v0 lv cheap excess moment res wt
  have sn := Std.le_of_lt sp
  have an : 0≤1-q := by grind only
  have ag : 2*d≤(1-q)*G := by
    have h : 0≤(1-q)*G-2*d := cancelNN sp (by grind only)
    grind only
  have gn : 0≤G := by
    apply Std.not_lt.mp; intro neg
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos an (Std.le_of_lt neg); grind only
  have hg := OrderedRing.mul_le_mul_of_nonneg_right (show 1-q≤1/2 by grind only) gn
  have gx : 0≤2*X-G := cancelNN sp (by grind only)
  have yu : 0≤U-Y d X := by dsimp only [Y]; apply cancelNN sp; grind only
  have u1 : 0≤1-U := cancelNN sp wn
  have pu : 0≤U-P := cancelNN sp (by grind only)
  have ep : 0≤P-(G-2*d) := cancelNN sp (by grind only)
  have se := OrderedRing.mul_nonneg sn ep
  have sd := OrderedRing.mul_le_mul_of_nonneg_left db.2 sn
  have gcap : G≤47/100 := by
    have h : 0≤47/100-G := cancelNN sp (by grind only)
    grind only
  have qcap := OrderedRing.mul_le_mul_of_nonneg_left gcap an
  have sg := OrderedRing.mul_le_mul_of_nonneg_left (show 156/1000≤G by grind only) sn
  have sep := OrderedRing.mul_nonneg sn (show 0≤P+(G-2*d)-156/1000 by grind only)
  have sdpos := OrderedRing.mul_nonneg sn (show 0≤d by grind only)
  have b1 : 3/100≤s ∧ s≤1/6 := by grind only
  have b2 : 1/2≤q ∧ q≤21/25 := by grind only
  have b3 : 7/100≤X ∧ X≤68/125 := by dsimp only [Y] at yu; grind only
  have b4 : 39/250≤G ∧ G≤47/100 := by grind only
  have b5 : 39/500≤P ∧ P≤1 := by grind only
  have b6 : 1/2≤U ∧ U≤1 := by dsimp only [Y] at yu; grind only
  have h0 : 0≤(1-q)*G-2*d := by grind only
  have h7 : 0≤L d s q X G := by dsimp only [L,V,Z]; apply cancelNN sp; grind only
  have h8 : 0≤ga d s q G := by dsimp only [ga]; grind only
  have h10 : 0≤q*E d s q G-s*(2*q-1)*P := by dsimp only [E,ga]; grind only
  have h11 : 0≤(d+s*(G+X))*ga d s q G-(1-q)*(d+s*G)+s*(2*d+3*s*G) := by
    dsimp only [ga]; grind only
  have h15 : 0≤P*(C d s G-s*(P+e d G))-s*(U-P)*(Y d X-(U-P)) := by
    dsimp only [C,e,Y]; apply cancelNN sp; grind only
  by_cases high : p.β<3*p.t
  · have hh : MarkedToLP.high p=true := by simp [MarkedToLP.high,high]
    rw [hh] at oc
    obtain ⟨h,j,⟨_,hu,_,ju⟩,pay,top,budget⟩ := spokes
    change p.b+p.e+p.Q*h+MarkedToLP.charged p*j≤p.m-p.c at budget
    simp only [MarkedToLP.charged,hh,ite_true] at budget
    have bn : 0≤p.b := by change 0≤s*P; exact OrderedRing.mul_nonneg sn (by grind only)
    have qn : 0≤p.Q := by change 0≤s-s*(1-U)-s*P; grind only
    have wn' : 0≤p.w := wn
    have mix := spokeMixed bn qn wn' hu pay top budget
    have h22 : 0≤P*(C d s G-s*(P+e d G))-s*((U-P)*(Y d X-(U-P))+(1-U)*e d G) := by
      dsimp only [p,raw,State.Q,State.α,State.D,State.c,State.β,State.e,State.m] at mix
      dsimp only [C,e,Y]; apply cancelNN sp; grind only
    dsimp only [p,raw,State.β,State.t,State.e,State.m,State.c] at high oc
    have h13 : 0≤P*(C d s G-s*P)-s*e d G*1 := by
      dsimp only [C,e]; apply cancelNN sp; grind only
    have h16 : 0≤d-3*s*(X-G) := by grind only
    by_cases sw : p.w≤p.Q
    · obtain ⟨bb,bb'⟩ := spokeBig bn wn' sw ju pay top budget
      dsimp only [p,raw,State.Q,State.α,State.D,State.c,State.β,State.e,State.m] at sw bb bb'
      apply bigEmpty d s q X G P U db b1 b2 b3 b4 b5 b6 h0 yu h7 h8 h10 h11 h13 h16 h17 h18
        _ h22
      all_goals (try dsimp only [C,e,Y]); apply cancelNN sp; grind only
    · have sw' : p.Q≤p.w := by grind only
      have ss := spokeSmall bn qn sw' hu pay budget
      dsimp only [p,raw,State.Q,State.α,State.D,State.c,State.β,State.e,State.m] at sw' ss
      have h6 : 0≤V d s q X := by
        dsimp only [V]; apply cancelNN sp; grind only
      have order : U-P<1-U := by
        apply Std.not_le.mp; intro rev
        have mul := OrderedRing.mul_le_mul_of_nonneg_left rev sn
        apply sw; change s*(1-U)≤s-s*(1-U)-s*P; grind only
      have lower : 81/2000≤d ∧ d≤11/250 := by grind only
      obtain ⟨h27,h28⟩ := topOr.resolve_right (by
        intro jump
        have near := jump (show 0<e d G by dsimp only [e]; grind only)
        dsimp only [Y] at near; grind only)
      apply smallEmpty d s q X G P U lower b1 b2 b3 b4 b5 b6 h0 gx yu pu h6 h7 h11 h13 h16
        h17 h18 _ h22 _ hsimple h27 h28
      all_goals (try dsimp only [C,e,Y]); apply cancelNN sp; grind only
  · have hh : MarkedToLP.high p=false := by simp [MarkedToLP.high,high]
    rw [hh] at oc
    dsimp only [p,raw,State.β,State.t,State.e,State.m,State.c,State.a] at high oc
    apply lowEmpty d s q X G P U db b1 b2 b3 b4 b5 b6 h0 yu h7 h8 h10 h11 _ h15 _ h17 h18 h20
    · dsimp only [C,e]; apply cancelNN sp; grind only
    · grind only

private theorem aligned (x : MiddleShort3006Inputs) (dom : MiddleShort1456Domain x.toMiddleShortData)
    {d s q X G P U : R} (db : 197/5000≤d ∧ d≤11/250) (sp : 0<s)
    (keep : x.β≤2919/2000 ∨ 3*x.t≤x.β ∨ x.wM≤x.Q)
    (hs : x.s=s) (hq : x.q=q) (hβ : x.β=3/2-d)
    (hD : x.D=1/2+s*X) (ht : x.t=1/2+s*G-s*X) (hm : x.m=1/2-d-s*G)
    (hb : x.b=s*P) (hQ : x.Q=s*(U-P)) (hw : x.wM=s*(1-U))
    (eqn : raw d s q X G P U=replayState x.toMiddleShortData) : False := by
  have hρ := dom.half
  have hE : x.E_phys=E d s q G := by
    rw [x.hE_eq,x.hΓ_eq,hρ,dom.unblocked,hs,hq,hβ,hm]
    dsimp only [E,ga]; grind only
  have ha : x.b+x.Q=s*U := by rw [hb,hQ]; grind only
  have an : 0≤x.b+x.Q := by have := x.hb_pos; have := x.hQ_nn; grind only
  have tn : 0≤2*x.q-1 := by have := x.hq.1; grind only
  have cap := dom.box.1.2
  change x.s≤1/6 at cap; rw [hs] at cap
  have sn := Std.le_of_lt sp
  have keep' : 81/2000≤d ∨ d≤3*s*(X-G) ∨ 1-U≤U-P := by
    simp only [hβ,ht,hQ,hw] at keep
    rcases keep with a|a|a
    · exact .inl (by grind only)
    · exact .inr (.inl (by grind only))
    · have h : 0≤(U-P)-(1-U) := cancelNN sp (by grind only)
      exact .inr (.inr (by grind only))
  apply lowerNorm db sp cap (hw ▸ x.hwM_nn) keep' (eqn ▸ dom.bills) (eqn ▸ dom.spokes)
  · have row := x.h2998_spread
    dsimp only [MiddleShortData.spread2998] at row
    have cut := OrderedRing.mul_le_mul_of_nonneg_left
      (posR_ge_self ((x.b+x.Q)+(x.t-x.m)-2*x.s+(x.D-(x.ρ-x.β*x.s)-x.s)))
      (OrderedRing.mul_nonneg tn an)
    have simple := Std.IsPreorder.le_trans _ _ _ cut row
    simp only [ha,hρ,hs,hq,hβ,hD,ht,hm] at simple
    dsimp only [L,V,Z]; apply cancelNN sp; grind only
  · have row := x.h2AL_bill
    dsimp only [MiddleShortData.twiceAL] at row
    simp only [ha,hρ,hs,hq,hβ,hD,ht,hm,hE] at row
    dsimp only [L,V,Z,Y,N,E,ga] at row ⊢; grind only
  · have row := x.hL_pi_total
    dsimp only at row
    have cut := OrderedRing.mul_le_mul_of_nonneg_left
      (posR_ge_self ((x.D-(x.ρ-x.β*x.s)-x.s)-x.Q)) an
    have lin : (x.b+x.Q)*((x.D-(x.ρ-x.β*x.s)-x.s)-x.Q)+
        x.b*((x.D+x.t-2*x.ρ)-2*(3/2-x.β)*x.s)≤x.b*(x.m-(x.ρ-x.β*x.s)) := by grind only
    simp only [hρ,hs,hβ,hD,ht,hm,hb,hQ] at lin
    dsimp only [C,e,Y]; apply cancelNN sp; grind only
  · rcases x.halltop_or_jump with ⟨ec,sz⟩|jump
    · left
      have qa := x.hq; rw [hq] at qa
      have qp : 0<q := by grind only
      have ap : 0<1-q := by grind only
      simp only [hE,hs,hq,hb,hQ] at ec
      simp only [hD,ha,hq,hw] at sz
      have ec' := OrderedRing.mul_le_mul_of_nonneg_left ec (Std.le_of_lt qp)
      have sz' := OrderedRing.mul_le_mul_of_nonneg_left sz (Std.le_of_lt ap)
      have paid := scaleDiv ((2*q-1)*(2*q-1)) qp
      have cost := scaleDiv (s*U) ap
      constructor
      · have paid' := congrArg (fun z : R => z*(s*P)) paid
        grind only
      · grind only
    · right; intro en
      have ep : 0<(x.D+x.t-2*x.ρ)-2*(3/2-x.β)*x.s := by
        have pos := OrderedRing.mul_pos sp en
        rw [hD,ht,hρ,hβ,hs]; dsimp only [e] at pos; grind only
      have row := jump ep
      simp only [hρ,hs,hβ,hD,hb,hQ] at row
      have h : 0≤U-(Y d X+2*P) := by dsimp only [Y]; apply cancelNN sp; grind only
      grind only
  · obtain ⟨ln,row⟩ := x.h3000_simple
    change 0<3*x.D-x.β at ln
    simp only [hβ,hD] at ln
    have qpos : 0<q := by have h := x.hq.1; rw [hq] at h; grind only
    apply simpleTangent qpos (by dsimp only [l0]; grind only) (Std.le_of_lt sp)
    simp only [hρ,hs,hq,hβ,hD,hE] at row
    dsimp only [l0,V]; grind only

/-- The two outer orderings are excluded on the entire replay domain. The third is
excluded through the closed score endpoint `2919/2000`. -/
theorem excludes_cases (x : MiddleShort3006Inputs) (dom : MiddleShort1456Domain x.toMiddleShortData)
    (keep : x.β≤2919/2000 ∨ 3*x.t≤x.β ∨ x.wM≤x.Q) : False := by
  let d := 3/2-x.β
  let X := (x.D-1/2)/x.s
  let G := (x.D+x.t-1)/x.s
  let P := x.b/x.s
  let U := (x.s-x.wM)/x.s
  have X' : x.s*X=x.D-1/2 := scaleDiv _ x.hs
  have G' : x.s*G=x.D+x.t-1 := scaleDiv _ x.hs
  have P' : x.s*P=x.b := scaleDiv _ x.hs
  have U' : x.s*U=x.s-x.wM := scaleDiv _ x.hs
  have hβ : x.β=3/2-d := by dsimp only [d]; grind only
  have hw : x.wM=x.s*(1-U) := by grind only
  have sc := dom.score
  have mass := x.hmass
  have sum := x.hDtm
  apply aligned x dom (d:=d) (s:=x.s) (q:=x.q) (X:=X) (G:=G) (P:=P) (U:=U)
    (by obtain ⟨_,_⟩ := sc; grind only) x.hs keep rfl rfl hβ (by grind only) (by grind only) (by grind only)
    P'.symm (by grind only) hw
  unfold raw replayState; rw [X',G',P',← hw]

theorem excludes_lower (x : MiddleShort3006Inputs) (dom : MiddleShort1456Domain x.toMiddleShortData)
    (hi : x.β≤2919/2000) : False := excludes_cases x dom (.inl hi)

/-- Only the strictly high, smaller-`Q` ordering above the proved endpoint remains. -/
theorem cover_of_residual
    (rest : ∀ x : MiddleShort3006Inputs, MiddleShort1456Domain x.toMiddleShortData →
      2919/2000<x.β → x.β<3*x.t → x.Q<x.wM →
      ¬InProvedBox x.toMiddleShortData → False) : MiddleShort1456Certificate := by
  intro x dom outside
  by_cases a : x.β≤2919/2000
  · exact excludes_lower x dom a
  by_cases b : 3*x.t≤x.β
  · exact excludes_cases x dom (.inr (.inl b))
  by_cases c : x.wM≤x.Q
  · exact excludes_cases x dom (.inr (.inr c))
  exact rest x dom (Std.not_le.mp a) (Std.not_le.mp b) (Std.not_le.mp c) outside

end Erdos1033.Leaf4MiddleShort1456Cover
