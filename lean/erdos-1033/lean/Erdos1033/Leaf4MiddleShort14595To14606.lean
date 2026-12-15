import Erdos1033.Leaf4MiddleShort1456Cover
import Erdos1033.EndToEndMasterAssembly

/-! The last closed gap interval `[0.0394,0.0405]` in the strictly high,
smaller-`Q` ordering. The high cash and reflected spread price the same
centered mass. A split at uncentered mass `s/25` eliminates that coordinate.
Every rational box is closed, including its shared splitting face. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section
namespace Erdos1033.Leaf4MiddleShort14595To14606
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

private def gB (d X G P : R) := G-X-1/2-d+P
private def lam (d q G : R) := (1-q)*G-2*d
private def cashCut (d s X G P U : R) :=
  P*(C d s G-s*(P+e d G))-s*(P*(1/25)+e d G*(1-U-1/25)+(U-P)*(Y d X-(U-P)))
private def wingCut (d s q X G P U : R) :=
  let w := 1-U
  let k := w-1/25
  let J := P*C d s G-s*U*(Y d X-(U-P))-s*gB d X G P*(P+k)
  V d s q X-(2*q-1)*((d+s*(G+X))*k-J-s*w*(2*lam d q G+3*(1/25)+2*(U-P)))-
    (5/2)*s*(2*q-1)*(2*X-G)*(P+k)

private def Alternatives (d s q X G P U : R) : Prop :=
  0≤3-5*q ∨ 0≤ -gB d X G P ∨ 0≤1-U-P ∨
  0≤2*(1-q)*lam d q G-(2*q-1)*U ∨ 0≤cashCut d s X G P U ∨ 0≤wingCut d s q X G P U

private theorem divUpper {a b k : R} (bp : 0<b) (h : a≤k*b) : a/b≤k := by
  have mul := Field.div_mul_cancel (x:=a) (Ne.symm (Std.ne_of_lt bp))
  apply Std.not_lt.mp; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_right bad bp
  grind only

private theorem divLower {a b k : R} (bp : 0<b) (h : k*b≤a) : k≤a/b := by
  have mul := Field.div_mul_cancel (x:=a) (Ne.symm (Std.ne_of_lt bp))
  apply Std.not_lt.mp; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_right bad bp
  grind only

/-- In physical units. If at most `h` is uncentered, the same centered mass
in both reflected bills can be bounded below by `w-h`. -/
private theorem coarseWing {q b w wc δ h Q el g M dt J K PW v : R}
    (qp : 3/5≤q) (qu : q<1) (bp : 0<b) (bw : w≤b)
    (cn : 0≤wc) (dn : 0≤δ) (wh : wc+δ=w) (dh : δ≤h)
    (qn : 0≤Q) (en : 0≤el) (gn : 0≤g) (mn : 0≤M) (dtn : 0≤dt)
    (j : K≤J-g*(b+wc))
    (spread : PW≤maxR 1 (2*wc/(b+wc))*K+wc*((1-q)*el/(2*q-1)+3*δ+2*Q))
    (bill : (2*q-1)*posR (M*wc-PW)+((2*q-1)/(1-q))*dt*(b+wc)≤v) :
    (2*q-1)*(M*(w-h)-(J-g*(b+w-h))-w*(2*el+3*h+2*Q))+
      (5/2)*(2*q-1)*dt*(b+w-h)≤v := by
  have tp : 0<2*q-1 := by grind only
  have tn := Std.le_of_lt tp
  have ap : 0<1-q := by grind only
  have dp : 0<b+wc := by grind only
  have one : maxR 1 (2*wc/(b+wc))=1 := by
    have hfrac : 2*wc/(b+wc)≤1 := divUpper dp (by grind only)
    unfold maxR; split <;> grind only
  rw [one,Semiring.one_mul] at spread
  have frac : (1-q)*el/(2*q-1)≤2*el := divUpper tp (by
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 1-q≤2*(2*q-1) by grind only) en
    grind only)
  have pr : (5/2)*(2*q-1)≤(2*q-1)/(1-q) := divLower ap (by
    have := OrderedRing.mul_le_mul_of_nonneg_right (show (5/2)*(1-q)≤1 by grind only) tn
    grind only)
  have rr := OrderedRing.mul_le_mul_of_nonneg_left
    (show (1-q)*el/(2*q-1)+3*δ+2*Q≤2*el+3*h+2*Q by grind only) cn
  have rr' := OrderedRing.mul_le_mul_of_nonneg_right (show wc≤w by grind only)
    (show 0≤2*el+3*h+2*Q by grind only)
  have s1 := OrderedRing.mul_le_mul_of_nonneg_left (show b+w-h≤b+wc by grind only) gn
  have s2 := OrderedRing.mul_le_mul_of_nonneg_left (show w-h≤wc by grind only) mn
  have p := posR_ge_self (M*wc-PW)
  have lp : M*(w-h)-(J-g*(b+w-h))-w*(2*el+3*h+2*Q)≤posR (M*wc-PW) := by grind only
  have cp := OrderedRing.mul_le_mul_of_nonneg_left lp tn
  have dp' := OrderedRing.mul_nonneg dtn (Std.le_of_lt dp)
  have cr := OrderedRing.mul_le_mul_of_nonneg_right pr dp'
  have tr : 0≤(5/2)*(2*q-1)*dt := OrderedRing.mul_nonneg (by grind only) dtn
  have cr' := OrderedRing.mul_le_mul_of_nonneg_left (show b+w-h≤b+wc by grind only) tr
  grind only

private theorem physicalAlternative (x : MiddleShort3006Inputs)
    (dom : MiddleShort1456Domain x.toMiddleShortData)
    {d s q X G P U : R} (sp : 0<s) (du : d≤81/2000) (xl : 7/100≤X)
    (high : x.β<3*x.t) (small : x.Q<x.wM)
    (hs : x.s=s) (hq : x.q=q) (hβ : x.β=3/2-d)
    (hD : x.D=1/2+s*X) (ht : x.t=1/2+s*G-s*X) (hm : x.m=1/2-d-s*G)
    (hb : x.b=s*P) (hQ : x.Q=s*(U-P)) (hw : x.wM=s*(1-U)) :
    Alternatives d s q X G P U := by
  classical
  unfold Alternatives
  by_cases pr : 0≤3-5*q
  · exact .inl pr
  apply Or.inr
  by_cases gp : 0≤ -gB d X G P
  · exact .inl gp
  apply Or.inr
  by_cases bw : 0≤1-U-P
  · exact .inl bw
  apply Or.inr
  by_cases el : 0≤2*(1-q)*lam d q G-(2*q-1)*U
  · exact .inl el
  apply Or.inr
  let c := x.ρ-x.β*x.s
  let α := x.D-c-x.s
  let eπ := (x.D+x.t-2*x.ρ)-2*(3/2-x.β)*x.s
  let elam := (1-x.q)*(x.D+x.t-2*x.ρ)-2*(3/2-x.β)*x.s-2*x.q*(x.ρ-1/2)
  let g := x.t-c-2*x.s+x.b
  have hρ := dom.half
  have eqY : α=s*Y d X := by dsimp only [α,c,Y]; rw [hρ,hβ,hs,hD]; grind only
  have eqE : eπ=s*e d G := by dsimp only [eπ,e]; rw [hρ,hβ,hs,hD,ht]; grind only
  have eqL : elam=s*lam d q G := by dsimp only [elam,lam]; rw [hρ,hβ,hs,hq,hD,ht]; grind only
  have eqG : g=s*gB d X G P := by dsimp only [g,c,gB]; rw [hρ,hβ,hs,ht,hb]; grind only
  have eqC : x.m-c=C d s G := by dsimp only [c,C]; rw [hρ,hβ,hs,hm]; grind only
  have qa : x.Q<α := by
    have mass := x.hmass; have bpos := x.hb_pos
    have ylo := OrderedRing.mul_le_mul_of_nonneg_left
      (show 1/2≤Y d X by dsimp only [Y]; grind only) (Std.le_of_lt sp)
    rw [eqY]; grind only
  have tp : 0<2*x.q-1 := by rw [hq]; grind only
  have ep : 2*(1-x.q)*elam<(2*x.q-1)*(x.b+x.Q) := by
    rw [eqL,hq,hb,hQ]
    have := OrderedRing.mul_pos sp (show 0<(2*q-1)*U-2*(1-q)*lam d q G by grind only)
    grind only
  have gpos : 0<g := eqG ▸ OrderedRing.mul_pos sp (by grind only)
  by_cases big : s*(1/25)≤x.δ
  · left
    have row := x.hhigh_cash high
    change x.b*x.δ+maxR (maxR 0 g) eπ*x.w_c+
      x.Q*maxR 0 (if x.Q<α then maxR (α-x.Q) eπ else α-x.Q)≤x.b*((x.m-c)-x.b-eπ) at row
    simp only [qa,ite_true] at row
    have fb := OrderedRing.mul_le_mul_of_nonneg_right (maxR_ge_right (maxR 0 g) eπ) x.hw_c_nn
    have yh := Std.IsPreorder.le_trans _ _ _ (maxR_ge_left (α-x.Q) eπ) (maxR_ge_right 0 _)
    have fh := OrderedRing.mul_le_mul_of_nonneg_left yh x.hQ_nn
    have coef := OrderedRing.mul_le_mul_of_nonneg_left big
      (show 0≤x.b-eπ by have h := x.he_π_le_b; change eπ≤x.b at h; grind only)
    have part := congrArg (fun z : R => eπ*z) x.hw_part
    have pay : x.b*(s*(1/25))+eπ*(x.wM-s*(1/25))+x.Q*(α-x.Q)≤x.b*((x.m-c)-x.b-eπ) := by
      grind only
    rw [hb,eqE,hw,hQ,eqY,eqC] at pay
    dsimp only [cashCut]; apply cancelNN sp; grind only
  · right
    have row := x.hhigh_reflected_wing high qa tp ep gpos
    obtain ⟨_,jk,price,bill⟩ := row
    let mid := x.b*(x.m-c)-(x.b+x.Q)*(α-x.Q)
    let J := x.b*(x.m-c)-(x.b+x.Q)*maxR eπ (α-x.Q)-
      (g+(x.Q-minR x.Q ((1-x.q)*elam/(2*x.q-1))))*(x.b+x.w_c)
    change J≤mid-g*(x.b+x.w_c) at jk
    have cmp : x.wM≤x.b := by
      have h := OrderedRing.mul_le_mul_of_nonneg_left (show 1-U≤P by grind only) (Std.le_of_lt sp)
      rw [hw,hb]; exact h
    have en : 0≤elam := x.heLam_nn
    have dt : 0≤x.D-x.t := by have := x.hord.2; grind only
    have md : 0≤x.D-x.m := by obtain ⟨_,_⟩ := x.hord; grind only
    have fin := coarseWing (q:=x.q) (b:=x.b) (w:=x.wM) (wc:=x.w_c) (δ:=x.δ)
      (h:=s*(1/25)) (Q:=x.Q) (el:=elam) (g:=g) (M:=x.D-x.m) (dt:=x.D-x.t)
      (J:=mid) (K:=J) (PW:=x.P_W)
      (by rw [hq]; grind only) x.hq.2 x.hb_pos cmp x.hw_c_nn x.hδ_nn x.hw_part
      (by grind only) x.hQ_nn en (Std.le_of_lt gpos) md dt jk price bill
    dsimp only [mid] at fin
    rw [eqG,eqC,eqY,eqL,hρ,hβ,hs,hq,hD,ht,hm,hb,hQ,hw] at fin
    dsimp only [wingCut,V]; apply cancelNN sp; grind only


-- The common row numbers and integer scalings agree with the 3294 small-order cover.
private def row0 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row0Valid (d s q X G P U : R) (h : 0≤(1-q)*G-2*d) :
    0≤value (coords d s q X G P U) row0 := by
  dsimp only [row0,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row18 : Poly 7 := (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row18Valid (d s q X G P U : R) (h : 0≤2*X-G) :
    0≤value (coords d s q X G P U) row18 := by
  dsimp only [row18,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row1 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 2) (.c 0))
private theorem row1Valid (d s q X G P U : R) (h : 0≤U-(Y d X)) :
    0≤value (coords d s q X G P U) row1 := by
  dsimp only [row1,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row19 : Poly 7 := (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 1) (.c 0))
private theorem row19Valid (d s q X G P U : R) (h : 0≤U-P) :
    0≤value (coords d s q X G P U) row19 := by
  dsimp only [row19,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row20 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row20Valid (d s q X G P U : R) (h : 0≤(V d s q X)) :
    0≤value (coords d s q X G P U) row20 := by
  dsimp only [row20,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row2 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 1) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row2Valid (d s q X G P U : R) (h : 0≤(L d s q X G)) :
    0≤value (coords d s q X G P U) row2 := by
  dsimp only [row2,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row5 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row5Valid (d s q X G P U : R) (h : 0≤(d+s*(G+X))*(ga d s q G)-(1-q)*(d+s*G)+s*(2*d+3*s*G)) :
    0≤value (coords d s q X G P U) row5 := by
  dsimp only [row5,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row12 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0))
private theorem row12Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*P)-s*(e d G)*1) :
    0≤value (coords d s q X G P U) row12 := by
  dsimp only [row12,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row13 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem row13Valid (d s q X G P U : R) (h : 0≤(d-3*s*(X-G))) :
    0≤value (coords d s q X G P U) row13 := by
  dsimp only [row13,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row9 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 1) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c (-3)) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-4)) (.c 0)) (.x (.c 6) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-8)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row9Valid (d s q X G P U : R) (h : 0≤(L d s q X G)-(2*q-1)*U*(d+s*(2*G-3/2-d+U))) :
    0≤value (coords d s q X G P U) row9 := by
  dsimp only [row9,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row10 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 7) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0))) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c (-8)) (.c 0))) (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 6) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.x (.c 0) (.c 0) (.c 8)))) (.x (.x (.x (.c 0) (.c 0) (.x (.c (-6)) (.c 4) (.c 0))) (.x (.c 0) (.c 0) (.c 12)) (.x (.c 0) (.x (.c 0) (.c 6) (.c 0)) (.c 0))) (.x (.x (.c 0) (.c 0) (.c (-4))) (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-6)))) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 0) (.c 4))) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.x (.c (-3)) (.c (-2)) (.c 0))) (.x (.c 0) (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 6) (.c 4) (.c 0))) (.c 0)) (.x (.x (.c 0) (.c 0) (.c (-2))) (.x (.c 0) (.c 0) (.c 4)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 0) (.c 8)) (.x (.c 0) (.c 0) (.c (-16))) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 0) (.c 2)) (.x (.c 0) (.c 0) (.c (-4))) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row10Valid (d s q X G P U : R) (h : 0≤2*s*(1-q)*(L d s q X G)+(2*q-1)*s*s*U*(2-(Y d X)-U)-(2*(2*q-1)*s*U-q*(E d s q G))*(N d s X G)) :
    0≤value (coords d s q X G P U) row10 := by
  dsimp only [row10,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row21 : Poly 7 := (.x (.x (.c 1) (.c 1) (.c 0)) (.c (-2)) (.c 0))
private theorem row21Valid (d s q X G P U : R) (h : 0≤(1-U)-(U-P)) :
    0≤value (coords d s q X G P U) row21 := by
  dsimp only [row21,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

private def row15 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem row15Valid (d s q X G P U : R) (h : 0≤P*((C d s G)-s*(P+(e d G)))-s*((U-P)*((Y d X)-(U-P))+(1-U)*(e d G))) :
    0≤value (coords d s q X G P U) row15 := by
  dsimp only [row15,coords,value,Y,e,C,V,Z,L,ga,E,N,l0,tangent] at h ⊢; grind only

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

private def priceBad : Poly 7 := (.x (.x (.x (.x (.x (.c 3) (.c (-5)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))
private theorem priceBadValid (d s q X G P U : R) (h : 0≤3-5*q) :
    0≤value (coords d s q X G P U) priceBad := by
  dsimp only [priceBad,coords,value,cashCut,wingCut,gB,lam,Y,e,C,V] at h ⊢
  grind only

private def gneg : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 2) (.c 0)) (.c (-2)) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0))
private theorem gnegValid (d s q X G P U : R) (h : 0≤-gB d X G P) :
    0≤value (coords d s q X G P U) gneg := by
  dsimp only [gneg,coords,value,cashCut,wingCut,gB,lam,Y,e,C,V] at h ⊢
  grind only

private def smallBottom : Poly 7 := (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c (-1)) (.c 0))
private theorem smallBottomValid (d s q X G P U : R) (h : 0≤1-U-P) :
    0≤value (coords d s q X G P U) smallBottom := by
  dsimp only [smallBottom,coords,value,cashCut,wingCut,gB,lam,Y,e,C,V] at h ⊢
  grind only

private def lamBad : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 2) (.c (-4)) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 1) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))
private theorem lamBadValid (d s q X G P U : R) (h : 0≤2*(1-q)*lam d q G-(2*q-1)*U) :
    0≤value (coords d s q X G P U) lamBad := by
  dsimp only [lamBad,coords,value,cashCut,wingCut,gB,lam,Y,e,C,V] at h ⊢
  grind only

private def cash4 : Poly 7 := (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 96) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-48)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-50)) (.c 0)) (.c 98) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 50) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-100)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-25)) (.c (-50)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-50)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 50) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-100)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 50) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem cash4Valid (d s q X G P U : R) (h : 0≤cashCut d s X G P U) :
    0≤value (coords d s q X G P U) cash4 := by
  dsimp only [cash4,coords,value,cashCut,wingCut,gB,lam,Y,e,C,V] at h ⊢
  grind only

private def strong4 : Poly 7 := (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-30)) (.c 152) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-96)) (.c 0)) (.x (.c 60) (.c (-304)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 90) (.c 0)) (.x (.c 50) (.c (-480)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-124)) (.c 0)) (.x (.c 0) (.c 348) (.c 0)) (.x (.c 0) (.c (-200)) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 50) (.c 0)) (.c 48) (.c 0)) (.x (.x (.c 0) (.c (-100)) (.c 0)) (.c (-96)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 200) (.c 0)) (.x (.c 0) (.c (-400)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-25)) (.c 0)) (.x (.c 0) (.c 50) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 50) (.c 0)) (.x (.c 0) (.c (-100)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.x (.c 0) (.c (-50)) (.c 0)) (.x (.c (-44)) (.c (-200)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 100) (.c 0)) (.x (.c 88) (.c 400) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-200)) (.c 0)) (.x (.c 0) (.c 400) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 125) (.c 0)) (.x (.c 0) (.c (-350)) (.c 0)) (.x (.c 0) (.c 200) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-100)) (.c 0)) (.x (.c 0) (.c 200) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 50) (.c 0)) (.x (.c 0) (.c (-100)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)))
private theorem strong4Valid (d s q X G P U : R) (h : 0≤wingCut d s q X G P U) :
    0≤value (coords d s q X G P U) strong4 := by
  dsimp only [strong4,coords,value,cashCut,wingCut,gB,lam,Y,e,C,V] at h ⊢
  grind only

private def rows : List (Poly 7) := [row0, row18, row1, row19, row20, row2, row5, row12, row13, row9, row10, row21, row15, row22, row23, row24, row25]
private def upperBox : Nat → SlotBounds.Check.I
  | 0 => ⟨394,405,10000⟩
  | 1 => ⟨9,50,300⟩
  | 2 => ⟨25,42,50⟩
  | 3 => ⟨35,272,500⟩
  | 4 => ⟨78,235,500⟩
  | 5 => ⟨39,500,500⟩
  | 6 => ⟨1,2,2⟩
  | _ => ⟨0,0,1⟩

-- The six pruned trees share one geometric subdivision. Each uses only the imported box verifier.
private def priceBadTree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.stop [(3,7),(7,1000),(8,12),(11,261),(12,4),(14,34),(0,4)])
    (.stop [(0,1)]))
    (.stop [(14,1)]))
    (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 3 ⟨35,272,500⟩ (.split 6 ⟨1,2,2⟩ (.stop [(3,21),(5,17),(6,141),(7,2000),(8,74),(10,533),(14,222),(0,55)])
    (.stop [(7,100),(10,37),(11,73),(12,1),(13,5),(14,9),(0,3)]))
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(3,5),(6,1),(10,50),(12,4),(14,38),(0,2)])
    (.stop [(3,1),(7,100),(8,7),(9,21),(10,33),(11,69),(14,28),(0,3)]))))
    (.stop [(0,1)]))
    (.stop [(3,1),(5,4),(6,12),(8,16),(14,100),(0,1)])))
private theorem priceBadChecked : NonStripPart2.Boxes.verify (priceBad::rows) upperBox priceBadTree=true := by decide +kernel

private def gnegTree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 5 ⟨39,500,500⟩ (.stop [(1,6),(3,7),(7,1000),(12,5),(14,54)])
    (.stop [(1,11),(3,1),(7,100),(8,9),(11,54),(14,14)]))
    (.split 1 ⟨18,59,600⟩ (.stop [(1,32),(3,1),(7,100),(8,10),(12,1),(14,44)])
    (.split 5 ⟨39,500,500⟩ (.stop [(1,350),(3,7),(7,1000),(8,183),(12,5),(14,272)])
    (.stop [(1,50),(3,2),(8,1),(14,48),(0,2)]))))
    (.stop [(14,1)]))
    (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 3 ⟨35,272,500⟩ (.split 6 ⟨1,2,2⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨156,313,1000⟩ (.split 5 ⟨39,500,500⟩ (.split 2 ⟨50,67,100⟩ (.stop [(6,1)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(1,28),(3,1),(6,16),(7,100),(14,45)])
    (.split 3 ⟨70,307,1000⟩ (.stop [(1,2),(6,1),(7,5)])
    (.stop [(1,40),(3,1),(6,24),(7,100),(14,20)]))))
    (.stop [(1,97),(3,5),(6,66),(7,200),(14,82),(0,3)]))
    (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨50,67,100⟩ (.stop [(7,1)])
    (.split 5 ⟨39,500,500⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(6,1),(14,5)])
    (.split 4 ⟨469,626,2000⟩ (.split 1 ⟨118,159,1200⟩ (.split 2 ⟨117,134,200⟩ (.stop [(7,1)])
    (.split 6 ⟨2,3,4⟩ (.stop [(3,3),(6,13),(7,500),(14,67),(0,1)])
    (.stop [(14,1)])))
    (.split 6 ⟨2,3,4⟩ (.stop [(3,22),(6,331),(14,500),(15,5),(0,6)])
    (.stop [(6,1),(14,1)])))
    (.stop [(6,19),(13,7),(14,50),(0,1)])))
    (.stop [(0,1)])))
    (.split 5 ⟨39,500,500⟩ (.split 6 ⟨2,3,4⟩ (.stop [(3,1)])
    (.split 2 ⟨50,67,100⟩ (.stop [(7,5),(10,1),(14,2)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(14,1)])
    (.stop [(3,1),(6,18),(14,50)]))))
    (.stop [(3,1),(6,13),(14,20),(0,1)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(6,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(3,1),(6,100),(8,11),(14,58)])
    (.stop [(3,1),(6,50),(14,30),(0,1)]))))
    (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(1,13),(6,15),(7,13),(12,1),(14,20)])
    (.stop [(6,3),(14,20)]))
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,94),(3,1),(6,62),(7,200),(14,71),(0,1)])
    (.stop [(6,1),(14,2)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(1,21),(3,6),(6,30),(12,5),(14,50)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,52),(3,2),(6,35),(7,100),(8,4),(9,14),(10,5),(14,45)])
    (.stop [(3,1),(10,16),(14,20),(16,3)])))))
    (.split 3 ⟨35,272,500⟩ (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.split 5 ⟨78,539,1000⟩ (.split 6 ⟨1,2,2⟩ (.stop [(1,156),(2,10),(3,12),(6,194),(8,144),(14,1000),(15,1),(17,35)])
    (.stop [(12,1)]))
    (.split 6 ⟨1,2,2⟩ (.split 2 ⟨67,84,100⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 6 ⟨2,3,4⟩ (.split 3 ⟨70,307,1000⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(1,177),(3,14),(5,48),(6,17),(7,500),(14,306),(0,4)])
    (.split 2 ⟨134,151,200⟩ (.stop [(1,4750),(3,508),(6,3148),(14,10000),(15,158),(0,120)])
    (.stop [(1,1)])))
    (.stop [(3,1)]))
    (.stop [(1,76),(3,2),(6,76),(14,200),(0,1)]))
    (.stop [(3,1),(14,50),(0,1)]))
    (.split 3 ⟨70,307,1000⟩ (.split 6 ⟨2,3,4⟩ (.stop [(1,104),(3,8),(6,98),(14,200),(15,1),(17,6),(0,5)])
    (.stop [(1,1),(6,1),(14,2)]))
    (.stop [(1,7),(3,1),(6,10),(14,20),(17,1)])))
    (.stop [(1,1)]))
    (.stop [(1,2),(6,1),(14,5)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.split 6 ⟨1,2,2⟩ (.stop [(1,26),(3,3),(6,26),(14,50),(0,3)])
    (.stop [(1,1),(6,1),(14,2)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.stop [(1,51),(3,2),(8,42),(9,16),(10,92),(12,3),(14,500),(16,88)])))))
    (.stop [(3,1),(8,25),(14,200),(0,1)])))
private theorem gnegChecked : NonStripPart2.Boxes.verify (gneg::rows) upperBox gnegTree=true := by decide +kernel

private def smallBottomTree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.stop [(3,4),(7,500),(8,2),(12,3),(14,11),(0,3)])
    (.split 1 ⟨18,59,600⟩ (.stop [(1,58),(3,1),(7,200),(12,1),(14,60)])
    (.split 5 ⟨39,500,500⟩ (.stop [(1,350),(3,7),(7,1000),(8,281),(12,1),(14,264),(0,8)])
    (.stop [(0,1)]))))
    (.stop [(14,1)]))
    (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 3 ⟨35,272,500⟩ (.split 6 ⟨1,2,2⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨156,313,1000⟩ (.split 5 ⟨39,500,500⟩ (.split 2 ⟨50,67,100⟩ (.stop [(6,1)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(1,28),(3,1),(6,16),(7,100),(14,45)])
    (.stop [(1,217),(3,4),(6,137),(7,500),(14,85),(0,6)])))
    (.stop [(0,1)]))
    (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨50,67,100⟩ (.stop [(7,1)])
    (.split 5 ⟨39,500,500⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(6,1),(14,5)])
    (.split 4 ⟨469,626,2000⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(2,1),(3,6),(7,1000),(14,132),(0,7)])
    (.stop [(3,22),(5,131),(6,301),(7,54),(14,500),(0,26)]))
    (.stop [(2,1),(3,1),(6,4),(14,20),(0,1)])))
    (.stop [(0,1)])))
    (.split 5 ⟨39,500,500⟩ (.split 6 ⟨2,3,4⟩ (.stop [(3,1)])
    (.stop [(3,1),(6,43),(14,200),(0,5)]))
    (.stop [(0,1)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(6,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(3,1),(6,50),(8,12),(14,29)])
    (.stop [(0,1)]))))
    (.stop [(12,1),(0,1)]))
    (.stop [(3,1),(12,1),(0,1)]))
    (.split 3 ⟨35,272,500⟩ (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.split 5 ⟨78,539,1000⟩ (.split 6 ⟨1,2,2⟩ (.stop [(1,156),(2,10),(3,12),(6,194),(8,144),(14,1000),(15,1),(17,35)])
    (.stop [(12,1)]))
    (.split 6 ⟨1,2,2⟩ (.split 2 ⟨67,84,100⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 6 ⟨2,3,4⟩ (.split 3 ⟨70,307,1000⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(1,99),(2,7),(3,11),(5,19),(6,46),(7,162),(14,200),(0,5)])
    (.stop [(1,5177),(3,621),(6,2034),(14,10000),(15,253),(0,253)]))
    (.stop [(3,1)]))
    (.stop [(1,5),(6,4),(14,20),(0,1)]))
    (.stop [(2,1),(3,1),(14,20),(0,1)]))
    (.split 3 ⟨70,307,1000⟩ (.stop [(1,106),(3,11),(6,43),(14,200),(15,5),(17,4),(0,15)])
    (.stop [(1,33),(3,2),(6,23),(14,50),(17,2),(0,3)])))
    (.stop [(1,1)]))
    (.stop [(0,1)]))))
    (.stop [(0,1)]))
    (.stop [(3,1),(12,1),(0,1)])))
    (.stop [(6,1),(8,4),(14,50),(16,3),(0,2)])))
private theorem smallBottomChecked : NonStripPart2.Boxes.verify (smallBottom::rows) upperBox smallBottomTree=true := by decide +kernel

private def lamBadTree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.stop [(3,7),(7,500),(8,21),(12,5),(14,17),(0,32)])
    (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 3 ⟨35,272,500⟩ (.stop [(6,3),(7,10),(8,1),(14,1),(0,1)])
    (.stop [(3,5),(6,25),(7,200),(8,8),(10,16),(12,2),(14,20),(0,8)]))
    (.stop [(0,1)]))
    (.stop [(3,1),(6,24),(8,22),(14,100),(0,5)])))
private theorem lamBadChecked : NonStripPart2.Boxes.verify (lamBad::rows) upperBox lamBadTree=true := by decide +kernel

private def cash4Tree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 5 ⟨39,500,500⟩ (.stop [(1,6),(3,7),(7,1000),(12,5),(14,54)])
    (.stop [(1,11),(3,1),(7,100),(8,9),(11,54),(14,14)]))
    (.split 1 ⟨18,59,600⟩ (.stop [(1,37),(3,1),(7,200),(8,3),(12,1),(14,37)])
    (.split 5 ⟨39,500,500⟩ (.stop [(1,350),(3,7),(7,1000),(8,183),(12,5),(14,272)])
    (.stop [(1,75),(3,1),(7,200),(8,71),(14,28)]))))
    (.stop [(14,1)]))
    (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 3 ⟨35,272,500⟩ (.split 6 ⟨1,2,2⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨156,313,1000⟩ (.split 5 ⟨39,500,500⟩ (.split 2 ⟨50,67,100⟩ (.stop [(6,1)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(1,28),(3,1),(6,16),(7,100),(14,45)])
    (.split 3 ⟨70,307,1000⟩ (.stop [(1,2),(6,1),(7,5)])
    (.stop [(1,42),(3,1),(6,22),(7,100),(14,19)]))))
    (.split 2 ⟨50,67,100⟩ (.stop [(6,1)])
    (.split 5 ⟨539,1000,1000⟩ (.split 3 ⟨70,307,1000⟩ (.stop [(1,2),(6,1),(7,5)])
    (.stop [(1,233),(3,6),(6,154),(7,500),(8,40),(14,90)]))
    (.stop [(4,1)]))))
    (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨50,67,100⟩ (.stop [(7,1)])
    (.split 5 ⟨39,500,500⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(6,1),(7,1),(14,5)])
    (.split 4 ⟨469,626,2000⟩ (.split 1 ⟨118,159,1200⟩ (.split 2 ⟨117,134,200⟩ (.stop [(7,1)])
    (.split 6 ⟨2,3,4⟩ (.stop [(3,5),(7,1000),(14,43),(0,3)])
    (.stop [(14,1)])))
    (.split 6 ⟨2,3,4⟩ (.stop [(3,29),(5,190),(6,358),(7,500),(14,132),(0,18)])
    (.stop [(6,1),(14,1)])))
    (.stop [(2,1),(3,1),(14,20)])))
    (.split 4 ⟨469,626,2000⟩ (.split 6 ⟨2,3,4⟩ (.split 1 ⟨118,159,1200⟩ (.split 5 ⟨539,1000,1000⟩ (.split 2 ⟨117,134,200⟩ (.stop [(7,1)])
    (.split 5 ⟨1078,1539,2000⟩ (.stop [(2,75),(3,517),(7,100000),(8,878),(0,265)])
    (.stop [(4,1)])))
    (.stop [(4,1)]))
    (.split 5 ⟨539,1000,1000⟩ (.split 2 ⟨117,134,200⟩ (.stop [(6,1)])
    (.split 5 ⟨1078,1539,2000⟩ (.split 3 ⟨140,377,2000⟩ (.split 6 ⟨4,5,8⟩ (.stop [(2,1),(3,1),(6,5)])
    (.stop [(3,1),(4,7),(5,12),(6,154),(7,200),(0,7)]))
    (.stop [(3,7),(6,100),(0,4)]))
    (.stop [(4,1)])))
    (.stop [(4,1)])))
    (.stop [(6,20),(8,5),(0,1)]))
    (.stop [(8,1)]))))
    (.split 5 ⟨39,500,500⟩ (.split 6 ⟨2,3,4⟩ (.stop [(3,1)])
    (.split 2 ⟨50,67,100⟩ (.stop [(7,200),(10,19),(0,1)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(14,1)])
    (.stop [(6,5),(0,1)]))))
    (.split 2 ⟨50,67,100⟩ (.stop [(7,5),(10,1)])
    (.split 5 ⟨539,1000,1000⟩ (.split 6 ⟨2,3,4⟩ (.stop [(3,1)])
    (.stop [(3,1),(6,50),(8,22),(0,2)]))
    (.stop [(4,1)]))))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(6,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(3,1),(6,50),(8,13),(14,31)])
    (.stop [(3,1),(6,100),(8,43),(14,24)]))))
    (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(1,37),(6,31),(12,1),(14,50)])
    (.stop [(10,54),(12,1),(14,100)]))
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,284),(7,500),(10,200),(14,3),(0,6)])
    (.stop [(10,20),(14,6),(0,1)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(1,98),(3,29),(6,100),(12,31),(0,8)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,31),(3,1),(7,100),(8,2),(9,10),(10,36),(0,1)])
    (.stop [(3,5),(10,36),(14,50),(0,2)])))))
    (.split 3 ⟨35,272,500⟩ (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.split 5 ⟨78,539,1000⟩ (.split 6 ⟨1,2,2⟩ (.stop [(1,156),(2,10),(3,12),(6,194),(8,144),(14,1000),(15,1),(17,35)])
    (.stop [(12,1)]))
    (.split 6 ⟨1,2,2⟩ (.split 2 ⟨67,84,100⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 6 ⟨2,3,4⟩ (.split 3 ⟨70,307,1000⟩ (.split 1 ⟨118,159,1200⟩ (.split 2 ⟨134,151,200⟩ (.split 5 ⟨617,1078,2000⟩ (.stop [(1,20),(2,1),(3,1),(5,2),(6,14),(7,18),(0,3)])
    (.split 3 ⟨140,377,2000⟩ (.stop [(1,500),(3,40),(5,329),(6,206),(7,426),(0,36)])
    (.stop [(1,7),(3,1),(6,5),(7,10),(0,1)])))
    (.stop [(1,1)]))
    (.split 2 ⟨134,151,200⟩ (.split 5 ⟨617,1078,2000⟩ (.stop [(1,50),(3,1),(6,22),(15,1),(0,4)])
    (.split 3 ⟨140,377,2000⟩ (.stop [(1,100),(3,8),(5,54),(6,62),(15,2),(0,7)])
    (.stop [(1,100),(3,12),(6,100),(0,9)])))
    (.stop [(1,1)])))
    (.stop [(3,1)]))
    (.stop [(1,241),(3,2),(6,239),(14,500),(0,4)]))
    (.stop [(2,1),(3,1),(14,20)]))
    (.split 3 ⟨70,307,1000⟩ (.split 6 ⟨2,3,4⟩ (.stop [(1,77),(3,5),(6,46),(14,100),(15,2)])
    (.stop [(1,4),(6,3),(14,5)]))
    (.stop [(1,7),(3,1),(6,10),(14,20),(17,1)])))
    (.stop [(1,1)]))
    (.stop [(1,2),(6,1),(14,5)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.split 6 ⟨1,2,2⟩ (.split 2 ⟨67,84,100⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 5 ⟨539,1000,1000⟩ (.split 6 ⟨2,3,4⟩ (.split 1 ⟨118,159,1200⟩ (.split 3 ⟨70,307,1000⟩ (.split 4 ⟨938,1095,4000⟩ (.split 2 ⟨134,151,200⟩ (.split 5 ⟨1078,1539,2000⟩ (.split 3 ⟨140,377,2000⟩ (.split 6 ⟨4,5,8⟩ (.stop [(2,1),(3,1)])
    (.stop [(1,100),(2,3),(3,3),(4,6),(5,7),(6,74),(7,84),(0,7)]))
    (.stop [(1,1000),(3,128),(4,13),(6,829),(7,654),(0,75)]))
    (.stop [(4,1)]))
    (.stop [(1,1)]))
    (.stop [(3,10),(8,100),(0,9)]))
    (.stop [(3,1)]))
    (.split 4 ⟨938,1095,4000⟩ (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨134,151,200⟩ (.split 5 ⟨1078,1539,2000⟩ (.split 3 ⟨140,377,2000⟩ (.split 6 ⟨4,5,8⟩ (.stop [(1,2),(2,1),(3,1)])
    (.stop [(1,500),(3,16),(4,28),(6,445),(15,11),(0,34)]))
    (.split 6 ⟨4,5,8⟩ (.stop [(3,1)])
    (.stop [(1,100),(3,3),(4,4),(6,98),(0,6)])))
    (.stop [(4,1)]))
    (.stop [(1,1)]))
    (.stop [(3,1)]))
    (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨134,151,200⟩ (.split 5 ⟨1078,1539,2000⟩ (.split 3 ⟨140,377,2000⟩ (.stop [(3,2),(15,1),(0,1)])
    (.stop [(1,50),(3,17),(4,2),(15,5),(0,9)]))
    (.stop [(4,1)]))
    (.stop [(1,1)]))
    (.stop [(3,1)]))))
    (.split 3 ⟨70,307,1000⟩ (.stop [(1,50),(4,1),(6,50),(8,16),(0,4)])
    (.stop [(1,10),(3,1),(6,10),(8,4),(0,1)])))
    (.stop [(4,1)]))
    (.stop [(8,1)]))
    (.split 5 ⟨539,1000,1000⟩ (.split 3 ⟨70,307,1000⟩ (.split 6 ⟨2,3,4⟩ (.split 4 ⟨469,626,2000⟩ (.split 2 ⟨134,151,200⟩ (.stop [(1,200),(3,16),(6,191),(8,109),(15,7),(0,7)])
    (.stop [(1,1)]))
    (.stop [(3,2),(8,20),(15,1),(17,5),(0,1)]))
    (.stop [(1,18),(6,20),(8,12),(16,3),(0,1)]))
    (.stop [(1,81),(3,7),(6,95),(8,37),(14,100),(16,15)]))
    (.stop [(4,1)])))
    (.stop [(1,1)]))
    (.stop [(10,4),(14,20),(16,7),(0,1)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.stop [(1,18),(3,3),(8,17),(10,46),(12,3),(14,200),(16,41)])))))
    (.stop [(8,1),(14,5),(16,1)])))
private theorem cash4Checked : NonStripPart2.Boxes.verify (cash4::rows) upperBox cash4Tree=true := by decide +kernel

private def strong4Tree : NonStripPart2.Boxes.Proof :=
  (.split 1 ⟨9,50,300⟩ (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 5 ⟨39,500,500⟩ (.stop [(1,6),(3,7),(7,1000),(12,5),(14,54)])
    (.stop [(1,11),(3,1),(7,100),(8,9),(11,54),(14,14)]))
    (.split 1 ⟨18,59,600⟩ (.stop [(1,32),(3,1),(7,100),(8,10),(12,1),(14,44)])
    (.split 5 ⟨39,500,500⟩ (.stop [(1,350),(3,7),(7,1000),(8,183),(12,5),(14,272)])
    (.stop [(1,75),(3,1),(7,200),(8,71),(14,28)]))))
    (.stop [(14,1)]))
    (.split 4 ⟨78,235,500⟩ (.split 2 ⟨25,42,50⟩ (.split 3 ⟨35,272,500⟩ (.split 6 ⟨1,2,2⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨156,313,1000⟩ (.split 5 ⟨39,500,500⟩ (.split 2 ⟨50,67,100⟩ (.stop [(6,1)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(1,28),(3,1),(6,16),(7,100),(14,45)])
    (.split 3 ⟨70,307,1000⟩ (.stop [(1,2),(6,1),(7,5)])
    (.stop [(1,40),(3,1),(6,24),(7,100),(14,20)]))))
    (.split 2 ⟨50,67,100⟩ (.stop [(6,1)])
    (.split 5 ⟨539,1000,1000⟩ (.split 3 ⟨70,307,1000⟩ (.stop [(1,2),(6,1),(7,5)])
    (.stop [(1,233),(3,6),(6,154),(7,500),(8,40),(14,90)]))
    (.stop [(4,1)]))))
    (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨50,67,100⟩ (.stop [(7,1)])
    (.split 5 ⟨39,500,500⟩ (.split 5 ⟨78,539,1000⟩ (.stop [(6,1),(14,5)])
    (.split 4 ⟨469,626,2000⟩ (.split 1 ⟨118,159,1200⟩ (.split 2 ⟨117,134,200⟩ (.stop [(7,1)])
    (.split 6 ⟨2,3,4⟩ (.stop [(3,21),(6,342),(7,2000),(14,593),(0,3)])
    (.stop [(14,1)])))
    (.split 6 ⟨2,3,4⟩ (.stop [(3,306),(6,6569),(14,10000),(0,82)])
    (.stop [(6,1),(14,1)])))
    (.stop [(3,2),(6,1),(14,50),(15,1)])))
    (.split 4 ⟨469,626,2000⟩ (.split 6 ⟨2,3,4⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(3,1453),(6,17340),(7,100000),(14,25703),(0,256)])
    (.stop [(3,22),(6,500),(14,498),(0,6)]))
    (.split 5 ⟨539,1000,1000⟩ (.split 2 ⟨117,134,200⟩ (.stop [(6,1),(7,5),(14,1)])
    (.split 1 ⟨118,159,1200⟩ (.stop [(1,454),(3,25),(6,311),(7,321),(14,1000),(0,7)])
    (.stop [(6,2000),(8,406),(13,1364),(14,109),(0,1)])))
    (.stop [(4,1)])))
    (.stop [(8,1)]))))
    (.split 5 ⟨39,500,500⟩ (.split 6 ⟨2,3,4⟩ (.stop [(3,1)])
    (.split 2 ⟨50,67,100⟩ (.stop [(7,5),(10,1),(14,2)])
    (.split 5 ⟨78,539,1000⟩ (.stop [(14,1)])
    (.stop [(3,1),(6,20),(14,50)]))))
    (.split 2 ⟨50,67,100⟩ (.stop [(7,5),(10,1)])
    (.split 5 ⟨539,1000,1000⟩ (.split 6 ⟨2,3,4⟩ (.stop [(3,1)])
    (.stop [(1,5),(3,2),(6,41),(8,12),(14,50)]))
    (.stop [(4,1)]))))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(6,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(3,1),(6,100),(8,11),(14,58)])
    (.stop [(3,2),(6,100),(14,59),(0,1)]))))
    (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(1,13),(6,15),(7,13),(12,1),(14,20)])
    (.stop [(6,3),(14,20)]))
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,3),(6,2),(7,5),(10,1),(13,1),(14,1)])
    (.stop [(6,1),(14,2)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 5 ⟨39,500,500⟩ (.stop [(1,21),(3,6),(6,30),(12,5),(14,50)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,52),(3,2),(6,35),(7,100),(8,4),(9,14),(10,5),(14,45)])
    (.stop [(3,1),(10,16),(14,20),(16,3)])))))
    (.split 3 ⟨35,272,500⟩ (.split 5 ⟨39,500,500⟩ (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.split 5 ⟨78,539,1000⟩ (.split 6 ⟨1,2,2⟩ (.stop [(1,156),(2,10),(3,12),(6,194),(8,144),(14,1000),(15,1),(17,35)])
    (.stop [(12,1)]))
    (.split 6 ⟨1,2,2⟩ (.split 2 ⟨67,84,100⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 6 ⟨2,3,4⟩ (.split 3 ⟨70,307,1000⟩ (.split 1 ⟨118,159,1200⟩ (.split 2 ⟨134,151,200⟩ (.split 5 ⟨617,1078,2000⟩ (.stop [(1,27),(2,1),(3,1),(6,12),(7,50),(14,45)])
    (.stop [(1,504),(3,27),(6,84),(7,1000),(13,74),(14,735),(0,6)]))
    (.stop [(1,1)]))
    (.split 2 ⟨134,151,200⟩ (.split 5 ⟨617,1078,2000⟩ (.stop [(1,49),(3,3),(6,41),(14,100),(15,1)])
    (.split 3 ⟨140,377,2000⟩ (.stop [(1,286),(3,15),(6,129),(14,500),(15,4),(0,5)])
    (.stop [(1,261),(3,18),(6,163),(14,500),(0,4)])))
    (.stop [(1,1)])))
    (.stop [(3,1)]))
    (.stop [(1,86),(3,1),(6,84),(14,200)]))
    (.stop [(2,1),(3,1),(14,20)]))
    (.split 3 ⟨70,307,1000⟩ (.split 6 ⟨2,3,4⟩ (.stop [(1,357),(3,23),(6,215),(14,500),(15,8),(0,2)])
    (.stop [(1,1),(6,1),(14,2)]))
    (.stop [(1,7),(3,1),(6,10),(14,20),(17,1)])))
    (.stop [(1,1)]))
    (.stop [(1,2),(6,1),(14,5)]))))
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.split 6 ⟨1,2,2⟩ (.split 2 ⟨67,84,100⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨469,626,2000⟩ (.split 5 ⟨539,1000,1000⟩ (.split 6 ⟨2,3,4⟩ (.split 1 ⟨118,159,1200⟩ (.split 3 ⟨70,307,1000⟩ (.stop [(1,6039),(3,376),(6,1270),(7,10000),(14,8320),(0,88)])
    (.stop [(3,1)]))
    (.split 4 ⟨938,1095,4000⟩ (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨134,151,200⟩ (.split 5 ⟨1078,1539,2000⟩ (.split 3 ⟨140,377,2000⟩ (.stop [(1,164),(14,200),(0,5)])
    (.stop [(1,59),(3,4),(6,40),(14,100),(0,1)]))
    (.stop [(4,1)]))
    (.stop [(1,1)]))
    (.stop [(3,1)]))
    (.stop [(1,2900),(3,393),(14,10000),(0,132)])))
    (.split 3 ⟨70,307,1000⟩ (.split 2 ⟨134,151,200⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(1,500),(3,11),(6,30),(13,131),(14,394),(0,3)])
    (.stop [(1,474),(3,13),(6,364),(13,500),(14,337),(0,6)]))
    (.stop [(1,1)]))
    (.split 2 ⟨134,151,200⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(1,34),(3,2),(6,25),(8,12),(14,50)])
    (.stop [(1,115),(3,6),(6,99),(8,15),(14,200),(0,1)]))
    (.stop [(1,1)]))))
    (.stop [(4,1)]))
    (.stop [(8,1)]))
    (.split 5 ⟨539,1000,1000⟩ (.stop [(1,1438),(3,72),(6,1021),(8,43),(14,2000),(16,336),(0,29)])
    (.stop [(0,1)])))
    (.stop [(1,1)]))
    (.stop [(1,1),(6,1),(14,2)]))))
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 4 ⟨156,313,1000⟩ (.stop [(1,1)])
    (.stop [(1,51),(3,2),(8,42),(9,16),(10,92),(12,3),(14,500),(16,88)])))))
    (.stop [(8,1),(14,5),(16,1)])))
private theorem strong4Checked : NonStripPart2.Boxes.verify (strong4::rows) upperBox strong4Tree=true := by decide +kernel

private theorem upperEmpty (d s q X G P U : R)
    (b0 : (197/5000)≤d ∧ d≤(81/2000))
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
    (h28 : 0≤(1-q)*(1/2-s*X-4*s*(1-U))-s*U)
    (alt : Alternatives d s q X G P U) : False := by
  let u := coords d s q X G P U
  have baseline : ∀ p ∈ rows, 0≤value u p := by
    intro p hp
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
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
  have box : ∀ i, inside (upperBox i) (u i) := by
    intro i
    rcases i with _|(_|(_|(_|(_|(_|(_|i))))))
    all_goals simp only [upperBox,inside,u,coords] <;> grind only
  have reject (p : Poly 7) (tr : NonStripPart2.Boxes.Proof)
      (ok : NonStripPart2.Boxes.verify (p::rows) upperBox tr=true) (hp : 0≤value u p) : False := by
    apply NonStripPart2.Boxes.sound (ps:=p::rows) (u:=u) ?_ upperBox box tr ok
    intro r hr
    rcases List.mem_cons.mp hr with eq|other
    · subst r; exact hp
    · exact baseline _ other
  rcases alt with h|h|h|h|h|h
  · exact reject priceBad priceBadTree priceBadChecked (priceBadValid d s q X G P U h)
  · exact reject gneg gnegTree gnegChecked (gnegValid d s q X G P U h)
  · exact reject smallBottom smallBottomTree smallBottomChecked (smallBottomValid d s q X G P U h)
  · exact reject lamBad lamBadTree lamBadChecked (lamBadValid d s q X G P U h)
  · exact reject cash4 cash4Tree cash4Checked (cash4Valid d s q X G P U h)
  · exact reject strong4 strong4Tree strong4Checked (strong4Valid d s q X G P U h)

private theorem upperNorm {d s q X G P U : R} (db : 197/5000≤d ∧ d≤81/2000)
    (sp : 0<s) (sc : s≤1/6) (wn : 0≤s*(1-U))
    (high : (raw d s q X G P U).β<3*(raw d s q X G P U).t)
    (small : (raw d s q X G P U).Q<(raw d s q X G P U).w)
    (extra : 7/100≤X → Alternatives d s q X G P U)
    (bills : NonStripPart2.BandBills (raw d s q X G P U))
    (spokes : SpokeRows (raw d s q X G P U))
    (h17 : 0≤L d s q X G-(2*q-1)*U*(d+s*(2*G-3/2-d+U)))
    (h18 : 0≤2*s*(1-q)*L d s q X G+(2*q-1)*s*s*U*(2-Y d X-U)-
      (2*(2*q-1)*s*U-q*E d s q G)*N d s X G)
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
  change p.β<3*p.t at high
  change p.Q<p.w at small
  have hh : MarkedToLP.high p=true := by simp [MarkedToLP.high,high]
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
  have sw' : p.Q≤p.w := Std.le_of_lt small
  have ss := spokeSmall bn qn sw' hu pay budget
  dsimp only [p,raw,State.Q,State.α,State.D,State.c,State.β,State.e,State.m] at sw' ss
  have h6 : 0≤V d s q X := by
    dsimp only [V]; apply cancelNN sp; grind only
  have order : U-P<1-U := by
    apply Std.not_le.mp; intro rev
    have mul := OrderedRing.mul_le_mul_of_nonneg_left rev sn
    have bad : p.w≤p.Q := by change s*(1-U)≤s-s*(1-U)-s*P; grind only
    exact (Std.not_lt_of_ge bad) small
  obtain ⟨h27,h28⟩ := topOr.resolve_right (by
    intro jump
    have near := jump (show 0<e d G by dsimp only [e]; grind only)
    dsimp only [Y] at near; grind only)
  apply upperEmpty d s q X G P U db b1 b2 b3 b4 b5 b6 h0 gx yu pu h6 h7 h11 h13 h16
    h17 h18 _ h22 _ hsimple h27 h28 (extra b3.1)
  all_goals (try dsimp only [C,e,Y]); apply cancelNN sp; grind only

private theorem aligned (x : MiddleShort3006Inputs) (dom : MiddleShort1456Domain x.toMiddleShortData)
    {d s q X G P U : R} (db : 197/5000≤d ∧ d≤81/2000) (sp : 0<s)
    (high : x.β<3*x.t) (small : x.Q<x.wM)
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
  have hh : (raw d s q X G P U).β<3*(raw d s q X G P U).t := by
    rw [hβ,ht] at high; dsimp only [raw,State.β,State.t]; grind only
  have sm : (raw d s q X G P U).Q<(raw d s q X G P U).w := by
    rw [hQ,hw] at small; dsimp only [raw,State.Q]; grind only
  apply upperNorm db sp cap (hw ▸ x.hwM_nn) hh sm
    (fun xl => physicalAlternative x dom sp db.2 xl high small hs hq hβ hD ht hm hb hQ hw)
    (eqn ▸ dom.bills) (eqn ▸ dom.spokes)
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

theorem excludes_upper (x : MiddleShort3006Inputs) (dom : MiddleShort1456Domain x.toMiddleShortData)
    (lo : 2919/2000≤x.β) (high : x.β<3*x.t) (small : x.Q<x.wM) : False := by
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
    (by obtain ⟨_,_⟩ := sc; grind only) x.hs high small rfl rfl hβ (by grind only) (by grind only) (by grind only)
    P'.symm (by grind only) hw
  unfold raw replayState; rw [X',G',P',← hw]

/-- The entire closed numerical window; no residual numerical or face hypothesis. -/
theorem hMidShort1456 : MiddleShort1456Certificate :=
  Leaf4MiddleShort1456Cover.cover_of_residual fun x dom lo hi sm _ =>
    excludes_upper x dom (Std.le_of_lt lo) hi sm

/-- The marked half-support face supplies all the numerical inputs on the same point. -/
theorem onFace (F : HalfSupportToMasterProfileGlue.HalfSupportFace)
    (marked : HalfSupportToMasterProfileGlue.HalfSupportLeaf4MarkedResidual F) :
    MasterContext F.profile EndToEndBridgeV3.realY0 → Leaf4 F.profile →
    182/125<F.profile.β → F.profile.β<14606/10000 →
    (3/500)*F.profile.s≤F.profile.w → MasterProfileToContradiction.ShortMiddle F.profile → False :=
  halfSupport_middleShort F marked hMidShort1456

/-- Compare the inferred cover type with the assembly's second residual type. -/
theorem master_type_rfl :
    let T {p : Prop} (_ : p) := p
    T hMidShort1456 = EndToEndMasterAssembly.MidShort1456Residual := rfl

end Erdos1033.Leaf4MiddleShort14595To14606
