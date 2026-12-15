import Erdos1033.MasterGlueExhaustion
import Erdos1033.FarkasAndLowerCutoff
import Erdos1033.Leaf1AndLeaf2Core
import Erdos1033.Leaf3AndForcedInvariants
import Erdos1033.QHalfExclusion
import Leaf4RawBillsAndSeams
import Leaf4UpperCutoff

/-! Non-strip interfaces on the original selected profile. The source of a
row is separate from the arithmetic that uses it. In particular S4's fresh
cut price is not the price of S2, and rational slot bounds are not bounds on
an arbitrary ordered field by rational approximation. -/

set_option autoImplicit false
namespace Erdos1033.NonStrip
open Lean.Grind MasterGlue

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- This witness is needed *before* selection on the active interval. -/
def LowerMoment (x : Profile F) : Prop :=
  let d := 3/2-x.β
  0 < x.s ∧ 3*x.s < 1/2 ∧ d ≤ (3*x.β-4)*(3*x.s) ∧
  ∃ l C z h : F, x.s*LowerCutoff263.K d l C = d ∧ 2*d ≤ l ∧ 0 ≤ z ∧
    0 ≤ LowerCutoff263.g l z ∧ 2*d ≤ h*(l+2*d) ∧
    LowerCutoff263.Charge l C z ∧ 0 ≤ LowerCutoff263.rawMoment d l z h x.s

theorem refuteLower {x : Profile F} (rows : LowerMoment x) (low : x.β ≤ 263/182) : False := by
  obtain ⟨sp,cap,o6,l,C,z,h,scale,ll,zz,gg,hh,charge,moment⟩ := rows
  exact (Std.not_lt_of_ge low) (LowerCutoff263.lowerCutoffOfRawMoment
    (β := x.β) (by grind only) sp cap o6 scale ll zz gg hh charge moment)

/-- The two-top and one-top window bills of 2968 §1. These masses are
endpoint observables; `Selected.masses` is an *interior*-only premise. -/
def EndpointBills (x : Profile F) : Prop :=
  let d := 3/2-x.β
  let v := x.D-1/2
  let A := 2*v-2*d*x.s
  let α := x.D-x.c-x.s
  let M := x.m-x.c
  2*d*x.s ≤ (1-3*x.s)*v ∧ ∃ b y e : F, A ≤ y ∧ y ≤ b ∧ 0 ≤ e ∧ b+y ≤ M ∧
    y*(e-y+A) ≤ b*(M-b-y) ∧ e*(α-e) ≤ b*(M-b-y) ∧ (2*b+e)*(α-e) ≤ b*M

theorem endpointScore {x : Profile F} (sel : Selected x) (ep : Endpoint x)
    (bills : EndpointBills x) : 145269/100000 < x.β := by
  obtain ⟨floor,b,y,e,ay,yb,ez,paid,active,one,all⟩ := bills
  have size := sel.priceMass
  have endeq := ep.2
  unfold Profile.t at endeq
  exact LeafCore.uncoloredEndpointLowerBound x.β (3/2-x.β) x.s (x.D-1/2) _
    (x.D-x.c-x.s) b y e (x.m-x.c)
    (by grind only) (by grind only) (by grind only) floor rfl
    (by unfold Profile.c; grind only) (by unfold Profile.c; grind only)
    ay yb ez paid active one all

theorem refuteLeaf2Low {x : Profile F} (sel : Selected x) (ep : NoCutEndpoint x)
    (rows : EndpointBills x) (low : x.β ≤ 145269/100000) : False :=
  (Std.not_lt_of_ge low) (endpointScore sel ep.1 rows)

/-- The measured S4 bills used to prove strict cheap mass. `A` is the
complement of the *fresh* price for the particular cut supplied by the caller. -/
def FreshCutBills (x : Profile F) (A ℓ h : F) : Prop :=
  let b := (1-A)*ℓ
  let Γ := x.c-(1-A)*x.m
  0 < A ∧ A ≤ 1 ∧ A*(x.D-1/2) = (3/2-x.β)*x.s ∧ 2*(x.D-1/2) ≤ ℓ ∧
    4*(x.s-b) ≤ 1-ℓ-h ∧ 0 ≤ Γ ∧ (Γ=0 → A*h=x.s+b)

theorem freshCutPositive {x : Profile F} {y₀ A ℓ h : F} (ctx : MasterContext x y₀)
    (sel : Selected x) (ep : Endpoint x) (rows : FreshCutBills x A ℓ h) :
    0 < x.c-(1-A)*x.m := by
  obtain ⟨ap,aq,bal,codeg,mid,cheap,zero⟩ := rows
  have lo := ctx.above
  have hi := ctx.masterHi
  have size := sel.priceMass
  have endeq := ep.2
  unfold Profile.t at endeq
  exact LeafCore.cutGapPositive (3/2-x.β) (x.D-1/2) x.s A ℓ h ((1-A)*ℓ) _
    (by grind only) (by grind only) ap aq (by grind only) bal rfl codeg mid
    (by unfold Profile.c; grind only) cheap zero

/-- The remaining 2963/2951/2970 conclusion is about a *saturated*, strictly
cheap, high-score cut. S4 proves saturation; it does not refute it. -/
def SaturatedShoreStep (x : Profile F) : Prop :=
  ∀ k : x.Cut, x.globalCut k → Saturated x k → 145269/100000 < x.β →
    ∀ A ℓ h : F, FreshCutBills x A ℓ h → 0 < x.c-(1-A)*x.m → False

theorem refuteLeaf1 {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (sel : Selected x) (leaf : Leaf1 x) (old : x.β ≤ 145269/100000 → EndpointBills x)
    (fresh : 145269/100000 < x.β → ∀ k : x.Cut, x.globalCut k → Saturated x k →
      ∃ A ℓ h : F, FreshCutBills x A ℓ h) (shore : SaturatedShoreStep x) : False := by
  obtain ⟨ep,k,cut,sat⟩ := leaf
  by_cases low : x.β ≤ 145269/100000
  · exact (Std.not_lt_of_ge low) (endpointScore sel ep (old low))
  · have high := Std.not_le.mp low
    obtain ⟨A,ℓ,h,rows⟩ := fresh high k cut sat
    exact shore k cut sat high A ℓ h rows (freshCutPositive ctx sel ep rows)

open Classical in
/-- Contact with the top neighbours of an anchor, with the original
`λ=(q-p)μ` weights (2976). -/
noncomputable def hits (x : Profile F) (anchor i : x.star.V) : Prop :=
  0 < x.star.μ.val (fun j => if x.degree j=x.D ∧ 0 < x.entry anchor j
    then x.entry i j*(x.star.q-x.star.p j) else 0)

open Classical in
noncomputable def firstShore (x : Profile F) (h : x.star.V) : x.star.V → Bool :=
  fun i => decide (hits x h i)

def PairMonotone (x : Profile F) : Prop :=
  ∀ P Q : x.star.V → x.star.V → Prop, (∀ i j, P i j → Q i j) → x.aePair P → x.aePair Q

/-- Joint a.e. coverage and independence, not disjointness of the two
anchor neighbourhoods. These are the geometric outputs of 2976/2986. -/
def AnchorColours (x : Profile F) : Prop :=
  ∃ u v : x.star.V, x.measurableCut (firstShore x u) ∧ x.aePair fun i j =>
    x.high i j → (hits x u i ∨ hits x v i) ∧ (hits x u j ∨ hits x v j) ∧
      ¬ (hits x u i ∧ hits x u j) ∧ ¬ (hits x v i ∧ hits x v j)

omit [LE F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem refuteLeaf2High {x : Profile F} (ep : NoCutEndpoint x)
    (mono : PairMonotone x) (colours : AnchorColours x) : False := by
  classical
  obtain ⟨u,v,meas,good⟩ := colours
  apply ep.2
  refine ⟨⟨firstShore x u,meas⟩,mono _ _ ?_ good⟩
  intro i j h edge
  obtain ⟨ci,cj,nu,nv⟩ := h edge
  change decide (hits x u i) ≠ decide (hits x u j)
  by_cases a : hits x u i <;> by_cases b : hits x u j <;> simp [a,b]
  · exact nu ⟨a,b⟩
  · exact nv ⟨ci.resolve_left a,cj.resolve_left b⟩

theorem refuteLeaf2 {x : Profile F} (sel : Selected x) (leaf : Leaf2 x)
    (rows : x.β ≤ 145269/100000 → EndpointBills x) (mono : PairMonotone x)
    (anchors : 145269/100000 < x.β → AnchorColours x) : False := by
  by_cases low : x.β ≤ 145269/100000
  · exact refuteLeaf2Low sel leaf.1 (rows low) low
  · exact refuteLeaf2High leaf.1 mono (anchors (Std.not_le.mp low))

/-- On Leaf 3 the bottom paid mass is `u+r`, not `u`. No ordered-field
point is replaced by a rational surrogate. -/
def slotPoint (x : Profile Rat) : SlotBounds.Point :=
  ⟨3/2-x.β,x.s,x.star.q,(x.D-1/2)/x.s,(x.D+x.t-1)/x.s,(x.u+x.r)/x.s,x.w/x.s⟩

theorem slotCoordinates {x : Profile Rat} (sel : Selected x) (inside : Interior x) :
    let p := slotPoint x
    p.β=x.β ∧ p.D=x.D ∧ p.t=x.t ∧ p.m=x.m ∧ p.Q=x.q_m ∧ p.w=x.w := by
  have sz := sel.priceMass
  have sum := (sel.masses inside).2.2.2.2
  have hn : x.s ≠ 0 := by grind
  have div (a : Rat) : x.s*(a/x.s)=a := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel hn
  have a := div (x.D-1/2); have b := div (x.D+x.t-1)
  have c := div (x.u+x.r); have d := div x.w
  dsimp [slotPoint,SlotBounds.Point.β,SlotBounds.Point.D,SlotBounds.Point.t,
    SlotBounds.Point.m,SlotBounds.Point.Q,SlotBounds.Point.J,SlotBounds.Point.U,SlotBounds.Point.w]
  unfold Profile.t at *
  grind only

theorem refuteLeaf3LowRat {x : Profile Rat} (sel : Selected x) (leaf : Leaf3 x)
    (box : SlotBounds.Numeric.Domain (slotPoint x) SlotBounds.Numeric.leafThreeBox)
    (rows : SlotBounds.Numeric.LeafThreeRows (slotPoint x) x.r)
    (low : x.t ≤ x.β/3) : False := by
  obtain ⟨beta,_,middle,_,_,_⟩ := slotCoordinates sel leaf.1
  exact SlotBounds.Numeric.leafThreeLowImpossible box (sel.masses leaf.1).2.2.1 rows
    (by rw [middle,beta]; exact low)

section PositiveBottom
open SlotBounds SlotBounds.Check SlotBounds.Numeric

/-- This six-terminal tree is the public checker's input from 3061,
lines 1558–1566. Its upstream theorem only exports the low-middle case. -/
private def positiveBottomTree : Tree :=
  .cut 4 ⟨0,139,125⟩
    (.cut 4 ⟨0,139,250⟩
      (.cut 4 ⟨0,139,500⟩ (.leaf [(0,1)])
        (.cut 1 ⟨3,25,150⟩
          (.cut 4 ⟨139,278,1000⟩ (.leaf [(2,83),(3,8),(5,100)])
            (.leaf [(1,2),(2,93),(3,11),(4,200)])) (.leaf [(2,100),(3,5),(5,81)])))
      (.leaf [(1,4),(2,33),(3,4),(4,200)])) (.leaf [(4,1)])

set_option maxHeartbeats 1600000 in
private theorem positiveBottomChecked :
    verify (lsRRows.map Row.polynomial) leafThreeBox positiveBottomTree = true := by decide +kernel

theorem refuteLeaf3PositiveRat {x : Profile Rat} (leaf : Leaf3 x)
    (box : Domain (slotPoint x) leafThreeBox)
    (base : x.q_m=0 → Holds (slotPoint x) [.K,.sep,.V])
    (extras : 0 < x.r → Holds (slotPoint x) [.rposK,.rposC,.rposStar])
    (pos : 0 < x.r) : False := by
  let p := slotPoint x
  have all : Holds p lsRRows := by
    intro r hr
    have mem : r ∈ [.K,.sep,.V] ++ [.rposK,.rposC,.rposStar] := hr
    rcases List.mem_append.mp mem with left | right
    · exact base leaf.2 r left
    · exact extras pos r right
  apply verify_sound (ξ := p.coord) ?_ positiveBottomTree leafThreeBox box positiveBottomChecked
  intro poly member
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp member
  have h := all r hr
  have identity : val p.coord r.polynomial = (r.factor:Rat)*r.slack p := by
    simp only [lsRRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Row.polynomial,Row.factor,Row.slack,val,Point.coord,Point.k,
        Point.V,Point.V₀,Point.Z,Point.β,Point.Y,Point.A,Point.T] <;> grind
  rw [identity]
  exact Rat.mul_nonneg Rat.natCast_nonneg h

theorem refuteLeaf3EarlyRat {x : Profile Rat} (sel : Selected x) (leaf : Leaf3 x)
    (box : Domain (slotPoint x) leafThreeBox) (rows : LeafThreeRows (slotPoint x) x.r)
    (early : 0 < x.r ∨ x.t ≤ x.β/3) : False := by
  rcases early with pos | low
  · apply refuteLeaf3PositiveRat leaf box (fun _ r hr => rows.base r ?_) rows.bottomOnly pos
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    grind only
  · exact refuteLeaf3LowRat sel leaf box rows low

end PositiveBottom

namespace SlotField
open SlotBounds SlotBounds.Check SlotBounds.Numeric
attribute [local instance] Ring.intCast Semiring.natCast

/-- Evaluate the existing integer-coefficient 3061 polynomial, without
rounding the coordinates of the selected profile to rationals. -/
def value (ξ : Nat → F) : {n : Nat} → Poly n → F
  | _, .c i => Int.cast i
  | _, .x (n := i) a b c => value ξ a+ξ i*(value ξ b+ξ i*value ξ c)

def coord (x : Profile F) : Nat → F
  | 0 => 3/2-x.β | 1 => x.s | 2 => x.star.q | 3 => (x.D-1/2)/x.s
  | 4 => (x.D+x.t-1)/x.s | 5 => (x.u+x.r)/x.s | 6 => x.w/x.s | _ => 0

def inside (b : I) (v : F) : Prop :=
  0 < b.d ∧ Int.cast b.l ≤ v*(b.d:F) ∧ v*(b.d:F) ≤ Int.cast b.h

/-- Only the rows used by the relevant original tree; `.low` is proved
from `t ≤ β/3` rather than included as a marked-measure assumption. -/
def EarlyRows (x : Profile F) : Prop :=
  (∀ i, inside (leafThreeBox i) (coord x i)) ∧
  (0 < x.r → ∀ r ∈ lsRRows, 0 ≤ value (coord x) r.polynomial) ∧
  (x.r=0 → x.t ≤ x.β/3 → ∀ r ∈ [Row.K,.V,.Vzero,.leaf3quad], 0 ≤ value (coord x) r.polynomial)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem valueAdd (ξ : Nat → F) {n : Nat} (p q : Poly n) :
    value ξ (add p q)=value ξ p+value ξ q := by
  induction n with
  | zero => cases p; cases q; simp only [add,value,Ring.intCast_add]
  | succ k ih =>
    cases p <;> cases q <;> simp only [add,value,ih,Ring.intCast_add] <;> grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem valueMul (ξ : Nat → F) {n : Nat} (i : Int) (p : Poly n) :
    value ξ (mul i p)=Int.cast i*value ξ p := by
  induction p <;> simp_all only [mul,value,Ring.intCast_mul] <;> grind only

private theorem comboNonneg {ξ : Nat → F} {n} {ps : List (Poly n)}
    (ok : ∀ p ∈ ps, 0 ≤ value ξ p) (w : List Weight) : 0 ≤ value ξ (combo ps w) := by
  induction w with
  | nil => simp only [combo,value,Ring.intCast_zero,Std.le_refl]
  | cons a t ih =>
    obtain ⟨i,k⟩ := a
    simp only [combo,valueAdd,valueMul]
    have h : 0 ≤ value ξ (ps[i]?.getD (.c 0)) := by
      cases eqn : ps[i]? with
      | none => simp [value,Ring.intCast_zero]
      | some p => exact ok p (List.mem_of_getElem? eqn)
    have hk := OrderedRing.nonneg_intCast_of_nonneg (R := F) (k:Int) (by omega)
    have := OrderedRing.mul_nonneg hk h
    grind only

private theorem affine {l h x c m : F} (hl : l ≤ x) (hh : x ≤ h)
    (a : c+l*m < 0) (b : c+h*m < 0) : c+x*m < 0 := by
  rcases Std.le_total (a := 0) (b := m) with hm | hm
  · have := OrderedRing.mul_le_mul_of_nonneg_right hh hm; grind only
  · have := OrderedRing.mul_le_mul_of_nonpos_right hl hm; grind only

private theorem quadratic {l h D x a b c : F} (pos : 0 < D)
    (lo : l ≤ x*D) (hi : x*D ≤ h) (ll : 2*D*D*a+(l+l)*D*b+2*l*l*c < 0)
    (lh : 2*D*D*a+(l+h)*D*b+2*l*h*c < 0) (hh : 2*D*D*a+(h+h)*D*b+2*h*h*c < 0) :
    a+x*(b+x*c) < 0 := by
  let f (i j : F) := 2*D*D*a+(i+j)*D*b+2*i*j*c
  have interpolate (t : F) (u : f t l < 0) (v : f t h < 0) : f t (x*D) < 0 := by
    have := affine (c := 2*D*D*a+t*D*b) (m := D*b+2*t*c) lo hi
      (by dsimp [f] at u; grind only) (by dsimp [f] at v; grind only)
    dsimp [f]; grind only
  have l' := interpolate l ll lh
  have h' := interpolate h (show f h l < 0 by dsimp [f]; grind only) hh
  have mid := interpolate (x*D) (by dsimp [f] at l' ⊢; grind only) (by dsimp [f] at h' ⊢; grind only)
  dsimp [f] at mid
  apply Classical.byContradiction; intro neg
  have := OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos pos pos))
    (Std.not_lt.mp neg)
  grind only

private def constantZero {n} : Poly n → Bool | .c i => i==0 | _ => false

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem valueZero {n} (ξ : Nat → F) (p : Poly n) (h : constantZero p=true) :
    value ξ p=0 := by
  cases p <;> simp_all [constantZero,value,Ring.intCast_zero]

/-- Reuse 3061's integer polarization `fix`; skip dimensions missing from
the polynomial. Every sign is a closed Lean integer comparison. -/
private def negative (b : Nat → I) : {n : Nat} → Poly n → Bool
  | _, .c i => decide (i < 0)
  | n+1, p@(.x a u v) =>
    if constantZero u && constantZero v then negative b a
    else negative b (fix (b n).lo p) &&
      (negative b (fix (b n).mid p) && negative b (fix (b n).hi p))
termination_by n _ => n

private theorem negativeSound {ξ : Nat → F} {b : Nat → I} (box : ∀ i, inside (b i) (ξ i))
    {n} (p : Poly n) (ok : negative b p=true) : value ξ p < 0 := by
  have cast {i : Int} (h : i < 0) : (Int.cast i:F) < 0 := by
    have w := OrderedRing.pos_intCast_of_pos (R := F) (-i) (by omega)
    rw [Ring.intCast_neg] at w; grind only
  induction n with
  | zero => cases p with | c i => exact cast (by simpa only [negative,decide_eq_true_eq] using ok)
  | succ n ih =>
    cases p with
    | c i => exact cast (by simpa only [negative,decide_eq_true_eq] using ok)
    | x a u v =>
      simp only [negative] at ok
      split at ok
      · rename_i h
        simp only [Bool.and_eq_true] at h
        obtain ⟨z,z'⟩ := h
        have h₀ := ih a ok
        simp only [value,valueZero ξ _ z,valueZero ξ _ z']; grind only
      · simp only [Bool.and_eq_true] at ok
        have h₁ := ih _ ok.1; have h₂ := ih _ ok.2.1; have h₃ := ih _ ok.2.2
        obtain ⟨hd,hl,hr⟩ := box n
        have hp := OrderedRing.pos_natCast_of_pos (R := F) (b n).d hd
        simp only [fix,I.lo,I.mid,I.hi,coef,valueAdd,valueMul,Ring.intCast_mul,
          Ring.intCast_add,Ring.intCast_natCast] at h₁ h₂ h₃
        apply quadratic hp hl hr <;> grind only

private def checkTree {n} (ps : List (Poly n)) (b : Nat → I) : Tree → Bool
  | .leaf w => negative b (combo ps w)
  | .cut i a l r => decide (b i = a) &&
    (checkTree ps (put b i a.left) l && checkTree ps (put b i a.right) r)

private theorem splitInside {b : I} {x : F} (h : inside b x) : inside b.left x ∨ inside b.right x := by
  obtain ⟨den,lo,hi⟩ := h
  have two : ((2:Nat):F)=2 := by rw [← Semiring.ofNat_eq_natCast]
  have scale : ((2*b.d:Nat):F)=2*(b.d:F) := by rw [Semiring.natCast_mul,two]
  simp only [inside,I.left,I.right,Ring.intCast_mul,Ring.intCast_add,scale]
  by_cases side : 2*x*(b.d:F) ≤ Int.cast b.l+Int.cast b.h
  · left; exact ⟨by omega,by grind only,by grind only⟩
  · right; exact ⟨by omega,by grind only,by grind only⟩

private theorem checkedImpossible {ξ : Nat → F} {n} {ps : List (Poly n)}
    (ok : ∀ p ∈ ps, 0 ≤ value ξ p) (t : Tree) (b : Nat → I)
    (box : ∀ i, inside (b i) (ξ i)) (checked : checkTree ps b t=true) : False := by
  induction t generalizing b with
  | leaf w => exact (Std.not_lt_of_ge (comboNonneg ok w)) (negativeSound box _ checked)
  | cut i a l r il ir =>
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨rfl,ll,rr⟩ := checked
    rcases splitInside (box i) with left | right
    · apply il _ _ ll
      intro j; by_cases eqn : i=j
      · subst j; simpa [put] using left
      · simpa [put,eqn] using box j
    · apply ir _ _ rr
      intro j; by_cases eqn : i=j
      · subst j; simpa [put] using right
      · simpa [put,eqn] using box j

/-- The 40-terminal v3 `lsLowProof`, inlined because the exported result
specializes its point type to `Rat`. -/
private def lowTree : Tree :=
  (.cut 4 ⟨0,139,125⟩ (.cut 4 ⟨0,139,250⟩ (.cut 4 ⟨0,139,500⟩ (.leaf [(0,1)])
  (.cut 1 ⟨3,25,150⟩ (.cut 4 ⟨139,278,1000⟩ (.leaf [(0,30),(1,31),(3,17),(4,50)]) (.leaf [(3,6),(4,25)]))
  (.cut 2 ⟨50,87,100⟩ (.cut 4 ⟨139,278,1000⟩ (.cut 3 ⟨35,278,500⟩
  (.cut 2 ⟨100,137,200⟩ (.leaf [(1,50),(3,37)]) (.cut 1 ⟨28,50,300⟩ (.leaf [(0,45),(1,50),(3,13),(4,48)]) (.leaf [(1,1)])))
  (.cut 1 ⟨28,50,300⟩ (.leaf [(0,78),(1,89),(4,100)]) (.cut 4 ⟨278,417,2000⟩ (.cut 1 ⟨78,100,600⟩
  (.cut 3 ⟨313,556,1000⟩ (.leaf [(1,1)]) (.cut 4 ⟨556,695,4000⟩ (.leaf [(0,59),(1,47),(2,13),(4,50)]) (.leaf [(0,21),(1,50),(4,49)])))
  (.cut 2 ⟨100,137,200⟩ (.leaf [(0,114),(1,100),(2,32),(4,93)]) (.leaf [(0,1)]))) (.leaf [(0,2),(1,100),(4,59)]))))
  (.cut 3 ⟨35,278,500⟩ (.cut 1 ⟨28,50,300⟩ (.cut 4 ⟨417,556,2000⟩ (.leaf [(0,34),(1,41),(3,17),(4,50)]) (.leaf [(3,1)]))
  (.leaf [(0,42),(1,50),(3,13),(4,48)])) (.cut 1 ⟨28,50,300⟩ (.leaf [(0,5),(1,6),(4,10)]) (.leaf [(0,72),(1,85),(4,100)]))))
  (.cut 4 ⟨139,278,1000⟩ (.leaf [(0,1)]) (.cut 1 ⟨28,50,300⟩ (.cut 4 ⟨417,556,2000⟩ (.cut 2 ⟨137,174,200⟩
  (.cut 4 ⟨834,973,4000⟩ (.leaf [(0,1)]) (.cut 3 ⟨35,278,500⟩ (.leaf [(3,1)]) (.leaf [(4,1)]))) (.leaf [(0,1)])) (.leaf [(3,37),(4,50)]))
  (.cut 4 ⟨417,556,2000⟩ (.cut 2 ⟨137,174,200⟩ (.cut 2 ⟨274,311,400⟩ (.cut 1 ⟨78,100,600⟩ (.cut 3 ⟨35,278,500⟩
  (.leaf [(0,73),(1,50),(3,77)]) (.leaf [(0,23),(1,24),(3,6),(4,25)])) (.leaf [(0,100),(1,100),(3,8),(4,63)]))
  (.leaf [(0,1)])) (.leaf [(0,1)])) (.cut 1 ⟨78,100,600⟩ (.cut 2 ⟨137,174,200⟩ (.cut 2 ⟨274,311,400⟩
  (.cut 1 ⟨156,178,1200⟩ (.cut 2 ⟨548,585,800⟩ (.cut 3 ⟨35,278,500⟩ (.leaf [(3,1)]) (.leaf [(4,1)]))
  (.cut 3 ⟨35,278,500⟩ (.leaf [(3,1)]) (.leaf [(4,1)]))) (.cut 2 ⟨548,585,800⟩ (.leaf [(0,126),(1,500),(3,53),(4,308)])
  (.leaf [(0,100),(1,100),(3,30),(4,89)]))) (.leaf [(0,100),(3,17),(4,26)])) (.leaf [(0,1)]))
  (.leaf [(0,50),(1,50),(3,12),(4,41)])))))))) (.leaf [(3,17),(4,50)])) (.leaf [(4,1)]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem twoTrees :
    checkTree (lsRRows.map Row.polynomial) leafThreeBox positiveBottomTree=true ∧
    checkTree (lsLowRows.map Row.polynomial) leafThreeBox lowTree=true := by decide +kernel

theorem refuteEarly {x : Profile F} (sel : Selected x) (leaf : Leaf3 x) (rows : EarlyRows x)
    (fork : 0 < x.r ∨ x.t ≤ x.β/3) : False := by
  obtain ⟨box,positive,bottom⟩ := rows
  by_cases pos : 0 < x.r
  · apply checkedImpossible (ξ := coord x) ?_ positiveBottomTree leafThreeBox box twoTrees.1
    intro p hp; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp; exact positive pos r hr
  have rz := Std.le_antisymm (Std.not_lt.mp pos) (sel.masses leaf.1).2.2.1
  have low := fork.resolve_left pos
  have sz := sel.priceMass
  have cancel (a : F) : x.s*(a/x.s)=a := by
    have := Field.div_mul_cancel (x := a) (by grind only : x.s≠0); grind only
  have L : 0 ≤ value (coord x) Row.low.polynomial := by
    have h₁ := cancel (x.D-1/2); have h₂ := cancel (x.D+x.t-1)
    simp only [Row.polynomial,value,coord,Ring.intCast_zero,Ring.intCast_neg]
    unfold Profile.t at low h₂ ⊢; grind only
  apply checkedImpossible (ξ := coord x) ?_ lowTree leafThreeBox box twoTrees.2
  intro p hp; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  by_cases eqn : r=.low
  · subst r; exact L
  · apply bottom rz low r
    simp only [lsLowRows,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    grind only

end SlotField

open SlotBounds SlotBounds.Numeric in
/-- The 2998 verifier has a narrower score and ratio window than 3011.
The numerical root is derived, not required as an extra premise. -/
theorem refuteLeaf4ShortRat {x : Profile Rat} (leaf : Leaf4 x)
    (score : Closed (182/125) x.β (1463/1000)) (tiny : x.w ≤ x.s/1000)
    (range : RangeInputs (slotPoint x)) (rows : Holds (slotPoint x) wingsShortRows) : False := by
  let p := slotPoint x
  obtain ⟨lo,hi⟩ := score
  have d₀ : 37/1000 ≤ p.d := by change _ ≤ 3/2-x.β; grind
  have d₁ : p.d ≤ 44/1000 := by change 3/2-x.β ≤ _; grind
  have base := (rootCoverage range (by change 36/1000 ≤ p.d; grind) d₁).2.1
    (by change 36122/1000000 ≤ p.d; grind)
  have pos := leaf.size.1
  have nz : x.s ≠ 0 := by grind
  have cancel := Rat.div_mul_cancel (a := x.w) nz
  have wup : p.W ≤ 1/1000 := by
    apply Classical.byContradiction; intro neg
    have := Rat.mul_lt_mul_of_pos_right (show 1/1000 < x.w/x.s by exact Rat.not_le.mp neg) pos
    grind
  have wlo : 0 ≤ p.W := by
    apply Rat.not_lt.mp; intro neg
    have := Rat.mul_lt_mul_of_pos_right (show x.w/x.s < 0 from neg) pos
    have wp := leaf.neither.1
    grind
  apply smallRatio2998 (p := p) ?_ rows
  intro i
  rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | i))))))
  · change 0 < 1000 ∧ 37 ≤ p.d*1000 ∧ p.d*1000 ≤ 44; grind
  · exact base 1
  · exact base 2
  · exact base 3
  · exact base 4
  · exact base 5
  · change 0 < 1000 ∧ 0 ≤ p.W*1000 ∧ p.W*1000 ≤ 1; grind
  · exact base (i+7)

/-- Coordinates of the upper-cutoff theorem: `x` precedes `g` here. -/
def upperPoint (x : Profile F) : Leaf4UpperCutoff.Point F :=
  ⟨3/2-x.β,x.s,x.star.q,x.D-1/2,x.D+x.t-1,x.u,x.w⟩

theorem upperCoordinates {x : Profile F} (sel : Selected x) (leaf : Leaf4 x) :
    let p := upperPoint x
    p.beta=x.β ∧ p.D=x.D ∧ p.t=x.t ∧ p.m=x.m ∧ p.c=x.c ∧ p.Q=x.q_m ∧
    p.alpha=x.D-x.c-x.s ∧ p.V=x.star.q*(x.D-1/2)-(3*(x.D-1/2)+(3/2-x.β))*x.s := by
  have sum := (sel.masses leaf.interior).2.2.2.2
  exact Leaf4UpperCutoff.rawCoordinates x.β x.s x.star.q x.D x.t x.m x.c x.u x.q_m x.r x.w
    (by unfold Profile.t; grind only) rfl sum leaf.bottomOnly

open Leaf4UpperCutoff in
/-- The part of `Base` not already supplied by selection, interior, and mass
conservation. The high-middle conditions are needed only on their true branch. -/
def UpperBills (x : Profile F) : Prop :=
  let p := upperPoint x
  (1/2 ≤ p.q ∧ p.q ≤ 1) ∧ p.alpha ≤ p.a ∧ 0 ≤ p.K ∧ 0 ≤ p.V ∧ 0 ≤ p.cheap ∧
    p.e ≤ p.b ∧ p.b+p.e ≤ p.C ∧ (p.beta < 3*p.t → High p)

theorem upperLaws {x : Profile F} (sel : Selected x) (leaf : Leaf4 x) (rows : UpperBills x) :
    Leaf4UpperCutoff.Laws (upperPoint x) := by
  obtain ⟨price,top,anchor,moment,cheap,charged,missed,high⟩ := rows
  obtain ⟨_,D,t,m,_,Q,_,_⟩ := upperCoordinates sel leaf
  have gp := sel.opposite leaf.interior leaf.topOnly leaf.bottomOnly
  have order := leaf.interior
  have bpos := (sel.masses order).1
  have wp := leaf.neither.1
  have size := leaf.size.2
  refine ⟨⟨price,?_,top,by rw [Q]; exact Std.le_of_lt leaf.topOnly,
    by rw [t,D]; exact Std.le_of_lt order.2,anchor,moment,cheap,charged,?_,missed,
    by rw [m,t]; exact Std.le_of_lt order.1,by change 6*x.s ≤ 1; grind only⟩,high⟩
  · change 0 ≤ x.D-1/2 ∧ 0 ≤ x.D+x.t-1 ∧ 0 ≤ x.u ∧ 0 ≤ x.w
    have := order.2; grind only
  · have prod := OrderedRing.mul_nonneg (show 0 ≤ (upperPoint x).q by grind only)
      (Std.le_of_lt gp)
    dsimp [upperPoint,Leaf4UpperCutoff.Point.e,Leaf4UpperCutoff.Point.K,
      Leaf4UpperCutoff.Point.A] at anchor prod ⊢
    grind only

theorem refuteLeaf4Large {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (sel : Selected x) (leaf : Leaf4 x) (enclosure : y₀ < 1463878/1000000)
    (score : 182/125 ≤ x.β) (large : 495/10000 ≤ x.w) (rows : UpperBills x) : False := by
  have eqβ := (upperCoordinates sel leaf).1
  have bound := Leaf4UpperCutoff.upperCutoff (p := upperPoint x)
    (by rw [eqβ]; exact score) (by rw [eqβ]; have := ctx.below; grind only) (upperLaws sel leaf rows)
  change x.w < 99/2000 at bound
  grind only

def PriceCeiling (x : Profile F) : Prop :=
  ∀ i, x.star.μ.typical i → x.star.p i ≤ x.star.q

/-- A subunit mean forces a nonfull bottom spoke. Its S2 price inequality
and the pointwise price ceiling already give the half-price floor. -/
theorem priceFloor {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀) (sel : Selected x)
    (leaf : Leaf4 x) (cap : PriceCeiling x) : 1/2 ≤ x.star.q := by
  have hit : ∃ i, x.star.μ.typical i ∧ x.star.f i < 1 := by
    apply Classical.byContradiction; intro none
    have all i (hi : x.star.μ.typical i) : x.star.f i = 1 := by
      have up := (sel.starInputs.spoke i hi).1.2
      have n : ¬ x.star.f i < 1 := fun h => none ⟨i,hi,h⟩
      grind only
    have it := sel.starInputs.intF
    obtain ⟨_,avg⟩ := x.star.μ.affine (h := x.star.f) 0 0 1 it it (fun i hi => by
      rw [all i hi]; grind only)
    have deg := sel.starInputs.degree
    have ord := leaf.interior
    have hi := ctx.masterHi
    unfold Interior Profile.t at ord
    grind only
  obtain ⟨i,hi,nonfull⟩ := hit
  have budget := (sel.starInputs.spoke i hi).2.2 nonfull
  have ceiling := cap i hi
  grind only

/-- The price ceiling kills the actual S2 excess at half price, including
ties; no positivity of an arbitrary affine `Mean` is assumed. -/
theorem halfExcessZero {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀) (sel : Selected x)
    (cap : PriceCeiling x) (half : x.star.q=1/2) : x.c-x.m/2+3*x.s-1/2=0 := by
  have z := sel.starInputs.intP
  have self : x.star.q=1-x.star.q := by rw [half]; grind only
  obtain ⟨_,zero⟩ := x.star.μ.affine (h := fun i => posPart (x.star.p i-(1-x.star.q)))
    0 0 0 z z (fun i hi => by
      have h := Std.le_trans (cap i hi) (Std.le_of_eq self)
      unfold posPart
      split <;> grind only)
  have ex := ctx.star.excess
  rw [zero,half] at ex
  grind only

/-- Six physical inequalities of the algebraic half-price proof. All other
`HalfSlice` fields follow from the real leaf, selection and the price ceiling. -/
def HalfBills (x : Profile F) : Prop :=
  let p := upperPoint x
  0 ≤ p.K ∧ p.e ≤ p.b ∧ p.alpha ≤ p.a ∧ p.Q*(p.alpha-p.Q) ≤ p.b*(p.C-p.b-p.e) ∧
    0 ≤ p.V ∧ 0 ≤ p.V-(p.D-p.t)*p.Z

theorem refuteLeaf4Half {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (sel : Selected x) (leaf : Leaf4 x) (half : x.star.q=1/2)
    (cap : PriceCeiling x) (rows : HalfBills x) : False := by
  let p := upperPoint x
  obtain ⟨K,eb,top,wing,raw,corr⟩ := rows
  obtain ⟨β,D,t,m,c,Q,α,_⟩ := upperCoordinates sel leaf
  have box := halfExcessZero ctx sel cap half
  have lo := ctx.above
  have hi := ctx.masterHi
  have ne := leaf.neither.1
  have ii := leaf.interior.2
  have qp := leaf.topOnly
  have sum := (sel.masses leaf.interior).2.2.2.2
  have rz := leaf.bottomOnly
  change 0 ≤ p.K at K
  change p.e ≤ p.b at eb
  change p.alpha ≤ p.a at top
  change p.Q*(p.alpha-p.Q) ≤ p.b*(p.C-p.b-p.e) at wing
  change 0 ≤ p.V at raw
  change 0 ≤ p.V-(p.D-p.t)*p.Z at corr
  change p.beta=x.β at β
  change p.D=x.D at D
  change p.t=x.t at t
  change p.m=x.m at m
  change p.c=x.c at c
  change p.Q=x.q_m at Q
  change p.alpha=x.D-x.c-x.s at α
  have gs : p.g=x.β-1-x.m := by dsimp [p,upperPoint,Profile.t]; grind only
  have xa : p.alpha=p.x+(x.β-1)*x.s := by dsimp [p,upperPoint,Leaf4UpperCutoff.Point.alpha]; grind only
  have xg : p.g ≤ 2*p.x := by change x.D+x.t-1 ≤ 2*(x.D-1/2); grind only
  have reserve : 0 ≤ p.g/2-2*(3/2-x.β)*x.s := by
    dsimp [p,upperPoint,Leaf4UpperCutoff.Point.K,Leaf4UpperCutoff.Point.A] at K ⊢
    rw [half] at K; grind only
  apply QHalf.halfExcluded x.β x.s p.x x.u x.q_m x.m x.c p.g p.e
  refine ⟨by grind only,by grind only,leaf.size.1,rfl,box,gs,rfl,reserve,eb,by grind only,
    xg,Std.le_of_lt qp,?_,by grind only,?_,?_,?_⟩
  · change p.alpha ≤ x.s-x.w at top
    grind only
  · unfold Leaf4UpperCutoff.Point.C at wing
    rw [Q,xa,m,c] at wing
    exact wing
  · dsimp [p,upperPoint,Leaf4UpperCutoff.Point.V] at raw ⊢
    rw [half] at raw; exact raw
  · dsimp [p,upperPoint,Leaf4UpperCutoff.Point.V,Leaf4UpperCutoff.Point.D,
      Leaf4UpperCutoff.Point.t,Leaf4UpperCutoff.Point.Z,Leaf4UpperCutoff.Point.A,
      Leaf4UpperCutoff.Point.c,Leaf4UpperCutoff.Point.beta] at corr ⊢
    rw [half] at corr; grind only

section Raw
open Leaf4RawBills

/-- In `State` the order is `g,x` (the opposite of `upperPoint`). -/
def rawState (x : Profile F) : State F :=
  ⟨3/2-x.β,x.s,x.star.q,x.D+x.t-1,x.D-1/2,x.u,x.w⟩

def rawObservables (x : Profile F) (h : {i : x.star.V // x.degree i=x.D})
    (bridge : x.star.V → Prop) : Observables x.star.V F :=
  ⟨x.degree,x.star.p,x.entry h.val,x.star.f,bridge⟩

open Classical in
noncomputable def bottomSet (x : Profile F) : x.star.V → Bool := fun i => decide (x.degree i=x.m)

/-- The imported positive moment agrees with the original selected mean
on its admissible observables. No change of vertex space or price law. -/
abbrev AlignedMoment (x : Profile F) :=
  {ν : Moment x.star.V F // ∀ f, x.star.μ.integrable f → ν.val f=x.star.μ.val f}

variable {x : Profile F} {h : {i : x.star.V // x.degree i=x.D}} {bridge : x.star.V → Prop}
  {μ : Moment x.star.V F}
local notation "st" => rawState x
local notation "obs" => rawObservables x h bridge
local notation "up" => upperPoint x

/-- The two row payments of the same limiting top spoke. It need
not be attained by an occupied pair. The other spoke's nonnegative charge
can be discarded, so this is also valid below the middle threshold. -/
def WingSpoke (x : Profile F) : Prop :=
  let p := upperPoint x
  ∃ j : F, j ≤ 1 ∧ p.alpha-p.Q ≤ p.b*j ∧ p.b+p.e+p.Q*j ≤ p.C

theorem wingSpokeBills (sel : Selected x) (leaf : Leaf4 x) (spoke : WingSpoke x) :
    (up).alpha ≤ (up).a ∧ (up).Q*((up).alpha-(up).Q) ≤ (up).b*((up).C-(up).b-(up).e) := by
  obtain ⟨j,cap,top,row⟩ := spoke
  have bp : 0 ≤ (up).b := Std.le_of_lt (sel.masses leaf.interior).1
  have qp : 0 ≤ (up).Q := by rw [(upperCoordinates sel leaf).2.2.2.2.2.1]; exact Std.le_of_lt leaf.topOnly
  have one := OrderedRing.mul_le_mul_of_nonneg_left cap bp
  have paid := OrderedRing.mul_le_mul_of_nonneg_left top qp
  have wing := OrderedRing.mul_le_mul_of_nonneg_left row bp
  constructor
  · unfold Leaf4UpperCutoff.Point.Q at top; grind only
  · grind only

/-- `GraphRows`, `BottomLevel` and `Probe` are imported, not copies. The
degree, price, top row, bottom spoke and bottom level here are those of `x`. -/
theorem probeAndMomentBills (sel : Selected x) (leaf : Leaf4 x) (g : GraphRows st obs μ)
    (bottom : BottomLevel st obs μ (bottomSet x)) (probe : Probe st obs μ (bottomSet x)) :
    0 ≤ (up).K ∧ (up).e ≤ (up).b ∧ 0 ≤ (up).V ∧
      0 ≤ (up).V-((up).D-(up).t)*(up).Z ∧ 0 ≤ (up).cheap := by
  obtain ⟨reserve,paid⟩ := probePayments g bottom probe
  have bp : 0 ≤ (up).b := Std.le_of_lt (sel.masses leaf.interior).1
  have mult := OrderedRing.mul_le_mul_of_nonneg_left
    (show probe.fh+probe.fj-1 ≤ 1 by have := probe.spokeHi; grind only) bp
  change 2*(up).d*(up).s ≤ (up).A*(up).g at reserve
  change (up).e ≤ (up).b*(probe.fh+probe.fj-1) at paid
  have cap (i : x.star.V) : 0 ≤ (st).q-(obs).price i := by have := (g.vertex.price i).2; grind only
  have raw := μ.nonneg (f := fun i => ((st).q-(obs).price i)*((st).D-(obs).deg i))
    (fun i => OrderedRing.mul_nonneg (cap i) (by have := (g.vertex.degree i).2; grind only))
  have corrected := μ.nonneg (f := fun i => ((st).q-(obs).price i)*(obs).v st i)
    (fun i => OrderedRing.mul_nonneg (cap i) (reducedRange g.vertex i).1)
  have cheap := μ.nonneg (f := fun i => pos ((st).A-(obs).price i)) (fun _ => by
    unfold pos; split <;> grind only)
  rw [rawDegreeMoment g] at raw
  rw [reducedDegreeMoment g] at corrected
  rw [bottomDeficitMoment g] at cheap
  exact ⟨by unfold Leaf4UpperCutoff.Point.K; grind only,by grind only,raw,corrected,cheap⟩

theorem refuteLeaf4HalfFromRaw {y₀ : F} {ν : AlignedMoment x}
    (ctx : MasterContext x y₀) (sel : Selected x) (leaf : Leaf4 x) (half : x.star.q=1/2)
    (g : GraphRows st obs ν.val) (bottom : BottomLevel st obs ν.val (bottomSet x))
    (probe : Probe st obs ν.val (bottomSet x))
    (spoke : WingSpoke x) : False := by
  obtain ⟨reserve,paid,raw,corrected,_⟩ := probeAndMomentBills sel leaf g bottom probe
  obtain ⟨top,wing⟩ := wingSpokeBills sel leaf spoke
  exact refuteLeaf4Half ctx sel leaf half (fun i _ => (g.vertex.price i).2)
    ⟨reserve,paid,top,wing,raw,corrected⟩

/-- On a neither triple the top hits at most one slot; on any triple it
hits at most two. Integrating the joint marked law gives `α ≤ s-w`. -/
theorem topBudgetFromMarks {I : Type} {a : Sample I x.star.V F}
    (g : GraphRows st obs μ) (mark : Marking st obs μ a) : (up).alpha ≤ (up).a := by
  let o := obs
  let p := st
  have zeroPair {u v : F} (e : u*v=0) : u=0 ∨ v=0 := by
    by_cases h : u=0
    · exact .inl h
    · have eqn := congrArg (u⁻¹ * ·) e
      exact .inr (by simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel h,
        Semiring.one_mul,Semiring.mul_zero] using eqn)
  have bound (z : Mark x.star.V) (law : MarkLaws p o z) (di : o.deg z.i < p.D)
      (dj : o.deg z.j < p.D) (dl : o.deg z.l < p.D) : z.total o.top ≤ 1 := by
    have tight := law.tight; dsimp [Mark.total] at tight
    obtain ⟨ij,il,jl⟩ := law.cap
    have a₁ := zeroPair (ij (by grind only))
    have a₂ := zeroPair (il (by grind only))
    have a₃ := zeroPair (jl (by grind only))
    have i : o.top z.i ≤ 1 := (g.vertex.top _).2
    have j : o.top z.j ≤ 1 := (g.vertex.top _).2
    have l : o.top z.l ≤ 1 := (g.vertex.top _).2
    unfold Mark.total; grind only
  have flat (i : x.star.V) (ht : p.t ≤ o.deg i) (notBridge : ¬o.bridge i) : o.top i=0 := by
    by_cases above : p.t < o.deg i
    · exact g.vertex.highMiss i above
    have tied := g.vertex.tieBridge i (Std.le_antisymm (Std.not_lt.mp above) ht)
    have nonneg : 0 ≤ o.top i := (g.vertex.top i).1
    change (0 < o.top i → o.bridge i) at tied
    grind only
  have point (i : I) : (a.mark i).total o.top ≤ 2-(a.mark i).kind.w := by
    let z := a.mark i
    change z.total o.top ≤ 2-z.kind.w
    have law : MarkLaws p o z := mark.tight i
    have supp := law.support; have gap : p.t < p.D := g.vertex.interior.tD
    have two (d : o.deg z.i = p.D) : z.total o.top ≤ 2 := by
      have miss : o.top z.i=0 := g.vertex.highMiss _ (by rw [d]; exact gap)
      have a₁ : o.top z.j ≤ 1 := (g.vertex.top _).2
      have a₂ : o.top z.l ≤ 1 := (g.vertex.top _).2
      unfold Mark.total; grind only
    cases kind : z.kind with
    | mixed =>
      rw [kind] at supp
      have v := two supp.1
      dsimp [Kind.w]; grind only
    | wing =>
      rw [kind] at supp
      have id := p.identities.1
      have tt := law.tight; dsimp [Mark.total] at tt
      have v := two (by have := supp.1; grind only)
      dsimp [Kind.w]; grind only
    | center =>
      rw [kind] at supp
      obtain ⟨ci,_,ord,j⟩ := supp
      have v := bound z law (by rw [ci]; exact gap) j (Std.lt_of_le_of_lt ord j)
      dsimp [Kind.w]; grind only
    | ordinary =>
      rw [kind] at supp
      have v := bound z law supp.1 supp.2.1 supp.2.2
      dsimp [Kind.w]; grind only
    | flat =>
      rw [kind] at supp
      obtain ⟨⟨di,dj,dl⟩,ni,nj,nl⟩ := supp
      dsimp [Kind.w,Mark.total]
      rw [flat _ di ni,flat _ dj nj,flat _ dl nl]; grind only
  have e := a.ν.mono point
  change a.ν.val (fun i => (a.mark i).total (obs).top) ≤ _ at e
  rw [mark.marginal,g.topPaid,a.ν.sub,a.ν.constVal,mark.mass,mark.neither] at e
  have hα : (st).α ≤ (st).a := by
    dsimp [State.α,State.a]; grind only
  rw [(st).identities.2.2.2] at hα
  exact hα

/-- The two price moments in 3000's `High` come from the original degree
and price marginals, and the price on the actual bottom level. -/
theorem upperPriceMoments (g : GraphRows st obs μ) (bottom : BottomLevel st obs μ (bottomSet x)) :
    (up).T*(up).b ≤ (up).q*(up).E ∧
      (up).d*(up).s ≤ ((up).A-3*(up).s)*(up).x+(up).M*(up).E := by
  let o := obs
  let p := st
  have qnn : 0 ≤ p.q := Std.le_of_lt g.vertex.interior.signs.2.1
  have aq : p.A ≤ p.q := by
    have T : 0 ≤ p.T := g.vertex.interior.signs.2.2.1
    unfold State.A; unfold State.T at T; grind only
  have E : μ.val (fun i => pos (o.price i-p.A)) = (up).E := by
    have identity (i : x.star.V) : o.price i*o.G p i=pos (o.price i-p.A) :=
      (priceIdentities g.vertex.interior.signs.1 (by unfold State.A; grind only) aq
        (g.vertex.price i).1 (g.vertex.price i).2).2.2.2.2
    rw [← funext identity]; exact allExcessMoment g
  have part (i : x.star.V) : p.T*(if bottomSet x i then o.price i else 0) ≤
      p.q*pos (o.price i-p.A) := by
    cases eqn : bottomSet x i with
    | true =>
      have h : o.price i=p.q := bottom.price i eqn
      simp only [ite_true,h]; unfold pos; split
      · dsimp [State.T,State.A]; grind only
      · grind only
    | false =>
      simp only [Bool.false_eq_true,ite_false,Semiring.mul_zero]
      apply OrderedRing.mul_nonneg qnn
      unfold pos; split <;> grind only
  have bottomCharge := μ.mono part
  rw [μ.scale,bottom.mass,μ.scale,E] at bottomCharge
  have payment (i : x.star.V) : o.price i*(p.D-o.deg i) ≤
      p.A*(p.D-o.deg i)+p.M*pos (o.price i-p.A) := by
    have range : p.m ≤ o.deg i ∧ o.deg i ≤ p.D := g.vertex.degree i
    unfold pos; split
    · rename_i h
      have := OrderedRing.mul_nonneg h (show 0 ≤ o.deg i-p.m by grind only)
      unfold State.M; grind only
    · rename_i h
      have := OrderedRing.mul_nonneg (show 0 ≤ p.A-o.price i by grind only)
        (show 0 ≤ p.D-o.deg i by grind only)
      grind only
  have leftEq (i : x.star.V) : o.price i*(p.D-o.deg i)=p.D*o.price i-o.price i*o.deg i := by grind only
  have delta : μ.val (fun i => p.D-o.deg i)=p.x := by
    rw [μ.sub,μ.constVal,g.one,g.mean]; unfold State.D; grind only
  have balance := μ.mono payment
  rw [funext leftEq,μ.sub,μ.scale,g.priceMass,g.paidDegree,μ.add,μ.scale,delta,μ.scale,E] at balance
  refine ⟨bottomCharge,?_⟩
  change p.D*(3*p.s)-p.β*p.s ≤ p.A*p.x+p.M*(up).E at balance
  change p.d*p.s ≤ (p.A-3*p.s)*p.x+p.M*(up).E
  unfold State.D State.β at balance; grind only

/-- What is still needed from 3000 on the high-middle branch, after
using the common moments, the occupied probe, and the joint marking. -/
def HighGeometry (x : Profile F) : Prop :=
  let p := upperPoint x
  (p.Q ≤ p.w → p.e*p.w ≤ p.b*(p.C-p.b-p.e-p.Q)) ∧
  (p.w ≤ p.Q → p.e*p.Q ≤ p.b*(p.C-p.b-p.e-p.w)) ∧
  (p.Q < p.alpha → p.alpha ≤ p.A*(1-p.D-4*p.w)) ∧
  (p.Q < p.alpha → 2*p.A*p.K < p.T*p.alpha →
    ∃ z, Leaf4UpperCutoff.Miss p z ∧
      (p.cut₁ < p.demand z → p.cut₂ < p.demand z → Leaf4UpperCutoff.CompletedCut p))

theorem refuteLeaf4LargeFromRaw {I : Type} {a : Sample I x.star.V F} {y₀ : F} {ν : AlignedMoment x}
    (ctx : MasterContext x y₀) (sel : Selected x) (leaf : Leaf4 x)
    (enclosure : y₀ < 1463878/1000000) (score : 182/125 ≤ x.β) (large : 495/10000 ≤ x.w)
    (g : GraphRows st obs ν.val) (mark : Marking st obs ν.val a)
    (bottom : BottomLevel st obs ν.val (bottomSet x)) (probe : Probe st obs ν.val (bottomSet x))
    (transfer : SpokeTransfer st obs ν.val a (bottomSet x))
    (high : (up).beta < 3*(up).t → HighGeometry x) : False := by
  obtain ⟨reserve,paid,raw,corrected,cheap⟩ := probeAndMomentBills sel leaf g bottom probe
  have top := topBudgetFromMarks g mark
  have missed := bottomCapacity g mark bottom (sel.masses leaf.interior).1 transfer
  apply refuteLeaf4Large ctx sel leaf enclosure score large
  refine ⟨⟨g.vertex.interior.half,Std.le_of_lt g.vertex.interior.price⟩,top,reserve,raw,cheap,paid,missed,?_⟩
  intro order
  obtain ⟨billQ,billW,pair,asym⟩ := high order
  obtain ⟨excess,price⟩ := upperPriceMoments g bottom
  refine ⟨?_,excess,by grind only,price,billQ,billW,pair,asym⟩
  have total : (up).b+(up).Q+(up).w=(up).s := by
    unfold Leaf4UpperCutoff.Point.Q Leaf4UpperCutoff.Point.a; grind only
  rw [← total]
  rcases Std.le_total (a := (up).Q) (b := (up).w) with q | w
  · have h := billQ q
    have qp : 0 ≤ (up).Q := by rw [(upperCoordinates sel leaf).2.2.2.2.2.1]; exact Std.le_of_lt leaf.topOnly
    have := OrderedAdd.add_le_add h (OrderedRing.mul_le_mul_of_nonneg_right paid qp)
    grind only
  · have h := billW w
    have := OrderedAdd.add_le_add h (OrderedRing.mul_le_mul_of_nonneg_right paid
      (show 0 ≤ (up).w from leaf.neither.1))
    grind only

end Raw

omit [OrderedRing F] in
/-- The two original lower score boxes have different proofs, and both
include their common face. Neither finite cover is an import of v3. -/
theorem refuteLeaf4Lower {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (leaf : Leaf4 x) (score : x.β ≤ 14606/10000)
    (low2996 : Refute4 x y₀ (Closed (263/182) x.β (182/125)))
    (mid3006 : Refute4 x y₀ (Closed (182/125) x.β (14606/10000))) : False := by
  by_cases lo : x.β ≤ 182/125
  · exact low2996 ctx leaf ⟨Std.le_of_lt ctx.above,lo⟩
  · exact mid3006 ctx leaf ⟨Std.le_of_lt (Std.not_le.mp lo),score⟩

/-- In the geometric exits of 3011 it is the enlarged apex's *mean* that
enters the sharp comparison, not the maximum degree of the apex. -/
def ApexComparison (x : Profile F) (y₀ : F) : Prop :=
  ∃ H : x.star.V → Bool, x.measurableCut H ∧
    let M := x.star.μ.val fun i => if H i then 1 else 0
    let I := x.star.μ.val fun i => if H i then x.degree i else 0
    0 < M ∧ I ≤ x.D*M ∧ y₀*M ≤ I+(x.t+x.m)*M

theorem refuteApexComparison {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (witness : ApexComparison x y₀) : False := by
  obtain ⟨H,_,pos,upper,lower⟩ := witness
  have short := OrderedRing.mul_lt_mul_of_pos_right ctx.below pos
  unfold Profile.t at lower
  grind only

/-- The top-strip source has both numerical exits and geometric exits.
`finish` is the unported 3011 proof, not an arithmetic theorem of v3.
There is deliberately no `w>0` assumption. -/
theorem refuteLeaf4Small {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (leaf : Leaf4 x) (score : TopScore x.β) (tiny : x.w ≤ (6/1000)*x.s)
    (finish : MasterContext x y₀ → Leaf4 x → TopScore x.β →
      Closed 0 x.w ((6/1000)*x.s) → ApexComparison x y₀) : False :=
  refuteApexComparison ctx (finish ctx leaf score ⟨leaf.neither.1,tiny⟩)

/-- The absolute cutoff starts at `1.456`, not at the master cutoff. -/
theorem refuteLeaf4LargeAll {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (sel : Selected x) (leaf : Leaf4 x) (enclosure : y₀ < 1463878/1000000)
    (large : 495/10000 ≤ x.w) (low2996 : Refute4 x y₀ (Closed (263/182) x.β (182/125)))
    (rows : 182/125 ≤ x.β → UpperBills x) : False := by
  by_cases score : 182/125 ≤ x.β
  · exact refuteLeaf4Large ctx sel leaf enclosure score large (rows score)
  · exact low2996 ctx leaf ⟨Std.le_of_lt ctx.above,Std.le_of_lt (Std.not_le.mp score)⟩

theorem refuteLeaf4SmallAll {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (leaf : Leaf4 x) (enclosure : y₀ < 1463878/1000000) (tiny : x.w ≤ (6/1000)*x.s)
    (low2996 : Refute4 x y₀ (Closed (263/182) x.β (182/125)))
    (mid3006 : Refute4 x y₀ (Closed (182/125) x.β (14606/10000)))
    (finish : MasterContext x y₀ → Leaf4 x → TopScore x.β →
      Closed 0 x.w ((6/1000)*x.s) → ApexComparison x y₀) : False := by
  by_cases score : x.β ≤ 14606/10000
  · exact refuteLeaf4Lower ctx leaf score low2996 mid3006
  · exact refuteLeaf4Small ctx leaf
      ⟨Std.le_of_lt (Std.not_le.mp score),Std.lt_trans ctx.below enclosure⟩ tiny finish

def CutInputs (x : Profile F) : Prop :=
  (x.β ≤ 145269/100000 → EndpointBills x) ∧ (145269/100000 < x.β →
    ∀ k : x.Cut, x.globalCut k → Saturated x k →
    ∃ A ℓ h : F, FreshCutBills x A ℓ h) ∧ SaturatedShoreStep x

def NoCutInputs (x : Profile F) : Prop :=
  (x.β ≤ 145269/100000 → EndpointBills x) ∧ PairMonotone x ∧
    (145269/100000 < x.β → AnchorColours x)

omit [OrderedRing F] in
private theorem splitLeaf3 {x : Profile F} (sel : Selected x) (leaf : Leaf3 x)
    (early : (0 < x.r ∨ x.t ≤ x.β/3) → False)
    (high : x.r=0 → x.β/3 < x.t → False) : False := by
  by_cases pos : 0 < x.r
  · exact early (.inl pos)
  by_cases low : x.t ≤ x.β/3
  · exact early (.inr low)
  exact high (Std.le_antisymm (Std.not_lt.mp pos) (sel.masses leaf.1).2.2.1) (Std.not_le.mp low)

/-- Checked on actual field coordinates. Only the `r=0, 3t>β` numerical
cover is not included; equality is already in the checked low branch. -/
theorem refuteLeaf3 {x : Profile F} (sel : Selected x) (leaf : Leaf3 x)
    (early : (0 < x.r ∨ x.t ≤ x.β/3) → SlotField.EarlyRows x)
    (high : x.r=0 → x.β/3 < x.t → False) : False :=
  splitLeaf3 sel leaf (fun fork => SlotField.refuteEarly sel leaf (early fork) fork) high

/-- Same selected profile in the closed strip, retaining `β < y₀`. -/
def MainStrip (x : Profile F) (y₀ : F) : Prop :=
  MasterContext x y₀ ∧ Leaf4 x ∧ Closed (14606/10000) x.β y₀ ∧
    Closed ((6/1000)*x.s) x.w (495/10000) ∧ 1/2 < x.star.q

private theorem reduceWithEarly {x : Profile F} {y₀ : F} (below : x.β < y₀)
    (enclosure : y₀ < 1463878/1000000) (select : Active x y₀ → Selected x)
    (lower : x.β ≤ 263/182 → LowerMoment x)
    (cut : MasterContext x y₀ → Leaf1 x → CutInputs x)
    (noCut : MasterContext x y₀ → Leaf2 x → NoCutInputs x)
    (early : MasterContext x y₀ → Leaf3 x → (0 < x.r ∨ x.t ≤ x.β/3) → False)
    (high : MasterContext x y₀ → Leaf3 x → x.r=0 → x.β/3 < x.t → False)
    (low2996 : Refute4 x y₀ (Closed (263/182) x.β (182/125)))
    (mid3006 : Refute4 x y₀ (Closed (182/125) x.β (14606/10000)))
    (small3011 : MasterContext x y₀ → Leaf4 x → TopScore x.β →
      Closed 0 x.w ((6/1000)*x.s) → ApexComparison x y₀)
    (large : MasterContext x y₀ → Leaf4 x → TopScore x.β → 495/10000 ≤ x.w → UpperBills x)
    (cap : MasterContext x y₀ → Leaf4 x → PriceCeiling x)
    (half : MasterContext x y₀ → Leaf4 x → x.star.q=1/2 → HalfBills x) : MainStrip x y₀ := by
  rcases pathA_exhaustion below enclosure select with lo | ⟨ctx,l1 | l2 | l3 | l4⟩
  · exact (refuteLower (lower lo) lo).elim
  · obtain ⟨old,fresh,shore⟩ := cut ctx l1
    exact (refuteLeaf1 ctx (select ctx.toActive) l1 old fresh shore).elim
  · obtain ⟨old,mono,anchors⟩ := noCut ctx l2
    exact (refuteLeaf2 (select ctx.toActive) l2 old mono anchors).elim
  · exact (splitLeaf3 (select ctx.toActive) l3 (early ctx l3) (high ctx l3)).elim
  · have sel := select ctx.toActive
    have score : 14606/10000 < x.β := Std.not_le.mp fun neg =>
      refuteLeaf4Lower ctx l4 neg low2996 mid3006
    have box : TopScore x.β := ⟨Std.le_of_lt score,Std.lt_trans below enclosure⟩
    have wlo : (6/1000)*x.s < x.w := Std.not_le.mp fun neg =>
      refuteLeaf4Small ctx l4 box neg small3011
    have whi : x.w < 495/10000 := Std.not_le.mp fun neg =>
      refuteLeaf4Large ctx sel l4 enclosure (by grind only) neg (large ctx l4 box neg)
    have ceiling := cap ctx l4
    have qlo := priceFloor ctx sel l4 ceiling
    have ne : x.star.q ≠ 1/2 := fun eqn => refuteLeaf4Half ctx sel l4 eqn ceiling (half ctx l4 eqn)
    exact ⟨ctx,l4,⟨box.1,Std.le_of_lt below⟩,⟨Std.le_of_lt wlo,Std.le_of_lt whi⟩,
      Std.lt_of_le_of_ne qlo (Ne.symm ne)⟩

/-- Same-profile reduction. The unported cases are named obligations, not
instances or shadow records. The 2992 early cuts work over the actual field. -/
theorem toMainStrip {x : Profile F} {y₀ : F} (below : x.β < y₀)
    (enclosure : y₀ < 1463878/1000000) (select : Active x y₀ → Selected x)
    (lower : x.β ≤ 263/182 → LowerMoment x)
    (cut : MasterContext x y₀ → Leaf1 x → CutInputs x)
    (noCut : MasterContext x y₀ → Leaf2 x → NoCutInputs x)
    (third : MasterContext x y₀ → Leaf3 x → (0 < x.r ∨ x.t ≤ x.β/3) → SlotField.EarlyRows x)
    (high : MasterContext x y₀ → Leaf3 x → x.r=0 → x.β/3 < x.t → False)
    (low2996 : Refute4 x y₀ (Closed (263/182) x.β (182/125)))
    (mid3006 : Refute4 x y₀ (Closed (182/125) x.β (14606/10000)))
    (small3011 : MasterContext x y₀ → Leaf4 x → TopScore x.β →
      Closed 0 x.w ((6/1000)*x.s) → ApexComparison x y₀)
    (large : MasterContext x y₀ → Leaf4 x → TopScore x.β → 495/10000 ≤ x.w → UpperBills x)
    (cap : MasterContext x y₀ → Leaf4 x → PriceCeiling x)
    (half : MasterContext x y₀ → Leaf4 x → x.star.q=1/2 → HalfBills x) : MainStrip x y₀ :=
  reduceWithEarly below enclosure select lower cut noCut (fun ctx leaf fork =>
    SlotField.refuteEarly (select ctx.toActive) leaf (third ctx leaf fork) fork)
    high low2996 mid3006 small3011 large cap half

/-- Over `Rat` the first two 2992 branches actually use the checked
numeric trees; the only outstanding Leaf 3 refuter is `r=0, 3t>β`. -/
theorem toMainStripRat {x : Profile Rat} {y₀ : Rat} (below : x.β < y₀)
    (enclosure : y₀ < 1463878/1000000) (select : Active x y₀ → Selected x)
    (lower : x.β ≤ 263/182 → LowerMoment x)
    (cut : MasterContext x y₀ → Leaf1 x → CutInputs x)
    (noCut : MasterContext x y₀ → Leaf2 x → NoCutInputs x)
    (third : MasterContext x y₀ → Leaf3 x → (0 < x.r ∨ x.t ≤ x.β/3) →
      SlotBounds.Numeric.Domain (slotPoint x) SlotBounds.Numeric.leafThreeBox ∧
      SlotBounds.Numeric.LeafThreeRows (slotPoint x) x.r)
    (high : MasterContext x y₀ → Leaf3 x → x.r=0 → x.β/3 < x.t → False)
    (low2996 : Refute4 x y₀ (Closed (263/182) x.β (182/125)))
    (mid3006 : Refute4 x y₀ (Closed (182/125) x.β (14606/10000)))
    (small3011 : MasterContext x y₀ → Leaf4 x → TopScore x.β →
      Closed 0 x.w ((6/1000)*x.s) → ApexComparison x y₀)
    (large : MasterContext x y₀ → Leaf4 x → TopScore x.β → 495/10000 ≤ x.w → UpperBills x)
    (cap : MasterContext x y₀ → Leaf4 x → PriceCeiling x)
    (half : MasterContext x y₀ → Leaf4 x → x.star.q=1/2 → HalfBills x) : MainStrip x y₀ :=
  reduceWithEarly below enclosure select lower cut noCut (fun ctx leaf fork => by
    obtain ⟨box,rows⟩ := third ctx leaf fork
    exact refuteLeaf3EarlyRat (select ctx.toActive) leaf box rows fork)
    high low2996 mid3006 small3011 large cap half

section Controls

/- A two-atom probability space tests what the *actual* master types imply.
It is not a graphon with the missing degree, payment and marked-slot laws. -/
private def controlMean (strict : Bool) : Mean Bool F where
  val f := if strict then (f false+4*f true)/5 else (f false+3*f true)/4
  integrable _ := True
  typical _ := True
  affine {f g h} a b k _ _ point := by
    have a₀ := point false trivial; have a₁ := point true trivial
    refine ⟨trivial,?_⟩
    cases strict <;> dsimp <;> grind only

private def controlStar (strict : Bool) (β : F) : Star F where
  V := Bool
  μ := controlMean strict
  p i := if i then (if strict then 15/32 else 1/2) else 0
  f i := if i then (if strict then (12-5*β)/17 else (2-β)/3) else 1
  q := if strict then 17/32 else 1/2
  oldWindowPrice _ := True

private def controlM (strict : Bool) (β : F) : F :=
  if strict then (13-4*β)/17 else (3-β)/4

private def controlD (strict ep : Bool) (β : F) : F :=
  if ep then (β-controlM strict β)/2 else 29/50

private def controlProfile (strict ep edges : Bool) (β Q w : F) : Profile F where
  β := β
  m := controlM strict β
  D := controlD strict ep β
  s := 1/8
  u := 1/8-Q-w
  q_m := Q
  r := 0
  w := w
  star := controlStar strict β
  degree _ := controlD strict ep β
  entry _ _ := if edges then 1 else 0
  aePair P := ∀ i j, P i j
  measurableCut _ := True
  capacity₀ _ := controlD strict ep β
  capacity₁ _ := controlD strict ep β+1

private theorem controlInput (strict : Bool) {β : F} (lo : 36/25 ≤ β) (hi : β ≤ 183/125) :
    StarInputs (controlStar strict β) (controlM strict β) (1/2-β*(1/8)) (1/8) := by
  refine ⟨trivial,?_,trivial,trivial,trivial,?_,?_,?_⟩
  · intro i _
    change Bool at i
    cases strict <;> cases i <;> dsimp [controlStar] <;> grind only
  all_goals cases strict <;> dsimp [controlStar,controlMean,controlM] <;> grind only

private theorem controlSelected (strict ep edges : Bool) {β Q w : F}
    (lo : 36/25 ≤ β) (hi : β ≤ 183/125) (qp : 0 ≤ Q) (wp : 0 ≤ w) (sum : Q+w < 1/8) :
    Selected (controlProfile strict ep edges β Q w) := by
  refine ⟨controlInput strict lo hi,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 2*controlM strict β+controlD strict ep β < β
    cases ep <;> cases strict <;> dsimp [controlM,controlD] <;> grind only
  · change β ≤ controlM strict β+2*controlD strict ep β
    cases ep <;> cases strict <;> dsimp [controlM,controlD] <;> grind only
  · change 0 < 3*(1/8:F) ∧ 3*(1/8:F) < 1/2; grind only
  · change 1/2-β*(1/8) ≤ controlM strict β
    cases strict <;> dsimp [controlM] <;> grind only
  · intro _ _ _
    exact Or.inl ⟨rfl,by change controlD strict ep β < controlD strict ep β+1; grind only⟩
  · intro _
    exact ⟨by change 0 < 1/8-Q-w; grind only,qp,Std.le_refl _,wp,
      by change 1/8-Q-w+Q+0+w=(1/8:F); grind only⟩
  · intro _ _ bad; exact Std.lt_irrefl (a := (0:F)) bad
  · intro _ _ _
    change 0 < controlD strict ep β+(β-controlM strict β-controlD strict ep β)-1
    cases strict <;> dsimp [controlM] <;> grind only

private theorem controlInterior (strict edges : Bool) {β Q w : F}
    (lo : 36/25 ≤ β) (hi : β ≤ 183/125) :
    Interior (controlProfile strict false edges β Q w) := by
  cases strict <;> dsimp [Interior,Profile.t,controlProfile,controlM,controlD] <;> grind only

private theorem controlEndpoint (strict edges : Bool) {β Q w : F}
    (lo : 36/25 ≤ β) :
    Endpoint (controlProfile strict true edges β Q w) := by
  cases strict <;> dsimp [Endpoint,Profile.t,controlProfile,controlM,controlD] <;> grind only

/-- Every chosen active score and every `w` in `[0,1/16]` occurs on a real
master Leaf 4 without the extra graphon hypotheses. Both the half-price and
strict-price controls satisfy the pointwise price ceiling. -/
theorem bareLeaf4Family (strict : Bool) {β w y₀ : F} (lo : 263/182 < β)
    (hi : β ≤ 183/125) (below : β < y₀) (wp : 0 ≤ w) (wh : w ≤ 1/16) :
    ∃ x : Profile F, Selected x ∧ MasterContext x y₀ ∧ Leaf4 x ∧ PriceCeiling x ∧
      x.β=β ∧ x.s=1/8 ∧ x.w=w ∧ x.star.q=(if strict then 17/32 else 1/2) := by
  let x := controlProfile strict false true β (1/32) w
  have root : 36/25 ≤ β := by grind only
  have sel : Selected x := controlSelected strict false true root hi (by grind only) wp (by grind only)
  have ctx : MasterContext x y₀ := ⟨⟨lo,below,hi⟩,s2_star_filling sel.starInputs⟩
  refine ⟨x,sel,ctx,⟨controlInterior strict true root hi,?_,rfl,?_,?_,?_⟩,?_,rfl,rfl,rfl,rfl⟩
  · change 0 < (1/32:F); grind only
  · change 0 < (1/8:F) ∧ (1/8:F) ≤ 1/6; grind only
  · change 0 ≤ w ∧ w < 1/8; grind only
  · change (23/1000:F) < 1/8; grind only
  · intro i _
    change Bool at i
    cases strict <;> cases i <;> dsimp [x,controlProfile,controlStar] <;> grind only

/-- A strict-price control at `β=1.462, w=.05`; even the ceiling and the
upper-strip score do not imply the large-mass exclusion. -/
theorem bareMasterNonStrip {y₀ : F} (below : 731/500 < y₀) :
    ∃ x : Profile F, Selected x ∧ MasterContext x y₀ ∧ Leaf4 x ∧ PriceCeiling x ∧
      1/2 < x.star.q ∧ 495/10000 < x.w ∧ ¬ MainStrip x y₀ := by
  obtain ⟨x,sel,ctx,leaf,cap,_,_,w,q⟩ := bareLeaf4Family true (w := (1/20:F))
    (by grind only) (by grind only) below (by grind only) (by grind only)
  have price : 1/2 < x.star.q := by rw [q]; dsimp; grind only
  have mass : 495/10000 < x.w := by rw [w]; grind only
  exact ⟨x,sel,ctx,leaf,cap,price,mass,fun strip => (Std.not_lt_of_ge strip.2.2.2.1.2) mass⟩

/-- Failure of the unqualified reduction even when `y₀` has the actual
40-place butterfly enclosure, not merely an arbitrary outward bound. -/
theorem noBareReduction {y₀ : F} (root : Leaf4UpperCutoff.ButterflyWindow y₀) :
    y₀ < 1463878/1000000 ∧
      ¬ ∀ x : Profile F, x.β < y₀ → (Active x y₀ → Selected x) → MainStrip x y₀ := by
  have lo := root.1; have hi := root.2
  refine ⟨by grind only,?_⟩
  intro claimed
  obtain ⟨x,sel,ctx,_,_,_,_,outside⟩ := bareMasterNonStrip (y₀ := y₀) (by grind only)
  exact outside (claimed x ctx.below (fun _ => sel))

/-- With the same valid two-atom star, changing only the endpoint degree or
the occupied relation realizes each of the first three leaves. -/
theorem bareFirstThreeLeaves {β y₀ : F} (lo : 263/182 < β) (hi : β ≤ 183/125) (below : β < y₀) :
    (∃ x : Profile F, Selected x ∧ MasterContext x y₀ ∧ Leaf1 x) ∧
    (∃ x : Profile F, Selected x ∧ MasterContext x y₀ ∧ Leaf2 x) ∧
    (∃ x : Profile F, Selected x ∧ MasterContext x y₀ ∧ Leaf3 x) := by
  let p (ep edges : Bool) := controlProfile true ep edges β 0 0
  have root : 36/25 ≤ β := by grind only
  have sel ep edges : Selected (p ep edges) :=
    controlSelected true ep edges root hi (Std.le_refl _) (Std.le_refl _) (by grind only)
  have ctx ep edges : MasterContext (p ep edges) y₀ :=
    ⟨⟨lo,below,hi⟩,s2_star_filling (sel ep edges).starInputs⟩
  have endpoint edges : Endpoint (p true edges) := controlEndpoint true edges root
  refine ⟨?_,?_,⟨p false true,sel _ _,ctx _ _,controlInterior true true root hi,rfl⟩⟩
  · let k : (p true false).Cut := ⟨fun _ => false,trivial⟩
    have cut : (p true false).globalCut k := by
      intro i j edge; exact (Std.lt_irrefl (a := (0:F)) edge.1).elim
    exact ⟨p true false,sel _ _,ctx _ _,endpoint false,k,cut,
      (sel true false).saturation (endpoint false).2 k cut⟩
  · refine ⟨p true true,sel _ _,ctx _ _,⟨endpoint true,?_⟩,?_⟩
    · intro ⟨k,cut⟩
      have order := (endpoint true).1; rw [(endpoint true).2] at order
      have edge : (p true true).high false false := by
        refine ⟨by change (0:F) < 1; grind only,?_⟩
        change (p true true).m+(p true true).D < (p true true).D+(p true true).D
        grind only
      exact cut false false edge rfl
    · change β ≤ 145269/100000 ∨ Closed _ β _
      by_cases band : β ≤ 145269/100000
      · exact .inl band
      · exact .inr ⟨Std.le_of_lt (Std.not_le.mp band),by grind only⟩

end Controls


end Erdos1033.NonStrip
