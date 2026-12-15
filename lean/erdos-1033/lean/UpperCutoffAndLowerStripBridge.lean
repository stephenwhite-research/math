import Erdos1033.MasterGlueExhaustion
import Erdos1033.NarrowingSoundnessEndToEnd
import Erdos1033.Leaf4FarkasCertVerifier
import Leaf4RawBillsAndSeams
import Leaf4UpperCutoff
import EndToEndBridgeV2
import Leaf4MarkedDataToLPRows

/-! Marked payments on the actual master profile. No band membership is used
to produce the large-mass bills. A noncheap profile cannot reach even Band 6.
The fresh-separator step is distinct from the original-price payments. -/

set_option autoImplicit false
namespace Erdos1033.UpperCutoffAndLowerStripBridge
open Lean.Grind MasterGlue Leaf4RawBills MarkedToLP EndToEndBridgeV2
open Leaf4UpperCutoff (Point Base High Miss CompletedCut Laws)

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- The common section of 3132's hypotheses used here, on one selected
profile. All numeric witnesses below are values of tests or probe limits;
there is no scalar row, regime guard, or cutoff in this record. -/
structure MarkedData (x : Profile R) where
  I : Type
  h : Typical x
  J : Typical x → Prop
  positive : PositiveMean x
  marks : I → Mark (Typical x)
  ν : TestIntegral I R
  n : R
  φ : R
  PQ : R
  Pn : R
  paid : R
  ah : R
  aj : R
  graph : GraphonTests (state x) (observed x h J) marks (starTests x positive) ν n φ PQ Pn paid
  marginal : PaidMarginal (observed x h J) marks (starTests x positive) ν
  unit : ∀ i j, 0 ≤ kernel x i j ∧ kernel x i j ≤ 1
  rows : ∀ i : Typical x, (starTests x positive).has (kernel x i) (x.degree i.val)
  roles : bottomRoles marks (bottom x)
  saturated : ∀ i, bottom x i = true → (observed x h J).price i = (state x).q
  near : ApproachingProbes (state x) (observed x h J) marks (starTests x positive) ν
    (kernel x) (bottom x) ah aj
  bottomIntegral : Measured (starTests x positive)
    (fun i => (observed x h J).price i * onBottom (bottom x) (fun _ => 1) i)

variable {x : Profile R} {y₀ : R}
local notation "S" => state x
local notation "U" => profileToUpperPoint x

private theorem bottomPaid (d : MarkedData x) :
    (starTests x d.positive).has (onBottom (bottom x) (observed x d.h d.J).price) (S).b :=
  bottomPaidFromMarks (p := S) d.marginal _ d.roles d.graph.mixed d.bottomIntegral

/-- The zero-deficit and paid-overlap budgets come from one actual probe,
not two independently optimized top and bridge rows. -/
theorem markedAnchor (d : MarkedData x) : 2*(S).d*(S).s ≤ (S).A*(S).g ∧ (S).e ≤ (S).b := by
  obtain ⟨h,j,u,v,pay,n,φ,pq,pn,g,_,_,dj,_,_,_,_,pj,keep,full,off,_⟩ :=
    d.near 1 (by grind only)
  have jr := d.rows j
  change (starTests x d.positive).has (kernel x j) ((observed x d.h d.J).deg j) at jr
  rw [dj] at jr
  exact occupiedPayments (p := S) g.one g.price keep full (fun i _ => g.vertex.price i)
    g.top g.paidTop (kernel x j) jr pj (bottom x) (fun i _ => d.saturated i) (bottomPaid d)
    off (fun i _ => ⟨(d.unit h i).2, (d.unit j i).2⟩)

private theorem spokes (d : MarkedData x) :
    (0 ≤ d.ah ∧ d.ah ≤ 1 ∧ 0 ≤ d.aj ∧ d.aj ≤ 1) ∧
    (S).e ≤ (S).b*(d.ah+d.aj-1) ∧ (S).α-(S).Q ≤ (S).b*d.ah ∧
    (S).b+(S).e+(S).Q*d.ah+charged S*d.aj ≤ (S).m-(S).c :=
  spokeLimitRows d.graph d.marginal _ _ (fun i hi => (d.roles i).2.2.2 hi) (bottomPaid d) d.near

private theorem alpha_eq : (U).alpha = (S).α := (S).identities.2.2.2.symm

private theorem selectedSigns (s : Selected x) (l : Leaf4 x) :
    0 < (S).x ∧ 0 < (S).g ∧ 0 < (S).b ∧ 0 ≤ (S).w := by
  have g := s.opposite l.interior l.topOnly l.bottomOnly
  have t := l.interior.2
  exact ⟨by change 0 < x.D-1/2; grind only, g, (s.masses l.interior).1, l.neither.1⟩

/-- All thirteen physical `Base` fields, on both score ranges. No `TopScore`
floor and no absolute or relative restriction on `w` is needed. -/
theorem markedBase (d : MarkedData x) (s : Selected x) (l : Leaf4 x) :
    Base U := by
  have i := d.graph.vertex.interior
  have ⟨xn,gn,bn,wn⟩ := selectedSigns s l
  have ⟨K,e⟩ := markedAnchor d
  obtain ⟨uv,ov,tp,fl⟩ := spokes d
  have cap := (spokeConsequences d.graph uv ov tp fl).1
  have qg := OrderedRing.mul_nonneg (Std.le_of_lt i.signs.2.1) (Std.le_of_lt gn)
  have ep : 0 ≤ (S).e := by dsimp only [State.A,State.e] at K ⊢; grind only
  exact ⟨⟨i.half, Std.le_of_lt i.price⟩,
    ⟨Std.le_of_lt xn, Std.le_of_lt gn, Std.le_of_lt bn, wn⟩,
    (by rw [alpha_eq]; exact topCount d.graph d.marginal), (wingRows d.graph).1, Std.le_of_lt i.tD,
    (show 0 ≤ (S).A*(S).g-2*(S).d*(S).s by grind only), (densityRows d.graph).2.2.2,
    (gammaRows d.graph).1, e, ep, (show (S).b+(S).e ≤ (S).m-(S).c by grind only),
    Std.le_of_lt i.mt, by have := l.size.2; change 6*x.s ≤ 1; grind only⟩

/-- Both order-dependent high bills, including the tie `Q=w`. `Miss 0` is
proved, not interpreted as a statement that the graphon's missed mass is zero. -/
theorem markedHighPayments (d : MarkedData x) (s : Selected x) (l : Leaf4 x)
    (hi : (U).beta < 3*(U).t) :
    (U).e*(U).s ≤ (U).b*((U).C-(U).b) ∧ (U).T*(U).b ≤ (U).q*(U).E ∧ ((U).D-(U).t)*(U).Z ≤ (U).V ∧
    (U).d*(U).s ≤ ((U).A-3*(U).s)*(U).x+(U).M*(U).E ∧
    ((U).Q ≤ (U).w → (U).e*(U).w ≤ (U).b*((U).C-(U).b-(U).e-(U).Q)) ∧
    ((U).w ≤ (U).Q → (U).e*(U).Q ≤ (U).b*((U).C-(U).b-(U).e-(U).w)) ∧ Miss U 0 := by
  have i := d.graph.vertex.interior
  have b := markedBase d s l
  have B : 0 ≤ (S).b := b.signs.2.2.1
  have Q : 0 ≤ (S).Q := b.topOnly
  have W : 0 ≤ (S).w := b.signs.2.2.2
  obtain ⟨uv,ov,tp,fl⟩ := spokes d
  have hh : high S = true := by
    have order : (S).β < 3*(S).t := hi
    simp only [high,order,decide_true]
  have opp := (spokeConsequences d.graph uv ov tp fl).2.1
  simp only [hh,ite_true] at opp
  simp only [charged,hh,ite_true] at fl
  have hd := OrderedRing.mul_le_mul_of_nonneg_left uv.2.1 B
  have jd := OrderedRing.mul_le_mul_of_nonneg_left uv.2.2.2 B
  have eh : (S).e ≤ (S).b*d.ah := by grind only
  have ej : (S).e ≤ (S).b*d.aj := by grind only
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left fl B
  have qt := OrderedRing.mul_le_mul_of_nonneg_left tp Q
  have qh := OrderedRing.mul_le_mul_of_nonneg_left eh Q
  have wj := OrderedRing.mul_le_mul_of_nonneg_left ej W
  have qr := Field.div_mul_cancel (x := (S).b) (show (S).q ≠ 0 by have := i.signs.2.1; grind only)
  have ex := OrderedRing.mul_nonneg (excessRow d.graph) (Std.le_of_lt i.signs.2.1)
  have er := congrArg ((S).T * ·) qr
  have ex' : (S).T*(S).b ≤ (S).q*(S).Eall := by dsimp only [State.E,State.Eall] at ex ⊢; grind only
  have vm := (densityRows d.graph).2.2.1
  have pr := (gammaRows d.graph).2.2
  refine ⟨opp,ex',(show (S).k*(S).Z ≤ (S).V₀ by dsimp only [State.V] at vm; grind only),?_,?_,?_,?_⟩
  · change (S).d*(S).s ≤ ((S).A-3*(S).s)*(S).x+(S).M*(S).Eall
    dsimp only [State.M,State.D,State.m,State.β,State.Eall] at pr ⊢
    grind only
  · intro order
    change (S).Q ≤ (S).w at order
    have k := OrderedRing.mul_le_mul_of_nonneg_left ej (show 0 ≤ (S).w-(S).Q by grind only)
    have u := OrderedRing.mul_le_mul_of_nonneg_left ov Q
    change (S).e*(S).w ≤ (S).b*((S).m-(S).c-(S).b-(S).e-(S).Q)
    grind only
  · intro order
    change (S).w ≤ (S).Q at order
    have k := OrderedRing.mul_le_mul_of_nonneg_left eh (show 0 ≤ (S).Q-(S).w by grind only)
    have u := OrderedRing.mul_le_mul_of_nonneg_left ov W
    change (S).e*(S).Q ≤ (S).b*((S).m-(S).c-(S).b-(S).e-(S).w)
    grind only
  · refine ⟨Std.le_refl _, ?_, ?_, ?_, W, ?_, ?_⟩
    · have := b.missed; grind only
    · have := b.charged; grind only
    · have := b.missed; have := b.charged; grind only
    · rw [alpha_eq]
      change ((S).b-(S).e)*0 ≤ (S).b*((S).m-(S).c-(S).b-(S).e)-(S).Q*((S).α-(S).Q)-(S).e*(S).w
      grind only
    · change ((S).b-(S).e)*0 ≤ (S).b*((S).m-(S).c-(S).b-(S).e)-(S).Q*(S).e-(S).e*(S).w
      grind only

/-- On the noncheap threshold the exact nine raw bills, without constructing
any of the checker's lifted coordinates or assuming a band model feasible. -/
theorem markedRaw (d : MarkedData x) (t : Leaf4Top x y₀)
    (nc : (S).α+(S).b ≤ (S).Q) : Raw (profileToRawState x) := by
  obtain ⟨K,e⟩ := markedAnchor d
  have sc := t.2.2
  obtain ⟨half,_,_,_,_,bottom,_,_,_,_,_,_,_,_⟩ := physicalRows d.graph d.marginal
    (by have := sc.2; dsimp [state]; grind only) (by have := sc.1; dsimp [state]; grind only) K e
  have i := d.graph.vertex.interior
  have k := i.signs.2.2.2.2.1
  have id := (S).identities.2.2.1
  have v := (densityRows d.graph).2.2.2
  obtain ⟨uv,ov,tp,fl⟩ := spokes d
  have z := (spokeConsequences d.graph uv ov tp fl).1
  exact ⟨half,(show 7*(S).s ≤ 100*(S).b by grind only),K,(show (S).g ≤ 2*(S).x by grind only),
    (show (S).d*(S).s ≤ (S).N*(S).x by dsimp only [State.V₀] at v; grind only),
    e,(gammaRows d.graph).1,(show (S).b+(S).e ≤ (S).m-(S).c by grind only),nc⟩

private theorem sq (v : R) : 0 ≤ v*v := by
  rcases Std.le_total (a:=0) (b:=v) with h|h
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos h h

/-- A short independent exclusion for the noncheap branch across all three
bands. Combining the top threshold with the anchor gives
`q*(x+w) ≤ .21*s`. The unreduced moment then rules out `w ≥ .027`. -/
theorem noncheapBelowBand6 {p : State R} (hq : 1/2 ≤ p.q) (hu : p.q < 1)
    (hs : 0 ≤ p.s) (hd : 35/1000 ≤ p.d) (N : 0 ≤ p.N)
    (K : 2*p.d*p.s ≤ p.A*p.g) (pay : p.e ≤ p.b)
    (moment : p.d*p.s ≤ p.N*p.x) (nc : p.α+p.b ≤ p.Q) : p.w < 27/1000 := by
  have A : 0 < p.A := by dsimp only [State.A]; grind only
  have q : 0 < p.q := by grind only
  have aq := OrderedRing.mul_pos A q
  have price := OrderedRing.mul_le_mul_of_nonneg_left pay (Std.le_of_lt A)
  have B : 2*p.q*p.d*p.s ≤ p.A*p.b := by
    dsimp only [State.A,State.e] at K price ⊢; grind only
  have top : p.x+p.w+2*p.b ≤ (1/2+p.d)*p.s := by
    rw [p.identities.2.2.2] at nc
    dsimp only [State.Q] at nc; grind only
  have tq := OrderedRing.mul_le_mul_of_nonneg_left top (Std.le_of_lt aq)
  have bq := OrderedRing.mul_le_mul_of_nonneg_left B (Std.le_of_lt q)
  have coef : p.q*p.A*(1/2+p.d)-4*p.q*p.q*p.d ≤ (21/100)*p.A := by
    have sign := OrderedRing.mul_nonneg (Std.le_of_lt q) (show 0 ≤ 4*p.q-p.A by dsimp [State.A]; grind only)
    have d := OrderedRing.mul_nonneg sign (show 0 ≤ p.d-35/1000 by grind only)
    have square := sq (p.q-55/100)
    dsimp only [State.A] at d ⊢; grind only
  have priceBound := OrderedRing.mul_le_mul_of_nonneg_right coef hs
  have bound : p.q*(p.x+p.w) ≤ (21/100)*p.s :=
    (Field.IsOrdered.mul_le_mul_iff_of_pos_left A).mp (by grind only)
  apply Std.not_le.mp
  intro large
  have wq := OrderedRing.mul_le_mul_of_nonneg_left large (Std.le_of_lt q)
  have raw := OrderedRing.mul_le_mul_of_nonneg_left
    (show p.q*p.x ≤ (21/100)*p.s-(27/1000)*p.q by grind only) N
  have paid := OrderedRing.mul_le_mul_of_nonneg_left moment (Std.le_of_lt q)
  have dq := OrderedRing.mul_le_mul_of_nonneg_right hd
    (OrderedRing.mul_nonneg (Std.le_of_lt q) hs)
  have square := sq (315*p.s-64*p.q)
  have qq := OrderedRing.mul_pos q q
  dsimp only [State.N] at raw paid
  grind only

theorem markedNoncheapCutoff (d : MarkedData x) (hs : 0 ≤ x.s) (score : x.β ≤ 293/200)
    (nc : (S).α+(S).b ≤ (S).Q) : x.w < 27/1000 := by
  have i := d.graph.vertex.interior
  have rows := densityRows d.graph
  have ⟨K,e⟩ := markedAnchor d
  exact noncheapBelowBand6 i.half i.price hs (by dsimp [state]; grind only)
    rows.1 K e (by have := rows.2.2.2; dsimp [State.V₀] at this; grind only) nc

theorem markedNoncheapBelowBand6 (d : MarkedData x) (t : Leaf4Top x y₀)
    (nc : (S).α+(S).b ≤ (S).Q) : x.w < 27/1000 :=
  markedNoncheapCutoff d (Std.le_of_lt t.2.1.size.1) (by have := t.2.2.2; grind only) nc

/-- On the low middle order the corrected moment rules out the *entire*
closed Bands 7 and 8, not just their noncheap regime. The score window
includes the lower score strip. No price-saturation or band tree is used. -/
theorem lowOrderBelowBand7 {p : State R} (hq : 1/2 ≤ p.q) (hu : p.q < 1)
    (hs : 0 < p.s) (sc : p.s ≤ 1/6) (dl : 36/1000 ≤ p.d) (du : p.d ≤ 44/1000)
    (gn : 0 ≤ p.g) (top : p.α ≤ p.a) (K : 2*p.d*p.s ≤ p.A*p.g)
    (zn : 0 ≤ p.Z) (vn : 0 ≤ p.V) (low : 3*p.t ≤ p.β) : p.w < 34/1000 := by
  apply Std.not_le.mp; intro large
  let X := (544/1000)*p.s-34/1000
  have ap : 0 < p.A := by dsimp [State.A]; grind only
  have ds := OrderedRing.mul_le_mul_of_nonneg_right dl (Std.le_of_lt hs)
  have ds' := OrderedRing.mul_le_mul_of_nonneg_right du (Std.le_of_lt hs)
  have ag := OrderedRing.mul_le_mul_of_nonneg_right
    (show p.A ≤ 1/2 by dsimp [State.A]; grind only) gn
  have gx : p.g+12/1000 ≤ p.x := by dsimp [State.t,State.β] at low; grind only
  have xX : p.x ≤ X := by
    rw [p.identities.2.2.2] at top
    dsimp [State.a,X] at *; grind only
  have sf : 115/1000 ≤ p.s := by dsimp [X] at xX; grind only
  have xb : 25/1000 ≤ X ∧ X ≤ 57/1000 := by dsimp [X]; grind only
  have xx : 0 ≤ p.x := by grind only
  have strip := OrderedRing.mul_le_mul_of_nonneg_right
    (show p.x+12/1000 ≤ 2*p.x-p.g by grind only) zn
  have v : 0 ≤ p.x*(p.q-3*p.s-p.Z)-(36/1000)*p.s-(12/1000)*p.Z := by
    dsimp [State.V,State.V₀,State.N,State.k,State.D,State.t] at vn
    grind only
  have nz : 0 ≤ p.q-3*p.s-p.Z := Std.not_lt.mp (fun h => by
    have := OrderedRing.mul_nonneg_of_nonpos_of_nonpos
      (show -p.x ≤ 0 by grind only) (Std.le_of_lt h)
    grind only)
  have xp := OrderedRing.mul_le_mul_of_nonneg_right xX nz
  have zfloor : p.q/2-(1464/1000)*p.s-p.A*X ≤ p.Z := by
    have ax := OrderedRing.mul_le_mul_of_nonneg_left xX (Std.le_of_lt ap)
    dsimp only [State.Z,State.c,State.β,State.A,State.D] at ax ⊢
    grind only
  have zp := OrderedRing.mul_le_mul_of_nonneg_left zfloor (show 0 ≤ X+12/1000 by grind only)
  have moment : 0 ≤ X*(p.q-3*p.s)-(36/1000)*p.s-
      (X+12/1000)*(p.q/2-(1464/1000)*p.s-p.A*X) := by grind only
  have aX := OrderedRing.mul_le_mul_of_nonneg_left
    (show p.g ≤ X-12/1000 by grind only) (Std.le_of_lt ap)
  have anchor : (72/1000)*p.s ≤ p.A*(X-12/1000) := by grind only
  have coef := OrderedRing.mul_le_mul_of_nonneg_left
    (show 1/2+X ≤ 557/1000 by grind only) (show 0 ≤ X+12/1000 by grind only)
  have elim := OrderedRing.mul_le_mul_of_nonneg_right anchor
    (show 0 ≤ X-(X+12/1000)*(1/2+X) by grind only)
  have bill := OrderedRing.mul_nonneg moment (show 0 ≤ X-12/1000 by grind only)
  -- The remaining cubic in s is negative even at the inclusive `s=1/6`.
  have square := sq (1/6-p.s)
  have cubic := OrderedRing.mul_nonneg square (show 0 ≤ 1/18-(1/6-p.s) by grind only)
  dsimp only [X,State.A] at elim bill
  grind only

theorem markedLowOrderCutoff (d : MarkedData x) (s : Selected x) (l : Leaf4 x)
    (lo : 182/125 ≤ x.β) (hi : x.β ≤ 1464/1000) (order : 3*(S).t ≤ (S).β) :
    x.w < 34/1000 := by
  have i := d.graph.vertex.interior
  have b := markedBase d s l
  have rows := densityRows d.graph
  exact lowOrderBelowBand7 i.half i.price l.size.1 l.size.2 (by dsimp [state]; grind only)
    (by dsimp [state]; grind only) b.signs.2.1 (topCount d.graph d.marginal)
    (markedAnchor d).1 rows.2.1 rows.2.2.1 order

/-- In the actual cheap regime this uses only three of 3132's ordinary
tests. Mixed-bridge cheapness follows from its paired bottom at price `q`. -/
structure PriceTests (d : MarkedData x) : Prop where
  pairs : PairPrices (observed x d.h d.J) d.marks
  inv : Measured (starTests x d.positive) (fun i => (observed x d.h d.J).price i *
    outside (bottom x) (invPrice (state x) (observed x d.h d.J)) i)
  miss : ∀ h, Measured (starTests x d.positive) (fun i => (observed x d.h d.J).price i *
    outside (bottom x) (fun j => (1-kernel x h j)*invPrice (state x) (observed x d.h d.J) j) i)

theorem markedMissedPair (d : MarkedData x) (pr : PriceTests d)
    (cheap : TopCheap S (observed x d.h d.J) d.marks true) :
    (U).alpha ≤ (U).A*(1-(U).D-4*(U).w) := by
  obtain ⟨h,j,u,v,pay,n,φ,pq,pn,g,_,_,_,uv,_,ph,_,_⟩ := d.near 1 (by grind only)
  have bridge (i) (mi : (d.marks i).kind=.mixed) :
      (observed x d.h d.J).price (d.marks i).j ≤ (S).A := by
    have supp := (d.graph.marks i).support
    rw [mi] at supp
    have p := (pr.pairs i).2.2
    rw [supp.2.2] at p; dsimp only [State.A]; grind only
  have r := (ordinarySlotsAt g d.marginal true cheap pr.pairs bridge _ d.roles d.saturated
    (bottomPaid d) ph ⟨pr.miss h,pr.inv⟩).1
  have qpos := g.vertex.interior.signs.2.1
  have apos := g.vertex.interior.signs.1
  have bn := d.graph.mixed
  have bnn := d.ν.mono d.graph.zero bn (fun i => by cases (d.marks i).kind <;> dsimp [Kind.b] <;> grind only)
  have bq := Field.div_mul_cancel (x := (S).b) (show (S).q ≠ 0 by grind only)
  have ell : 0 ≤ (S).b/(S).q := by
    apply Std.not_lt.mp; intro neg
    have := OrderedRing.mul_lt_mul_of_pos_right neg qpos
    grind only
  have sub := OrderedRing.mul_nonneg ell (show 0 ≤ 1-u by have := uv.2.1; grind only)
  have top := topCount d.graph d.marginal
  simp only [topOrdFloor,ite_true] at r
  have cash := OrderedRing.mul_le_mul_of_nonneg_right
    (show (S).a/(S).A ≤ 1-(S).D-4*(S).w by grind only) (Std.le_of_lt apos)
  have ca := Field.div_mul_cancel (x := (S).a) (show (S).A ≠ 0 by grind only)
  rw [alpha_eq]
  change (S).α ≤ (S).A*(1-(S).D-4*(S).w); grind only

private theorem linearCap {k c l : R} (kn : 0 ≤ k) (cn : 0 ≤ c) (ln : 0 ≤ l) :
    ∃ z, 0 ≤ z ∧ z ≤ l ∧ k*z ≤ c ∧ ∀ u, u ≤ l → k*u ≤ c → u ≤ z := by
  by_cases ok : k*l ≤ c
  · exact ⟨l,ln,Std.le_refl _,ok,fun _ h _ => h⟩
  have kp : 0 < k := by
    by_cases h : k=0
    · rw [h] at ok; grind only
    · grind only
  have id := Field.div_mul_cancel (x := c) (show k ≠ 0 by grind only)
  refine ⟨c/k,?_,?_,by grind only,?_⟩
  · apply Std.not_lt.mp; intro neg
    have := OrderedRing.mul_lt_mul_of_pos_right neg kp
    grind only
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right kp).mp; grind only
  · intro u _ h
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right kp).mp; grind only

/-- The largest admissible missed mass exists even when `b=e`: no division
by `b-e` in that case, no completeness of the field, and no assertion that
the largest admissible number is an observed mass. A lower bound on anchor
demand at any actual admissible mass therefore suffices at this maximum. -/
theorem greatestMiss {p : Point R} (zero : Miss p 0) :
    ∃ z, Miss p z ∧ ∀ u, Miss p u → u ≤ z := by
  have K : 0 ≤ p.b-p.e := zero.bottom
  have w := zero.neither
  obtain ⟨a,an,aw,ae,amax⟩ := linearCap (k:=1) (by grind only : (0:R) ≤ 1) zero.exterior w
  obtain ⟨b,bn,ba,bb,bmax⟩ := linearCap (k:=1) (by grind only : (0:R) ≤ 1) K an
  obtain ⟨c,cn,cb,ct,cmax⟩ := linearCap K
    (show 0 ≤ p.b*(p.C-p.b-p.e)-p.Q*(p.alpha-p.Q)-p.e*p.w by have := zero.cashTop; grind only) bn
  obtain ⟨z,zn,zc,zo,zmax⟩ := linearCap K
    (show 0 ≤ p.b*(p.C-p.b-p.e)-p.Q*p.e-p.e*p.w by have := zero.cashOpp; grind only) cn
  have t := OrderedRing.mul_le_mul_of_nonneg_left zc K
  refine ⟨z,⟨zn,by grind only,by grind only,by grind only,by grind only,by grind only,zo⟩,?_⟩
  intro u m
  exact zmax u (cmax u (bmax u (amax u m.neither (by have := m.exterior; grind only))
    (by have := m.bottom; grind only)) m.cashTop) m.cashOpp

/-- Ordinary, unscaled width intervals on the two possible shores of the
fresh cut. The mass subtracted on a shifted shore is `b/q`, not `b`. -/
def ShoreWidths (p : Point R) : Prop :=
  (p.Q=(1/2+p.d)*p.s+p.x-p.g ∧
    (p.b+p.w+p.cheap)/p.A+4*p.Q ≤ 1-p.t ∧ 1-p.t ≤ (p.b+p.w+p.cheap+2*p.Q)/p.A ∧
    p.a/p.A+4*p.w ≤ p.t-p.b/p.q ∧ p.t-p.b/p.q ≤ (p.a+2*p.w)/p.A) ∨
  (p.a=p.alpha ∧
    (p.b+p.w)/p.A+4*p.Q ≤ p.D-p.b/p.q ∧ p.D-p.b/p.q ≤ (p.b+p.w+2*p.Q)/p.A ∧
    (p.a+p.cheap)/p.A+4*p.w ≤ 1-p.D ∧ 1-p.D ≤ (p.a+p.cheap+2*p.w)/p.A)

private theorem unshifted {A c z h : R} (ap : 0 < A) (lo : c/A+4*z ≤ h)
    (hi : h ≤ (c+2*z)/A) : c ≤ A*(h-4*z) ∧ A*h ≤ c+2*z := by
  have c₁ := Field.div_mul_cancel (x:=c) (show A ≠ 0 by grind only)
  have c₂ := Field.div_mul_cancel (x:=c+2*z) (show A ≠ 0 by grind only)
  have l := OrderedRing.mul_le_mul_of_nonneg_right lo (Std.le_of_lt ap)
  have r := OrderedRing.mul_le_mul_of_nonneg_right hi (Std.le_of_lt ap)
  exact ⟨by grind only,by grind only⟩

/-- A filled pair in a newly selected price. The row counts and paid row
counts agree with the old window; equality of the two prices is not needed. -/
def FilledAnchors (p : Point R) : Prop :=
  ∃ (X : Type) (μ : TestIntegral X R) (pr h j : X → R),
    μ.has (fun _ => 1) 1 ∧ μ.has pr (3*p.s) ∧ μ.has h p.D ∧ μ.has j p.t ∧
    μ.has (fun i => pr i*h i) (p.D-p.c) ∧ μ.has (fun i => pr i*j i) (p.t-p.c) ∧
    ∃ keep, NullComplement μ keep ∧ ∀ i, keep i → pr i ≤ p.q ∧ (pr i < p.q → h i+j i=1)

/-- Integrating the filled fresh columns forces `K=0`; this is not a
zero-deficit input. A pair-specific full-measure set suffices. -/
theorem filledAnchorsZero {p : Point R} (f : FilledAnchors p) : p.K=0 := by
  obtain ⟨X,μ,pr,h,j,one,price,dh,dj,ph,pj,keep,full,cover⟩ := f
  have spent := full (μ.minus (μ.times p.q (μ.plus dh dj)) (μ.plus ph pj))
  have budget := full (μ.minus (μ.times p.q one) price)
  have eqn (i : X) : masked keep (fun i => p.q*(h i+j i)-(pr i*h i+pr i*j i)) i =
      masked keep (fun i => p.q*1-pr i) i := by
    unfold masked; split
    · rename_i ki
      dsimp only
      obtain ⟨cap,fill⟩ := cover i ki
      by_cases sub : pr i < p.q
      · have row := fill sub
        have a := congrArg (pr i * ·) row; rw [row]; grind only
      · rw [show pr i=p.q by grind only]; grind only
    · rfl
  have l := μ.mono spent budget (fun i => Std.le_of_eq (eqn i))
  have r := μ.mono budget spent (fun i => Std.le_of_eq (eqn i).symm)
  dsimp only [Point.K,Point.A,Point.D,Point.t,Point.c,Point.beta] at l r ⊢
  grind only

/-- If the deficit is positive, an actual occupied near-probe misses a
strictly sub-`q` exterior column. Thus the original probe cannot simply
be called filled. This holds at every requested accuracy. -/
theorem markedGapWitness (d : MarkedData x) (positive : 0 < (U).K) (η : R) (ηp : 0 < η) :
    ∃ h j : Typical x, 0 < kernel x h j ∧ x.degree h.val=(S).D ∧ x.degree j.val=(S).t ∧
      ∃ i : Typical x, bottom x i=false ∧ (observed x d.h d.J).price i < (S).q ∧
        kernel x h i+kernel x j i < 1 := by
  obtain ⟨h,j,u,v,pay,n,φ,pq,pn,g,occ,dh,dj,_,_,_,_,pj,keep,full,off,_⟩ := d.near η ηp
  refine ⟨h,j,occ,dh,dj,?_⟩
  apply Classical.byContradiction; intro none
  have jr := d.rows j
  change (starTests x d.positive).has (kernel x j) ((observed x d.h d.J).deg j) at jr
  rw [dj] at jr
  apply (show (U).K ≠ 0 by grind only)
  apply filledAnchorsZero
  refine ⟨Typical x,starTests x d.positive,(observed x d.h d.J).price,kernel x h,kernel x j,
    g.one,g.price,g.top,jr,g.paidTop,pj,keep,full,?_⟩
  intro i ki
  refine ⟨(g.vertex.price i).2,?_⟩
  intro sub
  have outer : bottom x i=false := by
    cases e : bottom x i
    · rfl
    · have eqn := d.saturated i e
      change (observed x d.h d.J).price i < (S).q at sub
      exact False.elim (by grind only)
  have no : ¬ kernel x h i+kernel x j i < 1 := fun gap => none ⟨i,outer,sub,gap⟩
  exact Std.le_antisymm (off i ki outer) (Std.not_lt.mp no)

/-- Payments in the fresh window: mixed triangles have one `q` slot;
on every other triangle at least one slot is cheap. `E` is the measured
sum of the slot excesses, not a bound for that sum. -/
def FreshPrices (p : Point R) : Prop :=
  ∃ (X I : Type) (ν : TestIntegral I R) (mark : I → Mark X) (pr : X → R),
    ν.has (fun _ => 1) p.s ∧ ν.has (fun i => (mark i).kind.b) p.b ∧
    ν.has (fun i => (mark i).total (fun k => excess p.A (pr k))) p.E ∧
    (∀ k, pr k ≤ p.q) ∧
    ∃ keep, NullComplement ν keep ∧ ∀ i, keep i →
      let z := mark i
      (pr z.i+pr z.j ≤ 1 ∧ pr z.i+pr z.l ≤ 1 ∧ pr z.j+pr z.l ≤ 1) ∧
      (z.kind=.mixed → pr z.l=p.q) ∧
      (z.kind≠.mixed → pr z.i ≤ p.A ∨ pr z.j ≤ p.A ∨ pr z.l ≤ p.A)

/-- The old marked window already supplies the excess integral and mixed
and top-only prices. If every remaining marked triangle has a cheap slot
almost everywhere, no new price is needed for the clipping field. -/
theorem markedPrices (d : MarkedData x) (pr : PriceTests d)
    (cheap : TopCheap S (observed x d.h d.J) d.marks true)
    (neither : ∃ keep, NullComplement d.ν keep ∧ ∀ i, keep i →
      (d.marks i).kind≠.mixed → (d.marks i).kind≠.wing →
      (observed x d.h d.J).price (d.marks i).i ≤ (S).A ∨
      (observed x d.h d.J).price (d.marks i).j ≤ (S).A ∨
      (observed x d.h d.J).price (d.marks i).l ≤ (S).A) : FreshPrices U := by
  let o := observed x d.h d.J
  let μ := starTests x d.positive
  have mass := d.ν.plus (d.ν.plus d.graph.mixed d.graph.wing) d.graph.neither
  have total : d.ν.has (fun _ => 1) (S).s := by
    have eqn (i) : ((d.marks i).kind.b+(d.marks i).kind.Q+(d.marks i).kind.w : R)=1 := by
      cases (d.marks i).kind <;> dsimp [Kind.b,Kind.Q,Kind.w] <;> grind only
    have count : (S).b+(S).Q+(S).w=(S).s := by dsimp [State.Q]; grind only
    exact (funext eqn) ▸ count ▸ mass
  have sg := d.graph.vertex.interior.signs
  have old := μ.minus (μ.plus (μ.minus (μ.times (S).A d.graph.bottom) d.graph.paidBottom)
    d.graph.price) (μ.times (S).A d.graph.one)
  have point (i) : (S).A*o.bottom i-o.price i*o.bottom i+o.price i-(S).A*1 =
      o.price i*o.G S i := by
    have h := (priceIdentities sg.1 (show (S).A+(S).q=1 by dsimp [State.A]; grind only)
      (show (S).A ≤ (S).q by have := d.graph.vertex.interior.half; dsimp [State.A]; grind only)
      (d.graph.vertex.price i).1 (d.graph.vertex.price i).2).2.2.2.2
    change o.price i*o.G S i=pos (o.price i-(S).A) at h
    rw [h]; unfold pos
    by_cases c : o.price i < (S).A
    · rw [(d.graph.filling i).1 c]; split <;> grind only
    by_cases e : (S).A < o.price i
    · rw [(d.graph.filling i).2 e]; split <;> grind only
    rw [show o.price i=(S).A by grind only]; split <;> grind only
  have cnt : (S).A*(S).m-((S).m-(S).c)+3*(S).s-(S).A*1=(U).E := by
    change (S).A*(S).m-((S).m-(S).c)+3*(S).s-(S).A*1=(S).Eall
    dsimp [State.A,State.Eall,State.Γ]; grind only
  have measured : μ.has (fun i => o.price i*o.G S i) (U).E := (funext point) ▸ cnt ▸ old
  obtain ⟨keep,full,slots⟩ := neither
  refine ⟨Typical x,d.I,d.ν,d.marks,o.price,total,d.graph.mixed,
    d.graph.excessMarginal _ measured,fun k => (d.graph.vertex.price k).2,keep,full,?_⟩
  intro i ki
  refine ⟨pr.pairs i,fun mix => ?_,fun nm => ?_⟩
  · have supp := (d.graph.marks i).support; rw [mix] at supp; exact supp.2.2
  · by_cases wing : (d.marks i).kind=.wing
    · exact .inl (cheap i (.inr ⟨rfl,wing⟩))
    · exact slots i ki nm wing

private theorem pairExcess {p : Point R} (ap : 0 < p.A) (half : 1/2 ≤ p.q)
    {a b : R} (ac : a ≤ p.q) (bc : b ≤ p.q) (sum : a+b ≤ 1) :
    excess p.A a+excess p.A b ≤ 2*p.T := by
  classical
  let clip (v : R) := if v ≤ p.A then p.A else v
  have pos (v : R) : 0 < clip v := by unfold clip; split <;> grind only
  have formula (v : R) : excess p.A v = 1-p.A/clip v := by
    have id : p.A/p.A=1 := by rw [Field.div_eq_mul_inv,Field.mul_inv_cancel (by grind only : p.A ≠ 0)]
    unfold excess clip; split <;> grind only
  have cap : clip a+clip b ≤ 1 := by
    by_cases ca : a ≤ p.A <;> by_cases cb : b ≤ p.A <;>
      simp only [clip,ca,cb,ite_true,ite_false] <;> dsimp only [Point.A] at * <;> grind only
  have aa := pos a; have bb := pos b
  have square := sq (clip a-clip b)
  have c := OrderedRing.mul_le_mul_of_nonneg_right cap (show 0 ≤ clip a+clip b by grind only)
  have al := congrArg (· * clip b)
    (Field.div_mul_cancel (x:=p.A) (show clip a ≠ 0 by grind only))
  have bl := congrArg (· * clip a)
    (Field.div_mul_cancel (x:=p.A) (show clip b ≠ 0 by grind only))
  have bound := OrderedRing.mul_le_mul_of_nonneg_left
    (show 4*(clip a*clip b) ≤ clip a+clip b by grind only) (Std.le_of_lt ap)
  rw [formula,formula]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos aa bb)).mp
  dsimp only [Point.T,Point.A] at al bl bound ⊢
  grind only

/-- A single fresh cheap slot gives the clipped ceiling without a
minimizer, Jensen witness or per-triangle numerical bill. -/
theorem freshPricesClip {p : Point R} (ap : 0 < p.A) (qp : 0 < p.q)
    (half : 1/2 ≤ p.q) (f : FreshPrices p) : p.E*p.q ≤ p.s*p.T+(p.s-p.b)*p.T*p.T := by
  obtain ⟨X,I,ν,mark,pr,mass,mixed,ex,cap,keep,full,source⟩ := f
  have one := Field.div_mul_cancel (x:=p.T) (show p.q ≠ 0 by grind only)
  have base := priceAtBottom ap (show p.A+p.q=1 by dsimp [Point.A]; grind only)
    (show p.A ≤ p.q by dsimp [Point.A]; grind only)
  have point (i : I) (ki : keep i) : (mark i).total (fun k => excess p.A (pr k)) ≤
      (p.T/p.q)*(mark i).kind.b+2*p.T*(1-(mark i).kind.b) := by
    obtain ⟨⟨ij,il,jl⟩,bot,cheap⟩ := source i ki
    by_cases mix : (mark i).kind=.mixed
    · have h := bot mix
      have ci : pr (mark i).i ≤ p.A := by dsimp [Point.A]; grind only
      have cj : pr (mark i).j ≤ p.A := by dsimp [Point.A]; grind only
      dsimp only [Mark.total]; rw [h,base]
      simp only [excess,ci,cj,ite_true,mix,Kind.b,Point.T]; grind only
    · have k : ((mark i).kind.b : R)=0 := by cases e : (mark i).kind <;> simp only [e,Kind.b] at * <;> grind only
      rw [k]; dsimp only [Mark.total]
      rcases cheap mix with iCheap|jCheap|lCheap
      · have := pairExcess ap half (cap _) (cap _) jl
        rw [show excess p.A (pr (mark i).i)=0 by simp only [excess,iCheap,ite_true]]; grind only
      · have := pairExcess ap half (cap _) (cap _) il
        rw [show excess p.A (pr (mark i).j)=0 by simp only [excess,jCheap,ite_true]]; grind only
      · have := pairExcess ap half (cap _) (cap _) ij
        rw [show excess p.A (pr (mark i).l)=0 by simp only [excess,lCheap,ite_true]]; grind only
  have pay := ν.mono (full ex)
    (full (ν.plus (ν.times (p.T/p.q) mixed) (ν.times (2*p.T) (ν.minus mass mixed))))
    (fun i => by unfold masked; split <;> first | exact point i ‹keep i› | exact Std.le_refl _)
  have bill := OrderedRing.mul_le_mul_of_nonneg_right pay (Std.le_of_lt qp)
  have id := congrArg (· * p.b) one
  dsimp only [Point.T] at bill id ⊢; grind only

/-- The two fresh witnesses need only agree on the listed physical
totals. No pointwise equality of the original and new prices is assumed. -/
def FreshCutInput (p : Point R) : Prop :=
  FilledAnchors p ∧ (p.c < p.q*p.t → FreshPrices p) ∧
  (p.c < p.q*p.t → 0 < p.cheap → p.q*p.g < p.b → ShoreWidths p)

theorem freshCut (p : Point R) (ap : 0 < p.A) (qp : 0 < p.q) (half : 1/2 ≤ p.q)
    (src : FreshCutInput p) : CompletedCut p := by
  obtain ⟨k,clipped,shores⟩ := src
  refine ⟨filledAnchorsZero k,fun price => freshPricesClip ap qp half (clipped price),?_⟩
  · intro price cheap size
    rcases shores price cheap size with ⟨id,l,h,l',h'⟩ | ⟨id,l,h,l',h'⟩
    · have a := unshifted ap l h
      have b := Leaf4UpperCutoff.clearShoreWidth ap qp l' h'
      exact .inl ⟨id,a.1,a.2,b.1,b.2⟩
    · have a := Leaf4UpperCutoff.clearShoreWidth ap qp l h
      have b := unshifted ap l' h'
      exact .inr ⟨id,a.1,a.2,b.1,b.2⟩

/-- Bounds for the two source anchor masses and the genuine fresh selection
after the three strict comparisons. This interface does not construct an
anchor set or claim the old integrals determine a new separator. -/
def AnchorInput (p : Point R) (z : R) : Prop :=
  ∃ H J, p.T*p.alpha ≤ p.A*H ∧ (p.T/p.A)*(p.s+p.b-z) ≤ J ∧
    (2*p.K < H → p.Zt+3*p.K+p.V/p.M < J →
      p.Zt+3*p.K+2*p.V/p.M-p.A*p.M < J → FreshCutInput p)

/-- These two guards are not paid LP rows. A `TopCheap ... true` supplied
by 3132's cheap regime needs no new price law. Anchor selection is needed
only in strict high middle, with `Q<α` and `2AK<Tα`. -/
def Geometry (d : MarkedData x) : Prop :=
  (U).beta < 3*(U).t → (U).Q < (U).alpha →
    (PriceTests d ∧ TopCheap S (observed x d.h d.J) d.marks true) ∧
    (2*(U).A*(U).K < (U).T*(U).alpha →
      ∀ z, Miss U z → (∀ v, Miss U v → v ≤ z) → AnchorInput U z)

theorem markedLaws (d : MarkedData x) (s : Selected x) (l : Leaf4 x)
    (geometry : Geometry d) : Laws U := by
  have b := markedBase d s l
  refine ⟨b,?_⟩
  intro ord
  obtain ⟨op,ex,top,price,bq,bw,zero⟩ := markedHighPayments d s l ord
  refine ⟨op,ex,top,price,bq,bw,fun c => markedMissedPair d (geometry ord c).1.1
    (geometry ord c).1.2,?_⟩
  intro cheap force
  obtain ⟨z,miss,big⟩ := greatestMiss zero
  obtain ⟨H,J,top,both,cut⟩ := (geometry ord cheap).2 force z miss big
  have signs := d.graph.vertex.interior.signs
  refine ⟨z,miss,fun c₁ c₂ => Leaf4UpperCutoff.anchorCut signs.1 signs.2.2.2.2.2 top both
    (fun h₁ h₂ h₃ => freshCut _ signs.1 signs.2.1 b.price.1 (cut h₁ h₂ h₃)) force c₁ c₂⟩

/-- In these cases item 4 needs no added geometry. Equality in the middle
order is on the low side; equality `Q=α` does not force an anchor cut. -/
theorem markedLawsWithoutCut (d : MarkedData x) (s : Selected x) (l : Leaf4 x)
    (ordinary : 3*(U).t ≤ (U).beta ∨ (U).alpha ≤ (U).Q) : Laws U := by
  apply markedLaws d s l
  intro hi cheap
  rcases ordinary with h|h
  · exact False.elim ((Std.not_lt_of_ge h) hi)
  · exact False.elim ((Std.not_lt_of_ge h) cheap)

theorem markedLargeSlot (d : MarkedData x) (s : Selected x) (t : Leaf4Top x y₀)
    (root : Leaf4UpperCutoff.ButterflyWindow y₀) (geometry : Geometry d) :
    ¬ 495/10000 ≤ x.w :=
  sourceUpperCutoff_discharges_large root t (markedLaws d s t.2.1 geometry)

theorem markedLargeWithoutCut (d : MarkedData x) (s : Selected x) (t : Leaf4Top x y₀)
    (root : Leaf4UpperCutoff.ButterflyWindow y₀)
    (ordinary : 3*(U).t ≤ (U).beta ∨ (U).alpha ≤ (U).Q) : ¬ 495/10000 ≤ x.w :=
  sourceUpperCutoff_discharges_large root t (markedLawsWithoutCut d s t.2.1 ordinary)

theorem markedBand8Consumers (d : MarkedData x) (t : Leaf4Top x y₀)
    (nc : (S).α+(S).b ≤ (S).Q) :
    Narrowing1033.Band8.Raw ⟨(S).d,(S).s,(S).q,(S).g,(S).x,(S).b,(S).w⟩ ∧
    Leaf4Cert.SourceFeasible Leaf4Cert.Band8.scale Leaf4Cert.Band8.highNoncheap.source (highGrid S) :=
  ⟨rawBills_to_narrowingBand8 (markedRaw d t nc),rawBills_to_farkasBand8_rows (markedRaw d t nc)⟩

/-- The real narrowing verifier runs on its original seven coordinates.
All seven root bounds are discharged; no lifted box or feasible LP state
is requested, and the lower endpoint `.040` is included. -/
theorem markedBand8NarrowingExcludes (d : MarkedData x) (t : Leaf4Top x y₀)
    (root : Leaf4UpperCutoff.ButterflyWindow y₀) (mem : InBand .b8 x.s x.w)
    (nc : (S).α+(S).b ≤ (S).Q) : False := by
  have ds := selectedScoreMassBox t.1 t.2.1 t.2.2 (Std.le_of_lt (root_cutoff_chain root).2.2.2.2.1)
  have ⟨K,e⟩ := markedAnchor d
  obtain ⟨q,g,z,b,_⟩ := rootBoxes d.graph d.marginal (by have := ds.1.1; grind only)
    ds.1.2 ds.2.1 t.2.1.size.2 K e
  have ⟨dd,ss,qq,ww⟩ := band8_full_physical_adapter ds.1 ds.2 q
    (show 40/1000 ≤ (S).w ∧ (S).w ≤ 99/2000 by
      obtain ⟨l,h,_⟩ := mem; dsimp [window] at l h; exact ⟨l,by change x.w ≤ 99/2000; grind only⟩)
  apply rawBills_refutes_narrowingBand8_original (markedRaw d t nc)
  refine ⟨dd,ss,qq,?_,?_,?_,ww⟩
  · change Narrowing1033.Within (100000000*(S).g) (161000,18500100)
    unfold Narrowing1033.Within; constructor <;> grind only
  · change Narrowing1033.Within (100000000*(S).x) (80500,9250100)
    unfold Narrowing1033.Within; constructor <;> grind only
  · change Narrowing1033.Within (100000000*(S).b) (161000,16666670)
    unfold Narrowing1033.Within; constructor <;> grind only

/-- Concrete master `middle` slot. Noncheap reduces to `w<.027`, low
middle order to `w<.034`, and only the strict high order uses cut data
above `.0495`. No `TopScore` hypothesis is used here. -/
theorem middleOfShort (root : Leaf4UpperCutoff.ButterflyWindow y₀)
    (input : MasterContext x y₀ → Leaf4 x → Closed (182/125) x.β (14606/10000) →
      ∃ d : MarkedData x, Selected x ∧ (495/10000 ≤ x.w → Geometry d))
    (short : MasterContext x y₀ → Leaf4 x → Closed (182/125) x.β (14606/10000) →
      (x.w < 27/1000 ∨ ((S).Q < (S).α+(S).b ∧
        (x.w < 34/1000 ∨ ((S).β < 3*(S).t ∧ x.w < 495/10000)))) → False) :
    Refute4 x y₀ (Closed (182/125) x.β (14606/10000)) := by
  intro c l box
  obtain ⟨d,s,g⟩ := input c l box
  by_cases nc : (S).α+(S).b ≤ (S).Q
  · exact short c l box (.inl (markedNoncheapCutoff d (Std.le_of_lt l.size.1)
      (by have := box.2; grind only) nc))
  by_cases low : 3*(S).t ≤ (S).β
  · exact short c l box (.inr ⟨Std.not_le.mp nc,.inl (markedLowOrderCutoff d s l box.1
      (by have := box.2; grind only) low)⟩)
  by_cases hw : x.w < 495/10000
  · exact short c l box (.inr ⟨Std.not_le.mp nc,.inr ⟨Std.not_le.mp low,hw⟩⟩)
  have eqβ : (U).beta = x.β := (selectedCoordinates s l).1
  have cut := Leaf4UpperCutoff.sourceUpperCutoff root (eqβ ▸ box.1)
    (eqβ ▸ Std.le_of_lt c.below) (markedLaws d s l (g (Std.not_lt.mp hw)))
  change x.w < 99/2000 at cut
  grind only

/-- All three band slots exclude the noncheap threshold. For the entire
closed Bands 7 and 8 only the strict high middle order remains. -/
theorem markedUpperTail {C : Type} (data : C → Profile R)
    (root : Leaf4UpperCutoff.ButterflyWindow y₀)
    (input : ∀ a, Leaf4Top (data a) y₀ → MarkedData (data a))
    (selected : ∀ a, Leaf4Top (data a) y₀ → Selected (data a))
    (cut : ∀ a (t : Leaf4Top (data a) y₀), 495/10000 ≤ (data a).w → Geometry (input a t))
    (rest : ∀ a, Leaf4Top (data a) y₀ → ∀ i : Band, (i=.b6 ∨ i=.b7 ∨ i=.b8) →
      InBand i (data a).s (data a).w →
      (state (data a)).Q < (state (data a)).α+(state (data a)).b →
      (i=.b6 ∨ (state (data a)).β < 3*(state (data a)).t) → False) :
    UpperStripTailEmpty data y₀ := by
  have band (a) (t : Leaf4Top (data a) y₀) (i : Band) (which : i=.b6 ∨ i=.b7 ∨ i=.b8)
      (mem : InBand i (data a).s (data a).w) : False := by
    by_cases h : (state (data a)).α+(state (data a)).b ≤ (state (data a)).Q
    · have small := markedNoncheapBelowBand6 (input a t) t h
      have lo := mem.1
      rcases which with rfl|rfl|rfl <;> dsimp [window] at lo <;> grind only
    · apply rest a t i which mem (Std.not_le.mp h)
      by_cases low : 3*(state (data a)).t ≤ (state (data a)).β
      · have small := markedLowOrderCutoff (input a t) (selected a t) t.2.1
          (by have := t.2.2.1; grind only) (by have := t.2.2.2; grind only) low
        have lo := mem.1
        rcases which with rfl|rfl|rfl
        · exact .inl rfl
        · dsimp [window] at lo; grind only
        · dsimp [window] at lo; grind only
      · exact .inr (Std.not_le.mp low)
  exact upperStripTailEmpty_of_bands678_and_laws data root
    (fun a t => band a t .b6 (.inl rfl)) (fun a t => band a t .b7 (.inr (.inl rfl)))
    (fun a t => band a t .b8 (.inr (.inr rfl)))
    (fun a t hw => markedLaws (input a t) (selected a t) t.2.1 (cut a t hw))

/-- End-to-end adapter. The selector supplies `Selected` itself. The caller
supplies the eight unrelated non-strip fields by completing the newly
produced middle slot, not by asserting that slot a second time. -/
theorem markedToMaster (root : RootWitness R) (V : VariationalSelector R root.y₀)
    (input : ∀ a, MasterContext (V.data a) root.y₀ → Leaf4 (V.data a) → MarkedData (V.data a))
    (geometry : ∀ a (c : MasterContext (V.data a) root.y₀) (l : Leaf4 (V.data a)),
      182/125 ≤ (V.data a).β → 495/10000 ≤ (V.data a).w → Geometry (input a c l))
    (bands : ∀ a, Leaf4Top (V.data a) root.y₀ → ∀ i : Band, (i=.b6 ∨ i=.b7 ∨ i=.b8) →
      InBand i (V.data a).s (V.data a).w →
      (state (V.data a)).Q < (state (V.data a)).α+(state (V.data a)).b →
      (i=.b6 ∨ (state (V.data a)).β < 3*(state (V.data a)).t) → False)
    (short : ∀ a, MasterContext (V.data a) root.y₀ → Leaf4 (V.data a) →
      Closed (182/125) (V.data a).β (14606/10000) →
      ((V.data a).w < 27/1000 ∨ ((state (V.data a)).Q < (state (V.data a)).α+(state (V.data a)).b ∧
        ((V.data a).w < 34/1000 ∨ ((state (V.data a)).β < 3*(state (V.data a)).t ∧
          (V.data a).w < 495/10000)))) → False)
    (other : (∀ a, Refute4 (V.data a) root.y₀ (Closed (182/125) (V.data a).β (14606/10000))) →
      NonStripLeafRefutations V.data root.y₀)
    (lower : Bands0To5Empty V.data root.y₀) : Erdos1033Main := by
  have middle (a) := middleOfShort (x:=V.data a) root.inWindow
    (fun c l b => ⟨input a c l,V.selected a c.toActive,geometry a c l b.1⟩) (short a)
  have tail := markedUpperTail V.data root.inWindow (fun a t => input a t.1 t.2.1)
    (fun a t => V.selected a t.1.toActive)
    (fun a t => geometry a t.1 t.2.1 (by have := t.2.2.1; grind only)) bands
  exact bands0To5Empty_to_erdos1033Main root V (other middle) tail lower

private def seam : State Rat :=
  ⟨363/10000,121769/1000000,694776/1000000,30318/1000000,15366/1000000,62135/1000000,99/2000⟩

private def mid : State Rat :=
  ⟨4/100,120621/1000000,681018/1000000,30261/1000000,15132/1000000,70550/1000000,5/100⟩

private theorem demandAntitone {p : Point R} {z v : R} (h : z ≤ v) (t : 0 ≤ p.T*p.M) :
    p.demand v ≤ p.demand z := by
  have := OrderedRing.mul_le_mul_of_nonneg_right h t
  dsimp only [Point.demand]; grind only

private theorem seamForces (z : Rat) (m : Miss (rawStateToUpperPoint seam) z) :
    let u := rawStateToUpperPoint seam
    u.cut₁ < u.demand z ∧ u.cut₂ < u.demand z := by
  let u := rawStateToUpperPoint seam
  have l : u.cut₁ < u.demand (u.C-u.b-u.e) := by decide +kernel
  have r : u.cut₂ < u.demand (u.C-u.b-u.e) := by decide +kernel
  have le := demandAntitone (p:=u) m.exterior (by decide +kernel)
  exact ⟨Std.lt_of_lt_of_le l le,Std.lt_of_lt_of_le r le⟩

/-- The *outputs* of 3132, including both band rows and the stronger
cheap floors, do not imply the large-mass laws. This is a scalar
counterexample at the shared closed endpoint, not a marked graphon. -/
theorem universalRowsDoNotSupplyCut :
    ∃ p : State Rat, TopScore p.β ∧ p.β < 1463877226961/1000000000000 ∧ p.Interior ∧
      InBand .b8 p.s p.w ∧ p.w=99/2000 ∧ 0 < (rawStateToUpperPoint p).K ∧
      (∃ h j pq lo, UniversalRows p true h j pq lo) ∧
      (let u := rawStateToUpperPoint p
       Base u ∧ Miss u 0 ∧ u.beta < 3*u.t ∧ u.Q < u.alpha ∧ 2*u.A*u.K < u.T*u.alpha ∧
         u.alpha ≤ u.A*(1-u.D-4*u.w) ∧
         (∀ z, Miss u z → u.cut₁ < u.demand z ∧ u.cut₂ < u.demand z)) ∧
      ¬ Laws (rawStateToUpperPoint p) := by
  refine ⟨seam,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel,?_,?_,?_⟩
  · refine ⟨999587/1000000,352723/1000000,413/1000000,7667/1000000,?_⟩
    have hi : seam.β < 3*seam.t := by decide +kernel
    simp only [UniversalRows,charged,high,hi,decide_true,ite_true,topPaidFloor,topOrdFloor]
    repeat' apply And.intro
    all_goals decide +kernel
  · refine ⟨?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,seamForces⟩
    · constructor <;> (repeat' apply And.intro) <;> decide +kernel
    · constructor <;> decide +kernel
  · intro l
    obtain ⟨z,miss,cut⟩ := (l.high (by decide +kernel)).asymmetric (by decide +kernel) (by decide +kernel)
    have ⟨a,b⟩ := seamForces z miss
    exact (by decide +kernel : (rawStateToUpperPoint seam).K ≠ 0) (cut a b).zero

/-- Even the stronger cheap rows alone allow a large `w` strictly inside
the master's middle score interval. No graphon realization is asserted. -/
theorem universalRowsDoNotRefuteMiddle :
    ∃ p : State Rat, 182/125 < p.β ∧ p.β < 14606/10000 ∧ p.Interior ∧
      99/2000 < p.w ∧ (∃ h j pq lo, UniversalRows p true h j pq lo) ∧
      ¬ Laws (rawStateToUpperPoint p) := by
  refine ⟨mid,by decide +kernel,by decide +kernel,
    ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    by decide +kernel,?_,?_⟩
  · refine ⟨999997/1000000,292202/1000000,3/1000000,12782/1000000,?_⟩
    have hi : mid.β < 3*mid.t := by decide +kernel
    simp only [UniversalRows,charged,high,hi,decide_true,ite_true,topPaidFloor,topOrdFloor]
    repeat' apply And.intro
    all_goals decide +kernel
  · intro l
    exact (by decide +kernel : ¬ (rawStateToUpperPoint mid).w < 99/2000)
      (Leaf4UpperCutoff.upperCutoff (by decide +kernel) (by decide +kernel) l)

/-- Points strictly inside both residual regions. The low-order top-score
Band 6 and the short middle score strip cannot be closed from the universal
rows alone, even at the stronger choice of the cheap floors. -/
theorem residualRowsInhabited :
    (∃ p : State Rat, TopScore p.β ∧ p.β < 1463877226961/1000000000000 ∧
      3*p.t < p.β ∧ InBand .b6 p.s p.w ∧ p.Q < p.α+p.b ∧
      ∃ h j pq lo, UniversalRows p true h j pq lo) ∧
    (∃ p : State Rat, 182/125 < p.β ∧ p.β < 14606/10000 ∧ p.β < 3*p.t ∧
      34/1000 < p.w ∧ p.w < 495/10000 ∧ p.Q < p.α+p.b ∧
      ∃ h j pq lo, UniversalRows p true h j pq lo) := by
  constructor
  · let p : State Rat :=
      ⟨363/10000,132908/1000000,686351/1000000,31050/1000000,43180/1000000,101661/1000000,28/1000⟩
    refine ⟨p,⟨by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide +kernel,
      ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,
      999910/1000000,818254/1000000,90/1000000,5424/1000000,?_⟩
    have order : ¬ p.β < 3*p.t := by decide +kernel
    simp only [UniversalRows,charged,high,order,decide_false,Bool.false_eq_true,ite_false,
      topPaidFloor,topOrdFloor,ite_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · let p : State Rat :=
      ⟨4/100,115055/1000000,673087/1000000,28207/1000000,14112/1000000,66647/1000000,48/1000⟩
    refine ⟨p,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,999983/1000000,285394/1000000,17/1000000,12782/1000000,?_⟩
    have order : p.β < 3*p.t := by decide +kernel
    simp only [UniversalRows,charged,high,order,decide_true,ite_true,topPaidFloor,topOrdFloor]
    repeat' apply And.intro
    all_goals decide +kernel


end Erdos1033.UpperCutoffAndLowerStripBridge
