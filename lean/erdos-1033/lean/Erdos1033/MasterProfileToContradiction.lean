import NonStripLeafRefutationsPart3
import NonStripWingCoverAndDispatch
import UpperCutoffAndLowerStripBridge
import AllNineBandsUnifiedStripRefutation
import Erdos1033.SharpnessConstruction
import Erdos1033.RealRootWitness

/-! The selected-profile back half. The short *middle-score* problem is not a
top-score native root. The hypotheses keep it separate from the nine-band bridge. -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace Erdos1033.MasterProfileToContradiction

open Lean.Grind MasterGlue NonStrip NonStripPart2 NonStripPart3
open NonStripWingCoverAndDispatch
open EndToEndBridgeV3 (realY0)
open EndToEndBridgeV2 (Leaf4Top)
open AllNineBandsUnifiedStripRefutation
open UpperCutoffAndLowerStripBridge (MarkedData Geometry)
open Leaf4RawBills (State)

local notation "R" => Real1033
local notation "P" => Profile Real1033

inductive Region where
  | tiny | band (i : BandIdx) | cutoff
  deriving DecidableEq

/-- The horizontal ceiling belongs to cutoff; the sloping floor belongs to Band 0. -/
noncomputable def region {F : Type} [Field F] [LE F] [LT F] (s w : F) : Region := by
  classical
  exact if 495/10000 ≤ w then .cutoff else
    if w < (3/500)*s then .tiny else .band (dispatchBand s w)

theorem region_spec {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] {s w : F}
    (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000) :
    match region s w with
    | .tiny => w < (3/500)*s
    | .cutoff => 495/10000 ≤ w
    | .band b => (3/500)*s ≤ w ∧ w < 495/10000 ∧ b = dispatchBand s w ∧ InBand b s w := by
  by_cases large : 495/10000 ≤ w
  · simpa only [region,ite_eq_left large] using large
  by_cases tiny : w < (3/500)*s
  · simpa only [region,ite_eq_right large,ite_eq_left tiny] using tiny
  simp only [region,ite_eq_right large,ite_eq_right tiny]
  exact ⟨Std.not_lt.mp tiny,Std.not_le.mp large,trivial,
    dispatch_mem sl su (Std.not_lt.mp tiny) (Std.le_of_lt (Std.not_le.mp large))⟩

/-- Physical, not grid-scaled. Only columns from 7 onwards are free witnesses. -/
def valuation (x : P) (aux : Nat → R) : Nat → R
  | 0 => (MarkedToLP.state x).d
  | 1 => x.s
  | 2 => x.star.q
  | 3 => (MarkedToLP.state x).g
  | 4 => (MarkedToLP.state x).x
  | 5 => x.u
  | 6 => x.w
  | j + 7 => aux j

/-- Only the auxiliary primitive bounds present in the chosen native root. -/
def AuxiliaryBounds (r : AllNineBands.Root) (aux : Nat → R) : Prop :=
  ∀ j i, primitiveInterval r (j+7) = some i →
    Int.cast i.1 ≤ 100000000*aux j ∧ 100000000*aux j ≤ Int.cast i.2

/-- On strict-price top-score profiles, produce one order, one role and one
auxiliary assignment for the dispatched band. No mass, price or physical box,
propagated bounds, product variables, or exclusion is a bridge output. -/
def StripToNativeFeasible (x : P) : Prop :=
  Selected x → Leaf4Top x realY0 → (3/500)*x.s ≤ x.w → x.w < 495/10000 → 1/2 < x.star.q →
    ∃ (h : HalfIdx) (br : BranchIdx) (aux : Nat → R),
      let r := nativeRoot (dispatchBand x.s x.w) h br
      AuxiliaryBounds r aux ∧ NativeRows r (valuation x aux)

private def physicalBox : Fin 6 → Int × Int
  | 0 => (3612270,3940000) | 1 => (2300000,16666670) | 2 => (50000000,94000000)
  | 3 => (161000,18500100) | 4 => (80500,9250100) | 5 => (161000,16666670)

set_option maxHeartbeats 5000000 in
private theorem physical_boxes (r : AllNineBands.Root) :
    ∀ j : Fin 6, primitiveInterval r j.val = some (physicalBox j) := by
  cases r <;> rename_i role <;> cases role <;>
    first | decide +kernel | (rename_i o; cases o <;> decide +kernel)

private theorem physical_inputs {x : P} (d : MarkedData x) (t : Leaf4Top x realY0)
    {r : AllNineBands.Root} {aux : Nat → R} (extra : AuxiliaryBounds r aux) :
    OtherInputs r (valuation x aux) := by
  have ds := MarkedToLP.selectedScoreMassBox t.1 t.2.1 t.2.2 (Std.le_of_lt Real1033.decimal_enclosure.2)
  have ⟨K,e⟩ := UpperCutoffAndLowerStripBridge.markedAnchor d
  obtain ⟨q,g,z,b,_⟩ := MarkedToLP.rootBoxes d.graph d.marginal
    (by have := ds.1.1; grind only) ds.1.2 ds.2.1 t.2.1.size.2 K e
  have scaled (j : Fin 6) : Int.cast (physicalBox j).1 ≤ 100000000*valuation x aux j ∧
      100000000*valuation x aux j ≤ Int.cast (physicalBox j).2 := by
    obtain ⟨⟨dl,du⟩,⟨sl,su⟩⟩ := ds
    obtain ⟨ql,qu⟩ := q
    obtain ⟨gl,gu⟩ := g
    obtain ⟨zl,zu⟩ := z
    obtain ⟨bl,bu⟩ := b
    change 23/1000 ≤ x.s at sl
    change x.s ≤ 1666667/10000000 at su
    change 1/2 ≤ x.star.q at ql
    change x.star.q ≤ 94/100 at qu
    change 161/100000 ≤ x.u at bl
    change x.u ≤ 1666667/10000000 at bu
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => dsimp [physicalBox,valuation]; constructor <;> grind only
  intro j ne i hit
  by_cases small : j < 6
  · let k : Fin 6 := ⟨j,small⟩
    have eq := (Option.some.inj ((physical_boxes r k).symm.trans hit))
    exact eq ▸ scaled k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ j by omega)
    rw [Nat.add_comm] at hit ⊢
    exact extra k i hit

private theorem band_bills {x : P} (d : MarkedData x) : BandBills (MarkedToLP.state x) :=
  bandBillsFromMarks d.graph d.marginal d.unit d.rows d.roles d.saturated d.near d.bottomIntegral

private theorem half_refuted {x : P} (sel : Selected x) (top : Leaf4Top x realY0)
    (d : MarkedData x) (q : x.star.q = 1/2) : False := by
  have b := band_bills d
  have base := UpperCutoffAndLowerStripBridge.markedBase d sel top.2.1
  have alpha : (upperPoint x).alpha = (MarkedToLP.state x).α :=
    (MarkedToLP.state x).identities.2.2.2.symm
  apply refuteLeaf4Half top.1 sel top.2.1 q (fun i hi => (d.graph.vertex.price ⟨i,hi⟩).2)
  refine ⟨base.anchor, b.bottom, base.top, ?_, b.V₀, b.V⟩
  rw [alpha]
  exact b.wingTop

/-- Equality in price uses the analytic half-price theorem on this very profile;
strict price uses the genuinely native rows on this very valuation. -/
theorem wedge_refuted {x : P} (sel : Selected x) (top : Leaf4Top x realY0)
    (d : MarkedData x) (bridge : StripToNativeFeasible x)
    (wl : (3/500)*x.s ≤ x.w) (wu : x.w < 495/10000) : False := by
  rcases EndToEndBridgeV2.qHalf_or_strict d.graph.vertex.interior.half with half | high
  · exact half_refuted sel top d half
  obtain ⟨h,br,aux,bounds,rows⟩ := bridge sel top wl wu high
  let u := valuation x aux
  have sl : 23/1000 ≤ u 1 := Std.le_of_lt top.2.1.floor
  have su : u 1 ≤ 1666667/10000000 := by change x.s ≤ _; have := top.2.1.size.2; grind only
  obtain ⟨band,lo | eq | ⟨_,excluded⟩⟩ := strip_and_qhalf_excluded u sl su wl (Std.le_of_lt wu)
  · exact (Std.not_lt_of_ge (Std.le_of_lt high)) lo.1
  · exact (Std.ne_of_lt high).symm eq.1
  · exact excluded _ band h br ⟨physical_inputs d top bounds, rows⟩

/-- The remaining middle-score region *after* the known lower-strip reductions. -/
def ShortMiddle (x : P) : Prop :=
  let p := MarkedToLP.state x
  x.w < 27/1000 ∨ (p.Q < p.α+p.b ∧ (x.w < 34/1000 ∨ (p.β < 3*p.t ∧ x.w < 495/10000)))

/-- Local inputs, not consequences of `Selected`. No band exclusion or master
refutation is a field. `middleShort` explicitly names the separate 3006 remainder. -/
structure ProfileBridges (x : P) : Prop where
  pre : x.β ≤ 263/182 → PreselectionBills x
  old : MasterContext x realY0 → Endpoint x → x.β ≤ 145269/100000 → SpokePayments x
  fresh : MasterContext x realY0 → Endpoint x → 145269/100000 < x.β →
    ∀ k : x.Cut, x.globalCut k → Saturated x k → ∃ A ℓ h, FreshCutBills x A ℓ h ∧
      (0 < x.c-(1-A)*x.m → MeasuredContacts x k A ℓ)
  anchors : MasterContext x realY0 → NoCutEndpoint x →
    Closed (145269/100000) x.β (1464/1000) → AnchorPayments x
  early : MasterContext x realY0 → Leaf3 x → (0 < x.r ∨ x.t ≤ x.β/3) → SlotField.EarlyRows x
  third : MasterContext x realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t → HighThirdBills x
  topMarks : MasterContext x realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t → 16/25 < x.star.q → AnchorMarks x
  wings : MasterContext x realY0 → Leaf3 x → x.r=0 → x.β/3 < x.t → 16/25 < x.star.q →
    IndependentBridges x → ∃ δ B, let p := MarkedToLP.state x
      0 ≤ δ ∧ WingOther p δ ∧ WingMeasures x δ B ∧ SpreadBills p δ B
  marked : MasterContext x realY0 → Leaf4 x → ∃ d : MarkedData x,
    182/125 ≤ x.β → 495/10000 ≤ x.w → Geometry d
  tinyWings : MasterContext x realY0 → Leaf4 x → 182/125 < x.β →
    x.β ≤ Numeric.tinyScoreCeiling → x.w < (3/500)*x.s → WingPayments (MarkedToLP.state x)
  tinyHigh : MasterContext x realY0 → Leaf4 x → Numeric.tinyScoreCeiling < x.β →
    x.w < (3/500)*x.s → Tiny3011Bridge x
  middleShort : MasterContext x realY0 → Leaf4 x → 182/125 < x.β → x.β < 14606/10000 →
    (3/500)*x.s ≤ x.w → ShortMiddle x → False

private theorem leaf3_refuted {x : P} (sel : Selected x) (a : ProfileBridges x)
    (c : MasterContext x realY0) (l : Leaf3 x) : False := by
  apply refuteLeaf3 sel l (a.early c l)
  intro zero high
  have third := a.third c l zero high
  by_cases cheap : x.star.q ≤ 16/25
  · exact cheapHighThird sel l high cheap third
  have q := Std.not_le.mp cheap
  have range := highPriceAnchorRange sel l (Std.le_of_lt q) third
  have ind := bridgesIndependent sel third range (a.topMarks c l zero high q)
  obtain ⟨δ,B,dn,other,measures,bills⟩ := a.wings c l zero high q ind
  have qb := other.1.2
  have raw := third.2.1
  have ub := spreadFromMeasures dn
    (by change 0 ≤ 1-x.star.q; change x.star.q ≤ 7/8 at qb; grind only)
    (by dsimp only [unseen]; grind only) (by change 0 < 2*x.star.q-1; grind only) measures
  exact wingBoxEmpty_real1033 _ δ other (spreadAtBudget
    (by change 0 < x.star.q; grind only) (by change 0 ≤ 2*x.star.q-1; grind only) ub bills)

private theorem enclosure : realY0 < 1463878/1000000 := by
  have := Real1033.decimal_enclosure.2; change Real1033.rootWitness.y₀ < _; grind only

/-- At high score 3011 dispatches to an apex or an uncentered terminal.
The apex comparison is not assumed to hold throughout the tiny region. -/
theorem below_wedge_refuted {x : P} (c : MasterContext x realY0) (l : Leaf4 x)
    (hi : 182/125 < x.β) (tiny : x.w < (3/500)*x.s)
    (lower : x.β ≤ Numeric.tinyScoreCeiling → BandBills (MarkedToLP.state x) ∧ WingPayments (MarkedToLP.state x))
    (upper : Numeric.tinyScoreCeiling < x.β → Tiny3011Bridge x) : False := by
  have window : x.w ≤ (6/1000)*x.s := by grind only
  by_cases low : x.β ≤ Numeric.tinyScoreCeiling
  · exact tinyFromBills l ⟨Std.le_of_lt hi,low⟩ window (lower low).1 (lower low).2
  have high := Std.not_le.mp low
  exact noTinyExit c (tinyFromAlternatives c (tinyDispatch3011 c l high ⟨l.neither.1,window⟩ (upper high)))

private theorem leaf4_refuted {x : P} (sel : Selected x) (a : ProfileBridges x)
    (bridge : StripToNativeFeasible x) (c : MasterContext x realY0) (l : Leaf4 x) : False := by
  obtain ⟨d,geometry⟩ := a.marked c l
  by_cases low : x.β ≤ 182/125
  · exact lowFromBandBills sel l ⟨Std.le_of_lt c.above,low⟩ (band_bills d)
  have hi := Std.not_le.mp low
  have route := region_spec (w := x.w) (Std.le_of_lt l.floor)
    (show x.s ≤ 1666667/10000000 by have := l.size.2; grind only)
  cases hr : region x.s x.w with
  | tiny =>
    rw [hr] at route
    exact below_wedge_refuted c l hi route (fun low => ⟨band_bills d,a.tinyWings c l hi low route⟩)
      (fun high => a.tinyHigh c l high route)
  | cutoff =>
    rw [hr] at route
    have laws := UpperCutoffAndLowerStripBridge.markedLaws d sel l (geometry (Std.le_of_lt hi) route)
    have eqβ := (upperCoordinates sel l).1
    have cut := EndToEndBridgeV3.real1033_sourceUpperCutoff_exact _ (eqβ ▸ Std.le_of_lt hi)
      (eqβ ▸ Std.le_of_lt c.below) laws
    change x.w < 99/2000 at cut
    change 495/10000 ≤ x.w at route
    grind only
  | band b =>
    rw [hr] at route
    obtain ⟨wl,wu,_,_⟩ := route
    by_cases mid : x.β < 14606/10000
    · exact UpperCutoffAndLowerStripBridge.middleOfShort Real1033.rootWitness.inWindow
        (fun _ _ _ => ⟨d,sel,geometry (Std.le_of_lt hi)⟩)
        (fun c' l' _ short => a.middleShort c' l' hi mid wl short)
        c l ⟨Std.le_of_lt hi,Std.le_of_lt mid⟩
    exact wedge_refuted sel ⟨c,l,Std.not_lt.mp mid,Std.lt_trans c.below enclosure⟩ d bridge wl wu

/-- The conditional back half, on one selected profile at the exact root. -/
theorem selected_profile_refuted {x : P} (sel : Selected x) (below : x.β < realY0)
    (a : ProfileBridges x) (bridge : StripToNativeFeasible x) : False := by
  rcases pathA_exhaustion below enclosure (fun _ => sel) with pre | ⟨c,l | l | l | l⟩
  · exact refuteLower (lowerMomentFromBills (a.pre pre)) pre
  · obtain ⟨ep,k,cut,sat⟩ := l
    by_cases low : x.β ≤ 145269/100000
    · exact (Std.not_lt_of_ge low) (endpointScore sel ep (endpointBillsFromSpokes (a.old c ep low)))
    obtain ⟨A,ℓ,h,bills,contacts⟩ := a.fresh c ep (Std.not_le.mp low) k cut sat
    exact noShoreExit (shoreFromContacts ep (contactsFromCut (contacts (freshCutPositive c sel ep bills))))
  · obtain ⟨ep,lo | hi⟩ := l
    · exact refuteLeaf2Low sel ep (endpointBillsFromSpokes (a.old c ep.1 lo)) lo
    · exact noCutFromPayments sel ep.1 hi (a.anchors c ep hi)
  · exact leaf3_refuted sel a c l
  · exact leaf4_refuted sel a bridge c l

private theorem arch (x : R) : ∃ n : Nat, x < (n : R) := by
  obtain ⟨q,h,_⟩ := Real1033.rational_between (show x < x+1 by grind only)
  let n := q.ceil.toNat + 1
  have above : q.ceil < (n : Int) := by dsimp [n]; omega
  exact ⟨n,Std.lt_trans h (Real1033.rat_lt.mpr
    (Std.lt_of_le_of_lt (Rat.le_ceil (x := q)) (Rat.intCast_lt_intCast.mpr above)))⟩

/-- For every positive real error, the *same executable family* works for
every sufficiently large order, with exactly `⌊n²/4⌋+1` edges. -/
theorem explicit_sharpness (ε : R) (pos : 0 < ε) : ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N,
    let G := SharpnessConstruction.explicitGraph n
    G.edgeCount = n^2/4+1 ∧ 4*G.edgeCount > n^2 ∧ (G.maximum : R) ≤ (realY0+ε)*(n : R) := by
  have root : SharpnessConstruction.IsY0 realY0 := by
    have ⟨l,u⟩ := Real1033.decimal_enclosure
    exact ⟨by change _ < Real1033.rootWitness.y₀; grind only,
      by change Real1033.rootWitness.y₀ < _; grind only,Real1033.rootWitness.isRoot⟩
  obtain ⟨N,start,bound⟩ := SharpnessConstruction.sharpness_limsup arch root (Std.le_refl _) ε pos
  refine ⟨N,start,?_⟩
  intro n hn
  have big := Nat.le_trans start hn
  have finite := SharpnessConstruction.sharpness n big root
  have positive : (0 : R) < (n : R) := OrderedRing.pos_natCast_of_pos n (by omega)
  have scaled := OrderedRing.mul_lt_mul_of_pos_right (bound n hn) positive
  rw [Field.div_mul_cancel (Std.ne_of_lt positive).symm] at scaled
  exact ⟨finite.1,finite.2.1,Std.le_of_lt scaled⟩

/-- Sharpness requires no profile bridge. The lower direction is explicitly
restricted to candidates for which the analytic and native inputs are supplied. -/
theorem two_sided_at_realY0 :
    (¬ ∃ x : P, Selected x ∧ x.β < realY0 ∧ ProfileBridges x ∧ StripToNativeFeasible x) ∧
    (∀ ε : R, 0 < ε → ∃ N : Nat, 100 ≤ N ∧ ∀ n ≥ N,
      let G := SharpnessConstruction.explicitGraph n
      G.edgeCount = n^2/4+1 ∧ 4*G.edgeCount > n^2 ∧ (G.maximum : R) ≤ (realY0+ε)*(n : R)) :=
  ⟨fun ⟨_,sel,below,a,b⟩ => selected_profile_refuted sel below a b, explicit_sharpness⟩

/-! Controls below witness the branch hypotheses, not a fully paid subroot
profile. Such a profile would contradict `selected_profile_refuted`. -/

theorem pinned_boundaries :
    region (1/10 : Rat) (1/2000) = .tiny ∧ (¬ ∃ b, InBand b (1/10 : Rat) (1/2000)) ∧
    region (1/10 : Rat) (3/5000) = .band 0 ∧ InBand 0 (1/10 : Rat) (3/5000) ∧
    region (1/10 : Rat) (495/10000) = .cutoff := by
  refine ⟨?_,rectangle_counterexample.2.2.2.2,?_,?_,?_⟩
  · rw [region,ite_eq_right (by decide +kernel),ite_eq_left (by decide +kernel)]
  · rw [region,ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel),
      dispatchBand,ite_eq_left (by decide +kernel)]
  · exact (interval_iff 0 (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel)
  · simp +decide [region]

/-- The two tiny terminals are both needed even strictly below the floor.
These are scalar witnesses with all scalar bills, not graphon realizations. -/
theorem strict_tiny_terminals :
    (∃ p : State Rat, 0 < p.w ∧ p.w < (3/500)*p.s ∧ BandBills p ∧ WingPayments p ∧
      AllTopsFits p ∧ ApexTrigger p ∧ ¬ UncenteredTrigger p) ∧
    (∃ p : State Rat, 0 < p.w ∧ p.w < (3/500)*p.s ∧ BandBills p ∧ WingPayments p ∧
      AllTopsFits p ∧ ¬ ApexTrigger p ∧ UncenteredTrigger p) := by
  constructor
  · exact ⟨apexControlState,by decide +kernel,by decide +kernel,tiny3011_apex_control⟩
  · let p : State Rat := { uncenteredControlState with w := uncenteredControlState.s*(5999/1000000) }
    have high : MarkedToLP.high p = true := by simp only [MarkedToLP.high,decide_eq_true_eq]; decide +kernel
    have bills : BandBills p := by
      constructor
      · constructor <;> decide +kernel
      all_goals first | decide +kernel | (rw [high]; decide +kernel)
    have wings : WingPayments p := ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
    have fits : AllTopsFits p := ⟨by decide +kernel,by decide +kernel⟩
    have noApex : ¬ ApexTrigger p := fun ap =>
      (Std.not_lt_of_ge (by decide +kernel : demand p ≤ R0 p + unseen p)) ap.2.1
    refine ⟨p,by decide +kernel,by decide +kernel,bills,wings,fits,noApex,?_⟩
    rcases Tiny3011.scalarCover (p := p) ⟨by decide +kernel,by decide +kernel⟩
      ⟨by decide +kernel,by decide +kernel⟩ ⟨by decide +kernel,by decide +kernel⟩ bills wings fits with ap | unc
    · exact False.elim (noApex ap)
    · exact unc

private def star (β q : R) : Star R where
  V := Bool
  μ := EndToEndBridgeV3.twoAtomMean R
  f i := if i then 0 else 1
  p i := if i then (4-β)/6 else (β-1)/4
  q := q
  oldWindowPrice _ := True

private def sample (β D q Q r w : R) (edges : Bool) : P where
  β := β
  D := D
  m := 2/5
  s := 1/10
  u := 1/10-Q-r-w
  q_m := Q
  r := r
  w := w
  star := star β q
  degree _ := D
  entry _ _ := if edges then 1 else 0
  aePair f := ∀ i j, f i j
  measurableCut _ := True
  capacity₀ _ := D
  capacity₁ _ := D+1

private theorem sample_selected {β D q Q r w : R} {edges : Bool}
    (bl : 36/25 ≤ β) (bh : β ≤ 2927/2000) (ql : 3/5 ≤ q) (qh : q ≤ 7/10)
    (dl : β ≤ 2/5+2*D) (dh : 4/5+D < β)
    (Qn : 0 ≤ Q) (rn : 0 ≤ r) (wn : 0 ≤ w) (sum : Q+r+w < 1/10)
    (sep : Q=0 ∨ r=0) : Selected (sample β D q Q r w edges) := by
  refine ⟨?_,by change 2*(2/5:R)+D < β; grind only,dl,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨trivial,?_,trivial,trivial,trivial,?_,?_,?_⟩
    · intro i _; change Bool at i
      cases i <;> dsimp [sample,star] <;> grind only
    all_goals dsimp [sample,star,Profile.c,EndToEndBridgeV3.twoAtomMean]
    all_goals grind only
  · change 0 < 3*(1/10:R) ∧ 3*(1/10:R) < 1/2; grind only
  · change 1/2-β*(1/10) ≤ 2/5; grind only
  · intro _ _ _; exact .inl ⟨rfl,by change D < D+1; grind only⟩
  · intro _; exact ⟨by change 0 < 1/10-Q-r-w; grind only,Qn,rn,wn,by dsimp [sample]; grind only⟩
  · intro _ a b; change 0 < Q at a; change 0 < r at b; grind only
  · intro _ _ _; change 0 < D+(β-2/5-D)-1; grind only

private theorem sample_below {β : R} (h : β ≤ 2927/2000) : β < realY0 := by
  have := Real1033.decimal_enclosure.1; change _ < Real1033.rootWitness.y₀; grind only

private theorem sample_ctx {β D q Q r w : R} {edges : Bool}
    (sel : Selected (sample β D q Q r w edges)) (lo : 263/182 < β) (hi : β ≤ 2927/2000) :
    MasterContext (sample β D q Q r w edges) realY0 :=
  ⟨⟨lo,sample_below hi,by change β ≤ 183/125; grind only⟩,s2_star_filling sel.starInputs⟩

private theorem interior_fixtures (w : R) (wn : 0 ≤ w) (wu : w ≤ 1/16)
    {β : R} (lo : 263/182 < β) (hi : β ≤ 2927/2000) :
    ∃ x : P, Selected x ∧ MasterContext x realY0 ∧ Leaf4 x ∧
      x.β = β ∧ x.s = 1/10 ∧ x.w = w ∧ x.star.q = 3/5 := by
  let x := sample β (57/100) (3/5) (1/100) 0 w false
  have sel : Selected x := sample_selected (by grind only) hi (by grind only) (by grind only)
    (by grind only) (by grind only) (by grind only) (by grind only) wn (by grind only) (.inr rfl)
  refine ⟨x,sel,sample_ctx sel lo hi,?_,rfl,rfl,rfl,rfl⟩
  constructor <;> dsimp [x,sample,Interior,Profile.t] <;> grind only

/-- Every mass up to `1/16`, including both pinned points and both ends of
the cutoff test, occurs on a selected, strict-price top-score profile. -/
theorem mass_controls (w : R) (wn : 0 ≤ w) (wu : w ≤ 1/16) :
    ∃ x : P, Selected x ∧ Leaf4Top x realY0 ∧ x.s = 1/10 ∧ x.w = w ∧ x.star.q = 3/5 := by
  obtain ⟨x,sel,c,l,β,s,m,q⟩ := interior_fixtures w wn wu (β := 2927/2000) (by grind only) (Std.le_refl _)
  exact ⟨x,sel,⟨c,l,by unfold TopScore; rw [β]; grind only⟩,s,m,q⟩

/-- On real selected profiles at the two pinned points the decision switches
from the tiny route to the native Band 0 route, including the floor equality. -/
theorem pinned_selected_routes :
    (∃ x : P, Selected x ∧ Leaf4Top x realY0 ∧ x.s = 1/10 ∧ x.w = 1/2000 ∧ region x.s x.w = .tiny) ∧
    (∃ x : P, Selected x ∧ Leaf4Top x realY0 ∧ x.s = 1/10 ∧ x.w = 3/5000 ∧ region x.s x.w = .band 0) := by
  constructor
  · obtain ⟨x,sel,t,s,w,_⟩ := mass_controls (1/2000) (by grind only) (by grind only)
    refine ⟨x,sel,t,s,w,?_⟩
    rw [s,w,region,ite_eq_right (by grind only),ite_eq_left (by grind only)]
  · obtain ⟨x,sel,t,s,w,_⟩ := mass_controls (3/5000) (by grind only) (by grind only)
    refine ⟨x,sel,t,s,w,?_⟩
    rw [s,w,region,ite_eq_right (by grind only),ite_eq_right (by grind only),
      dispatchBand,ite_eq_left (by dsimp [edge]; grind only)]

private theorem endpoint_fixtures {β : R} (lo : 263/182 < β) (hi : β ≤ 2927/2000) :
    (∃ x : P, Selected x ∧ MasterContext x realY0 ∧ Leaf1 x ∧ x.β=β) ∧
    (∃ x : P, Selected x ∧ MasterContext x realY0 ∧ NoCutEndpoint x ∧ x.β=β) := by
  let D := (β-2/5)/2
  let p (e : Bool) := sample β D (3/5) 0 0 0 e
  have sel e : Selected (p e) := sample_selected (by grind only) hi (by grind only) (by grind only)
    (by dsimp [D]; grind only) (by dsimp [D]; grind only)
    (Std.le_refl _) (Std.le_refl _) (Std.le_refl _) (by grind only) (.inr rfl)
  have ep e : Endpoint (p e) := by dsimp [Endpoint,Profile.t,p,sample,D]; grind only
  have ctx e := sample_ctx (sel e) lo hi
  constructor
  · let k : (p false).Cut := ⟨fun _ => false,trivial⟩
    have cut : (p false).globalCut k := fun _ _ high => (Std.lt_irrefl (a := (0:R)) high.1).elim
    exact ⟨p false,sel _,ctx _,⟨ep _,k,cut,(sel _).saturation (ep _).2 k cut⟩,rfl⟩
  · refine ⟨p true,sel _,ctx _,⟨ep _,?_⟩,rfl⟩
    intro ⟨k,cut⟩
    have high : (p true).high false false :=
      ⟨by change (0:R) < 1; grind only,by change 2/5+D < D+D; dsimp [D]; grind only⟩
    exact cut false false high rfl

private theorem third_fixtures {q r : R} (ql : 3/5 ≤ q) (qh : q ≤ 7/10)
    (rn : 0 ≤ r) (rh : r ≤ 1/100) :
    ∃ x : P, Selected x ∧ MasterContext x realY0 ∧ Leaf3 x ∧ x.r=r ∧ x.β/3 < x.t ∧ x.star.q=q := by
  let x := sample (731/500) (57/100) q 0 r 0 false
  have sel : Selected x := sample_selected (by grind only) (by grind only) ql qh
    (by grind only) (by grind only) (Std.le_refl _) rn (Std.le_refl _) (by grind only) (.inl rfl)
  refine ⟨x,sel,sample_ctx sel (by grind only) (by grind only),⟨?_,rfl⟩,rfl,?_,rfl⟩ <;>
    dsimp [x,sample,Interior,Profile.t] <;> grind only

/-- Every one of the preselection, endpoint, Leaf 3 and Leaf 4 branches of
the upstream fifteen-way dispatch has a selected real subroot witness. -/
theorem all_branch_controls (i : Fin 15) :
    ∃ x : P, Selected x ∧ x.β < realY0 ∧ SubrootBranchAt x realY0 i := by
  match i with
  | 0 =>
    let x := sample (263/182) (57/100) (3/5) 0 0 0 false
    have sel : Selected x := sample_selected (by grind only) (by grind only) (by grind only) (by grind only)
      (by grind only) (by grind only) (Std.le_refl _) (Std.le_refl _) (Std.le_refl _) (by grind only) (.inl rfl)
    exact ⟨x,sel,sample_below (β := (263/182:R)) (by grind only),Std.le_refl _⟩
  | 1 | 3 =>
    have both := endpoint_fixtures (β := 29/20) (by grind only) (by grind only)
    first | obtain ⟨x,sel,c,l,b⟩ := both.1; exact ⟨x,sel,c.below,c,l,by rw [b]; grind only⟩
          | obtain ⟨x,sel,c,l,b⟩ := both.2; exact ⟨x,sel,c.below,c,l,by rw [b]; grind only⟩
  | 2 | 4 =>
    have both := endpoint_fixtures (β := 731/500) (by grind only) (by grind only)
    first | obtain ⟨x,sel,c,l,b⟩ := both.1; exact ⟨x,sel,c.below,c,l,by rw [b]; grind only⟩
          | obtain ⟨x,sel,c,l,b⟩ := both.2; exact ⟨x,sel,c.below,c,l,by rw [b]; grind only,by rw [b]; grind only⟩
  | 5 =>
    obtain ⟨x,sel,c,l,r,_,_⟩ := third_fixtures (q := 3/5) (r := 1/100)
      (by grind only) (by grind only) (by grind only) (by grind only)
    exact ⟨x,sel,c.below,c,l,.inl (by rw [r]; grind only)⟩
  | 6 | 7 =>
    first
    | obtain ⟨x,sel,c,l,r,t,q⟩ := third_fixtures (q := 3/5) (r := 0)
        (by grind only) (by grind only) (by grind only) (by grind only)
      exact ⟨x,sel,c.below,c,l,r,t,by rw [q]; grind only⟩
    | obtain ⟨x,sel,c,l,r,t,q⟩ := third_fixtures (q := 7/10) (r := 0)
        (by grind only) (by grind only) (by grind only) (by grind only)
      exact ⟨x,sel,c.below,c,l,r,t,by rw [q]; grind only⟩
  | 8 =>
    obtain ⟨x,sel,c,l,b,_,_,_⟩ := interior_fixtures (1/50) (by grind only) (by grind only)
      (β := 29/20) (by grind only) (by grind only)
    exact ⟨x,sel,c.below,c,l,by rw [b]; constructor <;> grind only⟩
  | 9 =>
    obtain ⟨x,sel,c,l,b,_,_,_⟩ := interior_fixtures (1/50) (by grind only) (by grind only)
      (β := 729/500) (by grind only) (by grind only)
    exact ⟨x,sel,c.below,c,l,by rw [b]; grind only,by rw [b]; grind only⟩
  | 10 =>
    obtain ⟨x,sel,c,l,b,s,w,_⟩ := interior_fixtures (1/2000) (by grind only) (by grind only)
      (β := 731/500) (by grind only) (by grind only)
    exact ⟨x,sel,c.below,c,l,by rw [b]; grind only,by rw [b]; unfold Numeric.tinyScoreCeiling; grind only,
      by rw [s,w]; constructor <;> grind only⟩
  | 11 =>
    obtain ⟨x,sel,c,l,b,s,w,_⟩ := interior_fixtures (1/2000) (by grind only) (by grind only)
      (β := 2927/2000) (by grind only) (by grind only)
    exact ⟨x,sel,c.below,c,l,by rw [b]; unfold Numeric.tinyScoreCeiling; grind only,by rw [s,w]; constructor <;> grind only⟩
  | 12 | 14 =>
    first
    | obtain ⟨x,sel,c,l,b,_,w,_⟩ := interior_fixtures (495/10000) (by grind only) (by grind only)
        (β := 731/500) (by grind only) (by grind only)
      exact ⟨x,sel,c.below,c,l,by rw [b]; grind only,by rw [w]; exact Std.le_refl _⟩
    | obtain ⟨x,sel,c,l,b,s,w,q⟩ := interior_fixtures (1/50) (by grind only) (by grind only)
        (β := 731/500) (by grind only) (by grind only)
      exact ⟨x,sel,c.below,c,l,by rw [b]; grind only,by rw [s,w]; grind only,by rw [w]; grind only,
        by rw [q]; grind only⟩
  | 13 =>
    obtain ⟨x,sel,c,l,_,b,s,w,q⟩ := bareLeaf4Family false (F := Real1033) (β := 731/500) (w := 1/50)
      (by grind only) (by grind only) (sample_below (by grind only)) (by grind only) (by grind only)
    exact ⟨x,sel,c.below,c,l,by rw [b]; grind only,by rw [s,w]; grind only,by rw [w]; grind only,q⟩

private def midpoint (b : BandIdx) (s : R) := (edge s b.val + edge s (b.val+1))/2

private theorem step_control (b : BandIdx) : edge (1/10 : R) b.val < edge (1/10 : R) (b.val+1) := by
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => dsimp [edge]; grind only

private theorem ordered_edges {i j : Nat} (ij : i ≤ j) (hj : j ≤ 9) :
    edge (1/10 : R) i ≤ edge (1/10 : R) j := by
  induction j with
  | zero =>
    have eq : i=0 := by omega
    exact eq ▸ Std.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]; exact Std.le_refl _
    · exact Std.le_trans (ih (by omega) (by omega)) (Std.le_of_lt (step_control ⟨j,by omega⟩))

private theorem interior_region (b : BandIdx) {w : R}
    (l : edge (1/10 : R) b.val < w) (h : w < edge (1/10 : R) (b.val+1)) :
    region (1/10 : R) w = .band b := by
  have wl := Std.le_trans (ordered_edges (i:=0) (j:=b.val) (by omega) (by omega)) (Std.le_of_lt l)
  have wu := Std.lt_of_lt_of_le h (ordered_edges (j:=9) (by omega) (by omega))
  change (3/500)*(1/10:R) ≤ w at wl
  change w < 495/10000 at wu
  rw [region,ite_eq_right (Std.not_le.mpr wu),ite_eq_right (Std.not_lt.mpr wl)]
  let c := dispatchBand (1/10 : R) w
  have ⟨cl,cu⟩ := (interval_iff c (by grind only) (by grind only)).mp
    (dispatch_mem (by grind only) (by grind only) wl (Std.le_of_lt wu))
  suffices c=b from congrArg Region.band this
  apply Fin.ext
  by_cases lt : c.val < b.val
  · have le := ordered_edges (i:=c.val+1) (j:=b.val) (by omega) (by omega)
    exact False.elim ((Std.not_le.mpr l) (Std.le_trans cu le))
  by_cases gt : b.val < c.val
  · have le := ordered_edges (i:=b.val+1) (j:=c.val) (by omega) (by omega)
    exact False.elim ((Std.not_le.mpr h) (Std.le_trans le cl))
  omega

/-- Every one of the nine bands has an interior selected point, not just
a boundary point; all eight seams have a selected point in both neighbors. -/
theorem band_and_seam_controls :
    (∀ b : BandIdx, ∃ x : P, Selected x ∧ Leaf4Top x realY0 ∧ region x.s x.w = .band b ∧
      edge x.s b.val < x.w ∧ x.w < edge x.s (b.val+1)) ∧
    (∀ j : Fin 8, ∃ x : P, Selected x ∧ Leaf4Top x realY0 ∧ x.w = edge x.s (j.val+1) ∧
      InBand j.castSucc x.s x.w ∧ InBand j.succ x.s x.w) := by
  constructor
  · intro b
    have mid : 0 ≤ midpoint b (1/10) ∧ midpoint b (1/10) ≤ 1/16 ∧
        edge (1/10 : R) b.val < midpoint b (1/10) ∧
        midpoint b (1/10) < edge (1/10 : R) (b.val+1) := by
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => dsimp [midpoint,edge]; grind only
    obtain ⟨x,sel,t,s,w,_⟩ := mass_controls _ mid.1 mid.2.1
    refine ⟨x,sel,t,?_,by rw [s,w]; exact mid.2.2.1,by rw [s,w]; exact mid.2.2.2⟩
    rw [s,w]
    exact interior_region b mid.2.2.1 mid.2.2.2
  · intro j
    have bounds : 0 ≤ edge (1/10 : R) (j.val+1) ∧ edge (1/10 : R) (j.val+1) ≤ 1/16 := by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => dsimp [edge]; grind only
    obtain ⟨x,sel,t,s,w,_⟩ := mass_controls _ bounds.1 bounds.2
    have eq : x.w = edge x.s (j.val+1) := s ▸ w
    exact ⟨x,sel,t,eq,(adjacent_intersection j (Std.le_of_lt t.2.1.floor)
      (by rw [s]; grind only)).mpr eq⟩


end Erdos1033.MasterProfileToContradiction
