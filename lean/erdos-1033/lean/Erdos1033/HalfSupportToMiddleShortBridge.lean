import Erdos1033.HalfSupportToMasterProfileGlue
import Erdos1033.Leaf4MiddleShortAll41
import Erdos1033.Leaf4MiddleShortClosure
import Erdos1033.HalfSupportToLeaf4TinyClosure

/-! The finite half-support face supplies the numerical point; the only open
input is a cover of real points in rational boxes. No rounding of the point,
choice of a second face, or refutation of an arbitrary marked profile is used. -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace Erdos1033.HalfSupportToMiddleShortBridge

open Lean.Grind MasterGlue Leaf4RawBills StepKKTToLeaf4MiddleShort
open HalfSupportToMasterProfileGlue MasterProfileToContradiction
open EndToEndBridgeV3 (realY0)
open Leaf4MiddleShortRemainder (BottomFilling)

/-- The seven unscaled coordinates of `MarkedToLP.state`, on a numerical point. -/
def replayState (x : MiddleShortData) : State R :=
  ⟨3/2-x.β, x.s, x.q, x.D+x.t-1, x.D-1/2, x.b, x.wM⟩

def ScoreBands (d : R) : Prop :=
  Closed (40/1000) d (44/1000) ∨ Closed (395/10000) d (400/10000) ∨
    Closed (3940/100000) d (3950/100000)

def ShortMass (p : State R) : Prop :=
  p.w < 27/1000 ∨
    (27/1000 ≤ p.w ∧ p.w < 34/1000 ∧ p.Q < p.α+p.b) ∨
    (34/1000 ≤ p.w ∧ p.w < 495/10000 ∧ p.Q < p.α+p.b ∧ p.β < 3*p.t)

/-- The last five axes of the six-dimensional 3006 root; `ScoreBands` is the first. -/
def RootBox (p : State R) : Prop :=
  Closed (1/50) p.s (1/6) ∧ Closed (1/2) p.q (94/100) ∧
    Closed 0 (p.g/p.s) (11/10) ∧ Closed 0 (p.x/p.s) (55/100) ∧
    Closed (1/2) (p.a/p.s) 1

/-- Both spokes come from one probe pair, including on the `Q = w` seam. -/
def SpokeRows (p : State R) : Prop :=
  ∃ h j : R, (0 ≤ h ∧ h ≤ 1 ∧ 0 ≤ j ∧ j ≤ 1) ∧
    p.e ≤ p.b*(h+j-1) ∧ p.α-p.Q ≤ p.b*h ∧
    p.b+p.e+p.Q*h+MarkedToLP.charged p*j ≤ p.m-p.c

/-- Only scalar data reach the cover. The marked rows include the bottom
budget and top count; these need not be recovered from the 41 fields. -/
structure MiddleShort1456Domain (x : MiddleShortData) : Prop where
  half : x.ρ = 1/2
  unblocked : x.blk = 0
  score : Closed (182/125) x.β (14606/10000)
  bands : ScoreBands (replayState x).d
  box : RootBox (replayState x)
  massFloor : 23/1000 < x.s
  topOnly : 0 < x.Q
  price : 1/2 < x.q
  notTiny : (3/500)*x.s ≤ x.wM
  short : ShortMass (replayState x)
  bills : NonStripPart2.BandBills (replayState x)
  spokes : SpokeRows (replayState x)
  productSpread : x.P_Q ≤ (x.b+x.Q)*(2*x.s-(replayState x).α-(x.b+x.Q))-x.b*(x.t-x.m)

def baselineBoxCoords (x : MiddleShortData) : Nat → R
  | 0 => 3/2-x.β | 1 => x.s | 2 => x.q | 3 => (x.D+x.t-1)/x.s
  | 4 => (x.D-1/2)/x.s | _ => 0

def spreadBoxCoords (x : MiddleShortData) : Nat → R
  | 0 => x.s | 1 => x.q | 2 => (x.b+x.Q)/x.s
  | 3 => x.t-x.m+(x.D-(x.ρ-x.β*x.s)-x.s)
  | 4 => ((x.q-3*x.s)*(x.D-x.ρ)-(3*x.ρ-x.β)*x.s-
      (x.D-x.t)*((x.ρ-x.β*x.s)-(1-x.q)*x.D))/x.s
  | 5 => 3/2-x.β | _ => 0

open Leaf4MiddleShortRemainder.StripPrototype (box spreadBox)
open NonStrip.SlotField (inside)

/-- The two already checked boxes have different coordinates. They are
subsets across the score interval, not two of the three score bands. -/
def InProvedBox (x : MiddleShortData) : Prop :=
  (∀ i, inside (box i) (baselineBoxCoords x i)) ∨
  (∀ i, inside (spreadBox i) (spreadBoxCoords x i))

def MiddleShort1456Certificate : Prop :=
  ∀ x : MiddleShort3006Inputs, MiddleShort1456Domain x.toMiddleShortData →
    ¬ InProvedBox x.toMiddleShortData → False

theorem of_full_cover
    (cover : ∀ x : MiddleShort3006Inputs, MiddleShort1456Domain x.toMiddleShortData → False) :
    MiddleShort1456Certificate := fun x dom _ => cover x dom

private theorem outside_proved {k : Nat} (C : StepKKTMiddleShortContext k)
    (half : C.ρ = 1/2) (fill : BottomFilling C) :
    ¬ InProvedBox (Leaf4MiddleShortAll41.all41 C half fill).toMiddleShortData := by
  let x := (Leaf4MiddleShortAll41.all41 C half fill).toMiddleShortData
  rintro (base | spread)
  · apply Leaf4MiddleShortRemainder.StripPrototype.excludes C half
    exact base
  · apply Leaf4MiddleShortRemainder.StripPrototype.excludes_spread C half fill
    have eq : Leaf4MiddleShortRemainder.StripPrototype.spreadCoords C = spreadBoxCoords x := by
      funext i
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | 4 =>
        change (C.V_0-(C.D-C.t)*C.Z_phys)/C.s = _
        rw [C.V_0_eq]
        rfl
      | 5 | _+6 => rfl
    rw [eq]
    exact spread

private theorem div_bounds {s z lo hi : R} (sp : 0 < s) (low : lo*s ≤ z) (high : z ≤ hi*s) :
    Closed lo (z/s) hi := by
  have cancel := Field.div_mul_cancel (x := z) (Ne.symm (Std.ne_of_lt sp))
  constructor
  · apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad sp
    rw [cancel] at this
    exact (Std.not_lt_of_ge low) this
  · apply Std.not_lt.mp; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right bad sp
    rw [cancel] at this
    exact (Std.not_lt_of_ge high) this

private theorem root_box {p : State R} (band : ScoreBands p.d)
    (size : 23/1000 < p.s ∧ p.s ≤ 1/6) (gn : 0 ≤ p.g) (wn : 0 ≤ p.w)
    (bills : NonStripPart2.BandBills p) : RootBox p := by
  have range : 197/5000 ≤ p.d ∧ p.d ≤ 11/250 := by
    rcases band with h|h|h <;> obtain ⟨_,_⟩ := h <;> constructor <;> grind only
  have sp : 0 < p.s := by have := size.1; grind only
  have sn := Std.le_of_lt sp
  have dl := OrderedRing.mul_le_mul_of_nonneg_right range.1 sn
  have du := OrderedRing.mul_le_mul_of_nonneg_right range.2 sn
  have g2 : p.g ≤ 2*p.x := by
    have h := bills.interior.tD; dsimp only [State.t, State.D] at h; grind only
  have ax := p.identities.2.2.2
  have top := bills.top
  have amax : p.a ≤ p.s := by dsimp only [State.a]; grind only
  have xmax : p.x ≤ (55/100)*p.s := by grind only
  have gmax : p.g ≤ (11/10)*p.s := by grind only
  have xmin : 0 ≤ p.x := by grind only
  have anchor := bills.overlap
  have qmin := bills.interior.half
  have ag := OrderedRing.mul_le_mul_of_nonneg_right
    (show p.A ≤ 1 by dsimp only [State.A]; grind only) gn
  have amin : (1/2)*p.s ≤ p.a := by grind only
  have qmax : p.q ≤ 94/100 := by
    apply Std.not_lt.mp; intro bad
    have le := OrderedRing.mul_le_mul_of_nonneg_right
      (show p.A ≤ 6/100 by dsimp only [State.A]; grind only) gn
    grind only
  exact ⟨⟨by have := size.1; grind only, size.2⟩, ⟨qmin,qmax⟩,
    div_bounds sp (by grind only) gmax, div_bounds sp (by grind only) xmax,
    div_bounds sp amin (by grind only)⟩

private theorem marked_spokes {P : Profile R} (d : UpperCutoffAndLowerStripBridge.MarkedData P) :
    SpokeRows (MarkedToLP.state P) :=
  ⟨d.ah,d.aj,MarkedToLP.spokeLimitRows d.graph d.marginal _ _
    (fun i hi => (d.roles i).2.2.2 hi)
    (MarkedToLP.bottomPaidFromMarks (p := MarkedToLP.state P) d.marginal _ d.roles
      d.graph.mixed d.bottomIntegral) d.near⟩

/-- On the closed score interval the face itself supplies a single aligned
point, all 41 fields, the replay rows and the exclusions of both known boxes. -/
theorem halfSupport_middleShort_point (F : HalfSupportFace) (marked : HalfSupportLeaf4MarkedResidual F)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    (closed : Closed (182/125) F.profile.β (14606/10000))
    (notTiny : (3/500)*F.profile.s ≤ F.profile.w) (short : ShortMiddle F.profile) :
    ∃ x : MiddleShort3006Inputs, replayState x.toMiddleShortData = MarkedToLP.state F.profile ∧
      MiddleShort1456Domain x.toMiddleShortData ∧ ¬ InProvedBox x.toMiddleShortData := by
  have sat := marked.bottomSat ctx leaf
  obtain ⟨C,mu,kernel,table,score,mn,mx,_,price,half,blk,fill,_⟩ :=
    Leaf4MiddleShortAll41.of_half_face F.equalRowCost F.hdens ctx leaf sat
  let x := Leaf4MiddleShortAll41.all41 C half fill
  have s : C.s = F.profile.s := congrArg _ table
  have m : C.m = F.profile.m := mn
  have D : C.D = F.profile.D := mx
  have β : C.β = F.profile.β := score
  have q : C.q = F.profile.star.q := price
  have t : C.t = F.profile.t := by
    unfold StepKKTMiddleShortContext.t Profile.t; rw [m,D,β]; grind only
  have masses := C.face_profile_masses
  have b : StepKKTToMasterSelectedBridge.massU C.hK C.μ C.W C.w = C.b := masses.2.2.1
  have Q : StepKKTToMasterSelectedBridge.massQ C.hK C.μ C.W C.w = C.Q := masses.2.2.2.1
  have w : StepKKTToMasterSelectedBridge.massW C.hK C.μ C.W C.w = C.wM := masses.2.2.2.2.2
  rw [mu,kernel,table] at b Q w
  have bm : F.profile.u = C.b := b
  have wm : F.profile.w = C.wM := w
  have align : replayState x.toMiddleShortData = MarkedToLP.state F.profile := by
    change (⟨3/2-C.β,C.s,C.q,C.D+C.t-1,C.D-1/2,C.b,C.wM⟩ : State R) = _
    rw [β,s,q,D,t,← bm,← wm]; rfl
  have ceil := HalfSupportToMarkedInputsBridge.ceiling_of_bottom_saturation
    F.hm F.hp F.feas.2.1 F.face ctx sat
  obtain ⟨d,_⟩ := halfSupport_to_marked F ceil marked ctx leaf
  have bills := NonStripPart2.bandBillsFromMarks d.graph d.marginal d.unit d.rows d.roles
    d.saturated d.near d.bottomIntegral
  have bands : ScoreBands (MarkedToLP.state F.profile).d :=
    (Leaf4MiddleShortClosure.replay_score_domain F.profile).mp closed
  have short' : ShortMass (MarkedToLP.state F.profile) :=
    (Leaf4MiddleShortClosure.shortMiddle_mass_partition F.profile).mp short
  have gn : 0 ≤ (MarkedToLP.state F.profile).g := by
    have h := C.dg_pos; change 0 < C.D+C.t-2*C.ρ at h
    rw [D,t,half] at h; change 0 ≤ F.profile.D+F.profile.t-1; grind only
  have α : (replayState x.toMiddleShortData).α = C.α_phys := by
    change 1/2+(C.D-1/2)-(1/2-(3/2-(3/2-C.β))*C.s)-C.s = C.D-(C.ρ-C.β*C.s)-C.s
    rw [half]; grind only
  refine ⟨x,align,?_,outside_proved C half fill⟩
  refine ⟨half,blk,?_,align ▸ bands,align ▸ ?_,?_,?_,?_,?_,align ▸ short',
    align ▸ bills,align ▸ marked_spokes d,?_⟩
  · change Closed _ C.β _; rw [β]; exact closed
  · exact root_box bands ⟨leaf.floor,leaf.size.2⟩ gn leaf.neither.1 bills
  · change 23/1000 < C.s; rw [s]; exact leaf.floor
  · change 0 < C.Q; rw [← Q]; exact leaf.topOnly
  · change 1/2 < C.q; rw [q]
    exact HalfSupportToLeaf4TinyClosure.halfSupport_strict_q F ctx leaf sat bills
      (by have := closed.1; grind only)
  · change (3/500)*C.s ≤ C.wM; rw [s,← wm]; exact notTiny
  · rw [α]; exact Leaf4MiddleShortRemainder.upper_product_spread C half fill

theorem halfSupport_middleShort (F : HalfSupportFace) (marked : HalfSupportLeaf4MarkedResidual F)
    (cover : MiddleShort1456Certificate) :
    MasterContext F.profile realY0 → Leaf4 F.profile →
    182/125 < F.profile.β → F.profile.β < 14606/10000 →
    (3/500)*F.profile.s ≤ F.profile.w → ShortMiddle F.profile → False := by
  intro ctx leaf lo hi notTiny short
  obtain ⟨x,_,dom,outside⟩ := halfSupport_middleShort_point F marked ctx leaf
    ⟨Std.le_of_lt lo,Std.le_of_lt hi⟩ notTiny short
  exact cover x dom outside

/-- Compare the inferred propositions themselves, not two proofs of `False`.
The two functions on the left inspect the actual  and  projections. -/
theorem middleShort_types_rfl (F : HalfSupportFace) (marked : HalfSupportLeaf4MarkedResidual F)
    (cover : MiddleShort1456Certificate) :
    let T {p : Prop} (_ : p) := p
    let result := T (halfSupport_middleShort F marked cover)
    ((fun b : ProfileBridges F.profile => T b.middleShort),
     (fun b : HalfSupportNonMarkedBridges F => T b.middleShort)) =
    ((fun _ => result), (fun _ => result)) := rfl

end Erdos1033.HalfSupportToMiddleShortBridge
