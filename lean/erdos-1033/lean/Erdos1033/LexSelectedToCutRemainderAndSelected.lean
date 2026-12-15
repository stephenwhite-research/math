import Erdos1033.WeaklySafeCarrierAndMomentSelection
import Erdos1033.StepKKTToSelectedExtraBridge
import Erdos1033.HalfSupportToMasterProfileGlue
import Erdos1033.HalfSupportToNonLeaf4VariationalBridge
import Erdos1033.MarkedGraphonToUpperCutoffLawsV2
import Erdos1033.StepKKTToLeaf4MiddleShort
import Erdos1033.Leaf4MiddleShortRemainder

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

noncomputable section
namespace Erdos1033.LexSelectedToCutRemainderAndSelected

open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT
open StepGraphonMaximizationToKKT UnconditionalAdmissibleKKT SimplexMassMaximizerRowCost
open StepKKTToMasterSelectedBridge StepKKTToSelectedExtraBridge
open WeaklySafeCarrierAndMomentSelection HalfSupportToMasterProfileGlue
open HalfSupportToMarkedInputsBridge MasterGlue
open HalfSupportToNonLeaf4VariationalBridge
open EndToEndBridgeV3 (realY0)
open EndToEndBridgeV2 (profileToUpperPoint)

private abbrev R := Real1033

/-- Uniqueness refers to the same minimum and the same indexing as the canonical profile. -/
def UniqueBottom (F : HalfSupportFace) : Prop :=
  ∀ i, degree F.μ F.W i = F.profile.m → i = F.bot

private theorem mono {n : Nat} {μ f g : Mass n} (hp : ∀ i, 0 < μ i)
    (le : ∀ i, f i ≤ g i) : mean μ f ≤ mean μ g :=
  fsum_mono fun i => OrderedRing.mul_le_mul_of_nonneg_left (le i) (Std.le_of_lt (hp i))

private theorem common_of_sum_gt (F : HalfSupportFace) {i j : Fin F.m}
    (large : 1 < degree F.μ F.W i + degree F.μ F.W j) :
    ∃ k, 0 < F.W i k ∧ 0 < F.W j k := by
  apply Classical.byContradiction; intro no
  let V := KKTToSection.vertexMoment F.μ F.hp
  have sum : V.val (fun k => F.W i k + F.W j k) = degree F.μ F.W i + degree F.μ F.W j :=
    V.add _ _
  have bound : V.val (fun k => F.W i k + F.W j k) ≤ V.val (fun _ => 1) := by
    apply V.mono; intro k
    by_cases h : 0 < F.W i k
    · have a := Std.not_lt.mp (fun h' => no ⟨k,h,h'⟩)
      have b := (F.feas.2.1 i k).2; grind only
    · have a := Std.not_lt.mp h; have b := (F.feas.2.1 j k).2; grind only
  have mass : V.val (fun _ => 1) = 1 := KKTToSection.vertexMoment_mass F.μ F.hp F.one
  rw [sum,mass] at bound
  exact Std.not_lt_of_ge bound large

/-- The strict, maximal opening mask already contains every zero at a unique bottom.
An opposite allowed pair with a dangerous score has ordinary degree sum above one.
Any old common neighbor must then be the bottom itself. -/
theorem bottom_allowed (F : HalfSupportFace) (unique : UniqueBottom F) (i : Fin F.m) :
    Allowed F.W (AdmissibleZero F.μ F.W F.β) F.bot i := by
  let d := degree F.μ F.W
  let m := F.profile.m
  let D := F.profile.D
  let A := AdmissibleZero F.μ F.W F.β
  have bot : d F.bot = m := rfl
  have low (j) : m ≤ d j := argMin_le F.hm d j
  have high (j) : d j ≤ D := le_argMax F.hm d j
  have two : 2*m+D < F.β :=
    faceKKT_twoBottom_unconditional F.hm F.hp F.one F.feas F.face F.hs_pos
      (Std.le_of_eq F.hdens.symm) F.beta_le_masterHi
  have room : 1 < F.β-m := by
    have a := faceKKT_opposite_unconditional F.hm F.hp F.one F.feas F.face F.hs_pos
      (Std.le_of_eq F.hdens.symm) (Std.lt_trans F.hβ_lt ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves)
    change 0 < D + (F.β-m-D) - 1 at a; grind only
  by_cases hit : 0 < F.W F.bot i
  · exact .inl hit
  right
  apply (admissible_iff_local F.feas.1 _ _).mpr
  refine ⟨Std.le_antisymm (Std.not_lt.mp hit) (F.feas.2.1 _ _).1,?_⟩
  intro k _ ik
  change d F.bot + d i + d k < F.β
  by_cases ib : i = F.bot
  · rw [ib,bot]; have := high k; grind only
  by_cases kb : k = F.bot
  · rw [kb,bot]; have := high i; grind only
  have old : Allowed F.W A i k := by
    rcases ik with p | a | ⟨e,_⟩ | ⟨_,e⟩
    · exact .inl p
    · exact .inr a
    · exact (ib e).elim
    · exact (kb e).elim
  apply Std.not_le.mp; intro bad
  obtain ⟨z,iz,kz⟩ := common_of_sum_gt F (i:=i) (j:=k) (show 1 < d i + d k by grind only)
  have zi : 0 < F.W z i := F.feas.1 i z ▸ iz
  have allowedTri : TriangleOn (Allowed F.W A) (i,k,z) := ⟨old,.inl kz,.inl zi⟩
  rcases (admissible_compatible F.μ F.W F.β).slack _ allowedTri with occ | slack
  · have cap : d i + d k + d z ≤ F.β := F.feas.2.2 _ occ
    have l := low z
    have eq := unique z (show d z = m by grind only)
    exact hit (eq ▸ zi)
  · change d i + d k + d z < F.β at slack
    have := low z; grind only

theorem allBottomPrices (F : HalfSupportFace) (unique : UniqueBottom F) :
    AllBotBlockedCheap F.hm F.μ F.W (AdmissibleZero F.μ F.W F.β) F.w := by
  intro l hl i no
  rw [unique l hl] at no
  exact (no (bottom_allowed F unique i)).elim

theorem priceCeiling (F : HalfSupportFace) (unique : UniqueBottom F) :
    ∀ i, price F.μ F.w i ≤ price F.μ F.w F.bot :=
  priceCeiling_of_botMaxPrice F.hm F.hp F.feas.2.1 F.face
    ((allBottomPrices F unique) _ rfl)
    (fun i hi => Std.le_of_eq (congrArg (price F.μ F.w) (unique i hi)))

/-- Every weak carrier containing the bottom spokes has the same bottom ceiling.
Only the bottom price is identified pointwise under repricing. -/
theorem freshBottomCeiling (F : HalfSupportFace) (unique : UniqueBottom F)
    {C : Mask F.m} {v : Mass F.m} (signs : CarrierPairSigns F.W C v)
    (spokes : ∀ i, C F.bot i) (i : Fin F.m) : v i ≤ v F.bot := by
  apply Std.not_lt.mp; intro large
  have dom (j) : F.W i j ≤ F.W F.bot j := by
    by_cases hit : 0 < F.W i j
    · have h := signs.occupied i j hit
      rw [(signs.filling F.feas.2.1 F.bot j).1 (spokes j) (by grind only)]
      exact (F.feas.2.1 i j).2
    · exact Std.le_trans (Std.not_lt.mp hit) (F.feas.2.1 _ _).1
  have eq := unique i (Std.le_antisymm (mono F.hp dom) (argMin_le F.hm (degree F.μ F.W) i))
  exact Std.lt_irrefl (eq ▸ large)

private theorem mean_eq_pointwise {n : Nat} {μ f g : Mass n} (hp : ∀ i, 0<μ i)
    (le : ∀ i, f i≤g i) (eq : mean μ f=mean μ g) (i : Fin n) : f i=g i := by
  have nn j : 0≤μ j*(g j-f j) := OrderedRing.mul_nonneg (Std.le_of_lt (hp j)) (by have := le j; grind only)
  have zero : fsum (fun j => μ j*(g j-f j))=0 := by
    have e : fsum (fun j => μ j*(g j-f j))=mean μ g-mean μ f := by
      unfold mean; rw [←fsum_sub]; exact fsum_congr fun _ => by grind only
    rw [e,eq]; grind only
  have z := (fsum_eq_zero_iff nn).mp zero i
  apply Std.le_antisymm (le i); apply Std.not_lt.mp; intro lt
  have p := OrderedRing.mul_pos (hp i) (by grind only : 0<g i-f i); grind only

/-- The master context needs the bottom star, not endpoint saturation. -/
theorem masterContext (F : HalfSupportFace) (unique : UniqueBottom F) (active : 263/182 < F.β) :
    MasterContext F.profile realY0 := by
  refine ⟨⟨active,F.hβ_lt,F.beta_le_masterHi⟩,s2_star_filling ?_⟩
  have star := (faceKKT_starInputs_of_blockedCheap F.face F.bot ((allBottomPrices F unique) _ rfl)).1
  rw [F.hrows F.bot] at star
  exact star

theorem selected_of_saturation (F : HalfSupportFace) (unique : UniqueBottom F)
    (sat : F.profile.t = F.profile.D → ∀ k, F.profile.globalCut k → Saturated F.profile k) :
    HalfSupportSelectedResidual F where
  botBlockedGeT i _ no := (no (bottom_allowed F unique i)).elim
  priceCeiling := priceCeiling F unique
  saturation := sat
  noBottomOnly := faceKKT_equalRowCost_noBottomOnly F.hm F.hp F.one F.feas F.face F.hs_pos
    F.hdens F.beta_le_masterHi F.hrows (allBottomPrices F unique)
  mixedPos := faceKKT_equalRowCost_mixedPos F.hm F.hp F.one F.feas F.face F.hs_pos
    F.hdens F.beta_le_masterHi F.hrows (allBottomPrices F unique)

/-- Reprice the actual endpoint cut. The old occupied table supplies the middle
bound; the fresh table shares the bottom price because its degree level is a singleton. -/
theorem endpointSaturation (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) (active : 263/182 < F.β)
    (endp : F.profile.t = F.profile.D) (k : F.profile.Cut) (cut : F.profile.globalCut k) :
    Saturated F.profile k := by
  let d := degree F.μ F.W
  let m := F.profile.m
  let D := F.profile.D
  let s := F.profile.s
  let p := price F.μ F.w
  let q := p F.bot
  let V := KKTToSection.vertexMoment F.μ F.hp
  let L := indic (fun i => d i=m)
  let H := indic (fun i => d i=D)
  let I := indic (fun i => m<d i ∧ d i<D)
  let color : Fin F.m → Bool := k.val
  let cap (side : Bool) (i : Fin F.m) : R := if m<d i ∧ color i=side then 0 else 1
  have cap₀ : mean F.μ (cap true) = F.profile.capacity₀ k := rfl
  have cap₁ : mean F.μ (cap false) = F.profile.capacity₁ k := rfl
  have lo (i) : m≤d i := argMin_le F.hm d i
  have hi (i) : d i≤D := le_argMax F.hm d i
  have bot : d F.bot=m := rfl
  have ep : m+2*D=F.β := by change F.β-m-D=D at endp; grind only
  have below := Std.lt_trans F.hβ_lt ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  have sizes := faceKKT_minDeg_lt_half_lt_maxDeg F.hm F.hp F.one F.feas.2.1 F.face F.hs_pos
    (Std.le_of_eq F.hdens.symm) below
  have big : 1/2<D := sizes.2
  have md : m<D := Std.lt_trans sizes.1 sizes.2
  have qb := allBot_price_ge_half F.hm F.hp F.one F.feas.1 F.feas.2.1 F.face F.hs_pos
    (Std.le_of_eq F.hdens.symm) below (allBottomPrices F unique) F.bot rfl
  change 1/2≤q ∧ q<1 at qb
  have old (i j) (e : 0<F.W i j) : cutPairs d m D k.val i j := by
    by_cases small : d i+d j≤m+D
    · exact .inl small
    · exact .inr (cut i j ⟨e,Std.not_le.mp small⟩)
  let Z := cutZeros F.W d m D k.val
  let C := Allowed F.W Z
  have openPair (i j) (h : cutPairs d m D k.val i j) : C i j := by
    by_cases e : 0<F.W i j
    · exact .inl e
    · exact .inr ⟨Std.le_antisymm (Std.not_lt.mp e) (F.feas.2.1 _ _).1,h⟩
  have spoke i : C F.bot i := openPair _ _ (.inl (by rw [bot]; have := hi i; grind only))
  have car := cutZeros_carrier k.val F.feas.1 F.feas.2.1 hi ep old
  have ws : WeaklySafeCarrier F.μ F.W F.β C :=
    ⟨fun i j h => h.elim (fun e => .inl (F.feas.1 i j ▸ e)) (fun e => .inr (car.symm i j e)),
      fun _ _ e => .inl e,car.cap⟩
  obtain ⟨w,ck,sz,_,_,_,singleton⟩ := weakly_safe_carrier_band_invariance lex F.hp
    (by have := F.hβ_ge; grind only) below F.hdens F.face.balance F.hrows ws
  let v := price F.μ w
  have bq : v F.bot=q := singleton F.bot unique
  have qc (i) (h : d i=m) : v i=q := (congrArg v (unique i h)).trans bq
  have vb (i) : 0≤v i ∧ v i≤q := ⟨(ck.prices i).1,bq ▸ freshBottomCeiling F unique ck.signs spoke i⟩
  have sg : PairSigns F.W Z v := ⟨ck.signs.occupied,ck.signs.nonfull⟩
  have sizeEq : totalMarkedMass w=s := sz
  have mr : MomentRows F.μ F.W F.β s v := by
    rw [←sizeEq]; exact ⟨ck.balance,ck.paid,ck.rowConst⟩
  have qp : 0<q := by grind only
  obtain ⟨a,j,da,dj,hit,_⟩ := endpoint_occupied_top_edge_of_botPrice_pos F.hm F.hp F.feas F.face endp qp
  have tops : ∃ i j, d i=D ∧ d j=D ∧ k.val i≠k.val j :=
    ⟨a,j,da,dj,cut a j ⟨hit,by change m+D<d a+d j; change d a=D at da; change d j=D at dj; grind only⟩⟩
  obtain ⟨_,cheapTop,balance,codeg,gam⟩ := topShoreBalances F.hp F.one F.feas.2.1 (d:=d)
    rfl lo hi (b:=F.bot) bot old tops big F.hdens qc vb sg mr
  have payH : mean F.μ (fun i => v i*H i)=s+q*mean F.μ L := by
    have h := endpointTopPayment md ep hi F.feas.2.1 rfl old qc
      (w:=w) (fun z hz => (ck.support z hz).2) (fun f _ => marginal_test F.μ F.hp w f)
    rw [sz] at h; exact h
  have occupiedMid := occupiedMiddleBound F.hp F.face md ep lo hi old
  have botPaid : mean F.μ (fun i => p i*L i)=q*mean F.μ L := by
    have pt (i) : p i*L i=q*L i := by
      by_cases h : d i=m
      · rw [unique i h]
      · simp only [L,indic,h,ite_false,Semiring.mul_zero]
    rw [funext pt]; exact V.scale q L
  change 4*(s-mean F.μ (fun i => p i*L i)) ≤ mean F.μ I at occupiedMid
  rw [botPaid] at occupiedMid
  have part (i) : I i+L i+H i=1 := by
    have lb := lo i; have ub := hi i
    unfold I L H indic
    by_cases b : d i=m
    · have nt : d i≠D := by grind only
      rw [ite_eq_right (by grind only : ¬(m<d i ∧ d i<D)),ite_eq_left b,ite_eq_right nt]; grind only
    by_cases t : d i=D
    · rw [ite_eq_right (by grind only : ¬(m<d i ∧ d i<D)),ite_eq_right b,ite_eq_left t]; grind only
    · rw [ite_eq_left ⟨Std.lt_of_le_of_ne lb (Ne.symm b),Std.lt_of_le_of_ne ub t⟩,ite_eq_right b,ite_eq_right t]
      grind only
  have all : V.val (fun i => I i+L i+H i)=V.val (fun _ => 1) := congrArg V.val (funext part)
  have mass : V.val (fun _ => 1)=1 := KKTToSection.vertexMoment_mass F.μ F.hp F.one
  rw [V.add,V.add,mass] at all
  change mean F.μ I+mean F.μ L+mean F.μ H=1 at all
  let A := 1-q
  let f (i : Fin F.m) := posPart (A-v i)
  let Γ := 1/2-F.β*s-q*m
  change Γ=mean F.μ f at gam
  have nn i : 0≤f i := by unfold f posPart; split; assumption; exact Std.le_refl _
  have nonneg : 0≤Γ := by
    rw [gam]; exact fsum_nonneg fun i => OrderedRing.mul_nonneg (Std.le_of_lt (F.hp i)) (nn i)
  have zeroPrices (zero : Γ=0) : A*mean F.μ H=s+q*mean F.μ L := by
    have z : mean F.μ (fun _ => 0)=mean F.μ f := by
      change V.val (fun _ => 0)=_; rw [V.constVal,Semiring.zero_mul,←gam,zero]
    have pt (i) : v i*H i=A*H i := by
      by_cases t : d i=D
      · have put := mean_eq_pointwise F.hp nn z i
        have ge : A≤v i := by
          apply Std.not_lt.mp; intro lt
          change 0=posPart (A-v i) at put
          rw [posPart,ite_eq_left (show 0≤A-v i by grind only)] at put; grind only
        rw [Std.le_antisymm (cheapTop i t) ge]
      · simp only [H,indic,t,ite_false,Semiring.mul_zero]
    rw [funext pt] at payH
    exact (V.scale A H).symm.trans payH
  let δ := 3/2-F.β
  let x := D-1/2
  have dl : 9≤250*δ := by have := F.beta_le_masterHi; dsimp [δ]; grind only
  have dh : 10*δ≤1 := by dsimp [δ]; grind only
  have Apos : 0<A := by dsimp [A]; grind only
  have Aone : A≤1 := by dsimp [A]; grind only
  have Aq : 1-A=q := by dsimp [A]; grind only
  have Γpos : 0<Γ := LeafCore.cutGapPositive δ x s A (mean F.μ L) (mean F.μ H) (q*mean F.μ L) Γ
    dl dh Apos Aone F.hs_pos balance (by rw [Aq]) codeg (by grind only)
    (by dsimp [Γ,δ,x]; rw [Aq]; grind only) nonneg zeroPrices
  have cheap : ∃ i, v i<A := by
    apply Classical.byContradiction; intro none
    have zeros (i) : f i=0 := by
      have ge := Std.not_lt.mp (fun h => none ⟨i,h⟩)
      unfold f posPart; split <;> grind only
    rw [funext zeros] at gam
    change Γ=V.val (fun _ => 0) at gam; rw [V.constVal,Semiring.zero_mul] at gam; grind only
  obtain ⟨u,vu⟩ := cheap
  have lower (i) : cap (color u) i ≤ F.W u i := by
    by_cases ex : m<d i ∧ color i=color u
    · change (if m<d i ∧ color i=color u then 0 else 1)≤_; rw [ite_eq_left ex]; exact (F.feas.2.1 u i).1
    have ij : C u i := by
      by_cases b : d i=m
      · exact openPair _ _ (.inl (by rw [b]; have := hi u; grind only))
      · exact openPair _ _ (.inr (fun eq => ex ⟨Std.lt_of_le_of_ne (lo i) (Ne.symm b),eq.symm⟩))
    have cheapPair : v i<1-v u := by have h := (vb i).2; change v u<1-q at vu; grind only
    change (if m<d i ∧ color i=color u then 0 else 1)≤_
    rw [ite_eq_right ex,(ck.signs.filling F.feas.2.1 u i).1 ij cheapPair]
    exact Std.le_refl _
  have small : mean F.μ (cap (color u))≤D := Std.le_trans (mono F.hp lower) (hi u)
  have rooms := endpoint_shore_rooms_unconditional F.hm F.hp F.one F.feas F.face md endp qp k cut
  have bothRooms : D≤F.profile.capacity₀ k ∧ D≤F.profile.capacity₁ k :=
    ⟨rooms.1 ▸ rooms.2.2.1,rooms.2.1 ▸ rooms.2.2.2⟩
  have oneSmall : F.profile.capacity₀ k=D ∨ F.profile.capacity₁ k=D := by
    cases h : color u <;> rw [h] at small
    · exact .inr (Std.le_antisymm small bothRooms.2)
    · exact .inl (Std.le_antisymm small bothRooms.1)
  have notBoth (h₀ : F.profile.capacity₀ k=D) (h₁ : F.profile.capacity₁ k=D) : False := by
    have topSpoke (i) (t : d i=D) : F.W F.bot i=1 := by
      have upper (j) : F.W i j≤cap (color i) j := by
        change _ ≤ (if m<d j ∧ color j=color i then 0 else 1)
        by_cases ex : m<d j ∧ color j=color i
        · rw [ite_eq_left ex]; apply Std.not_lt.mp; intro e
          exact (cut i j ⟨e,by change m+D<d i+d j; rw [t]; have := ex.1; grind only⟩) ex.2.symm
        · rw [ite_eq_right ex]; exact (F.feas.2.1 i j).2
      have val : mean F.μ (F.W i)=mean F.μ (cap (color i)) := by
        change d i=_
        cases h : color i
        · exact t.trans (cap₁.trans h₁).symm
        · exact t.trans (cap₀.trans h₀).symm
      have atBot := mean_eq_pointwise F.hp upper val F.bot
      rw [F.feas.1 F.bot i,atBot]
      exact ite_eq_right (fun h => (Std.not_lt_of_ge (Std.le_of_eq bot)) h.1)
    have bill : s+q*mean F.μ L ≤ m-(1/2-F.β*s) := by
      rw [←payH]
      have pt (i) : v i*H i≤v i*F.W F.bot i := by
        apply OrderedRing.mul_le_mul_of_nonneg_left _ (vb i).1
        by_cases t : d i=D
        · rw [topSpoke i t]; exact Std.le_of_eq (ite_eq_left t)
        · simpa only [H,indic,t,ite_false] using (F.feas.2.1 _ _).1
      have paid := KKTToSection.paidRow_eq_deg_sub_rowCost F.μ F.W v F.bot
      rw [mr.rows,F.hdens] at paid
      exact Std.le_trans (mono F.hp pt) (Std.le_of_eq paid)
    have moment : (3*x+δ)*s≤(1-A)*x := by
      apply VariationalSelectorBridge.s4_moment_of_paidDegree (x:=F.profile)
        ⟨trivial,fun _ _ h => V.nonneg (fun i => h i trivial)⟩ (fun i _ => hi i) trivial F.hdens endp
        (v_cut:=v) trivial trivial (fun i _ => Aq.symm ▸ (vb i).2) mr.total
      have comm : (fun i => d i*v i) = (fun i => v i*d i) := funext fun _ => CommSemiring.mul_comm _ _
      change mean F.μ (fun i => d i*v i)≤F.β*s; rw [comm,mr.paid]; exact Std.le_refl _
    have smallS := (halfSupportFace_unconditional_laws F).2.2.2.2.2.2.1.2
    change 3*s<1/2 at smallS
    apply LeafCore.cutNotBoth δ x s A (mean F.μ L) (q*mean F.μ L) dl dh Aone
      (by grind only) balance (by rw [Aq]) codeg moment
    dsimp [δ,x]; grind only
  rcases oneSmall with h|h
  · exact .inl ⟨h,Std.lt_of_le_of_ne bothRooms.2 (fun z => notBoth h z.symm)⟩
  · exact .inr ⟨h,Std.lt_of_le_of_ne bothRooms.1 (fun z => notBoth z.symm h)⟩

theorem selected (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) (active : 263/182 < F.β) : HalfSupportSelectedResidual F :=
  selected_of_saturation F unique (endpointSaturation F unique lex active)

/-- `true` is the shore facing the top. Entries on a single exterior shore
are kept unchanged; the color assigned to the bottom has no significance. -/
structure AsymmetricShores (F : HalfSupportFace) (k : Fin F.m → Bool) : Prop where
  xDeg : ∀ i, k i=true → degree F.μ F.W i≤F.profile.t
  xEdge : ∀ i j, k i=true → k j=true → 0<F.W i j →
    degree F.μ F.W i+degree F.μ F.W j≤F.profile.m+F.profile.t
  yEdge : ∀ i j, k i=false → k j=false → 0<F.W i j →
    degree F.μ F.W i+degree F.μ F.W j≤F.profile.m+F.profile.D

def asymmetricMask (F : HalfSupportFace) (k : Fin F.m → Bool) : Mask F.m := fun i j =>
  0<F.W i j ∨ i=F.bot ∨ j=F.bot ∨ k i≠k j

/-- New cross edges and bottom spokes may create tight triangles, but never
one above the original cap. This tests all triples, including repeated cells. -/
theorem asymmetricCarrier (F : HalfSupportFace) {k : Fin F.m → Bool}
    (shore : AsymmetricShores F k) : WeaklySafeCarrier F.μ F.W F.β (asymmetricMask F k) := by
  let d := degree F.μ F.W
  let m := F.profile.m
  let D := F.profile.D
  let t := F.profile.t
  have eq : m+t+D=F.β := by change m+(F.β-m-D)+D=F.β; grind only
  have lo (i) : m≤d i := argMin_le F.hm d i
  have hi (i) : d i≤D := le_argMax F.hm d i
  have bot : d F.bot=m := rfl
  have two : 2*m+D<F.β := faceKKT_twoBottom_unconditional F.hm F.hp F.one F.feas
    F.face F.hs_pos (Std.le_of_eq F.hdens.symm) F.beta_le_masterHi
  have opp : 1<D+t := (halfSupportFace_unconditional_laws F).2.2.2.2.2.2.2.2.2.2.2.1
  have pair (i j) (c : asymmetricMask F k i j) : d i+d j+m≤F.β := by
    rcases c with hit|b|b|diff
    · apply Std.not_lt.mp; intro bad
      obtain ⟨z,iz,jz⟩ := common_of_sum_gt F (i:=i) (j:=j) (show 1<d i+d j by grind only)
      have cap : d i+d j+d z≤F.β := F.feas.2.2 (i,j,z) ⟨hit,jz,F.feas.1 i z ▸ iz⟩
      have := lo z; grind only
    · rw [b,bot]; have := hi j; grind only
    · rw [b,bot]; have := hi i; grind only
    · cases ei : k i <;> cases ej : k j
      all_goals first | exact (diff (ei.trans ej.symm)).elim |
        (have a : d i≤t := shore.xDeg i ei; have b := hi j; grind only) |
        (have a : d j≤t := shore.xDeg j ej; have b := hi i; grind only)
  refine ⟨fun i j h => h.elim (fun p => .inl (F.feas.1 i j ▸ p)) (fun h => h.elim
    (fun b => .inr (.inr (.inl b))) (fun h => h.elim (fun b => .inr (.inl b))
      (fun ne => .inr (.inr (.inr (Ne.symm ne)))))),fun _ _ h => .inl h,?_⟩
  rintro ⟨i,j,z⟩ ⟨ij,jz,zi⟩
  change d i+d j+d z≤F.β
  by_cases ib : i=F.bot
  · rw [ib,bot]; have := pair j z jz; grind only
  by_cases jb : j=F.bot
  · rw [jb,bot]; have := pair z i zi; grind only
  by_cases zb : z=F.bot
  · rw [zb,bot]; exact pair i j ij
  have old {a b} (ha : a≠F.bot) (hb : b≠F.bot) (e : k a=k b) (c : asymmetricMask F k a b) :
      0<F.W a b := c.elim id fun no => no.elim (fun x => (ha x).elim)
        (fun no => no.elim (fun x => (hb x).elim) (fun x => (x e).elim))
  have monochrome (c : Bool) (a : k i=c) (b : k j=c) (h : k z=c) : d i+d j+d z≤F.β :=
    F.feas.2.2 (i,j,z) ⟨old ib jb (a.trans b.symm) ij,old jb zb (b.trans h.symm) jz,
      old zb ib (h.trans a.symm) zi⟩
  have xpair {a b} (ha : a≠F.bot) (hb : b≠F.bot) (ea : k a=true) (eb : k b=true)
      (c : asymmetricMask F k a b) : d a+d b≤m+t := shore.xEdge a b ea eb (old ha hb (ea.trans eb.symm) c)
  have ypair {a b} (ha : a≠F.bot) (hb : b≠F.bot) (ea : k a=false) (eb : k b=false)
      (c : asymmetricMask F k a b) : d a+d b≤m+D := shore.yEdge a b ea eb (old ha hb (ea.trans eb.symm) c)
  cases a : k i <;> cases b : k j <;> cases c : k z
  · exact monochrome _ a b c
  · have := ypair ib jb a b ij; have h : d z≤t := shore.xDeg z c; grind only
  · have := ypair zb ib c a zi; have h : d j≤t := shore.xDeg j b; grind only
  · have := xpair jb zb b c jz; have h := hi i; grind only
  · have := ypair jb zb b c jz; have h : d i≤t := shore.xDeg i a; grind only
  · have := xpair zb ib c a zi; have h := hi j; grind only
  · have := xpair ib jb a b ij; have h := hi z; grind only
  · exact monochrome _ a b c

/-- The two original anchor rows fill every strictly sub-bottom-price column
in the fresh window. In particular their actual paid, not just ordinary,
integrals give zero deficit. -/
theorem asymmetricFilled (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) (ctx : MasterContext F.profile realY0)
    (leaf : Leaf4 F.profile) {k : Fin F.m → Bool} (shore : AsymmetricShores F k) :
    UpperCutoffAndLowerStripBridge.FilledAnchors (profileToUpperPoint F.profile) := by
  let U := profileToUpperPoint F.profile
  let d := degree F.μ F.W
  let q := price F.μ F.w F.bot
  let V := KKTToSection.vertexMoment F.μ F.hp
  have coords := NonStrip.upperCoordinates (halfSupport_to_selected F (selected F unique lex ctx.above)) leaf
  have ud : U.D=F.profile.D := coords.2.1
  have ut : U.t=F.profile.t := coords.2.2.1
  have uc : U.c=F.profile.c := coords.2.2.2.2.1
  obtain ⟨a,j,⟨da,dj,hit⟩,_⟩ := least_occupied_probe F.hm F.hp F.feas F.face F.hdens ctx leaf (fun _ => 0)
  change d a=F.profile.D at da
  change d j=F.profile.t at dj
  have opposite : 1<F.profile.D+F.profile.t := (halfSupportFace_unconditional_laws F).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨b,ab,jb⟩ := common_of_sum_gt F (i:=a) (j:=j) (by change 1<d a+d j; rw [da,dj]; exact opposite)
  have botScore : d a+d j+F.profile.m=F.β := by
    rw [da,dj]; change F.profile.D+(F.β-F.profile.m-F.profile.D)+F.profile.m=F.β; grind only
  have cap : d a+d j+d b≤F.β := F.feas.2.2 (a,j,b) ⟨hit,jb,F.feas.1 a b ▸ ab⟩
  have low : F.profile.m≤d b := argMin_le F.hm d b
  have bid := unique b (show d b=F.profile.m by grind only)
  rw [bid] at ab jb
  have aY : k a=false := by
    cases h : k a; rfl
    have le : d a≤F.profile.t := shore.xDeg a h
    exact ((Std.not_le_of_gt leaf.interior.2) (da ▸ le)).elim
  have jX : k j=true := by
    cases h : k j
    · have h' : d a+d j≤F.profile.m+F.profile.D := shore.yEdge a j aY h hit
      have mt := leaf.interior.1; grind only
    · rfl
  have below := Std.lt_trans F.hβ_lt ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  obtain ⟨w,ck,same,_,_,_,singleton⟩ := weakly_safe_carrier_band_invariance lex F.hp
    (by have := F.hβ_ge; grind only) below F.hdens F.face.balance F.hrows (asymmetricCarrier F shore)
  let v := price F.μ w
  have bq : v F.bot=q := singleton F.bot unique
  have vb (i) : v i≤q := bq ▸ freshBottomCeiling F unique ck.signs (fun _ => .inr (.inl rfl)) i
  have cheapA : v a≤1-q := by have z := ck.signs.occupied a F.bot ab; change v a+v F.bot≤1 at z; grind only
  have cheapJ : v j≤1-q := by have z := ck.signs.occupied j F.bot jb; change v j+v F.bot≤1 at z; grind only
  have covered (i) (sub : v i<q) : F.W a i+F.W j i=1 := by
    have off : F.profile.m<d i := Std.lt_of_le_of_ne (argMin_le F.hm d i) (fun e =>
      (Std.ne_of_lt sub) ((congrArg v (unique i e.symm)).trans bq))
    have disj := (KKTToSection.unconditional_exterior_disjoint F.μ F.W F.β F.feas.1 F.feas.2.1
      F.feas.2.2 hit (i:=i) (by change F.β<d a+d j+d i; grind only)).2
    cases h : k i
    · have cross : asymmetricMask F k j i := .inr (.inr (.inr (fun eq => by rw [jX,h] at eq; contradiction)))
      have full := (ck.signs.filling F.feas.2.1 j i).1 cross (show v i<1-v j by grind only)
      have nn := (F.feas.2.1 a i).1; grind only
    · have cross : asymmetricMask F k a i := .inr (.inr (.inr (fun eq => by rw [aY,h] at eq; contradiction)))
      have full := (ck.signs.filling F.feas.2.1 a i).1 cross (show v i<1-v a by grind only)
      have nn := (F.feas.2.1 j i).1; grind only
  have rows (i) : V.val (fun z => v z*F.W i z)=d i-F.profile.c := by
    change mean F.μ _=_
    rw [KKTToSection.paidRow_eq_deg_sub_rowCost,ck.rowConst,F.hdens,same]; rfl
  have bal : V.val v=3*U.s := ck.balance.trans (congrArg (3*·) same)
  refine ⟨Fin F.m,V.asTests,v,F.W a,F.W j,KKTToSection.vertexMoment_mass F.μ F.hp F.one,
    bal,da.trans ud.symm,dj.trans ut.symm,?_,?_,fun _ => True,?_,fun i _ => ⟨vb i,covered i⟩⟩
  · change V.val _=U.D-U.c; rw [rows,da,ud,uc]
  · change V.val _=U.t-U.c; rw [rows,dj,ut,uc]
  · intro f z h
    have eq : MarkedToLP.masked (fun _ : Fin F.m => True) f=f := by funext i; simp [MarkedToLP.masked]
    rw [eq]; exact h

section Physical
open StepKKTToLeaf4MiddleShort StepKKTToLeaf4MiddleShort.StepKKTMiddleShortContext
variable {n : Nat} (C : StepKKTMiddleShortContext n)

private theorem physicalMiss {U : Leaf4UpperCutoff.Point R}
    (bb : U.b=C.b) (ww : U.w=C.wM) (qq : U.Q=C.Q) (cc : U.C=C.C_phys)
    (ee : U.e=C.e_π) (aa : U.alpha=C.α_phys) (high : C.β<3*C.t) (qa : C.Q<C.α_phys) :
    Leaf4UpperCutoff.Miss U C.δ := by
  have pay := C.spoke_payments (S:=C.b+C.e_π+C.δ) (H:=0) (B:=0)
    (fun _ _ h j e => C.high_HB_spoke_floor high h j.1 e) (fun i _ => C.L_pi_nonneg i) (fun i _ => C.L_pi_nonneg i)
  have ext : C.δ≤C.C_phys-C.b-C.e_π := by
    have le : C.b*(C.b+C.e_π+C.δ)≤C.b*C.C_phys := by grind only
    have l := (Field.IsOrdered.mul_le_mul_iff_of_pos_left C.b_pos).mp le; grind only
  obtain ⟨h,j,edge,hh,hj⟩ := C.exists_HB_pair
  have bottom : C.δ≤C.b-C.e_π := by have := C.high_HB_spoke_floor high hh hj edge; have := C.L_pi_le_b h; have := C.L_pi_le_b j; grind only
  have wpart := C.w_partition
  have nn := C.w_c_nonneg
  have cash := C.high_cash high
  have bc : C.e_π≤C.bridgeFloor :=
    maxR_ge_right _ _
  have tf₁ : C.α_phys-C.Q≤C.topFloor := by
    unfold topFloor; rw [ite_eq_left qa]; exact Std.le_trans (maxR_ge_left _ _) (maxR_ge_right _ _)
  have tf₂ : C.e_π≤C.topFloor := by
    unfold topFloor; rw [ite_eq_left qa]; exact Std.le_trans (maxR_ge_right _ _) (maxR_ge_right _ _)
  have w := OrderedRing.mul_le_mul_of_nonneg_right bc nn
  have t₁ := OrderedRing.mul_le_mul_of_nonneg_left tf₁ C.Q_nonneg
  have t₂ := OrderedRing.mul_le_mul_of_nonneg_left tf₂ C.Q_nonneg
  have ew := congrArg (C.e_π*·) wpart
  constructor
  · exact C.δ_nonneg
  · rwa [cc,bb,ee]
  · rwa [bb,ee]
  · rw [cc,ee]; grind only
  · rw [ww]; grind only
  · rw [bb,ee,cc,qq,aa,ww]; grind only
  · rw [bb,ee,cc,qq,ww]; grind only

private def lamMass (P : Fin n → Prop) : R := mean C.μ fun i => if P i then C.q-C.p i else 0

private theorem anchor_bills (qa : C.Q<C.α_phys) :
    C.T*C.α_phys≤C.A*lamMass C C.isH ∧
      (C.T/C.A)*(C.s+C.b-C.δ)≤lamMass C C.isH+lamMass C C.isB := by
  let V := KKTToSection.vertexMoment C.μ C.hp
  have payBridge : C.b+C.w_c≤mean C.μ (fun i => C.p i*C.indV C.isB i) := by
    rw [C.pi_integral]
    change tripleIntegral C.wt (C.indT C.isU)+tripleIntegral C.wt (C.indT C.isW_cen)≤_
    unfold tripleIntegral; rw [←fsum_add]
    apply fsum_mono; intro i; rw [←fsum_add]; apply fsum_mono; intro j; rw [←fsum_add]
    apply fsum_mono; intro k
    let z : Triple n := (i,j,k)
    have atom : C.wt z*(C.indT C.isU z)+C.wt z*(C.indT C.isW_cen z)=
        C.wt z*(C.indT C.isU z+C.indT C.isW_cen z) := by grind only
    change C.wt z*(C.indT C.isU z)+C.wt z*(C.indT C.isW_cen z)≤_
    rw [atom]
    by_cases hw : 0<C.wt z
    · apply OrderedRing.mul_le_mul_of_nonneg_left _ (C.wt_nonneg z)
      have nn (a) : 0≤C.indV C.isB a := by unfold indV; split <;> grind only
      have ni := nn i; have nj := nn j; have nk := nn k
      change C.indT C.isU z+C.indT C.isW_cen z≤C.indV C.isB i+C.indV C.isB j+C.indV C.isB k
      by_cases mix : C.isU z
      · have nc : ¬C.isW_cen z := fun a => a.1.1 mix
        rw [show C.indT C.isU z=1 from ite_eq_left mix,show C.indT C.isW_cen z=0 from ite_eq_right nc]
        rcases C.isU_slots hw mix with ⟨_,⟨_,b⟩|⟨b,_⟩⟩|⟨_,⟨_,b⟩|⟨b,_⟩⟩|⟨_,⟨_,b⟩|⟨b,_⟩⟩
        all_goals have e : C.indV C.isB _=1 := ite_eq_left b; grind only
      · rw [show C.indT C.isU z=0 from ite_eq_right mix]
        by_cases cen : C.isW_cen z
        · rw [show C.indT C.isW_cen z=1 from ite_eq_left cen]
          rcases cen.2 with b|b|b
          all_goals have e : C.indV C.isB _=1 := ite_eq_left b; grind only
        · rw [show C.indT C.isW_cen z=0 from ite_eq_right cen]; grind only
    · have z0 : C.wt z=0 := Std.le_antisymm (Std.not_lt.mp hw) (C.wt_nonneg z)
      change C.wt z*_≤C.wt z*_; rw [z0]; grind only
  have cheap {P : Fin n → Prop} (hyp : ∀ i, P i → C.p i≤C.A) :
      C.T*mean C.μ (fun i => C.p i*C.indV P i) ≤ C.A*lamMass C P := by
    let f := fun i => if P i then C.q-C.p i else 0
    change C.T*V.val _≤C.A*V.val f
    rw [←V.scale,←V.scale]; apply V.mono; intro i
    by_cases h : P i
    · rw [show C.indV P i=1 from ite_eq_left h,show f i=C.q-C.p i from ite_eq_left h]
      have le := OrderedRing.mul_le_mul_of_nonneg_left (hyp i h) (Std.le_of_lt C.q_pos)
      dsimp only [T,A] at le ⊢; grind only
    · rw [show C.indV P i=0 from ite_eq_right h,show f i=0 from ite_eq_right h]; grind only
  have h := cheap (fun _ => C.top_price_le_A_of_Q_lt_alpha qa)
  rw [C.pi_H_eq] at h
  have j := cheap (fun _ => Leaf4MiddleShortRemainder.bridgeCheap C)
  have pj := OrderedRing.mul_le_mul_of_nonneg_left payBridge C.T_nonneg
  obtain ⟨u,du⟩ := C.hD_attained
  have alpha : C.α_phys≤C.a := by
    have := C.top_L_pi_ge_alpha_sub_Q du; have := C.L_pi_le_b u; dsimp only [a]; grind only
  refine ⟨Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left alpha C.T_nonneg) h,?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right C.A_pos).mp
  have div := Field.div_mul_cancel (x:=C.T) (Ne.symm (Std.ne_of_lt C.A_pos))
  have part := C.mass_partition; have w := C.w_partition
  have rewrite : (C.T/C.A)*(C.s+C.b-C.δ)*C.A=(C.s+C.b-C.δ)*C.T := by
    calc
      _ = (C.s+C.b-C.δ)*((C.T/C.A)*C.A) := by grind only
      _ = _ := by rw [div]
  rw [rewrite]
  have e : C.s+C.b-C.δ=C.a+(C.b+C.w_c) := by dsimp only [a]; grind only
  rw [e]; grind only

open Leaf4RawBills SupportIndexedMarkLawsAndMoments

private theorem physicalPrices {U : Leaf4UpperCutoff.Point R}
    (us : U.s=C.s) (ub : U.b=C.b) (uA : U.A=C.A) (uq : U.q=C.q) (uE : U.E=C.E_phys)
    (high : C.β<3*C.t) (qa : C.Q<C.α_phys) (k : Fin n → Bool)
    (xdeg : ∀ i, k i=true → C.d i≤C.t)
    (xedge : ∀ i j, k i=true → k j=true → 0<C.W i j → C.d i+C.d j≤C.m+C.t)
    (yedge : ∀ i j, k i=false → k j=false → 0<C.W i j → C.d i+C.d j≤C.m+C.D)
    (faces : ∀ i, k i=true → ∃ j, C.isH j ∧ 0<C.W j i) :
    UpperCutoffAndLowerStripBridge.FreshPrices U := by
  have cheap {i j l : Fin n} (wt : 0<C.wt (i,j,l)) : C.p i≤C.A ∨ C.p j≤C.A ∨ C.p l≤C.A := by
    obtain ⟨ij,jl,li⟩ := C.wt_pos_occ wt
    have tight : C.d i+C.d j+C.d l=C.β := C.wt_pos_sum wt
    have de := C.Dtm_eq_β
    have top {a b c} (ax : k a=true) (bx : k b=true) (ab : 0<C.W a b)
        (sum : C.d a+C.d b+C.d c=C.β) : C.p c≤C.A :=
      C.top_price_le_A_of_Q_lt_alpha qa (show C.d c=C.D by
        have := xedge a b ax bx ab; have := C.hD_ge c; grind only)
    have bridge {a b c} (ay : k a=false) (by' : k b=false) (cx : k c=true) (ab : 0<C.W a b)
        (sum : C.d a+C.d b+C.d c=C.β) : C.p c≤C.A :=
      Leaf4MiddleShortRemainder.bridgeCheap C ⟨by have := yedge a b ay by' ab; have := xdeg c cx; grind only,
        faces c cx⟩
    cases a : k i <;> cases b : k j <;> cases c : k l
    · have := yedge i j a b ij; have := yedge j l b c jl; have := yedge l i c a li; grind only
    · exact .inr (.inr (bridge a b c ij tight))
    · exact .inr (.inl (bridge c a b li (by grind only)))
    · exact .inl (top b c jl (by grind only))
    · exact .inl (bridge b c a jl (by grind only))
    · exact .inr (.inl (top c a li (by grind only)))
    · exact .inr (.inr (top a b ij tight))
    · exact .inr (.inr (top a b ij tight))
  have arrange (τ : PosSupp C.w) :
      ∃ z : Mark (Fin n), IsSlotPerm τ.val z ∧ z.kind.b=C.indT C.isU τ.val ∧
        (z.kind=.mixed → C.p z.l=C.q) ∧ (z.kind≠.mixed → C.p z.i≤C.A ∨ C.p z.j≤C.A ∨ C.p z.l≤C.A) := by
    rcases τ with ⟨⟨i,j,l⟩,wt⟩
    by_cases mix : C.isU (i,j,l)
    · have ind : C.indT C.isU (i,j,l)=1 := ite_eq_left mix
      rcases mix with a|b|c
      · exact ⟨⟨.mixed,j,l,i⟩,.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))),ind.symm,fun _ => C.hL_sat i a,
          fun no => (no rfl).elim⟩
      · exact ⟨⟨.mixed,l,i,j⟩,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))),ind.symm,fun _ => C.hL_sat j b,
          fun no => (no rfl).elim⟩
      · exact ⟨⟨.mixed,i,j,l⟩,.inl ⟨rfl,rfl,rfl⟩,ind.symm,fun _ => C.hL_sat l c,
          fun no => (no rfl).elim⟩
    · exact ⟨⟨.ordinary,i,j,l⟩,.inl ⟨rfl,rfl,rfl⟩,(show C.indT C.isU (i,j,l)=0 from ite_eq_right mix).symm,
        fun h => by contradiction,fun _ => cheap wt⟩
  let mark := fun τ => (arrange τ).choose
  let I := posSuppIntegral C.w
  let g := fun i => excess U.A (C.p i)
  have paid (i) : C.p i*g i=posR (C.p i-C.A) := by
    dsimp only [g]; rw [uA]
    exact (priceIdentities C.A_pos (show C.A+C.q=1 by unfold A; grind only)
      (show C.A≤C.q by have := C.hq_bounds.1; unfold A; grind only) (C.p_nonneg i) (C.hp_le i)).2.2.2.2
  have val : I (fun i => (mark i).total g)=U.E := by
    rw [show (fun i => (mark i).total g)=(fun i => slots i.val g) from
      funext (fun i => (arrange i).choose_spec.1.total_eq g)]
    exact ((posSuppIntegral_lift C.wt_nonneg (fun τ => slots τ g)).1.trans (C.pi_integral g).symm).trans
      ((congrArg (mean C.μ) (funext paid)).trans uE.symm)
  refine ⟨Fin n,PosSupp C.w,posSuppTestIntegral C.w,mark,C.p,?_,?_,val,
    fun i => Std.le_trans (C.hp_le i) (Std.le_of_eq uq.symm),fun _ => True,?_,?_⟩
  · exact ((posSuppIntegral_lift C.wt_nonneg (fun _ => 1)).1.trans C.total_wt).trans us.symm
  · change I (fun i => (mark i).kind.b)=U.b
    rw [show (fun i => (mark i).kind.b)=(fun i => C.indT C.isU i.val) from
      funext fun i => (arrange i).choose_spec.2.1]
    exact (posSuppIntegral_lift C.wt_nonneg (C.indT C.isU)).1.trans ub.symm
  · intro f v h
    have eq : MarkedToLP.masked (fun _ : PosSupp C.w => True) f=f := by funext i; simp [MarkedToLP.masked]
    rw [eq]; exact h
  · intro τ _
    have h := (arrange τ).choose_spec
    obtain ⟨ij,il,jl⟩ := h.1.occupied_edges C.symW (C.wt_pos_occ τ.property)
    exact ⟨⟨C.face.signs.occupied _ _ ij,C.face.signs.occupied _ _ il,C.face.signs.occupied _ _ jl⟩,
      fun mix => (h.2.2.1 mix).trans uq.symm,fun nm => uA.symm ▸ h.2.2.2 nm⟩
end Physical

open MarkedToLP (Typical PositiveMean kernel starTests)
open MarkedGraphonToUpperCutoffLawsV2 (AnchorThresholdGraphon AsymmetricCutPartition asymmetricCut_of_anchorThresholds)

structure WidthLevels (F : HalfSupportFace) : Prop where
  bounds : 1/2≤(profileToUpperPoint F.profile).q ∧ (profileToUpperPoint F.profile).q<1
  bottom : mean F.μ (fun i => if degree F.μ F.W i=F.profile.m then price F.μ F.w i else 0) =
    (profileToUpperPoint F.profile).b
  top : mean F.μ (fun i => if degree F.μ F.W i=F.profile.D then price F.μ F.w i else 0) =
    (profileToUpperPoint F.profile).a
  topSpoke : ∀ i, degree F.μ F.W i=F.profile.D → 0<F.W i F.bot

/-- Convert the strict scalar anchor tests to a partition of the original finite
kernel. The uncentered old-triple mass is an admissible miss, so it is bounded
by the greatest miss used by the numerical test. -/
theorem shores_of_guards (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile) :
    let U := profileToUpperPoint F.profile
    U.beta<3*U.t → U.Q<U.alpha → 2*U.A*U.K<U.T*U.alpha → ∀ z,
      (∀ y, Leaf4UpperCutoff.Miss U y → y≤z) →
      U.Zt+3*U.K+U.V/U.M<(U.T/U.A)*(U.s+U.b-z) →
      U.Zt+3*U.K+2*U.V/U.M-U.A*U.M<(U.T/U.A)*(U.s+U.b-z) →
      ∃ k : Fin F.m → Bool, AsymmetricShores F k ∧
        (∀ i, k i=true → ∃ h, degree F.μ F.W h=F.profile.D ∧ 0<F.W h i) ∧
        UpperCutoffAndLowerStripBridge.FreshPrices U ∧ WidthLevels F := by
  intro U high qa trigger z greatest threshold₁ threshold₂
  obtain ⟨C,cμ,cW,cw,cβ,cm,cD,_cb,cq,half,blk⟩ :=
    StepKKTToLeaf4MiddleShort.context_of_half_face F.equalRowCost F.hdens ctx leaf
      (fun i h => congrArg (price F.μ F.w) (unique i h))
  let d := degree F.μ F.W
  have cd (i) : C.d i=d i := by change degree C.μ C.W i=degree F.μ F.W i; rw [cμ,cW]
  have cp (i) : C.p i=price F.μ F.w i := by change price C.μ C.w i=_; rw [cμ,cw]
  change C.m=F.profile.m at cm
  change C.D=F.profile.D at cD
  change C.q=F.profile.star.q at cq
  have cs : C.s=F.profile.s := congrArg totalMarkedMass cw
  have ct : C.t=F.profile.t := by
    change C.β-C.D-C.m=F.β-F.profile.m-F.profile.D; rw [cβ,cm,cD]; grind only
  have cc : C.c=F.profile.c := by
    change C.ρ-C.β*C.s=1/2-F.β*F.profile.s; rw [half,cβ,cs]
  have masses := C.face_profile_masses
  have b : U.b=C.b := by
    have h := masses.2.2.1
    change massU _ C.μ C.W C.w = C.b at h; rw [cμ,cW,cw] at h; exact h
  have w : U.w=C.wM := by
    have h := masses.2.2.2.2.2
    change massW _ C.μ C.W C.w = C.wM at h; rw [cμ,cW,cw] at h; exact h
  have coords := NonStrip.upperCoordinates (halfSupport_to_selected F (selected F unique lex ctx.above)) leaf
  have ud : U.D=C.D := coords.2.1.trans cD.symm
  have ut : U.t=C.t := coords.2.2.1.trans ct.symm
  have um : U.m=C.m := coords.2.2.2.1.trans cm.symm
  have uc : U.c=C.c := coords.2.2.2.2.1.trans cc.symm
  have ub : U.beta=C.β := coords.1.trans cβ.symm
  have uQ : U.Q=C.Q := by
    have h := masses.2.2.2.1
    change massQ _ C.μ C.W C.w = C.Q at h; rw [cμ,cW,cw] at h; exact coords.2.2.2.2.2.1.trans h
  have ua : U.alpha=C.α_phys := coords.2.2.2.2.2.2.1.trans (by
    change F.profile.D-F.profile.c-F.profile.s=C.D-C.c-C.s; rw [cD,cc,cs])
  have uA : U.A=C.A := congrArg (1-·) cq.symm
  have uT : U.T=C.T := congrArg (fun y : R => 2*y-1) cq.symm
  have uC : U.C=C.C_phys := by change U.m-U.c=C.m-C.c; rw [um,uc]
  have ug : U.g=C.dg := by change F.profile.D+F.profile.t-1=C.D+C.t-2*C.ρ; rw [ct,cD,half]; grind only
  have uδ : U.d=C.u := congrArg (3/2-·) cβ.symm
  have us : U.s=C.s := cs.symm
  have ue : U.e=C.e_π := by change U.g-2*U.d*U.s=C.dg-2*C.u*C.s; rw [ug,uδ,us]
  have uK : U.K=C.eLam := by
    change U.A*U.g-2*U.d*U.s=C.A*C.dg-2*C.u*C.s-2*C.q*(C.ρ-1/2)
    rw [uA,ug,uδ,us,half]; grind only
  have uV : 0≤U.V := by
    have h := C.V_0_nonneg; rw [C.V_0_eq] at h
    have val := coords.2.2.2.2.2.2.2
    change U.V=_ at val; rw [val]
    change 0≤(C.q-3*C.s)*(C.D-C.ρ)-(3*C.ρ-C.β)*C.s at h
    rw [cq,cs,cD,half,cβ] at h
    change 0≤F.profile.star.q*(F.profile.D-1/2)-(3*(F.profile.D-1/2)+(3/2-F.β))*F.profile.s
    grind only
  have highC : C.β<3*C.t := by rwa [←ub,←ut]
  have qaC : C.Q<C.α_phys := by rwa [←uQ,←ua]
  have miss := physicalMiss C b w uQ uC ue ua highC qaC
  have yz := greatest _ miss
  obtain ⟨hb,both⟩ := anchor_bills C qaC
  have h₂ : (U.T/U.A)*(U.s+U.b-z) ≤ lamMass C C.isH+lamMass C C.isB := by
    rw [uT,uA,us,b]; apply Std.le_trans _ both
    have pos := OrderedRing.mul_nonneg C.T_nonneg (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr C.A_pos))
    rw [←Field.div_eq_mul_inv] at pos; exact OrderedRing.mul_le_mul_of_nonneg_left (by grind only) pos
  have h₁ : 2*U.K<lamMass C C.isH := by
    rw [←uT,←ua,←uA] at hb
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (uA ▸ C.A_pos)).mp
    have := Std.lt_of_lt_of_le trigger hb; grind only
  let pm := face_positiveMean F.hm F.hp F.one F.W F.β F.w
  let cell (i : Fin F.m) : Typical F.profile := ⟨i,trivial⟩
  let V := KKTToSection.vertexMoment F.μ F.hp
  have eval (f : Typical F.profile → R) :
      (starTests F.profile pm).has f (mean F.μ (fun i => f (cell i))) :=
    ⟨fun i => f (cell i),trivial,rfl,fun _ => rfl⟩
  have test (f : Typical F.profile → R) {v : R} (e : mean F.μ (fun i => f (cell i))=v) :
      (starTests F.profile pm).has f v := e ▸ eval f
  let H (i : Typical F.profile) := decide (C.isH i.val)
  let J (i : Typical F.profile) := decide (C.isB i.val)
  have lam (P : Fin F.m → Prop) : mean F.μ (fun i => if decide (P i)=true then U.q-price F.μ F.w i else 0)=
      lamMass C P := by
    unfold lamMass; rw [cμ]; apply congrArg (mean F.μ); funext i
    change (if decide (P i)=true then F.profile.star.q-price F.μ F.w i else 0)=_
    rw [cp,cq]; by_cases h : P i <;> simp [h]
  have row (i : Fin F.m) : mean F.μ (fun j => (U.q-price F.μ F.w j)*F.W i j)=U.c-U.A*d i := by
    have h := C.lambda_row i; rw [uA,uc,←cd]
    change (mean C.μ (fun j => C.W i j*(C.q-C.p j)))=C.c-C.A*C.d i at h
    rw [←h,cμ,cW]; apply congrArg (mean F.μ); funext j
    rw [cq,cp]; exact CommSemiring.mul_comm _ _
  let G : AnchorThresholdGraphon F.profile pm := {
    W := kernel F.profile, inH := H, inJ := J, H_lam := lamMass C C.isH, J_lam := lamMass C C.isB,
    W_eq := rfl, symm := fun i j => F.feas.1 i.val j.val, box := fun i j => F.feas.2.1 i.val j.val,
    degBounds := fun i => by
      change U.m≤d i.val ∧ d i.val≤U.D
      have a : C.m≤C.d i.val := C.hm_le _
      have b : C.d i.val≤C.D := C.hD_ge _
      exact ⟨Std.le_trans (Std.le_of_eq um) (Std.le_trans a (Std.le_of_eq (cd _))),
        Std.le_trans (Std.le_of_eq (cd _).symm) (Std.le_trans b (Std.le_of_eq ud.symm))⟩,
    priceBounds := fun i => ⟨(F.face.prices i.val).1,priceCeiling F unique i.val⟩,
    botSat := fun i h => congrArg (price F.μ F.w) (unique i.val (h.trans (um.trans cm))),
    triCap := fun a b c ab bc ac => ub.symm ▸ cβ.symm ▸ F.feas.2.2 (a.val,b.val,c.val)
      ⟨ab,bc,F.feas.1 a.val c.val ▸ ac⟩,
    oneMeas := test _ (KKTToSection.vertexMoment_mass F.μ F.hp F.one),
    degMeas := test _ F.hdens, priceMeas := test _ F.face.balance,
    paidDegMeas := test _ (by rw [ub,cβ]; exact F.face.paid),
    disjHJ := fun _ h => (Std.ne_of_lt C.t_lt_D) ((_root_.of_decide_eq_true h.2).1.symm.trans (_root_.of_decide_eq_true h.1)),
    degH := fun i h => (cd i.val).symm.trans ((_root_.of_decide_eq_true h).trans ud.symm),
    degJ := fun i h => (cd i.val).symm.trans ((_root_.of_decide_eq_true h).1.trans ut.symm),
    jHasH := fun i h => by
      obtain ⟨j,hj,e⟩ := (_root_.of_decide_eq_true h).2
      refine ⟨cell j,decide_eq_true hj,?_⟩
      change 0<F.W j i.val
      exact (congrArg (fun w : Kernel F.m R => w j i.val) cW) ▸ e,
    lamH := test _ (lam _), lamJ := test _ (lam _), rowDeg := fun _ _ => eval _,
    rowLamAnchor := fun i _ => test _ (row i.val),
    rowLamLower := fun i _ => ⟨_,test _ (row i.val),Std.le_refl _⟩,
    measH := fun _ _ => ⟨_,eval _⟩, measJ := fun _ _ => ⟨_,eval _⟩, measTail := fun _ _ _ => ⟨_,eval _⟩,
    threshH := h₁, thresh1 := Std.lt_of_lt_of_le threshold₁ h₂, thresh2 := Std.lt_of_lt_of_le threshold₂ h₂ }
  have Apos : 0<U.A := uA ▸ C.A_pos
  have Knn : 0≤U.K := uK ▸ C.eLam_nonneg
  have mt : U.m<U.t := by rw [um,ut]; exact C.m_lt_t
  have tD : U.t<U.D := by rw [ut,ud]; exact C.t_lt_D
  have opp : 1<U.D+U.t := by rw [ud,ut]; exact C.Dt_gt_one
  let P := asymmetricCut_of_anchorThresholds Apos Knn uV mt tD opp high G
  let k := fun i => P.inX (cell i)
  have inY (i) (off : d i≠F.profile.m) (y : k i=false) : P.inY (cell i)=true := by
    rcases P.partCover (cell i) with b|x|h
    · exact (off (((P.botIff _).mp b).trans (um.trans cm))).elim
    · change k i=true at x; rw [y] at x; contradiction
    · exact h
  have old {i j} (e : 0<F.W i j) : 0<P.W (cell i) (cell j) := by rw [P.W_eq]; exact e
  have shore : AsymmetricShores F k := by
    refine ⟨fun i h => (ct ▸ ut ▸ P.xDegCap (cell i) h),fun i j a b e => ?_,fun i j a b e => ?_⟩
    · have h := P.xEdgeCap (cell i) (cell j) a b (old e)
      rw [show (profileToUpperPoint F.profile).m=F.profile.m from um.trans cm,
        show (profileToUpperPoint F.profile).t=F.profile.t from ut.trans ct] at h; exact h
    · by_cases bi : d i=F.profile.m
      · change d i+d j≤_; rw [bi]; have ubnd : d j≤F.profile.D := le_argMax F.hm d j; grind only
      by_cases bj : d j=F.profile.m
      · change d i+d j≤_; rw [bj]; have ubnd : d i≤F.profile.D := le_argMax F.hm d i; grind only
      have h := P.yEdgeCap (cell i) (cell j) (inY i bi a) (inY j bj b) (old e)
      rw [show (profileToUpperPoint F.profile).m=F.profile.m from um.trans cm,
        show (profileToUpperPoint F.profile).D=F.profile.D from ud.trans cD] at h; exact h
  have faces (i) (h : k i=true) : ∃ a, d a=F.profile.D ∧ 0<F.W a i := by
    change decide (_ ∧ ∃ a : Typical F.profile, G.inH a=true ∧ 0<G.W a (cell i))=true at h
    obtain ⟨a,ha,e⟩ := (_root_.of_decide_eq_true h).2
    exact ⟨a.val,(G.degH a ha).trans (ud.trans cD),e⟩
  refine ⟨k,shore,faces,physicalPrices C us b uA cq.symm ?_ highC qaC k ?_ ?_ ?_ ?_,?_⟩
  · change 3*U.s-U.A+(U.c-U.q*U.m)=C.E_phys
    rw [us,uA,uc,um,show U.q=C.q from cq.symm,C.E_phys_eq,C.Γ_phys_eq,blk]; grind only
  · intro i hi; rw [cd i,ct]; exact shore.xDeg i hi
  · intro i j hi hj e; rw [cd i,cd j,cm,ct]; rw [cW] at e; exact shore.xEdge i j hi hj e
  · intro i j hi hj e; rw [cd i,cd j,cm,cD]; rw [cW] at e; exact shore.yEdge i j hi hj e
  · intro i hi; obtain ⟨j,dj,e⟩ := faces i hi
    refine ⟨j,?_,?_⟩
    · change C.d j=C.D; rw [cd,cD]; exact dj
    · rwa [cW]
  · have band {P : Fin F.m → Prop} {e : R} (lev : ∀ i, P i ↔ d i=e) :
        mean F.μ (fun i => if d i=e then price F.μ F.w i else 0)=mean C.μ (fun i => C.p i*C.indV P i) := by
      rw [cμ]; apply congrArg (mean F.μ); funext i
      by_cases h : d i=e
      · simp [StepKKTToLeaf4MiddleShort.StepKKTMiddleShortContext.indV,h,(lev i).mpr h,cp,Semiring.mul_one]
      · have no : ¬P i := fun a => h ((lev i).mp a)
        simp [StepKKTToLeaf4MiddleShort.StepKKTMiddleShortContext.indV,h,no,Semiring.mul_zero]
    constructor
    · change 1/2≤F.profile.star.q ∧ F.profile.star.q<1
      rw [←cq]; exact C.hq_bounds
    · exact (band (P:=C.isL) (fun i => by change C.d i=C.m ↔ _; rw [cd,cm])).trans (C.pi_L_eq.trans b.symm)
    · apply (band (P:=C.isH) (fun i => by change C.d i=C.D ↔ _; rw [cd,cD])).trans
      apply C.pi_H_eq.trans; change C.b+C.Q=U.s-U.w
      rw [us,w]; have := C.mass_partition; grind only
    · intro i hi; apply Std.not_le.mp; intro miss
      have hh : C.isH i := by change C.d i=C.D; rw [cd,cD]; exact hi
      have val := C.top_L_pi_ge_alpha_sub_Q hh
      have zero : C.L_pi i=0 := by
        change mean C.μ _=0
        rw [show (fun j => C.p j*C.indV C.isL j*C.W i j)=(fun _ => 0) from ?_]
        · change (KKTToSection.vertexMoment C.μ C.hp).val (fun _ => 0)=0
          rw [Leaf4RawBills.Moment.constVal,Semiring.zero_mul]
        · funext j
          by_cases h : C.isL j
          · have eq := unique j ((cd j).symm.trans (h.trans cm))
            have z : F.W i F.bot=0 := Std.le_antisymm miss (F.feas.2.1 _ _).1
            rw [cW,eq,z,Semiring.mul_zero]
          · simp [StepKKTToLeaf4MiddleShort.StepKKTMiddleShortContext.indV,h,Semiring.mul_zero,Semiring.zero_mul]
      grind only

-- Use an existing five-element type as labels. These label vertices, not marks.
private abbrev Role := Leaf4RawBills.Kind
local notation "rBot" => Leaf4RawBills.Kind.mixed
local notation "rXt" => Leaf4RawBills.Kind.wing
local notation "rXr" => Leaf4RawBills.Kind.center
local notation "rYd" => Leaf4RawBills.Kind.ordinary
local notation "rYr" => Leaf4RawBills.Kind.flat

private def role (F : HalfSupportFace) (k : Fin F.m → Bool) (i : Fin F.m) : Role :=
  if i=F.bot then rBot else if k i then (if degree F.μ F.W i=F.profile.t then rXt else rXr)
    else if degree F.μ F.W i=F.profile.D then rYd else rYr

private def Shape (a b c : Role) : Prop :=
  ((a=rBot ∧ b=rXt ∧ c=rYd) ∨ (a=rBot ∧ b=rYd ∧ c=rXt) ∨
    (b=rBot ∧ a=rXt ∧ c=rYd) ∨ (b=rBot ∧ a=rYd ∧ c=rXt) ∨
    (c=rBot ∧ a=rXt ∧ b=rYd) ∨ (c=rBot ∧ b=rXt ∧ a=rYd)) ∨
  ((a=rYd ∧ b=rXr ∧ c=rXr) ∨ (b=rYd ∧ a=rXr ∧ c=rXr) ∨ (c=rYd ∧ a=rXr ∧ b=rXr)) ∨
  ((a=rXt ∧ b=rYr ∧ c=rYr) ∨ (b=rXt ∧ a=rYr ∧ c=rYr) ∨ (c=rXt ∧ a=rYr ∧ b=rYr))

private theorem carrierShape (F : HalfSupportFace) (unique : UniqueBottom F)
    (leaf : Leaf4 F.profile) {k : Fin F.m → Bool} (sh : AsymmetricShores F k)
    (high : F.β<3*F.profile.t) {i j l : Fin F.m}
    (atom : CarrierTight F.μ F.W F.β (asymmetricMask F k) (i,j,l)) :
    Shape (role F k i) (role F k j) (role F k l) := by
  let d := degree F.μ F.W
  let m := F.profile.m
  let t := F.profile.t
  let D := F.profile.D
  have sum : m+t+D=F.β := by change m+(F.β-m-D)+D=F.β; grind only
  have mt : m<t := leaf.interior.1
  have tD : t<D := leaf.interior.2
  have lo (x) : m≤d x := argMin_le F.hm d x
  have hi (x) : d x≤D := le_argMax F.hm d x
  have bot : d F.bot=m := rfl
  have gt {a} (ne : a≠F.bot) : m<d a :=
    Std.lt_of_le_of_ne (lo a) (fun h => ne (unique a h.symm))
  obtain ⟨⟨ij,jl,li⟩,tight⟩ := atom
  change d i+d j+d l=F.β at tight
  have edges {a b} (c : asymmetricMask F k a b) (e : k a=k b) (ha : a≠F.bot) (hb : b≠F.bot) :
      0<F.W a b := c.elim id fun z => z.elim (fun h => (ha h).elim)
        (fun z => z.elim (fun h => (hb h).elim) (fun n => (n e).elim))
  have xx {a b} (c : asymmetricMask F k a b) (x : k a=true) (y : k b=true) (na : a≠F.bot) (nb : b≠F.bot) :
      d a+d b≤m+t := sh.xEdge a b x y (edges c (x.trans y.symm) na nb)
  have yy {a b} (c : asymmetricMask F k a b) (x : k a=false) (y : k b=false) (na : a≠F.bot) (nb : b≠F.bot) :
      d a+d b≤m+D := sh.yEdge a b x y (edges c (x.trans y.symm) na nb)
  have mixed {a b} (eq : d a+d b+m=F.β) (c : asymmetricMask F k a b) :
      (role F k a=rXt ∧ role F k b=rYd) ∨ (role F k a=rYd ∧ role F k b=rXt) := by
    have na : a≠F.bot := fun h => by have := hi b; rw [h,bot] at eq; grind only
    have nb : b≠F.bot := fun h => by have := hi a; rw [h,bot] at eq; grind only
    cases x : k a <;> cases y : k b
    · have := yy c x y na nb; grind only
    · have dy : d b≤t := sh.xDeg b y; have h := hi a
      simp [role,na,nb,x,y,show d a=D by grind only,show d b=t by grind only,d,D,t]
    · have dx : d a≤t := sh.xDeg a x; have h := hi b
      simp [role,na,nb,x,y,show degree F.μ F.W a=F.profile.t by change d a=t; grind only,
        show degree F.μ F.W b=F.profile.D by change d b=D; grind only]
    · have := xx c x y na nb; grind only
  have rb : role F k F.bot=rBot := by simp [role]
  by_cases ib : i=F.bot
  · subst i; rw [bot] at tight; have := mixed (by grind only : d j+d l+m=F.β) jl
    simp only [Shape,rb]; grind only
  by_cases jb : j=F.bot
  · subst j; rw [bot] at tight; have := mixed (by grind only : d l+d i+m=F.β) li
    simp only [Shape,rb]; grind only
  by_cases lb : l=F.bot
  · subst l; rw [bot] at tight; have := mixed tight ij
    simp only [Shape,rb]; grind only
  have pairX {a b c} (ab : asymmetricMask F k a b) (x : k a=true) (y : k b=true)
      (na : a≠F.bot) (nb : b≠F.bot) (nc : c≠F.bot) (eq : d a+d b+d c=F.β) :
      role F k a=rXr ∧ role F k b=rXr ∧ role F k c=rYd := by
    have cap := xx ab x y na nb; have lb := gt na; have rb := gt nb; have hi := hi c
    have dc : d c=D := by grind only
    have cy : k c=false := by cases h : k c; rfl; have le : d c≤t := sh.xDeg c h; grind only
    have ha : d a≠t := by grind only
    have hb : d b≠t := by grind only
    dsimp only [d,t,D] at dc ha hb
    simp [role,na,nb,nc,x,y,cy,dc,ha,hb]
  have pairY {a b c} (ab : asymmetricMask F k a b) (x : k a=false) (y : k b=false) (z : k c=true)
      (na : a≠F.bot) (nb : b≠F.bot) (nc : c≠F.bot) (eq : d a+d b+d c=F.β) :
      role F k a=rYr ∧ role F k b=rYr ∧ role F k c=rXt := by
    have cap := yy ab x y na nb; have lb := gt na; have rb := gt nb
    have le : d c≤t := sh.xDeg c z
    have dc : d c=t := by grind only
    have ha : d a≠D := by grind only
    have hb : d b≠D := by grind only
    dsimp only [d,t,D] at dc ha hb
    simp [role,na,nb,nc,x,y,z,dc,ha,hb]
  unfold Shape
  cases a : k i <;> cases b : k j <;> cases c : k l
  · have := yy ij a b ib jb; have := yy jl b c jb lb; have := yy li c a lb ib
    change F.β<3*t at high; grind only
  · exact .inr (.inr (.inr (.inr (by have := pairY ij a b c ib jb lb tight; grind only))))
  · have := pairY li c a b lb ib jb (by grind only); grind only
  · have := pairX jl b c jb lb ib (by grind only); grind only
  · have := pairY jl b c a jb lb ib (by grind only); grind only
  · have := pairX li c a lb ib jb (by grind only); grind only
  · have := pairX ij a b ib jb lb tight; grind only
  · have := pairX ij a b ib jb lb tight; grind only

private def flag {n : Nat} (r : Fin n → Role) (a : Role) (i : Fin n) : R := if r i=a then 1 else 0

private theorem roleAccounts {n : Nat} (μ : Mass n) (hp : ∀ i, 0<μ i) (w : List (R × Triple n))
    (r : Fin n → Role) (nn : ∀ τ, 0≤weightAt w τ)
    (shape : ∀ τ : SupportIndexedMarkLawsAndMoments.PosSupp w, Shape (r τ.val.1) (r τ.val.2.1) (r τ.val.2.2))
    (pair : ∀ τ : SupportIndexedMarkLawsAndMoments.PosSupp w, ∀ i j,
      (i=τ.val.1 ∧ j=τ.val.2.1) ∨ (i=τ.val.2.1 ∧ j=τ.val.2.2) ∨ (i=τ.val.2.2 ∧ j=τ.val.1) →
      r i=r j → r i=rXr ∨ r i=rYr → price μ w i+price μ w j≤1) :
    let v := price μ w
    let p := fun a => mean μ fun i => v i * flag r a i
    let m := fun a => mean μ (flag r a)
    p rXr=2*(p rYd-p rBot) ∧ p rYr=2*(totalMarkedMass w-p rYd) ∧
      p rXt=totalMarkedMass w-p rYd+p rBot ∧
      (∀ a, a=rXr ∨ a=rYr → (∀ i, r i=a → 0<v i) → 2*p a≤m a) := by
  intro v p m
  let N := SupportIndexedMarkLawsAndMoments.posSuppMoment w
  let S := fun a (τ : SupportIndexedMarkLawsAndMoments.PosSupp w) => slots τ.val (flag r a)
  have marg (f) : N.val (fun τ => slots τ.val f)=mean μ (fun i => v i*f i) :=
    (SupportIndexedMarkLawsAndMoments.posSuppIntegral_lift nn _).2.trans (marginal_test μ hp w f).symm
  have pm (a) : N.val (S a)=p a := marg _
  have total : N.val (fun _ => 1)=totalMarkedMass w :=
    (SupportIndexedMarkLawsAndMoments.posSuppIntegral_lift nn (fun _ => 1)).2
  have counts (τ) : S rXr τ=2*(S rYd τ-S rBot τ) ∧ S rYr τ=2*(1-S rYd τ) ∧ S rXt τ=1-S rYd τ+S rBot τ := by
    rcases shape τ with (⟨a,b,c⟩|⟨a,c,b⟩|⟨b,a,c⟩|⟨b,c,a⟩|⟨c,a,b⟩|⟨c,b,a⟩)|
      (⟨a,b,c⟩|⟨b,a,c⟩|⟨c,a,b⟩)|(⟨a,b,c⟩|⟨b,a,c⟩|⟨c,a,b⟩)
    all_goals simp [S,slots,flag,a,b,c] <;> grind only
  constructor
  · rw [←pm,funext (fun τ => (counts τ).1),N.scale,N.sub,pm,pm]
  constructor
  · rw [←pm,funext (fun τ => (counts τ).2.1),N.scale,N.sub,total,pm]
  constructor
  · rw [←pm,funext (fun τ => (counts τ).2.2),N.add,N.sub,total,pm,pm]
  intro a ordinary pos
  let f (i) := if r i=a then 1/v i else 0
  have pt (i) : v i*f i=flag r a i := by
    by_cases h : r i=a
    · have hp := pos i h
      simp only [f,flag,h,ite_true,Field.div_eq_mul_inv,Semiring.one_mul]
      exact Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt hp))
    · simp [f,flag,h,Semiring.mul_zero]
  have vol : N.val (fun τ => slots τ.val f)=m a := (marg f).trans (congrArg (mean μ) (funext pt))
  rw [←vol,←pm,←N.scale]
  apply N.mono; intro τ
  let i := τ.val.1; let j := τ.val.2.1; let l := τ.val.2.2
  have pair₀ {b c} (ok : (b=i ∧ c=j) ∨ (b=j ∧ c=l) ∨ (b=l ∧ c=i)) (b₀ : r b=a) (c₀ : r c=a) :
      4≤1/v b+1/v c := StepKKTToLeaf4MiddleShort.inv_add_inv_ge_four (pos b b₀) (pos c c₀)
        (pair τ b c ok (b₀.trans c₀.symm) (b₀ ▸ ordinary))
  have ij := pair₀ (b:=i) (c:=j) (.inl ⟨rfl,rfl⟩)
  have jl := pair₀ (b:=j) (c:=l) (.inr (.inl ⟨rfl,rfl⟩))
  have li := pair₀ (b:=l) (c:=i) (.inr (.inr ⟨rfl,rfl⟩))
  have sh : Shape (r i) (r j) (r l) := shape τ
  change 2*(flag r a i+flag r a j+flag r a l)≤f i+f j+f l
  rcases ordinary with rfl|rfl <;>
    rcases sh with (⟨a,b,c⟩|⟨a,c,b⟩|⟨b,a,c⟩|⟨b,c,a⟩|⟨c,a,b⟩|⟨c,b,a⟩)|
      (⟨a,b,c⟩|⟨b,a,c⟩|⟨c,a,b⟩)|(⟨a,b,c⟩|⟨b,a,c⟩|⟨c,a,b⟩)
  all_goals simp [flag,f,a,b,c] <;> grind only

private def anc (b : Bool) : Role := if b then rXt else rYd
private def remn (b : Bool) : Role := if b then rXr else rYr
private def height (F : HalfSupportFace) (b : Bool) := if b then F.profile.t else F.profile.D
private def onSide (F : HalfSupportFace) (k : Fin F.m → Bool) (b : Bool) (i : Fin F.m) := i≠F.bot ∧ k i=b
private def sideInd (F : HalfSupportFace) (k : Fin F.m → Bool) (b : Bool) (i : Fin F.m) : R :=
  if onSide F k b i then 1 else 0

private theorem roleSide (F : HalfSupportFace) (k : Fin F.m → Bool) (b : Bool) (i : Fin F.m) :
    (role F k i=anc b ↔ onSide F k b i ∧ degree F.μ F.W i=height F b) ∧
    (role F k i=remn b ↔ onSide F k b i ∧ degree F.μ F.W i≠height F b) ∧
    (sideInd F k b i=flag (role F k) (anc b) i+flag (role F k) (remn b) i) := by
  by_cases id : i=F.bot <;> cases b <;> cases e : k i <;>
    by_cases t : degree F.μ F.W i=F.profile.t <;> by_cases D : degree F.μ F.W i=F.profile.D
  all_goals simp [role,anc,remn,height,onSide,sideInd,flag,id,e,t,D] <;> grind only

private theorem roleBottom (F : HalfSupportFace) (k : Fin F.m → Bool) (i : Fin F.m) :
    role F k i=rBot ↔ i=F.bot := by
  by_cases eq : i=F.bot
  · simp [role,eq]
  · cases e : k i <;> simp [role,eq,e] <;> split <;> decide

private theorem shoreGeometry (F : HalfSupportFace) (unique : UniqueBottom F)
    (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile) {k : Fin F.m → Bool}
    (sh : AsymmetricShores F k) (faces : ∀ i, k i=true → ∃ h, degree F.μ F.W h=F.profile.D ∧ 0<F.W h i)
    (level : WidthLevels F) (v : Mass F.m) (sg : CarrierPairSigns F.W (asymmetricMask F k) v)
    (bq : v F.bot=F.profile.star.q) (ceil : ∀ i, v i≤F.profile.star.q) :
    (∀ b i, role F k i=anc b → v i≤1-F.profile.star.q) ∧
    (∀ b i, onSide F k b i → v i<1-F.profile.star.q →
      role F k i=anc b ∧ mean F.μ (sideInd F k b)=1-height F b ∧
      ∀ j, F.W i j=1-sideInd F k b j) := by
  let d := degree F.μ F.W
  let m := F.profile.m; let t := F.profile.t; let D := F.profile.D
  have mt : m<t := leaf.interior.1; have tD : t<D := leaf.interior.2
  have bot : d F.bot=m := rfl
  have lx (i) (ne : i≠F.bot) : m<d i := Std.lt_of_le_of_ne (argMin_le F.hm d i) (fun h => ne (unique i h.symm))
  have opp : 1<D+t := (halfSupportFace_unconditional_laws F).2.2.2.2.2.2.2.2.2.2.2.1
  have dtm : D+t+m=F.β := by change D+(F.β-m-D)+m=F.β; grind only
  have bc {i} (e : 0<F.W i F.bot) : v i≤1-F.profile.star.q := by have := sg.occupied _ _ e; grind only
  constructor
  · intro b i r
    obtain ⟨side,di⟩ := (roleSide F k b i).1.mp r
    cases b
    · exact bc (level.topSpoke i di)
    · obtain ⟨h,dh,edge⟩ := faces i side.2
      change d i=t at di; change d h=D at dh
      obtain ⟨j,hj,ij⟩ := common_of_sum_gt F (i:=h) (j:=i) (by change 1<d h+d i; grind only)
      have cap : d h+d i+d j≤F.β := F.feas.2.2 (h,i,j) ⟨edge,ij,F.feas.1 _ _ ▸ hj⟩
      have := argMin_le F.hm d j
      have md : m≤d j := argMin_le F.hm d j
      exact bc (unique j (show d j=m by grind only) ▸ ij)
  let V := KKTToSection.vertexMoment F.μ F.hp
  have one : V.val (fun _ => 1)=1 := KKTToSection.vertexMoment_mass F.μ F.hp F.one
  have cap (b i) (s : onSide F k b i) : d i≤height F b := by
    cases b
    · exact le_argMax F.hm d i
    · exact sh.xDeg i s.2
  obtain ⟨a,j,⟨da,dj,hit⟩,_⟩ := least_occupied_probe F.hm F.hp F.feas F.face F.hdens ctx leaf (fun _ => 0)
  change d a=D at da; change d j=t at dj
  have ay : k a=false := by cases e : k a; rfl; have le : d a≤t := sh.xDeg a e; grind only
  have jx : k j=true := by
    cases e : k j
    · have h : d a+d j≤m+D := sh.yEdge a j ay e hit; grind only
    · rfl
  have existsA (b : Bool) : ∃ i, onSide F k b i ∧ d i=height F b := by
    cases b
    · exact ⟨a,⟨fun h => by rw [h,bot] at da; grind only,ay⟩,da⟩
    · exact ⟨j,⟨fun h => by rw [h,bot] at dj; grind only,jx⟩,dj⟩
  have room (b : Bool) : height F b≤1-mean F.μ (sideInd F k b) := by
    obtain ⟨i,s,di⟩ := existsA b
    have upper (j) : F.W i j≤1-sideInd F k b j := by
      by_cases z : onSide F k b j
      · rw [show sideInd F k b j=1 from ite_eq_left z]
        apply Std.not_lt.mp; intro pos
        have e : 0<F.W i j := by grind only
        have above := lx j z.1
        cases b
        · have le : d i+d j≤m+D := sh.yEdge i j s.2 z.2 e; change d i=D at di; grind only
        · have le : d i+d j≤m+t := sh.xEdge i j s.2 z.2 e; change d i=t at di; grind only
      · rw [show sideInd F k b j=0 from ite_eq_right z]; have := (F.feas.2.1 i j).2; grind only
    have h := V.mono upper
    rw [V.sub,one] at h; exact di ▸ h
  intro b i s cheap
  have lower (j) : 1-sideInd F k b j≤F.W i j := by
    by_cases z : onSide F k b j
    · rw [show sideInd F k b j=1 from ite_eq_left z]; have := (F.feas.2.1 i j).1; grind only
    have mask : asymmetricMask F k i j := by
      by_cases bj : j=F.bot
      · exact .inr (.inr (.inl bj))
      · exact .inr (.inr (.inr (fun eq => z ⟨bj,eq.symm.trans s.2⟩)))
    have full := (sg.filling F.feas.2.1 i j).1 mask (by have := ceil j; grind only)
    rw [show sideInd F k b j=0 from ite_eq_right z,full]; grind only
  have h := V.mono lower
  rw [V.sub,one] at h
  change 1-mean F.μ (sideInd F k b)≤d i at h
  have g := cap b i s; have e := room b
  have eq : d i=height F b := by grind only
  refine ⟨(roleSide F k b i).1.mpr ⟨s,eq⟩,by grind only,fun j => (mean_eq_pointwise F.hp lower ?_ j).symm⟩
  change V.val (fun j => 1-sideInd F k b j)=d i; rw [V.sub,one]
  change 1-mean F.μ (sideInd F k b)=d i; grind only

private theorem widthInterval {A c p h r : R} (ap : 0<A) (anchor : A*h=c)
    (low : 2*p≤r) (high : A*r≤p) :
    c/A+2*p≤h+r ∧ h+r≤(c+p)/A := by
  have nz := Ne.symm (Std.ne_of_lt ap)
  have hc := Field.div_mul_cancel (x:=c) nz
  have hp := Field.div_mul_cancel (x:=c+p) nz
  have floor := OrderedRing.mul_le_mul_of_nonneg_right low (Std.le_of_lt ap)
  constructor <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ap).mp <;> grind only

private theorem bottomGapCalc {u q e : R} (lo : u<1-q → e=1) (hi : 1-q<u → e=0) :
    posPart ((1-q)-u)=e*(1-u)-q*e := by
  by_cases a : u<1-q
  · rw [lo a]; unfold posPart; split <;> grind only
  by_cases b : 1-q<u
  · rw [hi b]; unfold posPart; split <;> grind only
  have eq : u=1-q := by grind only
  rw [eq]; unfold posPart; split <;> grind only

theorem asymmetricWidths (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile)
    {k : Fin F.m → Bool} (sh : AsymmetricShores F k)
    (faces : ∀ i, k i=true → ∃ h, degree F.μ F.W h=F.profile.D ∧ 0<F.W h i)
    (level : WidthLevels F) :
    let U := profileToUpperPoint F.profile
    U.beta<3*U.t → 0<U.cheap → U.q*U.g<U.b → UpperCutoffAndLowerStripBridge.ShoreWidths U := by
  intro U high gp sep
  let d := degree F.μ F.W
  let V := KKTToSection.vertexMoment F.μ F.hp
  let r := role F k
  let M := fun b => V.val (sideInd F k b)
  let vol := fun a => V.val (flag r a)
  have coords := NonStrip.upperCoordinates (halfSupport_to_selected F (selected F unique lex ctx.above)) leaf
  have eqβ : U.beta=F.β := coords.1
  have eqD : U.D=F.profile.D := coords.2.1
  have eqt : U.t=F.profile.t := coords.2.2.1
  have eqm : U.m=F.profile.m := coords.2.2.2.1
  have eqc : U.c=F.profile.c := coords.2.2.2.2.1
  have hb : d F.bot=F.profile.m := rfl
  have mt := leaf.interior.1; have tD := leaf.interior.2
  have qhalf : 1/2≤U.q := level.bounds.1
  have qp : 0<U.q := by grind only
  have ap : 0<U.A := by
    have qlt : U.q<1 := level.bounds.2
    change 0<1-U.q; grind only
  have aLeQ : U.A≤U.q := by change 1-U.q≤U.q; grind only
  have below := Std.lt_trans F.hβ_lt ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  obtain ⟨w,ck,same,_,band,_,single⟩ := weakly_safe_carrier_band_invariance lex F.hp
    (by have := F.hβ_ge; grind only) below F.hdens F.face.balance F.hrows (asymmetricCarrier F sh)
  let v := price F.μ w
  let p := fun a => V.val (fun i => v i*flag r a i)
  have bq : v F.bot=U.q := single F.bot unique
  have ceil (i) : v i≤U.q := bq ▸ freshBottomCeiling F unique ck.signs (fun _ => .inr (.inl rfl)) i
  obtain ⟨cheapA,saturation⟩ := shoreGeometry F unique ctx leaf sh faces level v ck.signs bq ceil
  have tight (z : SupportIndexedMarkLawsAndMoments.PosSupp w) :
      CarrierTight F.μ F.W F.β (asymmetricMask F k) z.val := by
    apply Classical.byContradiction; intro no
    exact (Std.ne_of_lt z.property) ((ck.table z.val).2 no).symm
  have part (z : SupportIndexedMarkLawsAndMoments.PosSupp w) : Shape (r z.val.1) (r z.val.2.1) (r z.val.2.2) :=
    carrierShape F unique leaf sh (eqβ ▸ eqt ▸ high) (tight z)
  have pair (z : SupportIndexedMarkLawsAndMoments.PosSupp w) (i j)
      (pos : (i=z.val.1 ∧ j=z.val.2.1) ∨ (i=z.val.2.1 ∧ j=z.val.2.2) ∨ (i=z.val.2.2 ∧ j=z.val.1))
      (eq : r i=r j) (ord : r i=rXr ∨ r i=rYr) : v i+v j≤1 := by
    have mask : asymmetricMask F k i j := by
      obtain ⟨ij,jl,li⟩ := (tight z).1
      rcases pos with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    have sameSide : ∃ b, onSide F k b i ∧ onSide F k b j := by
      rcases ord with e|e
      · exact ⟨true,((roleSide F k true i).2.1.mp e).1,((roleSide F k true j).2.1.mp (eq.symm.trans e)).1⟩
      · exact ⟨false,((roleSide F k false i).2.1.mp e).1,((roleSide F k false j).2.1.mp (eq.symm.trans e)).1⟩
    obtain ⟨b,a,c⟩ := sameSide
    exact ck.signs.occupied _ _ (mask.elim id fun no => no.elim (fun h => (a.1 h).elim)
      (fun z => z.elim (fun h => (c.1 h).elim) (fun ne => (ne (a.2.trans c.2.symm)).elim)))
  obtain ⟨xr,yr,xt,lower⟩ := roleAccounts F.μ F.hp w r (fun z => (ck.table z).1) part pair
  change p rXr=2*(p rYd-p rBot) at xr
  change p rYr=2*(totalMarkedMass w-p rYd) at yr
  change p rXt=totalMarkedMass w-p rYd+p rBot at xt
  have specB (i) : r i=rBot ↔ d i=F.profile.m :=
    (roleBottom F k i).trans ⟨fun eq => eq ▸ hb,unique i⟩
  have specD (i) : r i=rYd ↔ d i=F.profile.D := by
    constructor
    · intro h; exact ((roleSide F k false i).1.mp h).2
    · intro h
      have y : k i=false := by cases e : k i; rfl; have le : d i≤F.profile.t := sh.xDeg i e; grind only
      exact (roleSide F k false i).1.mpr ⟨⟨fun eq => by rw [eq,hb] at h; grind only,y⟩,h⟩
  have pin (a e) (sp : ∀ i, r i=a ↔ d i=e) :
      p a=mean F.μ (fun i => if d i=e then price F.μ F.w i else 0) := by
    apply Eq.trans _ (band e)
    apply congrArg (mean F.μ); funext i
    change v i*flag r a i=(if d i=e then v i else 0)
    by_cases h : d i=e
    · simp [flag,h,(sp i).mpr h,Semiring.mul_one]
    · have ne : r i≠a := fun e => h ((sp i).mp e); simp [flag,h,ne,Semiring.mul_zero]
  have pb := (pin rBot _ specB).trans level.bottom
  have pd := (pin rYd _ specD).trans level.top
  have ss : totalMarkedMass w=U.s := same
  have aeq : U.a=U.s-U.w := rfl
  have qeq : U.Q=U.a-U.b := rfl
  have xpay : p rXr=2*U.Q := by rw [xr,pd,pb,qeq]
  have ypay : p rYr=2*U.w := by rw [yr,ss,pd,aeq]; grind only
  have tpay : p rXt=U.b+U.w := by rw [xt,ss,pd,pb,aeq]; grind only
  have one : V.val (fun _ => 1)=1 := KKTToSection.vertexMoment_mass F.μ F.hp F.one
  have volume : M true+M false+vol rBot=1 := by
    change V.val _+V.val _+V.val _=1
    rw [←V.add,←V.add,←one]; apply congrArg V.val; funext i
    by_cases h : i=F.bot <;> cases e : k i
    all_goals have rb := roleBottom F k i
    all_goals simp [sideInd,onSide,h,e,flag,r,rb] <;> grind only
  have qmass : U.q*vol rBot=U.b := by
    rw [←pb]; change U.q*V.val _=V.val _; rw [←V.scale]; apply congrArg V.val; funext i
    by_cases h : r i=rBot
    · have eq := (roleBottom F k i).mp h; rw [eq]; rw [bq]
    · simp [flag,h,Semiring.mul_zero]
  have μL : vol rBot=U.b/U.q := by
    have z := Field.div_mul_cancel (x:=U.b) (Ne.symm (Std.ne_of_lt qp))
    apply Std.le_antisymm <;> apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right qp).mp <;> grind only
  have gap (i) : posPart (U.A-v i)=F.W F.bot i*(1-v i)-U.q*F.W F.bot i := by
    have fill := ck.signs.filling F.feas.2.1 F.bot i
    have mask : asymmetricMask F k F.bot i := .inr (.inl rfl)
    apply bottomGapCalc
    · intro h; apply fill.1 mask; change v i<1-v F.bot; rwa [bq]
    · intro h; apply fill.2; change 1-v F.bot<v i; rwa [bq]
  have gamma : V.val (fun i => posPart (U.A-v i))=U.cheap := by
    rw [funext gap,V.sub,V.scale]
    change rowCost F.μ F.W v F.bot-U.q*d F.bot=U.c-U.q*U.m
    rw [ck.rowConst,F.hdens,same,hb,eqm,eqc]; rfl
  obtain ⟨i,cheap⟩ : ∃ i,v i<U.A := by
    apply Classical.byContradiction; intro none
    have pt (i) : posPart (U.A-v i)=0 := by
      have le := Std.not_lt.mp (fun h => none ⟨i,h⟩); unfold posPart; split <;> grind only
    rw [funext pt,V.constVal,Semiring.zero_mul] at gamma; grind only
  have ne {i} (ch : v i<U.A) : i≠F.bot := fun eq => by rw [eq,bq] at ch; grind only
  let s := k i
  obtain ⟨_,sat,row⟩ := saturation s i ⟨ne cheap,rfl⟩ cheap
  have g : U.D+U.t=1+U.g := by dsimp only [Leaf4UpperCutoff.Point.D,Leaf4UpperCutoff.Point.t]; grind only
  have only (j) (ch : v j<U.A) : r j=anc s := by
    obtain ⟨a,hs,_⟩ := saturation (k j) j ⟨ne ch,rfl⟩ ch
    by_cases h : k j=s
    · exact h ▸ a
    exfalso
    have ml : vol rBot=U.g := by
      change M s=1-height F s at sat
      change M (k j)=1-height F (k j) at hs
      cases y : s <;> cases jx : k j <;> simp only [y,jx,height,ite_true,ite_false,Bool.false_eq_true] at h hs sat
      all_goals first | contradiction | grind only
    rw [ml] at qmass; grind only
  have geOrd (a) (ha : a=rXr ∨ a=rYr) (j) (h : r j=a) : U.A≤v j := by
    apply Std.not_lt.mp; intro ch
    have e := (only j ch).symm.trans h
    cases hs : s <;> rcases ha with rfl|rfl <;> simp [hs,anc] at e
  have anchors (b) : U.A*vol (anc b)=p (anc b)+(if b=s then U.cheap else 0) := by
    have pt (j) : U.A*flag r (anc b) j-v j*flag r (anc b) j =
        if b=s then posPart (U.A-v j) else 0 := by
      by_cases h : r j=anc b
      · have le : v j≤U.A := cheapA b j h
        by_cases bs : b=s
        · simp only [flag,h,bs,ite_true,Semiring.mul_one]; unfold posPart; split <;> grind only
        · have rev : U.A≤v j := by
            apply Std.not_lt.mp; intro ch
            have eq := h.symm.trans (only j ch)
            cases b <;> cases ss : s <;> simp [anc,ss] at eq bs
          simp only [flag,h,bs,ite_true,ite_false,Semiring.mul_one]; grind only
      · by_cases bs : b=s
        · have rev := Std.not_lt.mp (fun ch => h (bs ▸ only j ch))
          simp only [flag,bs,ite_true]; unfold posPart; split <;> grind only
        · simp [flag,h,bs,Semiring.mul_zero] <;> grind only
    have val := congrArg V.val (funext pt)
    rw [V.sub,V.scale] at val
    change U.A*vol (anc b)-p (anc b)=_ at val
    by_cases bs : b=s
    · simp only [bs,ite_true] at val ⊢; rw [gamma] at val; grind only
    · simp only [bs,ite_false] at val ⊢; rw [V.constVal,Semiring.zero_mul] at val; grind only
  have tot (b) : M b=vol (anc b)+vol (remn b) :=
    (congrArg V.val (funext fun j => (roleSide F k b j).2.2)).trans (V.add _ _)
  have win (b) :
      (p (anc b)+(if b=s then U.cheap else 0))/U.A+2*p (remn b)≤M b ∧
      M b≤(p (anc b)+(if b=s then U.cheap else 0)+p (remn b))/U.A := by
    have ord : remn b=rXr ∨ remn b=rYr := by cases b <;> decide
    have low := lower (remn b) ord (fun j e => Std.lt_of_lt_of_le ap (geOrd _ ord j e))
    have up : U.A*vol (remn b)≤p (remn b) := by
      change U.A*V.val _≤V.val _; rw [←V.scale]; apply V.mono; intro j
      by_cases h : r j=remn b
      · simp only [flag,h,ite_true,Semiring.mul_one]; exact geOrd _ ord j h
      · simp [flag,h,Semiring.mul_zero]
    rw [tot]; exact widthInterval ap (anchors b) low up
  have pS (b) : V.val (fun j => v j*sideInd F k b j)=p (anc b)+p (remn b) := by
    change V.val _=V.val _+V.val _; rw [←V.add]; apply congrArg V.val; funext j
    rw [(roleSide F k b j).2.2]; grind only
  have balance : V.val v=3*U.s := ck.balance.trans (congrArg (3*·) ss)
  have bill := KKTToSection.paidRow_eq_deg_sub_rowCost F.μ F.W v i
  rw [ck.rowConst,F.hdens,same] at bill
  change V.val (fun j => v j*F.W i j)=d i-F.profile.c at bill
  have eql : d i=height F s := ((roleSide F k s i).1.mp (only i cheap)).2
  have paid : height F s-U.c=3*U.s-(p (anc s)+p (remn s)) := by
    rw [←pS,←balance,←V.sub,←eql,eqc,←bill]
    apply congrArg V.val; funext j; rw [row]; grind only
  have X := win true; have Y := win false
  change M s=1-height F s at sat
  cases hs : s <;> simp only [hs,height,anc,remn,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
    tpay,pd,xpay,ypay,←eqt,←eqD] at X Y sat paid
  · right
    have ym : M false=1-U.D := sat
    have xm : M true=U.D-U.b/U.q := by rw [μL] at volume; grind only
    rw [xm] at X; rw [ym] at Y
    refine ⟨?_,?_,?_,?_,?_⟩
    · have h : U.alpha=U.D-U.c-U.s := by
        dsimp only [Leaf4UpperCutoff.Point.alpha,Leaf4UpperCutoff.Point.D,Leaf4UpperCutoff.Point.c,
          Leaf4UpperCutoff.Point.beta]; grind only
      rw [h]; grind only
    all_goals grind only
  · left
    have xm : M true=1-U.t := sat
    have ym : M false=U.t-U.b/U.q := by rw [μL] at volume; grind only
    rw [xm] at X; rw [ym] at Y
    refine ⟨?_,?_,?_,?_,?_⟩
    · have counted : U.Q=2*U.s-U.t+U.c := by grind only
      rw [counted]
      dsimp only [Leaf4UpperCutoff.Point.t,Leaf4UpperCutoff.Point.c,Leaf4UpperCutoff.Point.beta]; grind only
    all_goals grind only

/-- Only the ordinary-width conclusion, on exactly its original strict branch. -/
def WidthRemainder (x : Profile R) : Prop :=
  let u := profileToUpperPoint x
  182/125≤x.β → 495/10000≤x.w → u.beta<3*u.t → u.Q<u.alpha →
    2*u.A*u.K<u.T*u.alpha → ∀ z, Leaf4UpperCutoff.Miss u z →
    (∀ v, Leaf4UpperCutoff.Miss u v → v≤z) →
    u.Zt+3*u.K+u.V/u.M<(u.T/u.A)*(u.s+u.b-z) →
    u.Zt+3*u.K+2*u.V/u.M-u.A*u.M<(u.T/u.A)*(u.s+u.b-z) →
    u.c<u.q*u.t → 0<u.cheap → u.q*u.g<u.b → UpperCutoffAndLowerStripBridge.ShoreWidths u

theorem cut_iff_widths (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile) :
    CutRemainder F.profile ↔ WidthRemainder F.profile := by
  constructor
  · intro cut lo large high qa trg z mz gz t₁ t₂
    exact (cut lo large high qa trg z mz gz t₁ t₂).2.2
  · intro widths lo large high qa trg z mz gz t₁ t₂
    obtain ⟨_,shore,_,prices,_⟩ := shores_of_guards F unique lex ctx leaf high qa trg z gz t₁ t₂
    exact ⟨UpperCutoffAndLowerStripBridge.filledAnchorsZero (asymmetricFilled F unique lex ctx leaf shore),
      fun _ => prices,widths lo large high qa trg z mz gz t₁ t₂⟩

theorem cutRemainder (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) (ctx : MasterContext F.profile realY0) (leaf : Leaf4 F.profile) :
    CutRemainder F.profile := by
  intro _ _ high qa trg z _ greatest t₁ t₂
  obtain ⟨_,sh,faces,prices,bands⟩ := shores_of_guards F unique lex ctx leaf high qa trg z greatest t₁ t₂
  exact ⟨UpperCutoffAndLowerStripBridge.filledAnchorsZero (asymmetricFilled F unique lex ctx leaf sh),
    fun _ => prices,fun _ => asymmetricWidths F unique lex ctx leaf sh faces bands high⟩

theorem leaf4Marked_of_cut (F : HalfSupportFace) (unique : UniqueBottom F)
    (cut : MasterContext F.profile realY0 → Leaf4 F.profile → CutRemainder F.profile) :
    HalfSupportLeaf4MarkedResidual F where
  bottomSat _ _ i h := congrArg (price F.μ F.w) (unique i h)
  probe ctx leaf := probe_of_spoke_domination F.hm F.hp F.feas F.face F.hdens ctx leaf
    (fun k _ => Std.le_of_eq (spoke_eq_of_column_twins F.hm F.hp F.feas F.face F.hdens ctx leaf k
      (fun i h => congrArg (fun j => F.W j k) (unique i h))))
  freshCut ctx leaf := (fresh_selection_iff F.hm F.hp F.feas F.face F.hdens ctx leaf F.hrows
    (fun i h => congrArg (price F.μ F.w) (unique i h))).mpr (cut ctx leaf)

theorem leaf4Marked_of_widths (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W))
    (width : MasterContext F.profile realY0 → Leaf4 F.profile → WidthRemainder F.profile) :
    HalfSupportLeaf4MarkedResidual F :=
  leaf4Marked_of_cut F unique fun ctx leaf => (cut_iff_widths F unique lex ctx leaf).mpr (width ctx leaf)

theorem leaf4Marked (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) : HalfSupportLeaf4MarkedResidual F :=
  leaf4Marked_of_cut F unique (cutRemainder F unique lex)

private theorem sum_bijection {n m : Nat} (e : Fin n → Fin m)
    (inj : ∀ i j, e i=e j → i=j) (sur : ∀ j, ∃ i, e i=j) (f : Fin m → R) :
    fsum (fun i => f (e i))=fsum f := by
  have slice (j : Fin m) : (fsum fun i => if e i=j then f (e i) else 0)=f j := by
    obtain ⟨k,rfl⟩ := sur j
    have pt (i : Fin n) : (if e i=e k then f (e i) else 0)=(if k=i then f (e k) else 0) := by
      by_cases eq : k=i
      · subst i; simp only [ite_true]
      · rw [ite_eq_right eq,ite_eq_right (fun h => eq (inj _ _ h).symm)]
    rw [funext pt,fsum_indicator]
  calc
    _ = fsum (fun i => fsum fun j => if e i=j then f (e i) else 0) :=
      fsum_congr fun i => (fsum_indicator (e i) _).symm
    _ = _ := (fsum_swap _).trans (fsum_congr slice)

/-- The graph theorem's displayed table, not a second choice of the existential
table inside `HalfSupport`, supplies the prices in both downstream interfaces. -/
theorem finite_graph_to_selected {n : Nat} (hn : 0<n)
    (G : FiniteGraphToStepGraphon.FiniteSimpleGraph n) {B : R}
    (he : 4*FiniteGraphToStepGraphon.edgeCount G > n^2)
    (cap : FiniteGraphToStepGraphon.FiniteCap G B) (bad : B<realY0) :
    ∃ F : HalfSupportFace, F.β<B ∧ F.m≤n ∧ LexSelected F.β (F.μ,F.W) ∧ UniqueBottom F ∧
      HalfDensityMaximizerBridge.HalfSupport F.β B (F.μ,F.W) ∧
      (263/182<F.β → HalfSupportSelectedResidual F ∧ MasterContext F.profile realY0) ∧
      HalfSupportLeaf4MarkedResidual F ∧ (MasterContext F.profile realY0 → Leaf4 F.profile →
        ∃ d : UpperCutoffAndLowerStripBridge.MarkedData F.profile, 182/125≤F.profile.β →
          495/10000≤F.profile.w → UpperCutoffAndLowerStripBridge.Geometry d) := by
  obtain ⟨β,K,hK,μ,W,best,w,b1,bB,by₀,Kn,hp,half,lex,supp,face,rows,uniq,_,_⟩ :=
    finite_graph_to_lex_unique_bottom_marked hn G he cap bad
  have low : ∃ i, degree μ W i≤β/3 := by
    obtain ⟨_,e,inj,sur,_,_,_,_,⟨j,hj⟩,_⟩ := supp
    refine ⟨e j,?_⟩
    have eq := sum_bijection e inj (fun i => (sur i).mp (hp i)) (fun i => μ i*W (e j) i)
    change (fsum fun i => μ (e i)*W (e j) (e i))≤β/3 at hj
    rw [eq] at hj; exact hj
  obtain ⟨j,dj⟩ := low
  have paid := KKTToSection.paidRow_eq_deg_sub_rowCost μ W (price μ w) j
  have paynn : 0≤mean μ (fun i => price μ w i*W j i) := fsum_nonneg fun i =>
    OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (OrderedRing.mul_nonneg (face.prices i).1 (best.1.2.2.1 j i).1)
  rw [paid,rows] at paynn
  have below := Std.lt_trans by₀ ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  have pos : 0<totalMarkedMass w := by
    apply Std.not_le.mp; intro no
    have nn := OrderedRing.mul_le_mul_of_nonneg_left no (show 0≤β by grind only)
    grind only
  let F : HalfSupportFace := ⟨K,μ,W,β,w,b1,by₀,best,hp,half,⟨j,dj⟩,face,rows,pos,
    SupportIndexedMarkLawsAndMoments.faceKKT_mass_le_one_sixth hp face⟩
  exact ⟨F,bB,Kn,lex,uniq,supp,fun a => ⟨selected F uniq lex a,masterContext F uniq a⟩,
    leaf4Marked F uniq lex,halfSupport_to_marked F (priceCeiling F uniq) (leaf4Marked F uniq lex)⟩

end Erdos1033.LexSelectedToCutRemainderAndSelected
