import Erdos1033.HalfSupportToBands1To8Complete
import Erdos1033.Band0SparseHighTransport
import Erdos1033.Band0WindowGeometry
import Erdos1033.Band0MixedPhysical

/-! Physical Band 0 rows on the actual finite support. The finite marking, contact averages,
and attained probes are shared with the upper bands; their slope assumptions are not. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
noncomputable section
namespace Erdos1033.HalfSupportToBand0Complete

open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppMoment)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula MarkedBranch.Remaining
open MainStripBandAssembler AllNineBandsUnifiedStripRefutation

local notation "R" => Real1033
variable {n : Nat} {μ : Fin n → R} {one : fsum μ=1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
  (T : EqualRowCostFaceKKT μ one W β A₀ w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "pr" => price μ w
local notation "m₀" => minDeg k μ W
local notation "D₀" => maxDeg k μ W
local notation "t₀" => (β-m₀-D₀)
local notation "q₀" => pr (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0
local notation "Sat" => BottomSaturated T
local notation "Z" => mark5 (w := w) k μ W t₀
local notation "Vμ" => vertMoment T.pos
local notation "ν" => posSuppMoment w

theorem spoke_eq (leaf : Leaf) (i : Fin n) :
    spoke μ W w m₀ i=HalfSupportToBand0.bottomSpoke T i := by
  have mb : bottomMass μ W w m₀=(S).b := (bottomMass_leaf T leaf).1
  let f := fun u => if dg u=m₀ then pr u*W i u else 0
  have val : paidTest μ w (HalfSupportToBands1To8.onBottom dg m₀ (W i))=mean μ f := by
    apply fsum_congr; intro x
    change μ x*pr x*HalfSupportToBands1To8.onBottom dg m₀ (W i) x=
      μ x*(if dg x=m₀ then pr x*W i x else 0)
    unfold HalfSupportToBands1To8.onBottom; split <;> grind only
  change (bottomMass μ W w m₀)⁻¹*paidTest μ w _=mean μ f/(S).b
  rw [mb,val,Field.div_eq_mul_inv (mean μ f) (S).b,CommSemiring.mul_comm]

theorem low_eq (h : Fin n) : lowValue T h=HalfSupportToBand0.lowMass T := by
  have te := (faceState_coords k μ one W β w).2.2.1
  apply congrArg (Vμ).val; funext i
  change (if dg i≤(S).t then pos ((S).A-pr i) else 0)=_
  rw [te]

private def lesser (x y : R) := if x≤y then x else y

private theorem least_slot {t : Triple n} {z : Mark (Fin n)}
    (p : SupportIndexedMarkLawsAndMoments.IsSlotPerm t z) (f : Fin n → R)
    (a : f z.l≤f z.i) (b : f z.l≤f z.j) :
    lesser (f t.1) (lesser (f t.2.1) (f t.2.2))=f z.l := by
  rcases p with ⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩|⟨i,j,l⟩ <;>
    simp only [i,j,l] at a b ⊢ <;> dsimp only [lesser] <;> repeat' split <;> grind only

theorem spread_eq (leaf : Leaf) (sat : Sat) :
    (sample T).PQ dg=HalfSupportToBand0.wingSpread T := by
  apply congrArg (ν).val; funext u
  let z := Z u
  change z.kind.Q*z.Δ dg=
    if hasTop k μ W u.val ∧ ¬hasBot k μ W u.val then
      t₀+m₀-2*lesser (dg u.val.1) (lesser (dg u.val.2.1) (dg u.val.2.2)) else 0
  have iffW := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.1
  by_cases h : hasTop k μ W u.val ∧ ¬hasBot k μ W u.val
  · have kw : z.kind=.wing := iffW.mpr h
    rw [kw,ite_eq_left h]; simp only [Kind.Q,Semiring.one_mul,Mark.Δ]
    have ml := (finiteMarkLaws T leaf sat (h := topAnchor k μ W) rfl u).support
    rw [show (Z u).kind=.wing from kw] at ml
    change dg z.j+dg z.l=(S).m+(S).t ∧ dg z.l≤dg z.j ∧ dg z.j≤(S).t at ml
    obtain ⟨_,_,te,me,_,_,_,_,_⟩ := faceState_coords k μ one W β w
    rw [me,te] at ml
    have sc := (mark5_perm k μ W t₀ u).total_eq dg |>.trans
      (SupportIndexedMarkLawsAndMoments.posSupp_tight T.face u).2
    change dg z.i+dg z.j+dg z.l=β at sc
    have td : t₀<D₀ := leaf.2.1.interior.2
    rw [least_slot (mark5_perm k μ W t₀ u) dg (by change dg z.l≤dg z.i; grind only) ml.2.1]
    grind only
  · rw [ite_eq_right h]
    have nw : z.kind≠.wing := fun e => h (iffW.mp e)
    cases e : z.kind <;> first | exact False.elim (nw e) | exact Semiring.zero_mul _

theorem observed_eq (leaf : Leaf) (sat : Sat) (a : ProbePair T) (rest : Inputs R) :
    observedInputs T a rest=HalfSupportToBand0.measuredInputs T a.h a.j (observedInputs T a rest) := by
  dsimp only [observedInputs,HalfSupportToBand0.measuredInputs]
  rw [spoke_eq T leaf a.h,spoke_eq T leaf a.j,spread_eq T leaf sat,low_eq T a.h]

private def middleBlock (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :
    List (Nat × R) :=
  let C := p.m-p.c
  let h0 := topOrdFloor p (cheap r)
  let H := (if cheap r then p.T*p.a else p.T*p.b)/p.A
  let ell := p.b/p.q
  let Ealt := (1+1/2)*p.s+p.d*p.s+p.q*p.g+p.q*p.d-p.A/2
  [(26,r026 C p.b p.e),(27,r027 p.b C p.e o.toBool p.s p.a),(28,r028 p.b C p.e p.Q),
   (29,r029 p.b C p.e p.Q p.α),(30,r030 p.b (v.ah+v.aj-1) p.e),(31,r031 p.b v.ah p.α p.Q),
   (32,r032 C p.b p.e p.Q v.ah o.toBool p.w v.aj),(33,r033 p.Γ v.low),
   (34,r034 v.low p.Γ p.A H p.T p.w p.N p.Z p.q),(35,r035 v.low p.Γ p.A p.D ell v.ah (cheap r) p.a p.b),
   (36,r036 p.D h0 p.w ell v.ah),(37,r037 ell h0 (p.b/p.A) p.Q),(38,r038 p.F p.Q v.pq),
   (39,r039 p.a p.s p.α p.w p.b p.F v.pq),(40,r040 p.V p.T p.F p.Q v.pq),
   (41,r041 p.V₀ p.k p.q v.low p.A p.T (p.b/p.A) p.Q p.F v.pq),(42,r042 p.A p.V p.q p.F p.E p.T p.Q p.w v.pq),
   (43,r043 p.A p.V p.F p.q p.Eall p.T p.s),(44,r044 p.A p.V p.q p.M p.E p.T p.F p.Q p.w),
   (45,r045 p.A p.V p.F p.q p.Eall p.T p.s p.a p.α p.w),(46,r046 p.A p.V p.T p.F p.Q p.q p.E v.pq),
   (47,r047 p.A p.V p.T p.F p.Q p.q v.pq),(48,r048 p.V p.x p.A (p.d*p.s) p.g p.Z),
   (49,r049 p.x p.A (p.d*p.s) p.g p.Z p.V),(50,r050 p.Eall Ealt),(51,r051 Ealt p.Eall)]

private theorem middle_layout (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) :
    (emitted p .b0 o r v).take 51=(emitted p .b0 o r v).take 25++middleBlock p v o r := by
  cases r <;> cases o <;> rfl

private theorem middle_sign {p : State R} {v : Inputs R} {o : MiddleOrder} {r : MainRole}
    (ord : StrictOrder p o) (base : UniversalRows p (cheap r) v.ah v.aj v.pq v.low)
    (wing : 0≤2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*p.E+p.T*v.pq ∧
      0≤2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*(2*p.T*p.Q)+p.T*v.pq) :
    ∀ z∈middleBlock p v o r, 0≤z.2 := by
  have oo : o.toBool=high p := by
    cases o with
    | low => exact (decide_eq_false (Std.not_lt.mpr ord)).symm
    | high => exact (decide_eq_true ord).symm
  have ch : (if high p then p.w*v.aj else 0)=charged p*v.aj := by
    unfold charged; split <;> grind only
  have fl : (if cheap r then p.T*p.a else p.T*p.b)=p.T*topPaidFloor p (cheap r) := by
    unfold topPaidFloor; split <;> rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45⟩ := base
  obtain ⟨r46,r47⟩ := wing
  obtain ⟨vEq,eEq⟩ := alternateFactors p
  intro z hz
  simp only [middleBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> rw [hh]
  all_goals dsimp only [r026,r027,r028,r029,r030,r031,r032,r033,r034,r035,r036,r037,r038,r039,r040,r041,
    r042,r043,r044,r045,r046,r047,r048,r049,r050,r051]
  all_goals try rw [oo]
  all_goals try rw [ch]
  all_goals try rw [fl]
  all_goals first | assumption | grind only [topPaidFloor]

/-- In Band 0 the wedge includes both its upper and lower slope. Its universal prefix has
51 entries, rather than the 50 present in the other eight bands. -/
theorem emitted_first51 (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (wedge : HalfSupportToBand0.Slopes S)
    (a : ProbePair T) (o : MiddleOrder) (ord : StrictOrder S o) (r : MainRole)
    (hr : StrictRole S (blindMass T) (centerMass T) r) (rest : Inputs R) :
    ∀ z∈(emitted S .b0 o r (observedInputs T a rest)).take 51, 0≤z.2 := by
  intro z hz; rw [middle_layout,List.mem_append] at hz
  exact hz.elim (HalfSupportToBand0.first25 T leaf q wedge sat o r _ ord z)
    (middle_sign ord (finiteUniversalRows T leaf sat q a r hr)
      (wingExcessRows (finiteGraphonTests T leaf sat a.top) (finitePairPrices T a.h)) z)

theorem observed_nonfork_box (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (wedge : HalfSupportToBand0.Slopes S)
    (a : ProbePair T) (o : HalfIdx) (r : BranchIdx) (nr : r.val<3) (rest : Inputs R) :
    Leaf4Band0Emitted.PhysicalBox S (observedInputs T a rest) o r := by
  rw [observed_eq T leaf sat a rest]
  exact HalfSupportToBand0.nonfork_physical_box T leaf q wedge sat a.h a.j _ o r nr

private def cheapBlock (p : State R) (v : Inputs R) : List (Nat × R) :=
  [(52,r052 v.low p.Γ p.a p.A p.D p.w p.α p.q),(53,r053 p.T p.Q p.w p.E),
   (54,r054 p.q (momentValue p) p.k v.low p.F p.E p.T p.w v.pq),
   (55,r055 p.A p.V₀ p.q p.M p.E p.k v.low p.T p.b p.Q p.w),
   (56,r056 p.A p.V₀ p.q p.M p.k p.E v.low p.T p.b p.Q v.pq p.w)]

private def blindBlock (p : State R) (v : Inputs R) : List (Nat × R) :=
  let bh := p.b/p.A
  [(60,r060 p.N p.Z (H₀ p) p.T bh p.w),(61,r061 p.D (p.a/p.A) bh p.w),
   (62,r062 p.q v.low p.Γ p.A (H₀ p) p.T bh p.w p.N p.Z),
   (63,r063 p.A p.V p.T p.k p.b p.F p.Q v.pq),
   (64,r064 p.A p.V p.F p.q p.Eall p.T p.s p.k p.b),
   (65,r065 p.A p.V p.q p.F p.E p.T p.k p.b p.Q p.w v.pq)]

private def roleBlock (p : State R) (r : MainRole) (v : Inputs R) : List (Nat × R) :=
  (if cheap r then cheapBlock p v else []) ++
  match r with
  | .noncheap => [(57,r057 p.Q p.α p.b)]
  | .noforkcheap => [(58,r058 p.α p.b p.Q),(59,r059 p.Q p.α)]++blindBlock p v
  | .smallH => [(66,r066 p.α p.b p.Q),(67,r067 p.A (K p) p.T p.a)]
  | _ => [(68,r068 p.α p.b p.Q),(69,r069 p.T p.a p.A (K p))]

private theorem role_layout (p : State R) (o : MiddleOrder) (r : MainRole) (v : Inputs R) :
    (emitted p .b0 o r v).take (51+(roleBlock p r v).length)=
      (emitted p .b0 o r v).take 51++roleBlock p r v := by
  cases r <;> cases o <;> rfl

private theorem cheap_sign (leaf : Leaf) (sat : Sat) (a : ProbePair T) (rest : Inputs R)
    (guard : (S).Q<(S).α+(S).b) :
    ∀ z∈cheapBlock S (observedInputs T a rest), 0≤z.2 := by
  let g := finiteGraphonTests T leaf sat a.top
  let m := finitePaidMarginal T a.h
  let p := finitePairPrices T a.h
  let tops := finiteTopCheap T leaf sat a.top true (fun _ => guard)
  let raw := finiteRawSection T leaf sat a.top
  obtain ⟨_,_,ex⟩ := finitePairExcess T a.h
  have h52 := cheapMissRewrite g m p tops (show (Vμ).asTests.has (lowDensity S (observations T a.h)) (lowValue T a.h) from rfl) ⟨_,rfl⟩
  have h53 := cheap_excess g p tops
  have h54 := row054 g m (finiteMomentSection T a.h) p tops ex
  have h55 := row055 g m raw
  have h56 := row056 g m raw
  intro z hz
  simp only [cheapBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh|hh <;> rw [hh] <;> first | exact h52 | exact h53 | exact h54 | exact h55 | exact h56

private theorem blind_sign (leaf : Leaf) (sat : Sat) (a : ProbePair T) (rest : Inputs R)
    (hr : StrictRole S (blindMass T) (centerMass T) .noforkcheap) :
    ∀ z∈blindBlock S (observedInputs T a rest), 0≤z.2 := by
  obtain ⟨h,hd,no⟩ := positiveBlind_witness T hr.2
  let g := finiteGraphonTests T leaf sat hd
  let m := finitePaidMarginal T h
  let p := finitePairPrices T h
  let tops := finiteTopCheap T leaf sat hd true (fun _ => hr.1)
  let blind := finiteBlindBridge T leaf sat hd ((noContact_iff T h).mpr no)
  let s := finiteMissSection T h
  have h60 := row060 g m s p tops blind
  have h61 := row061 g m p tops blind ⟨_,rfl⟩
  have h62 := row062 g m s p tops blind
  have h63 := row063 g p blind
  have h64 := row064 g blind
  have h65 := row065 g blind
  have eq : lowValue T h=lowValue T a.h := (low_eq T h).trans (low_eq T a.h).symm
  rw [eq] at h62
  intro z hz
  simp only [blindBlock,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hh|hh|hh|hh|hh|hh <;> rw [hh] <;> first | exact h60 | exact h61 | exact h62 | exact h63 | exact h64 | exact h65

private theorem role_sign (leaf : Leaf) (sat : Sat) (a : ProbePair T) (o : MiddleOrder) (ord : StrictOrder S o)
    (r : MainRole) (hr : StrictRole S (blindMass T) (centerMass T) r) (rest : Inputs R) :
    ∀ z∈roleBlock S r (observedInputs T a rest), 0≤z.2 := by
  obtain ⟨_,_,_,_,uniq,bill,_⟩ := finiteMeasuredDispatch T leaf sat
  have guards := closed_role_guards hr (fun e => bill (((uniq o r ord hr).2).symm.trans e))
  intro z hz
  unfold roleBlock at hz
  rcases List.mem_append.mp hz with ch|rh
  · by_cases yes : cheap r=true
    · rw [ite_eq_left yes] at ch
      apply cheap_sign T leaf sat a rest _ z ch
      cases r <;> first | exact hr.1 | contradiction
    · simp [yes] at ch
  · cases r with
    | noncheap => simp at rh; subst z; exact guards
    | noforkcheap =>
      change z∈[(58,_),(59,_)]++blindBlock S (observedInputs T a rest) at rh
      rcases List.mem_append.mp rh with pair|mem
      · simp at pair; rcases pair with e|e <;> subst z <;> first | exact guards.1 | exact guards.2
      · exact blind_sign T leaf sat a rest hr z mem
    | smallH | once | empty | center =>
      simp at rh
      rcases rh with e|e <;> subst z <;> first | exact guards.1 | exact guards.2 | exact guards.2.1

/-- Number of emitted occurrences preceding R070; this depends on the strict branch. -/
def beforeWindow : MainRole → Nat
  | .noncheap => 52
  | .noforkcheap => 64
  | _ => 58

theorem emitted_through69 (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (wedge : HalfSupportToBand0.Slopes S)
    (a : ProbePair T) (o : MiddleOrder) (ord : StrictOrder S o) (r : MainRole)
    (hr : StrictRole S (blindMass T) (centerMass T) r) (rest : Inputs R) :
    ∀ z∈(emitted S .b0 o r (observedInputs T a rest)).take (beforeWindow r), 0≤z.2 := by
  have eq : beforeWindow r=51+(roleBlock S r (observedInputs T a rest)).length := by cases r <;> rfl
  intro z hz; rw [eq,role_layout,List.mem_append] at hz
  exact hz.elim (emitted_first51 T leaf sat q wedge a o ord r hr rest z) (role_sign T leaf sat a o ord r hr rest z)

open Leaf4Bands1To8 (middle role)

/-- The native high and low noncheap witnesses require no window rows at all. -/
theorem noncheap_excluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (wedge : HalfSupportToBand0.Slopes S)
    (h : HalfIdx) (ord : StrictOrder S (middle h))
    (guard : StrictRole S (blindMass T) (centerMass T) .noncheap) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  let rest := forkExtras T a
  let v := observedInputs T a rest
  have box := observed_nonfork_box T leaf sat q wedge a h 0 (by decide) rest
  have needed : Band0SparseTransport.Needed S v h 0 := by
    refine ⟨emitted_through69 T leaf sat q wedge a (middle h) ord .noncheap guard rest,?_⟩
    cases h <;> simp [Band0SparseTransport.late]
  cases h with
  | low => exact Band0SparseTransport.lowExcluded S v 0 box needed
  | high => exact Band0SparseTransport.highExcluded S v 0 box needed

theorem low_noforkcheap_excluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (ord : StrictOrder S .low)
    (guard : StrictRole S (blindMass T) (centerMass T) .noforkcheap) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  let rest := forkExtras T a
  let v := observedInputs T a rest
  apply Band0SparseTransport.lowExcluded S v 1
    (observed_nonfork_box T leaf sat q wedge a .low 1 (by decide) rest)
  refine ⟨emitted_through69 T leaf sat q wedge a .low ord .noforkcheap guard rest,?_⟩
  intro i hi z hz
  change (emitted S .b0 .low .noforkcheap v)[i]?=some z at hz
  change i∈[69] at hi
  obtain rfl := List.mem_singleton.mp hi
  have read : (emitted S .b0 .low .noforkcheap v)[69]?=some (75,r075 (S).b (S).Q v.adj) := rfl
  rw [read] at hz
  cases hz
  have ub := (HalfSupportToBand0.mixedWingContact_bounds T leaf).2
  change 0≤(S).b*(S).Q-HalfSupportToBand0.mixedWingContact T
  grind only

theorem high_noforkcheap_excluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (ord : StrictOrder S .high)
    (guard : StrictRole S (blindMass T) (centerMass T) .noforkcheap) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  let rest := forkExtras T a
  let v := observedInputs T a rest
  apply Band0SparseTransport.highExcluded S v 1
    (observed_nonfork_box T leaf sat q wedge a .high 1 (by decide) rest)
  refine ⟨emitted_through69 T leaf sat q wedge a .high ord .noforkcheap guard rest,?_⟩
  intro i hi z hz
  change (emitted S .b0 .high .noforkcheap v)[i]?=some z at hz
  change i∈[64] at hi
  obtain rfl := List.mem_singleton.mp hi
  have read : (emitted S .b0 .high .noforkcheap v)[64]?=
      some (70,r070 (S).N (S).c (S).A (S).β (H₀ S) (3-2) ((S).T*(S).b/(S).A)) := rfl
  rw [read] at hz
  cases hz
  exact Band0WindowGeometry.high_window T leaf sat q wedge ord guard.1

private theorem spare_price (p : State R) (qp : 0<p.q) (cap : p.E≤2*p.T*p.Q+3*p.T*p.w) :
    0≤r082 p.T p.s ((p.s-p.b)*p.T) (p.q*p.q/(p.A+p.T)) p.A p.q p.w p.Eall := by
  have nq := Ne.symm (Std.ne_of_lt qp)
  have qa : p.A+p.T=p.q := by dsimp only [State.A,State.T]; grind only
  have ident : p.q*p.q/p.q=p.q := by
    rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel nq,Semiring.mul_one]
  have cancel : p.b/p.q*p.q=p.b := Field.div_mul_cancel nq
  have rel : p.E=p.Eall-p.T*(p.b/p.q) := rfl
  have mass : p.q*p.Eall=p.q*p.E+p.T*p.b := calc
    _ = p.q*(p.E+p.T*(p.b/p.q)) := congrArg (p.q*·) (by grind only)
    _ = p.q*p.E+p.T*(p.b/p.q*p.q) := by grind only
    _ = _ := by rw [cancel]
  have h := OrderedRing.mul_le_mul_of_nonneg_left cap (Std.le_of_lt qp)
  unfold r082; rw [qa,ident,mass]
  clear mass qa ident rel cancel cap nq
  dsimp only [State.A,State.T,State.Q] at h ⊢
  grind only

theorem low_smallH_excluded (leaf : Leaf) (sat : Sat) (q : 1/2<q₀)
    (wedge : HalfSupportToBand0.Slopes S) (ord : StrictOrder S .low)
    (guard : StrictRole S (blindMass T) (centerMass T) .smallH) : False := by
  obtain ⟨a⟩ := probes_exist T leaf
  let rest := forkExtras T a
  let v := observedInputs T a rest
  apply Band0SparseTransport.lowExcluded S v 2
    (observed_nonfork_box T leaf sat q wedge a .low 2 (by decide) rest)
  refine ⟨emitted_through69 T leaf sat q wedge a .low ord .smallH guard rest,?_⟩
  intro i hi z hz
  change (emitted S .b0 .low .smallH v)[i]?=some z at hz
  change i∈[62,63] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · have read : (emitted S .b0 .low .smallH v)[62]?=some (74,
        r074 ((S).b*((S).a+3*(S).w-(S).F)-(S).a*((S).α-(S).Q))) := rfl
    rw [read] at hz; cases hz
    exact Band0MixedPhysical.low_mixed T leaf sat
  · have read : (emitted S .b0 .low .smallH v)[63]?=some (75,r075 (S).b (S).Q v.adj) := rfl
    rw [read] at hz; cases hz
    have ub := (HalfSupportToBand0.mixedWingContact_bounds T leaf).2
    change 0≤(S).b*(S).Q-HalfSupportToBand0.mixedWingContact T
    grind only

end Erdos1033.HalfSupportToBand0Complete
