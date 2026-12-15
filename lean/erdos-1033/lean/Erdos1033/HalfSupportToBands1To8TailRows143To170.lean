import Erdos1033.HalfSupportToBands1To8Closure
import Erdos1033.HalfSupportToBands1To8StructuralSections

/-! Shared terminal fork rows on the original positive-support marked table. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
namespace Erdos1033.HalfSupportToBands1To8TailRows143To170
open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppMoment posSupp_tight)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula MarkedBranch.Remaining
open MainStripBandAssembler Leaf4Bands1To8
local notation "R" => Real1033
variable {n : Nat} {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)} {A₀ : Mask n}
variable (T : EqualRowCostFaceKKT μ one W β A₀ w (1/2-β*totalMarkedMass w))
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
local notation "J" => Bridge dg W D₀ t₀

private theorem ml {a b c : R} (h : a≤b) (hc : 0≤c) : c*a≤c*b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc
private theorem mr {a b c : R} (h : a≤b) (hc : 0≤c) : a*c≤b*c :=
  OrderedRing.mul_le_mul_of_nonneg_right h hc
private theorem nn {a b : R} (ha : 0≤a) (hb : 0≤b) : 0≤a*b := OrderedRing.mul_nonneg ha hb
private theorem cancel (x : R) {y : R} (h : 0<y) : x/y*y=x := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt h)),Semiring.mul_one]

private def active (i : Fin n) : Prop := dg i=D₀ ∨ J i
private theorem rawAny (u : PosSupp w) (P : Fin n → Prop) :
    AnySlot u.val P ↔ P (Z u).i ∨ P (Z u).j ∨ P (Z u).l := by
  have h := mark5_perm k μ W t₀ u
  unfold SupportIndexedMarkLawsAndMoments.IsSlotPerm at h
  unfold AnySlot; grind only

private theorem placement (leaf : Leaf) (u : PosSupp w) :
    let z := Z u
    (z.kind=.mixed → dg z.i=D₀ ∧ dg z.l=m₀) ∧
    (z.kind=.wing → dg z.i=D₀ ∧ dg z.l≤dg z.j) ∧
    (z.kind=.center → J z.i ∧ dg z.l≤dg z.j) := by
  have md : m₀<D₀ := Std.lt_trans leaf.2.1.interior.1 leaf.2.1.interior.2
  dsimp only [mark5, sortPair]
  repeat' split
  all_goals dsimp only
  all_goals grind only [hasTop,hasBot,AnySlot]

private theorem activeCheap (leaf : Leaf) (sat : Sat) (cheap : (S).Q<(S).α+(S).b)
    {i : Fin n} (h : active T i) : pr i≤(S).A :=
  h.elim (HalfSupportToBand0.cheap_on_top T leaf sat cheap)
    (fun b => physical_bridge_cheap T leaf sat b)

private theorem anchorSlots (leaf : Leaf) (sat : Sat) (a : ProbePair T) (u : PosSupp w) :
    let z := Z u; let H := active T
    (z.kind=.mixed → H z.i ∧ H z.j ∧ ¬H z.l) ∧
    (z.kind=.wing → H z.i ∧ ¬H z.j ∧ ¬H z.l) ∧ (z.kind=.center → H z.i) := by
  let z := Z u
  have pl := placement T leaf u
  have sup := (finiteMarkLaws T leaf sat a.top u).support
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have td : t₀<D₀ := leaf.2.1.interior.2
  have no {x : Fin n} (lt : dg x<t₀) : ¬active T x := by
    rintro (top|mid); · grind only
    have := mid.1; grind only
  refine ⟨?_,?_,fun h => Or.inr ((pl.2.2 h).1)⟩
  · intro mx; rw [mx] at sup
    exact ⟨.inl (pl.1 mx).1,.inr sup.2.1,no (by have := (pl.1 mx).2; grind only)⟩
  · intro wi; rw [wi] at sup
    have coords := faceState_coords k μ one W β w
    have sum : dg z.j+dg z.l=m₀+t₀ := sup.1.trans (by rw [coords.2.2.2.1,coords.2.2.1])
    have nb := ((mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.1.mp wi).2
    have never : ¬(dg z.i=m₀ ∨ dg z.j=m₀ ∨ dg z.l=m₀) :=
      fun h => nb ((rawAny T u (fun i => dg i=m₀)).mpr h)
    have j : m₀≤dg z.j := argMin_le k dg z.j
    have l : m₀≤dg z.l := argMin_le k dg z.l
    exact ⟨.inl (pl.2.1 wi).1,no (by grind only),no (by grind only)⟩

private theorem modeEq (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    (if r=.center then (physicalInputs T a).n else 0*(S).w)=(sample T).n ∧
    (if fork r && !o.toBool then (physicalInputs T a).phi else 0*(S).w)=(sample T).φ := by
  have m := finiteRoleMasses T leaf
  constructor
  · rw [m.1]; by_cases c : r=.center
    · simp only [c,ite_true]; rfl
    · have z : centerMass T=0 := by
        cases r <;> first | contradiction | exact guard.2.2.2.2 | exact once_no_centers T leaf sat q guard.1 guard.2.2.2
      simp only [c,ite_false,Semiring.zero_mul,z]
  · cases o with
    | low => simp only [fr,MiddleOrder.toBool]; exact m.2.symm
    | high =>
      have z := high_means_no_flat (finiteGraphonTests T leaf sat a.top) ord
      simp only [fr,MiddleOrder.toBool,z,Semiring.zero_mul]; rfl

private def front (p : State R) (v : Inputs R) (n₁ φ : R) : List (Nat × R) :=
  let B := p.b+n₁; let both := v.pq+v.pn
  [(143,r143 v.used p.E p.T (p.w-n₁)),(144,r144 v.extra_e v.used p.T p.Q),
   (145,r145 p.q (momentValue p) p.k v.low p.F v.used v.extra_e p.T both),
   (146,r146 p.A p.V p.T p.F φ p.Q p.M n₁ p.q p.E p.k both),
   (147,r147 p.A p.V p.T p.F φ p.Q p.M n₁ p.q p.E p.k both),
   (148,r148 p.A p.V₀ p.q p.k v.low p.T B p.M p.Q n₁ both),
   (149,r149 v.R_act p.a B),(150,r150 p.s p.b p.Q v.R_act),
   (151,r151 p.T p.s v.R_act p.q p.Eall),(152,r152 p.A v.O_act v.R_act),
   (153,r153 p.T v.O_act p.Eall),(154,r154 p.s (v.O_act-v.R_act)),
   (155,r155 p.N (p.q*v.O_act-v.R_act))]

private theorem frontSign (leaf : Leaf) (sat : Sat) (a : ProbePair T)
    (ch : (S).Q<(S).α+(S).b) :
    ∀ z ∈ front S (physicalInputs T a) (sample T).n (sample T).φ, 0≤z.2 := by
  let o := observations T a.h
  let g := finiteGraphonTests T leaf sat a.top
  let pair := fun u : PosSupp w => o.G S (Z u).j+o.G S (Z u).l
  let eq := (ν).val fun u => (Z u).kind.Q*pair u
  let ec := (ν).val fun u => (Z u).kind.n*pair u
  have ee : PairExcessTests S o Z (ν).asTests eq ec := ⟨rfl,rfl⟩
  let tops := finiteTopCheap T leaf sat a.top true (fun _ => ch)
  have cc (u : PosSupp w) (h : (Z u).kind=.center) : o.price (Z u).i≤(S).A :=
    physical_bridge_cheap T leaf sat ((placement T leaf u).2.2 h).1
  have free {i : Fin n} (hi : o.price i≤(S).A) : o.G S i=0 := by
    simp only [Observables.G,excess,ite_eq_left hi]
  have used : (ν).asTests.has (fun u => if (Z u).kind=.wing ∨ (Z u).kind=.center then
      (Z u).total (o.G S) else 0) (eq+ec) := by
    change (ν).val _= (ν).val _ + (ν).val _
    rw [← (ν).add]; apply congrArg (ν).val; funext u
    cases e : (Z u).kind <;>
      simp only [Kind.Q,Kind.n,reduceCtorEq,or_self,true_or,or_true,ite_true,ite_false,pair,
        Mark.total,Semiring.one_mul,Semiring.zero_mul,Semiring.add_zero,AddCommMonoid.zero_add]
    · rw [free (tops u (Or.inr ⟨rfl,e⟩))]; grind only
    · rw [free (cc u e)]; grind only
  have second : (ν).asTests.has (fun u => if (Z u).kind=.center then (Z u).total (o.G S) else 0) ec := by
    apply congrArg (ν).val; funext u
    cases e : (Z u).kind <;> simp only [Kind.n,reduceCtorEq,ite_true,ite_false,pair,Mark.total,
      Semiring.one_mul,Semiring.zero_mul]
    rw [free (cc u e)]; grind only
  let marg := finitePaidMarginal T a.h
  let pairs := finitePairPrices T a.h
  have ⟨_,x143,x144⟩ := fork_excess g pairs tops cc used second
  have p145 := row145 g marg (finiteMomentSection T a.h) ee
  have p146 := row146 g pairs cc ee; have p147 := row147 g pairs cc ee
  have p148 := row148 g marg (finiteRawSection T leaf sat a.top) pairs cc
  obtain ⟨x149,x150,x151,x152,x153,x154,x155⟩ := anchor_measure_rows g marg (active T)
    (fun _ => activeCheap T leaf sat ch) (anchorSlots T leaf sat a) rfl rfl
  intro z hz
  simp only [front,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst z
  all_goals first | exact x143 | exact x144 | exact p145 | exact p146 | exact p147 | exact p148 | exact x149 | exact x150 | exact x151 | exact x152 | exact x153 | exact x154 | exact x155
private theorem cf {p : State R} {Y : Type} {o : Observables Y R} (v : VertexLaws p o) (x : Y) :
    0<clippedPrice p o x ∧ p.A≤clippedPrice p o x ∧ o.price x≤clippedPrice p o x ∧
    clippedPrice p o x≤p.q ∧ 0≤o.r p x ∧
    (1+o.r p x)*clippedPrice p o x=p.q := by
  have sg := v.interior.signs
  have hh := v.interior.half; have bx := v.price x
  have aq : p.A≤p.q := by dsimp [State.A]; grind only
  have rn := (priceIdentities sg.1 (show p.A+p.q=1 by dsimp [State.A]; grind only) aq bx.1 bx.2).1
  by_cases h : o.price x≤p.A
  · have := cancel p.q sg.1
    simp only [clippedPrice,Observables.r,rate,h,ite_true] at rn ⊢; grind only
  · have xp : 0<o.price x := by grind only
    have := cancel p.q xp
    simp only [clippedPrice,Observables.r,rate,h,ite_false] at rn ⊢; grind only

private theorem antirate {p : State R} {Y : Type} {o : Observables Y R} (v : VertexLaws p o)
    {x y : Y} (h : clippedPrice p o x≤clippedPrice p o y) : o.r p y≤o.r p x := by
  have a := cf v x; have b := cf v y
  have m := ml h (show 0≤1+o.r p x by grind only)
  apply Std.not_lt.mp; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_right bad b.1; grind only

private def choose₂ {Y : Type} (f : Y → R) (x y : Y) : Y := if f x≤f y then y else x
private def pick {Y : Type} (p : State R) (o : Observables Y R) (z : Mark Y) : Y :=
  let c := clippedPrice p o
  choose₂ c z.i (choose₂ c z.j z.l)

private theorem pickInfo {Y : Type} {p : State R} {o : Observables Y R}
    (v : VertexLaws p o) (z : Mark Y) :
    let c := clippedPrice p o; let x := pick p o z
    (x=z.i ∨ x=z.j ∨ x=z.l) ∧ (c z.i≤c x ∧ c z.j≤c x ∧ c z.l≤c x) ∧
      leastRate p o z=o.r p x ∧ (o.price z.i≤p.A → x=z.j ∨ x=z.l) := by
  have ci : o.price z.i≤p.A → clippedPrice p o z.i=p.A := fun h => ite_eq_left h
  have cj := (cf v z.j).2.1; have cl := (cf v z.l).2.1
  let c := clippedPrice p o
  have both (x y : Y) : c x≤c (choose₂ c x y) ∧ c y≤c (choose₂ c x y) ∧
      (choose₂ c x y=x ∨ choose₂ c x y=y) := by
    unfold choose₂; split <;> grind only
  let b := choose₂ c z.j z.l
  have jb := both z.j z.l; have ib := both z.i b
  change (pick p o z=z.i ∨ pick p o z=z.j ∨ pick p o z=z.l) ∧ _
  have mem : pick p o z=z.i ∨ pick p o z=z.j ∨ pick p o z=z.l := by
    change choose₂ c z.i b=_ ∨ _; rcases ib.2.2 with e|e
    · exact .inl e
    · change choose₂ c z.i b=_ ∨ choose₂ c z.i b=_ ∨ choose₂ c z.i b=_
      rw [e]; exact .inr jb.2.2
  have j : c z.j≤c (pick p o z) := Std.le_trans jb.1 ib.2.1
  have l : c z.l≤c (pick p o z) := Std.le_trans jb.2.1 ib.2.1
  refine ⟨mem,⟨ib.1,j,l⟩,?_,?_⟩
  · have i' := antirate v ib.1; have j' := antirate v j; have l' := antirate v l
    change o.r p (pick p o z)≤_ at i'
    rcases mem with e|e|e <;> rw [e] at i' j' l' ⊢ <;> unfold leastRate clip <;> grind only
  · intro h
    have le : c z.i≤c b := by rw [show c z.i=p.A from ci h]; exact Std.le_trans cj jb.1
    change choose₂ c z.i b=z.j ∨ choose₂ c z.i b=z.l
    rw [choose₂,ite_eq_left le]; exact jb.2.2

private theorem oppRates {Y : Type} {p : State R} {o : Observables Y R} (v : VertexLaws p o)
    {x y : Y} (pair : o.price x+o.price y≤1) (ord : clippedPrice p o y≤clippedPrice p o x) :
    larger p.T (p.q*p.q/(p.A+o.r p x)-p.A) ≤ o.r p y := by
  let a := clippedPrice p o x; let b := clippedPrice p o y
  have sg := v.interior.signs; have hh := v.interior.half
  have hx := cf v x; have hy := cf v y
  have ab : a+b≤1 := by
    unfold a b clippedPrice; split <;> split <;> dsimp only [State.A] at * <;> grind only
  have le : b≤a := ord
  have bx : 0<b := hy.1; have ax : 0<a := hx.1
  have eqx : (p.A+o.r p x)*a=p.q*(1-a) := by
    have e : (1+o.r p x)*a=p.q := hx.2.2.2.2.2; dsimp only [State.A]; grind only
  have eqy : (p.A+o.r p y)*b=p.q*(1-b) := by
    have e : (1+o.r p y)*b=p.q := hy.2.2.2.2.2; dsimp only [State.A]; grind only
  have ht : p.T≤o.r p y := by
    have e : (1+o.r p y)*b=p.q := hy.2.2.2.2.2
    have := ml (show 2*b≤1 by grind only) (Std.le_of_lt sg.2.1)
    apply Std.not_lt.mp; intro bad; have := OrderedRing.mul_lt_mul_of_pos_right bad bx
    dsimp only [State.T] at *; grind only
  have prod : p.q*p.q≤(p.A+o.r p x)*(p.A+o.r p y) := by
    have e : ((p.A+o.r p x)*a)*((p.A+o.r p y)*b)=(p.q*(1-a))*(p.q*(1-b)) := by rw [eqx,eqy]
    have := ml ab (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.1))
    apply Std.not_lt.mp; intro bad; have := OrderedRing.mul_lt_mul_of_pos_right bad (OrderedRing.mul_pos ax bx)
    grind only
  have dp : 0<p.A+o.r p x := by grind only
  have ub : p.q*p.q/(p.A+o.r p x)-p.A≤o.r p y := by
    have := cancel (p.q*p.q) dp
    apply Std.not_lt.mp; intro bad; have := OrderedRing.mul_lt_mul_of_pos_right bad dp; grind only
  unfold larger; split <;> assumption

private theorem rawRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (x : Fin n) :
    (S).A*dg x≤(S).c ∧ pr x*dg x≤(S).c := by
  have g := finiteGraphonTests T leaf sat a.top
  have h := (Vμ).mono (f:=fun i => pr i*W x i) (g:=fun i => (S).q*W x i)
    (fun i => mr (g.vertex.price i).2 (T.box x i).1)
  have c := (faceState_coords k μ one W β w).2.2.2.2.2.1
  rw [(Vμ).scale,show (Vμ).val (fun i => pr i*W x i)=_ from paidRow T x] at h
  change dg x-(1/2-β*totalMarkedMass w)≤(S).q*dg x at h
  exact ⟨by rw [c]; dsimp only [State.A]; grind only,by rw [c]; exact price_mul_deg_le_c T x⟩

private def nearEnd (p : State R) (v : Inputs R) (n₁ φ : R) : List (Nat × R) :=
  [(166,r166 p.T n₁ p.A v.xc),(167,r167 p.T (p.w-n₁-φ) p.A v.xu),
   (168,r168 p.c v.xc n₁ p.q p.m p.D v.pn),(169,r169 p.A p.c v.xc n₁ p.q (floorH p))]

private theorem nearSign (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (ch : (S).Q<(S).α+(S).b) :
    ∀ z ∈ nearEnd S (physicalInputs T a) (sample T).n (sample T).φ, 0≤z.2 := by
  let g := finiteGraphonTests T leaf sat a.top
  let o := observations T a.h
  let x (u : PosSupp w) := pick S o (Z u)
  have cf' (u : PosSupp w) (h : (Z u).kind=.center) := (placement T leaf u).2.2 h
  have chi (u : PosSupp w) := pickInfo g.vertex (Z u)
  have eq : (fun u : PosSupp w => leastRate S o (Z u))=fun u => o.r S (x u) :=
    funext fun u => (chi u).2.2.1
  have ht : LeastTests S o Z (ν).asTests (physicalInputs T a).xc (physicalInputs T a).xu := ⟨rfl,rfl⟩
  have mc := ht.1; have mu := ht.2
  have same (u) : o.r S (x u)=leastRate S o (Z u) := (congrFun eq u).symm
  have fc (u : PosSupp w) (h : (Z u).kind=.center) : floorH S≤(S).A*dg (Z u).l := by
    have kinds := (mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.2.1.mp h
    have ne : dg (Z u).l≠m₀ := fun e => kinds.1.2 ((rawAny T u (fun i => dg i=m₀)).mpr (.inr (.inr e)))
    have le : m₀≤dg (Z u).l := argMin_le k dg (Z u).l
    exact HalfSupportToBand0.bridge_neighbor_floor T leaf q sat ch (cf' u h).1 (by grind only)
      ((T.symm ..) ▸ (mark5_edges T t₀ u).2.2)
  have ⟨s166,s167,s168,s169⟩ := least_ratio_rows g x
    (fun u h => (chi u).2.2.2 (physical_bridge_cheap T leaf sat (cf' u h).1))
    (fun u => (chi u).1) (fun u => (chi u).2.1) (rawRows T leaf sat a) fc
    (xc := (physicalInputs T a).xc) (xu := (physicalInputs T a).xu)
    (by change (ν).asTests.has (fun u => (Z u).kind.n*o.r S (x u)) _; simp only [same]; exact mc)
    (by change (ν).asTests.has (fun u => ((Z u).kind.w-(Z u).kind.n-(Z u).kind.φ)*o.r S (x u)) _
        simp only [same]; exact mu)
  intro z hz; simp only [nearEnd,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h <;> subst z <;> first | exact s166 | exact s167 | exact s168 | exact s169
private def take (once : Bool) : Kind → R
  | .ordinary => 1 | .flat => if once then 1 else 0 | _ => 0
private theorem takeNN (flag : Bool) (kd : Kind) : 0≤take flag kd := by
  cases flag <;> cases kd <;> dsimp only [take] <;> grind only
private def family (flag : Bool) : Moment (PosSupp w) R where
  val f := (ν).val fun u => take flag (Z u).kind*f u
  add f g := by rw [← (ν).add]; exact congrArg (ν).val (funext fun _ => by grind only)
  scale c f := by rw [← (ν).scale]; exact congrArg (ν).val (funext fun _ => by grind only)
  mono h := (ν).mono fun u => ml (h u) (takeNN ..)

private theorem familyMass (leaf : Leaf) (sat : Sat) (a : ProbePair T) (flag : Bool) :
    (family T flag).mass=keptMass S (sample T).n (sample T).φ flag := by
  let g := finiteGraphonTests T leaf sat a.top
  have m : (ν).val (fun u => (Z u).kind.w)=(S).w := g.neither
  have n' : (ν).val (fun u => (Z u).kind.n)=(sample T).n := g.center
  have f : (ν).val (fun u => (Z u).kind.φ)=(sample T).φ := g.flat
  change (ν).val (fun u => take flag (Z u).kind*1)=_
  cases flag
  · change _=(S).w-(sample T).n-(sample T).φ
    rw [← m,← n',← f,← (ν).sub,← (ν).sub]; apply congrArg (ν).val
    funext u; cases (Z u).kind <;> dsimp [take,Kind.w,Kind.n,Kind.φ] <;> grind only
  · change _=(S).w-(sample T).n
    rw [← m,← n',← (ν).sub]; apply congrArg (ν).val
    funext u; cases (Z u).kind <;> dsimp [take,Kind.w,Kind.n] <;> grind only

local notation "O" => observations T (topAnchor k μ W)
private def site (u : PosSupp w) := pick S O (Z u)
private def rho (u : PosSupp w) := (O).r S (site T u)
private def fee (u : PosSupp w) := larger (S).T ((S).q*(S).q/((S).A+rho T u)-(S).A)

private theorem feeFloor (u : PosSupp w) :
    (S).T≤fee T u ∧ (S).q*(S).q/((S).A+rho T u)-(S).A≤fee T u := by
  unfold fee larger; split <;> grind only

private theorem rateCap (leaf : Leaf) (sat : Sat) (a : ProbePair T) (flag : Bool)
    (ok : OnceFlat k μ W w t₀ a.j flag) : (family T flag).val (rho T)≤K S := by
  obtain ⟨lo,mid,hi,m,_,_,sec⟩ := finiteReciprocalSection T leaf sat a ok
  have eq (u : PosSupp w) : lo u=rho T u := by
    have h := sec.1 u
    have z := (pickInfo (finiteGraphonTests T leaf sat (h:=topAnchor k μ W) rfl).vertex (Z u)).2.2.1
    change leastRate S O (Z u)=rho T u at z
    rw [← z]; unfold leastRate clip
    obtain ⟨le,le',hp⟩ := h
    change lo u≤mid u at le
    change ((lo u=(O).r S (Z u).i ∧ mid u=(O).r S (Z u).j ∧ hi u=(O).r S (Z u).l) ∨ _) at hp
    rcases hp with h|h|h|h|h|h <;> dsimp only [observations,Observables.r] at h ⊢ <;> grind only
  have ht := sec.2.1
  change (ν).val (fun u => take flag (Z u).kind*lo u)=m at ht
  rw [funext eq] at ht
  exact Std.le_trans (Std.le_of_eq ht) sec.2.2.2.2

include T in
private theorem opposite (v x y z : Fin n) (xy : 0<W x y) (sc : dg x+dg y+dg z=β)
    (vx : 0<W v x) (vy : 0<W v y) : dg v≤dg z := by
  have c := T.cap (v,x,y) ⟨vx,xy,by rw [T.symm]; exact vy⟩
  change dg v+dg x+dg y≤β at c; grind only

/-- Every selected mark has a common missed slot for this particular occupied pair. -/
private theorem hole (leaf : Leaf) (sat : Sat) {h j : Fin n} (hd : dg h=D₀) (jd : dg j=t₀)
    (flag : Bool) (ok : OnceFlat k μ W w t₀ j flag) (u : PosSupp w)
    (on : take flag (Z u).kind=1) :
    ∃ y, (y=(Z u).i ∨ y=(Z u).j ∨ y=(Z u).l) ∧ dg y≠m₀ ∧ W h y=0 ∧ W j y=0 := by
  have ks := mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)
  have miss : Missed k μ W t₀ flag u.val := by
    cases e : (Z u).kind <;> rw [e] at on
    case ordinary =>
      obtain ⟨ne,nj,up⟩ := ks.2.2.2.2.mp e
      exact ⟨ne,nj,Or.inr up⟩
    case flat =>
      have yes : flag=true := by cases flag <;> first | rfl | (change (0:R)=1 at on; grind only)
      obtain ⟨ne,nj,_⟩ := ks.2.2.2.1.mp e
      exact ⟨ne,nj,Or.inl yes⟩
    all_goals change (0:R)=1 at on; grind only
  obtain ⟨ne,nb,rr⟩ := miss
  let x := u.val.1; let y := u.val.2.1; let z := u.val.2.2
  obtain ⟨⟨xy,yz,zx⟩,s⟩ := posSupp_tight T.face u
  change dg x+dg y+dg z=β at s
  have N : dg x≠D₀ ∧ dg y≠D₀ ∧ dg z≠D₀ := by have := ne.1; unfold hasTop at this; grind only
  have B : dg x≠m₀ ∧ dg y≠m₀ ∧ dg z≠m₀ := by have := ne.2; unfold hasBot at this; grind only
  have NJ : ¬J x ∧ ¬J y ∧ ¬J z := by unfold AnySlot at nb; grind only
  have topcap (i : Fin n) (bh : ¬J i) (hit : 0<W h i) : dg i<t₀ := by
    apply Std.not_le.mp; intro le
    have eq : dg i=t₀ := by
      apply Std.le_antisymm _ le; apply Std.not_lt.mp; intro gt
      have kill := (finiteGraphRows T leaf sat hd).vertex.highMiss i
        (by rw [(faceState_coords k μ one W β w).2.2.1]; exact gt)
      exact (Std.ne_of_lt hit) kill.symm
    exact bh ⟨eq,h,hd,hit⟩
  have noThree : ¬(0<W j x ∧ 0<W j y ∧ 0<W j z) := by
    intro ⟨ex,ey,ez⟩
    have lx := opposite T j y z x yz (by grind only) ey ez
    have ly := opposite T j z x y zx (by grind only) ez ex
    have lz := opposite T j x y z xy s ex ey
    have all : AllSlots u.val (fun i => t₀≤dg i) := by change t₀≤dg x ∧ t₀≤dg y ∧ t₀≤dg z; grind only
    exact rr.elim (fun yes => ok yes u ⟨ne,nb,all⟩ ⟨ex,ey,ez⟩) (fun no => no all)
  have cx := topcap x NJ.1; have cy := topcap y NJ.2.1; have cz := topcap z NJ.2.2
  have hx := opposite T h y z x yz (by grind only)
  have hy := opposite T h z x y zx (by grind only)
  have hz := opposite T h x y z xy s
  have jx := opposite T j y z x yz (by grind only)
  have jy := opposite T j z x y zx (by grind only)
  have jz := opposite T j x y z xy s
  have lx : dg x≤D₀ := le_argMax k dg x; have ly : dg y≤D₀ := le_argMax k dg y
  have lz : dg z≤D₀ := le_argMax k dg z
  have zero (v i : Fin n) (e : ¬0<W v i) : W v i=0 := Std.le_antisymm (Std.not_lt.mp e) (T.box v i).1
  have raw : AnySlot u.val (fun i => dg i≠m₀ ∧ W h i=0 ∧ W j i=0) := by
    change (dg x≠m₀ ∧ W h x=0 ∧ W j x=0) ∨ (dg y≠m₀ ∧ W h y=0 ∧ W j y=0) ∨
      (dg z≠m₀ ∧ W h z=0 ∧ W j z=0)
    by_cases ex : 0<W h x <;> by_cases ey : 0<W h y <;> by_cases ez : 0<W h z <;> grind only
  rcases (rawAny T u _).mp raw with a|a|a
  · exact ⟨_,.inl rfl,a⟩
  · exact ⟨_,.inr (.inl rfl),a⟩
  · exact ⟨_,.inr (.inr rfl),a⟩

private theorem costAt (leaf : Leaf) (sat : Sat) (flag : Bool)
    (exc : ∀ j, J j → OnceFlat k μ W w t₀ j flag)
    (blind : blindMass T=0) {v : Fin n} (av : active T v) :
    (family T flag).val (fun u => fee T u*W (site T u) v)≤K S := by
  obtain ⟨h,j,hd,jd,edge,side⟩ : ∃ h j, dg h=D₀ ∧ dg j=t₀ ∧ 0<W h j ∧ (v=h ∨ v=j) := by
    rcases av with hd|bj
    · obtain ⟨j,bj,e⟩ := zeroBlind_neighbors T blind hd
      exact ⟨_,_,hd,bj.1,e,.inl rfl⟩
    · obtain ⟨jd,h,hd,e⟩ := bj; exact ⟨_,_,hd,jd,e,.inr rfl⟩
  let gap (i : Fin n) := exteriorGap μ W m₀ h j i
  let f (i : Fin n) := gap i*(O).r S i
  let g := finiteGraphonTests T leaf sat (h:=topAnchor k μ W) rfl
  have iy (i : Fin n) := cf g.vertex i
  have gn (i : Fin n) : 0≤gap i := by
    dsimp only [gap,exteriorGap]; split
    · exact Std.le_refl _
    · rename_i e; have m : m₀≤dg i := argMin_le k dg i
      have := (SupportIndexedMarkLawsAndMoments.unconditional_off_bottom_disjoint T.symm T.box T.cap
        (show D₀+t₀+m₀=β by grind only) hd jd (i:=i) (by grind only) edge).2
      grind only
  have fn (i : Fin n) : 0≤f i := nn (gn i) (iy i).2.2.2.2.1
  have cap : (ν).val (fun u => (Z u).total f)≤K S := by
    have marg := finitePaidMarginal T (topAnchor k μ W) f _ rfl
    change (ν).val _=(Vμ).val (fun i => pr i*f i) at marg
    rw [marg,← HalfSupportToBand0.deficit_gap T hd jd]; apply (Vμ).mono; intro i
    have prc := priceIdentities g.vertex.interior.signs.1
      (show (S).A+(S).q=1 by dsimp [State.A]; grind only)
      (show (S).A≤(S).q by have := g.vertex.interior.half; dsimp [State.A]; grind only)
      (g.vertex.price i).1 (g.vertex.price i).2
    have hpaid : pr i*(O).r S i≤q₀-pr i := prc.2.2.2.1
    by_cases bot : dg i=m₀
    · simp only [f,gap,exteriorGap,bot,ite_true,sat i bot]; grind only
    · have h' := mr hpaid (gn i); simp only [f,gap,exteriorGap,bot,ite_false] at h' ⊢; grind only
  apply Std.le_trans _ cap
  change (ν).val (fun u => take flag (Z u).kind*(fee T u*W (site T u) v))≤_
  apply (ν).mono; intro u
  have fi := fn (Z u).i; have fj := fn (Z u).j; have fl := fn (Z u).l
  change take flag (Z u).kind*(fee T u*W (site T u) v)≤f (Z u).i+f (Z u).j+f (Z u).l
  have dis : take flag (Z u).kind=0 ∨ take flag (Z u).kind=1 := by
    cases flag <;> cases (Z u).kind <;> dsimp [take] <;> grind only
  rcases dis with off|on
  · rw [off]; grind only
  · rw [on,Semiring.one_mul]
    let x := site T u
    by_cases occ : 0<W x v
    · obtain ⟨y,mem,out,hy,jy⟩ := hole T leaf sat hd jd flag (exc j ⟨jd,h,hd,edge⟩) u on
      have diff : x≠y := by
        intro e; have ev : W v y=0 := side.elim (fun t => t ▸ hy) (fun t => t ▸ jy)
        rw [e,T.symm,ev] at occ; exact Std.lt_irrefl occ
      have choice := pickInfo g.vertex (Z u)
      have xm : x=(Z u).i ∨ x=(Z u).j ∨ x=(Z u).l := choice.1
      have capP : pr x+pr y≤1 := by
        have ps := finitePairPrices T (topAnchor k μ W) u
        change pr (Z u).i+pr (Z u).j≤1 ∧ pr (Z u).i+pr (Z u).l≤1 ∧ pr (Z u).j+pr (Z u).l≤1 at ps
        rcases mem with e|e|e <;> rcases xm with b|b|b <;> grind only
      have le : clippedPrice S O y≤clippedPrice S O x := by
        rcases mem with e|e|e <;> rw [e] <;> first | exact choice.2.1.1 | exact choice.2.1.2.1 | exact choice.2.1.2.2
      have pay : fee T u≤(O).r S y := oppRates g.vertex capP le
      have cost := mr pay (T.box x v).1
      have up := ml (T.box x v).2 (iy y).2.2.2.2.1
      have gy : f y=(O).r S y := by simp only [f,gap,exteriorGap,out,ite_false,hy,jy]; grind only
      change fee T u*W x v≤_
      rcases mem with e|e|e <;> rw [e] at gy <;> grind only
    · have z : W x v=0 := Std.le_antisymm (Std.not_lt.mp occ) (T.box x v).1
      change fee T u*W x v≤_; rw [z]; grind only
private theorem momentSum {X : Type} (s : Moment X R) (f : Fin n → X → R) :
    s.val (fun x => fsum (fun i => f i x))=fsum (fun i => s.val (f i)) := by
  unfold fsum; generalize List.finRange n=l
  induction l with
  | nil => change s.val (fun _ => 0)=0; rw [s.constVal,Semiring.zero_mul]
  | cons i l ih => change s.val (fun x => f i x+_)=s.val (f i)+_; rw [s.add,ih]

private theorem exchange {X : Type} (s : Moment X R) (f : X → Fin n → R) :
    s.val (fun x => (Vμ).val (f x))=(Vμ).val (fun i => s.val (fun x => f x i)) := by
  change s.val (fun x => fsum (fun i => μ i*f x i))=fsum (fun i => μ i*s.val (fun x => f x i))
  rw [momentSum]; exact fsum_congr fun i => s.scale _ _

private def expPrice (i : Fin n) := pos (pr i-(S).A)
private theorem expMass (leaf : Leaf) (sat : Sat) :
    (Vμ).val (expPrice T)=(S).Eall := by
  let g := finiteGraphRows T leaf sat (h:=topAnchor k μ W) rfl
  have f (i : Fin n) : pr i*(O).G S i=expPrice T i :=
    (priceIdentities g.vertex.interior.signs.1 (show (S).A+(S).q=1 by dsimp [State.A]; grind only)
      (show (S).A≤(S).q by have := g.vertex.interior.half; dsimp [State.A]; grind only)
      (g.vertex.price i).1 (g.vertex.price i).2).2.2.2.2
  rw [← funext f]; exact allExcessMoment g

private theorem omegaRow (x : Fin n) : (Vμ).val (fun i => (1-pr i)*W x i)=(S).c := by
  have eq (i : Fin n) : (1-pr i)*W x i=W x i-pr i*W x i := by grind only
  rw [funext eq,(Vμ).sub,show (Vμ).val (fun i => pr i*W x i)=_ from paidRow T x]
  change dg x-(dg x-(1/2-β*totalMarkedMass w))=(S).c
  rw [(faceState_coords k μ one W β w).2.2.2.2.2.1]; grind only

private theorem neighborExcess (leaf : Leaf) (sat : Sat) (u : PosSupp w) :
    (Vμ).val (fun i => expPrice T i*W (site T u) i)≤rho T u*(S).c := by
  let x := site T u
  let v := (finiteGraphonTests T leaf sat (h:=topAnchor k μ W) rfl).vertex
  have hp := cf v x
  have rn : 0≤rho T u := hp.2.2.2.2.1
  have eq : (1+rho T u)*clippedPrice S O x=(S).q := hp.2.2.2.2.2
  rw [← omegaRow T x,← (Vμ).scale]; apply (Vμ).mono; intro i
  change expPrice T i*W x i≤rho T u*((1-pr i)*W x i)
  by_cases hit : 0<W x i
  · have py : pr i≤(S).q := (v.price i).2
    have qu := v.interior.price
    have comp : clippedPrice S O x≤1-pr i := by
      have h := T.face.signs.occupied _ _ hit
      unfold clippedPrice; split
      · dsimp only [State.A]; grind only
      · change pr x≤_; grind only
    have pay := ml comp (show 0≤1+rho T u by grind only)
    have w0 := nn rn (show 0≤1-pr i by grind only)
    have single : expPrice T i≤rho T u*(1-pr i) := by
      dsimp only [expPrice,pos]; split <;> (try dsimp only [State.A]) <;> grind only
    have := mr single (T.box x i).1; grind only
  · rw [show W x i=0 from Std.le_antisymm (Std.not_lt.mp hit) (T.box x i).1]; grind only

private def maskedD (d : Fin n → R) := masked (active T) d

/-- Integrate each anchor's own pair budget, not the budget of one global pair. -/
private theorem integratedCost (leaf : Leaf) (sat : Sat) (flag : Bool)
    (exc : ∀ j, J j → OnceFlat k μ W w t₀ j flag) (blind : blindMass T=0)
    (d : Fin n → R) (dn : ∀ i, 0≤d i) :
    (family T flag).val (fun u => fee T u*(Vμ).val (fun i => maskedD T d i*W (site T u) i))≤
      K S*(Vμ).val (maskedD T d) := by
  let s := family T flag; let f := maskedD T d
  have eq (u : PosSupp w) : fee T u*(Vμ).val (fun i => f i*W (site T u) i)=
      (Vμ).val (fun i => f i*(fee T u*W (site T u) i)) := by
    rw [← (Vμ).scale]; exact congrArg (Vμ).val (funext fun _ => by grind only)
  change s.val (fun u => fee T u*(Vμ).val (fun i => f i*W (site T u) i))≤K S*(Vμ).val f
  rw [funext eq,exchange T,← (Vμ).scale]; apply (Vμ).mono; intro i
  rw [s.scale]
  by_cases ai : active T i
  · have pay := costAt T leaf sat flag exc blind ai
    have := ml pay (dn i)
    rw [show f i=d i from ite_eq_left ai]
    change d i*(family T flag).val _≤K S*d i; grind only
  · have z : f i=0 := ite_eq_right ai
    rw [z]; grind only

private theorem densityBills (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (ch : (S).Q<(S).α+(S).b) (blind : blindMass T=0) (flag : Bool)
    (exc : ∀ j, J j → OnceFlat k μ W w t₀ j flag)
    (d : Fin n → R) (d0 total anc ξ : R) (dn : ∀ i, 0≤d i) (xn : 0≤ξ)
    (mass : (Vμ).val d=total) (maskedMass : (Vμ).val (maskedD T d)=anc)
    (row : ∀ x, d0≤(Vμ).val (fun i => d i*W x i))
    (dom : ∀ i, ξ*expPrice T i≤(S).T*d i) :
    let l := keptMass S (sample T).n (sample T).φ flag
    let den := (S).A*l+K S; let num := larger ((S).T*den) ((S).q*(S).q*l-(S).A*den)
    let target := (S).T*l*(d0-total+anc)+ξ*(l*(S).Eall-(S).c*K S)
    0≤r156 anc (K S) (S).T l d0 total ∧ 0≤r159 (K S) anc target ∧
      0≤r161 (S).T (K S) anc den num (pos target) ∧
      0≤r170 ξ (S).c ((family T flag).val (rho T)) l (S).T d0 (total/3) anc (S).Eall (K S) := by
  let s := family T flag
  let f := maskedD T d
  let I (u : PosSupp w) := (Vμ).val (fun i => f i*W (site T u) i)
  let l := keptMass S (sample T).n (sample T).φ flag
  let g := finiteGraphonTests T leaf sat a.top; have sg := g.vertex.interior.signs
  have tn := sg.2.2.1; have kn := (HalfSupportToBand0.anchor_payments T leaf q sat).1
  have fm : (Vμ).val f=anc := maskedMass
  have fn (i : Fin n) : 0≤f i := by
    dsimp only [f,maskedD,masked]; split <;> first | exact dn i | exact Std.le_refl _
  have fn' (i : Fin n) : f i≤d i := by
    dsimp only [f,maskedD,masked]; split <;> first | exact dn i | exact Std.le_refl _
  have sn : 0≤anc := fm ▸ (Vμ).nonneg fn
  have cn : 0≤(S).c := by
    rw [(faceState_coords k μ one W β w).2.2.2.2.2.1]
    have h := ExtremalPriceCeilingAndBottomLaws.rowCost_bounds T; grind only
  have hm : s.mass=l := familyMass T leaf sat a flag
  have ln : 0≤l := hm ▸ s.nonneg (fun _ => by change (0:R)≤1; grind only)
  have kin : (s.val (rho T))≤K S := rateCap T leaf sat a flag (exc a.j ⟨a.mid,a.h,a.top,a.hit⟩)
  have in0 (u) : 0≤I u := (Vμ).nonneg fun i => nn (fn i) (T.box _ _).1
  have cp : s.val (fun u => fee T u*I u)≤K S*anc := by
    rw [← fm]; exact integratedCost T leaf sat flag exc blind d dn
  have ir : (S).T*s.val I≤K S*anc := by
    rw [← s.scale]; exact Std.le_trans (s.mono fun u => mr (feeFloor T u).1 (in0 u)) cp
  have plain (u) : anc+d0-total≤I u := by
    let x := site T u
    have h := (Vμ).mono (f:=fun i => f i-f i*W x i) (g:=fun i => d i-d i*W x i) (fun i => by
      have := mr (fn' i) (show 0≤1-W x i by have := (T.box x i).2; grind only)
      grind only)
    rw [(Vμ).sub,(Vμ).sub,fm,mass] at h; have h' := row x
    change anc-I u≤_ at h; grind only
  have improved (u) : (S).T*(d0-total+anc)+ξ*((S).Eall-(S).c*rho T u)≤(S).T*I u := by
    let x := site T u; let e := expPrice T
    have b := (Vμ).mono (f:=fun i => ξ*(e i-e i*W x i))
      (g:=fun i => (S).T*((d i-f i)-(d i*W x i-f i*W x i))) (fun i => by
        by_cases ai : active T i
        · have fi : f i=d i := ite_eq_left ai
          have cheap := activeCheap T leaf sat ch ai
          have ei : e i=0 := by dsimp only [e,expPrice,pos]; split <;> grind only
          rw [fi,ei]; grind only
        · have fi : f i=0 := ite_eq_right ai
          have := mr (dom i) (show 0≤1-W x i by have := (T.box x i).2; grind only)
          change ξ*(expPrice T i-expPrice T i*W x i)≤_
          rw [fi]; grind only)
    rw [(Vμ).scale,(Vμ).scale,(Vμ).sub,(Vμ).sub,(Vμ).sub,(Vμ).sub,mass,fm,
      show (Vμ).val e=(S).Eall from expMass T leaf sat] at b
    have ne := ml (neighborExcess T leaf sat u) xn
    have lower := ml (row x) tn
    change ξ*((S).Eall-(Vμ).val (fun i => expPrice T i*W (site T u) i))≤
      (S).T*((total-anc)-((Vμ).val (fun i => d i*W x i)-I u)) at b
    grind only
  obtain ⟨r1,r2,r4⟩ := missed_anchor_rows s.asTests I (rho T) tn xn cn hm rfl rfl kin ir plain improved
  have r3 := coupled_jensen s.asTests (rho T) (fee T) I sg.1 tn ln kn sn xn cn hm rfl kin rfl cp
    (fun u => ⟨(cf (finiteGraphonTests T leaf sat (h:=topAnchor k μ W) rfl).vertex _).2.2.2.2.1,
      in0 u,(feeFloor T u).1,(feeFloor T u).2,improved u⟩)
  exact ⟨r1,r2,r3,r4⟩
private def lin (a b : R) (i : Fin n) := a+b*pr i

private theorem linForms (a : ProbePair T) (u v : R) :
    let d := lin (μ:=μ) (w:=w) u v
    (Vμ).val d=u+v*(3*(S).s) ∧
      (Vμ).val (maskedD T d)=u*(physicalInputs T a).O_act+v*(physicalInputs T a).R_act ∧
      ∀ x, (Vμ).val (fun i => d i*W x i)=u*dg x+v*(dg x-(S).c) := by
  let d := lin (μ:=μ) (w:=w) u v
  let h := indicator (F:=R) (active T)
  have m : (Vμ).mass=1 := KKTToSection.vertexMoment_mass μ T.pos one
  have p : (Vμ).val pr=3*(S).s := T.face.balance
  have mi : (Vμ).val h=(physicalInputs T a).O_act := rfl
  have pi : (Vμ).val (fun i => pr i*h i)=(physicalInputs T a).R_act := rfl
  refine ⟨?_,?_,?_⟩
  · change (Vμ).val (fun i => u+v*pr i)=_
    rw [(Vμ).add,(Vμ).constVal,m,(Vμ).scale,p]; grind only
  · have eq (i : Fin n) : maskedD T d i=u*h i+v*(pr i*h i) := by
      dsimp only [maskedD,d,lin,h,indicator,masked]; split <;> grind only
    rw [funext eq,(Vμ).add,(Vμ).scale,(Vμ).scale,mi,pi]
  · intro x
    have eq (i : Fin n) : d i*W x i=u*W x i+v*(pr i*W x i) := by dsimp [d,lin]; grind only
    rw [funext eq,(Vμ).add,(Vμ).scale,(Vμ).scale,
      show (Vμ).val (fun i => pr i*W x i)=_ from paidRow T x,
      (faceState_coords k μ one W β w).2.2.2.2.2.1]; rfl

private def triad (p : State R) (l anch diff xi : R) : List (Nat × R) :=
  let den := p.A*l+K p; let num := larger (p.T*den) (p.q*p.q*l-p.A*den)
  let target := p.T*l*(diff+anch)+xi*(l*p.Eall-p.c*K p)
  [(159,r159 (K p) anch target),(160,r160 (pos target) target),
   (161,r161 p.T (K p) anch den num (pos target))]

private def loopRows (p : State R) (v : Inputs R) (l : R) : List (Nat × R) :=
  let den := p.A*l+K p; let num := larger (p.T*den) (p.q*p.q*l-p.A*den)
  [(156,r156 (p.q*v.O_act-v.R_act) (K p) p.T l p.Z p.N),
   (156,r156 v.O_act (K p) p.T l p.m 1),(156,r156 v.R_act (K p) p.T l (p.m-p.c) (3*p.s)),
   (157,r157 num p.T den),(158,r158 num p.q l p.A den)] ++
  triad p l (v.O_act-v.R_act) (p.c-1+3*p.s) p.A ++
  triad p l v.R_act (p.m-p.c-3*p.s) p.q ++ triad p l v.O_act (p.m-1) 1

private def last (p : State R) (v : Inputs R) (n₁ φ : R) :=
  (170,r170 p.q p.c v.xu (p.w-n₁-φ) p.T (p.m-p.c) p.s v.R_act p.Eall (K p))

private theorem xuEq (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    (family T false).val (rho T)=(physicalInputs T a).xu := by
  change (ν).val (fun u => take false (Z u).kind*rho T u) =
    (ν).val (fun u => ((Z u).kind.w-(Z u).kind.n-(Z u).kind.φ)*leastRate S O (Z u))
  apply congrArg (ν).val; funext u
  have h := (pickInfo (finiteGraphonTests T leaf sat (h:=topAnchor k μ W) rfl).vertex (Z u)).2.2.1
  change take false (Z u).kind*rho T u=((Z u).kind.w-(Z u).kind.n-(Z u).kind.φ)*leastRate S O (Z u)
  change leastRate S O (Z u)=rho T u at h
  rw [h]; cases (Z u).kind <;> dsimp only [take,Kind.w,Kind.n,Kind.φ] <;> grind only

private theorem loopSign (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (ch : (S).Q<(S).α+(S).b) (blind : blindMass T=0) (flag : Bool)
    (exc : ∀ j, J j → OnceFlat k μ W w t₀ j flag) :
    (∀ z∈loopRows S (physicalInputs T a) (keptMass S (sample T).n (sample T).φ flag), 0≤z.2) ∧
      0≤(last S (physicalInputs T a) (sample T).n (sample T).φ).2 := by
  let v := physicalInputs T a
  let l := keptMass S (sample T).n (sample T).φ flag
  let g := finiteGraphonTests T leaf sat a.top; have sg := g.vertex.interior.signs
  have ap := sg.1; have qp := sg.2.1; have tn := sg.2.2.1
  let d := lin (μ:=μ) (w:=w)
  have ds (x) : (S).m≤dg x ∧ dg x≤(S).D := g.vertex.degree x
  have ps (x) : 0≤pr x ∧ pr x≤(S).q := (price_ceiling_and_bottom T leaf sat).1 x
  have qu := g.vertex.interior.price
  have facts (i : Fin n) :
      0≤d (S).q (-1) i ∧ 0≤d 1 0 i ∧ 0≤d 0 1 i ∧ 0≤d 1 (-1) i ∧
      0*expPrice T i≤(S).T*d (S).q (-1) i ∧
      1*expPrice T i≤(S).T*d 1 0 i ∧ (S).q*expPrice T i≤(S).T*d 0 1 i ∧
      (S).A*expPrice T i≤(S).T*d 1 (-1) i := by
    have p := ps i
    have h₁ := nn tn (show 0≤(S).q-pr i by grind only)
    have h₂ := nn tn p.1
    have h₃ := nn tn (show 0≤1-pr i by grind only)
    have h₄ := ml p.2 (Std.le_of_lt ap); have h₅ := ml p.2 (Std.le_of_lt qp)
    dsimp only [d,lin,expPrice,pos]; split <;> dsimp only [State.T,State.A] at * <;> grind only
  have eL := linForms T a (S).q (-1)
  have eO := linForms T a 1 0
  have eP := linForms T a 0 1
  have eN := linForms T a 1 (-1)
  have lambda := densityBills T leaf sat q a ch blind flag exc (d (S).q (-1))
    (S).Z (S).N ((S).q*v.O_act-v.R_act) 0 (fun i => (facts i).1) (Std.le_refl _)
    (by rw [eL.1]; dsimp only [State.N]; grind only) (by rw [eL.2.1]; dsimp only [v]; grind only)
    (fun x => by rw [eL.2.2 x]; have := ml (ds x).2 (Std.le_of_lt ap)
                 dsimp only [State.Z,State.A] at *; grind only) (fun i => (facts i).2.2.2.2.1)
  have ordinary := densityBills T leaf sat q a ch blind flag exc (d 1 0)
    (S).m 1 v.O_act 1 (fun i => (facts i).2.1) (by grind only)
    (by rw [eO.1]; grind only) (by rw [eO.2.1]; dsimp only [v]; grind only)
    (fun x => by rw [eO.2.2 x]; have := (ds x).1; grind only) (fun i => (facts i).2.2.2.2.2.1)
  have pi (f : Bool) (ok : ∀ j, J j → OnceFlat k μ W w t₀ j f) :=
    densityBills T leaf sat q a ch blind f ok (d 0 1) ((S).m-(S).c) (3*(S).s) v.R_act (S).q
      (fun i => (facts i).2.2.1) (Std.le_of_lt qp) (by rw [eP.1]; grind only)
      (by rw [eP.2.1]; dsimp only [v]; grind only)
      (fun x => by rw [eP.2.2 x]; have := (ds x).1; grind only) (fun i => (facts i).2.2.2.2.2.2.1)
  have neutral := densityBills T leaf sat q a ch blind flag exc (d 1 (-1))
    (S).c (1-3*(S).s) (v.O_act-v.R_act) (S).A (fun i => (facts i).2.2.2.1) (Std.le_of_lt ap)
    (by rw [eN.1]; grind only) (by rw [eN.2.1]; dsimp only [v]; grind only)
    (fun x => by rw [eN.2.2 x]; grind only) (fun i => (facts i).2.2.2.2.2.2.2)
  have paid := pi flag exc
  have jens (z : R) := jensen_primitives (S).T (S).A (S).q l (K S) z
  constructor
  · intro z hz
    change z∈loopRows S v l at hz
    simp only [loopRows,triad,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (((h|h|h|h|h)|(h|h|h))|(h|h|h))|(h|h|h)
    all_goals subst z
    · exact lambda.1
    · exact ordinary.1
    · exact paid.1
    · exact (jens 0).1
    · exact (jens 0).2.1
    · rw [show (S).c-1+3*(S).s=(S).c-(1-3*(S).s) by grind only]; exact neutral.2.1
    · exact (jens _).2.2
    · rw [show (S).c-1+3*(S).s=(S).c-(1-3*(S).s) by grind only]; exact neutral.2.2.1
    · exact paid.2.1
    · exact (jens _).2.2
    · exact paid.2.2.1
    · exact ordinary.2.1
    · exact (jens _).2.2
    · exact ordinary.2.2.1
  · have p := (pi false (fun _ _ h => by contradiction)).2.2.2
    rw [xuEq T leaf sat a,show 3*(S).s/3=(S).s by grind only] at p
    exact p
/-- Zero-based slices of the actual evaluator output. The centered role inserts
three earlier single rows and two pairs, shifting both slices by seven. -/
def tailSlice (ls : List (Nat × R)) (r : MainRole) : List (Nat × R) :=
  let start := if r=.center then 132 else 125
  (ls.drop start).take 27 ++ (ls.drop (start+37)).take 5

private def tailValues (p : State R) (v : Inputs R) (r : MainRole) (n₁ φ : R) :=
  (front p v n₁ φ ++ loopRows p v (keptMass p n₁ φ (r==.once))) ++
  (nearEnd p v n₁ φ ++ [last p v n₁ φ])

private theorem layout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    tailSlice (emitted p (physicalBand b) o r v) r =
      tailValues p v r (if r=.center then v.n else 0*p.w)
        (if fork r && !o.toBool then v.phi else 0*p.w) := by
  rw [sameEmitted]; cases r <;> cases o <;> first | contradiction | rfl

/-- In the actual loop order, the three plain rows use λ, ordinary and paid
mass; the three triplets use neutral, paid and ordinary mass. -/
theorem emittedTailTags (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    (tailSlice (emitted p (physicalBand b) o r v) r).map Prod.fst =
    [143,144,145,146,147,148,149,150,151,152,153,154,155,156,156,156,157,158,
     159,160,161,159,160,161,159,160,161,166,167,168,169,170] := by
  rw [layout _ _ _ _ _ fr]; rfl

private theorem forkHalf (leaf : Leaf) (sat : Sat) (a : ProbePair T)
    (strict : 2*(S).A*K S<(S).T*(S).a) : 1/2<q₀ := by
  let g := finiteGraphonTests T leaf sat a.top
  have kn : 0≤K S := by
    rw [← HalfSupportToBand0.deficit_gap T a.top a.mid]
    apply (Vμ).nonneg; intro i
    by_cases bot : dg i=m₀
    · rw [sat i bot]; grind only
    · have mn : m₀≤dg i := argMin_le k dg i
      have h := (SupportIndexedMarkLawsAndMoments.unconditional_off_bottom_disjoint T.symm T.box T.cap
        (show D₀+t₀+m₀=β by grind only) a.top a.mid (i:=i) (by grind only) a.hit).2
      exact nn (by have := (price_ceiling_and_bottom T leaf sat).1 i; grind only) (by grind only)
  have ak := nn (show 0≤2*(S).A by have := g.vertex.interior.signs.1; grind only) kn
  have hh : 1/2≤q₀ := g.vertex.interior.half
  apply Std.not_le.mp; intro bad
  have tz : (S).T=0 := by change 2*q₀-1=0; grind only
  rw [tz] at strict; grind only

/-- All 32 signed occurrences, for every minimizing probe pair on the same
finite KKT table. Neither a band inequality nor a separate price bound is needed. -/
theorem emittedTailRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z ∈ tailSlice (emitted S (physicalBand b) o r (physicalInputs T a)) r, 0≤z.2 := by
  have strict : 2*(S).A*K S<(S).T*(S).a := by cases r <;> first | contradiction | exact guard.2.2.1
  have ch : (S).Q<(S).α+(S).b := by cases r <;> first | contradiction | exact guard.1
  have blind : blindMass T=0 := by cases r <;> first | contradiction | exact guard.2.1
  have q := forkHalf T leaf sat a strict
  have eq := modeEq T leaf sat q a o r fr ord guard
  have h := loopSign T leaf sat q a ch blind (r==.once) (fun _ br => physicalOnceFlat T leaf sat q br guard)
  intro z hz
  rw [layout _ _ _ _ _ fr,eq.1,eq.2] at hz
  simp only [tailValues,List.mem_append,List.mem_singleton] at hz
  rcases hz with (h₁|h₂)|(h₃|h₄)
  · exact frontSign T leaf sat a ch z h₁
  · exact h.1 z h₂
  · exact nearSign T leaf sat q a ch z h₃
  · exact h₄ ▸ h.2

/-- The mixed-contact column is absent from both slices. -/
theorem emittedTailRowsWithContact (leaf : Leaf) (sat : Sat) (a : ProbePair T) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) (contact : R) :
    ∀ z ∈ tailSlice (emitted S (physicalBand b) o r {physicalInputs T a with adj := contact}) r, 0≤z.2 := by
  have e := emittedTailRows T leaf sat a b o r fr ord guard
  rw [layout _ _ _ _ _ fr] at e ⊢
  exact e

open HalfSupportToMasterProfileGlue LexSelectedToCutRemainderAndSelected
open WeaklySafeCarrierAndMomentSelection

/-- Native half-support entry point: only the unique bottom and the native leaf,
order and role assumptions; an occupied minimizing pair exists on this face. -/
theorem halfSupportFace_tailRows (F : HalfSupportFace) (unique : UniqueBottom F)
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole) (fr : fork r=true)
    (ord : StrictOrder (faceState F.hm F.μ F.one F.W F.β F.w) o)
    (guard : StrictRole (faceState F.hm F.μ F.one F.W F.β F.w)
      (blindMass F.equalRowCost) (centerMass F.equalRowCost) r) :
    ∃ a : ProbePair F.equalRowCost, ∀ z ∈ tailSlice
      (emitted (faceState F.hm F.μ F.one F.W F.β F.w) (physicalBand b) o r
        (physicalInputs F.equalRowCost a)) r, 0≤z.2 := by
  obtain ⟨a⟩ := probes_exist F.equalRowCost leaf
  exact ⟨a,emittedTailRows F.equalRowCost leaf
    (HalfSupportToBands1To8StructuralSections.halfSupportFace_bottomSat F unique) a b o r fr ord guard⟩

/-- On the selected face the installed six structural sections and upper cutoff
remain available alongside the tail signs; none is a row hypothesis. -/
theorem halfSupportFace_sectionsAndTailRows (F : HalfSupportFace) (unique : UniqueBottom F)
    (lex : LexSelected F.β (F.μ,F.W)) (activeScore : 263/182<F.β)
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole) (fr : fork r=true)
    (ord : StrictOrder (faceState F.hm F.μ F.one F.W F.β F.w) o)
    (guard : StrictRole (faceState F.hm F.μ F.one F.W F.β F.w)
      (blindMass F.equalRowCost) (centerMass F.equalRowCost) r) :
    HalfSupportToBands1To8StructuralSections.StructuralConclusions F (r==.once) ∧
      Leaf4UpperCutoff.Laws (EndToEndBridgeV2.profileToUpperPoint F.profile) ∧
      ∃ a : ProbePair F.equalRowCost, ∀ z ∈ tailSlice
        (emitted (faceState F.hm F.μ F.one F.W F.β F.w) (physicalBand b) o r
          (physicalInputs F.equalRowCost a)) r, 0≤z.2 :=
  ⟨HalfSupportToBands1To8StructuralSections.halfSupportFace_allSixStructuralSections_of_strictFork
     F unique lex activeScore leaf r fr guard,
   (HalfSupportToBands1To8StructuralSections.halfSupportFace_upperCutoff_v2_bundle
     F unique lex activeScore leaf).2.2.2.2.1,
   halfSupportFace_tailRows F unique leaf b o r fr ord guard⟩
end Erdos1033.HalfSupportToBands1To8TailRows143To170
