import Erdos1033.HalfSupportToBands1To8Closure
import Erdos1033.HalfSupportToBands1To8StructuralSections

/-! Shared fork signs on the native positive-support table. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Erdos1033.HalfSupportToBands1To8ForkRows107To140
open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT UnconditionalAdmissibleKKT
open StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppMoment posSupp_tight)
open HalfSupportToBands1To8 HalfSupportToBands1To8Complete
open Leaf4RawBills MarkedToLP MarkedBranch MarkedBranch.Formula MarkedBranch.Remaining
open MainStripBandAssembler Leaf4Bands1To8
local notation "R" => Real1033
variable {n : Nat} {μ : Fin n → R} {one : fsum μ=1} {W : Kernel n R} {β : R}
  {w : List (R × Triple n)}
variable (T : EqualRowCostFaceKKT μ one W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w))
local notation "k" => T.nonempty
local notation "dg" => degree μ W
local notation "pr" => price μ w
local notation "m₀" => minDeg k μ W
local notation "D₀" => maxDeg k μ W
local notation "t₀" => (β-m₀-D₀)
local notation "c₀" => (1/2-β*totalMarkedMass w)
local notation "q₀" => pr (botAnchor k μ W)
local notation "S" => faceState k μ one W β w
local notation "Leaf" => EndToEndBridgeV2.Leaf4Top (faceBotProfile k μ one W β w)
  ExtremalPriceCeilingAndBottomLaws.realY0
local notation "Sat" => BottomSaturated T
local notation "Z" => mark5 (w := w) k μ W t₀
local notation "Vμ" => vertMoment T.pos
local notation "ν" => posSuppMoment w
local notation "J" => Bridge dg W D₀ t₀
local notation "sp" => spoke μ W w m₀
local notation "cheapS" => ((S).Q<(S).α+(S).b)
local notation "strictS" => (2*(S).A*K S<(S).T*(S).a)
local notation "Za" => HalfSupportToBands1To8StructuralSections.mark5 k μ W t₀
local notation "Zs" => HalfSupportToBands1To8StructuralSections.symmMark5 k μ W t₀ w
local notation "σ" => HalfSupportToBands1To8StructuralSections.symmMoment w
private theorem ml {a b c : R} (h : a≤b) (hc : 0≤c) : c*a≤c*b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc
private theorem mr {a b c : R} (h : a≤b) (hc : 0≤c) : a*c≤b*c :=
  OrderedRing.mul_le_mul_of_nonneg_right h hc
private theorem nn {a b : R} (ha : 0≤a) (hb : 0≤b) : 0≤a*b := OrderedRing.mul_nonneg ha hb

private theorem markEq (u : PosSupp w) :
    (Za u.val).kind=(Z u).kind ∧ (Za u.val).i=(Z u).i ∧
    dg (Za u.val).j=dg (Z u).j ∧ dg (Za u.val).l=dg (Z u).l ∧
    ((Z u).kind=.mixed → Za u.val=Z u) := by
  dsimp only [HalfSupportToBands1To8StructuralSections.mark5,mark5,
    HalfSupportToBands1To8StructuralSections.sortPair,sortPair]
  repeat' split
  all_goals dsimp only
  all_goals grind only

private theorem symInfo (u : PosSupp w × Bool) :
    (Zs u).kind=(Z u.1).kind ∧ (Zs u).i=(Z u.1).i ∧
    dg (Zs u).j=dg (Z u.1).j ∧ dg (Zs u).l=dg (Z u.1).l ∧
    ((Z u.1).kind=.mixed → Zs u=Z u.1) := by
  have e := markEq T u.1
  dsimp only [HalfSupportToBands1To8StructuralSections.symmMark5]
  split
  · rename_i h; obtain ⟨alt,tie,_⟩ := h; dsimp only; grind only
  · exact e

private theorem spreadEq :
    HalfSupportToBands1To8StructuralSections.wingSpread T=(sample T).PQ dg ∧
    HalfSupportToBands1To8StructuralSections.centerSpread T=(sample T).Pn dg := by
  constructor <;> apply congrArg (ν).val <;> funext u
  all_goals have e := markEq T u; dsimp only [Mark.Δ,sample]; rw [e.1,e.2.2.1,e.2.2.2.1]

private theorem bFacts (leaf : Leaf) : bottomMass μ W w m₀=(S).b ∧ 0<bottomMass μ W w m₀ := by
  have ⟨e,h⟩ := bottomMass_leaf T leaf
  exact ⟨e.trans (faceState_coords k μ one W β w).2.2.2.2.2.2.2.1.symm,e ▸ h⟩

private theorem modeEq (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    (if r=.center then (physicalInputs T a).n else 0*(S).w)=centerMass T ∧
    (if fork r && !o.toBool then (physicalInputs T a).phi else 0*(S).w)=flatMass T := by
  constructor
  · by_cases c : r=.center
    · simp only [c,ite_true]; rfl
    · have z : centerMass T=0 := by
        cases r <;> first | contradiction | exact guard.2.2.2.2 | exact once_no_centers T leaf sat q guard.1 guard.2.2.2
      simp only [c,ite_false,Semiring.zero_mul,z]
  · cases o with
    | low => simp only [fr,MiddleOrder.toBool]; rfl
    | high =>
      have z := high_means_no_flat (finiteGraphonTests T leaf sat a.top) ord
      rw [← (finiteRoleMasses T leaf).2,z]; simp only [fr,MiddleOrder.toBool,Semiring.zero_mul]; rfl

private def jrow (p : State R) (once : Bool) (φ : R) :=
  if once then p.t-p.c-p.a-p.w else p.t-p.c-p.a-2*p.w-φ

private theorem simpleSigns (leaf : Leaf) (sat : Sat) (a : ProbePair T)
    (ch : cheapS) (sf : strictS) (bl : blindMass T=0) :
    let p := S; let v := physicalInputs T a; let n₁ := centerMass T; let φ := flatMass T
    let uw := upperW p.a p.b p.Q p.w φ (p.w-n₁) (eta p)
    0≤r109 (p.m-p.c) p.b p.e p.Q v.ah p.w φ v.aj ∧
    0≤r122 (basePQ p) uw p.b n₁ v.lj v.pq ∧
    0≤r123 (basePQ p) uw p.w p.β p.c n₁ φ v.pq ∧
    0≤r128 p.V p.T p.F p.Q p.M n₁ (v.pq+v.pn) φ ∧ 0≤r133 p.T p.Q p.w (p.w-n₁) p.E := by
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  let ps := HalfSupportToBands1To8StructuralSections.finiteSymmPairPrices T a.h
  have co (h : Fin n) (hd : dg h=D₀) : ∃ j, dg j=t₀ ∧ 0<W h j := by
    obtain ⟨j,bj,e⟩ := zeroBlind_neighbors T bl hd; exact ⟨j,bj.1,e⟩
  have one := HalfSupportToBands1To8StructuralSections.physical_row109 T leaf sat ch sf a.top a.mid a.hit a.sumMin
  have two := HalfSupportToBands1To8StructuralSections.physical_row122 T leaf sat ch co sf a.top a.leastJ
  have three := HalfSupportToBands1To8StructuralSections.physical_row123 T leaf sat ch co sf
  have br := HalfSupportToBands1To8StructuralSections.finiteBridgeRoles T (h:=a.h) leaf sat ch sf
    false (by intro h; contradiction) a.bridgeMin
  have cc := fun u hu => (br.2.2.1 u hu).2
  have four := row128 g ps cc
  have five := (fork_excess g ps (HalfSupportToBands1To8StructuralSections.finiteSymmTopCheap T leaf sat ch a.h)
     cc (show (σ).asTests.has _ ((σ).val _) from rfl) (show (σ).asTests.has _ ((σ).val _) from rfl)).1
  rw [(spreadEq T).1] at two three four
  rw [(spreadEq T).2] at four
  exact ⟨one,two,three,four,five⟩

/- The slot measures below count multiplicity even if two marked roles
project to the same underlying vertex. -/
private abbrev VM := Moment (Fin n) R
private def plus {X : Type} (a b : Moment X R) : Moment X R where
  val f := a.val f+b.val f
  add f g := by rw [a.add,b.add]; grind only
  scale c f := by rw [a.scale,b.scale]; grind only
  mono h := OrderedAdd.add_le_add (a.mono h) (b.mono h)
private inductive Part | top | mixedJ | bot | up | down | cen | cup | cdown | rest
private def atPart {X : Type} (p : Part) (z : Mark X) (f : X → R) : R :=
  match p with
  | .top => (z.kind.b+z.kind.Q)*f z.i
  | .mixedJ => z.kind.b*f z.j
  | .bot => z.kind.b*f z.l
  | .up => z.kind.Q*f z.j
  | .down => z.kind.Q*f z.l
  | .cen => z.kind.n*f z.i
  | .cup => z.kind.n*f z.j
  | .cdown => z.kind.n*f z.l
  | .rest => (z.kind.w-z.kind.n)*z.total f
private def marginal (p : Part) : VM (n:=n) where
  val f := (σ).val fun u => atPart p (Zs u) f
  add f g := by
    rw [← (σ).add]; apply congrArg (σ).val; funext u
    cases p <;> dsimp only [atPart,Mark.total] <;> grind only
  scale c f := by
    rw [← (σ).scale]; apply congrArg (σ).val; funext u
    cases p <;> dsimp only [atPart,Mark.total] <;> grind only
  mono := by
    intro f g h; apply (σ).mono; intro u
    have a := h (Zs u).i; have b := h (Zs u).j; have c := h (Zs u).l
    cases p <;> cases e : (Zs u).kind <;>
      simp only [atPart,Mark.total,e,Kind.b,Kind.Q,Kind.w,Kind.n] <;> grind only
local notation "Hμ" => marginal T .top
local notation "Bμ" => marginal T .mixedJ
local notation "Lμ" => marginal T .bot
local notation "Uμ" => marginal T .up
local notation "Vq" => marginal T .down
local notation "Cμ" => marginal T .cen
local notation "Xμ" => marginal T .cup
local notation "Yμ" => marginal T .cdown
local notation "Oμ" => marginal T .rest
local notation "Jμ" => plus Bμ Cμ
private def massPart (p : State R) (n₁ : R) : Part → R
  | .top => p.a | .mixedJ | .bot => p.b | .up | .down => p.Q
  | .cen | .cup | .cdown => n₁ | .rest => 3*(p.w-n₁)
private theorem masses (leaf : Leaf) (sat : Sat) (a : ProbePair T) (p : Part) :
    (marginal T p).mass=massPart S (centerMass T) p := by
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  have b : (σ).val (fun u => (Zs u).kind.b)=(S).b := g.mixed
  have q : (σ).val (fun u => (Zs u).kind.Q)=(S).Q := g.wing
  have wv : (σ).val (fun u => (Zs u).kind.w)=(S).w := g.neither
  have c : (σ).val (fun u => (Zs u).kind.n)=centerMass T := g.center
  cases p <;> dsimp only [massPart,Moment.mass,marginal,atPart,Mark.total]
  all_goals try simp only [Semiring.mul_one,Moment.add,b,q,c]
  · dsimp only [State.a,State.Q]; grind only
  · rw [show (fun u => ((Zs u).kind.w-(Zs u).kind.n)*(1+1+1 : R)) =
        (fun u => 3*((Zs u).kind.w-(Zs u).kind.n)) from funext fun _ => by grind only,
        (σ).scale,(σ).sub,wv,c]

private theorem splitPaid (a : ProbePair T) (f : Fin n → R) :
    (Vμ).val (fun i => pr i*f i)=(Hμ).val f+(Bμ).val f+(Lμ).val f+
    (Uμ).val f+(Vq).val f+(Cμ).val f+(Xμ).val f+(Yμ).val f+(Oμ).val f := by
  rw [← show (σ).val (fun u => (Zs u).total f)=(Vμ).val (fun i => pr i*f i) from
    HalfSupportToBands1To8StructuralSections.finiteSymmPaidMarginal T a.h f _ rfl]
  dsimp only [marginal]; repeat' rw [← (σ).add]
  apply congrArg (σ).val; funext u
  cases e : (Zs u).kind <;> simp only [atPart,Mark.total,e,Kind.b,Kind.Q,Kind.n,Kind.w] <;> grind only

private def onP (a : VM (n:=n)) (P : Fin n → Prop) :=
  ∀ {f g : Fin n → R}, (∀ x, P x → f x≤g x) → a.val f≤a.val g
private theorem pw (leaf : Leaf) (u : PosSupp w) :
    ((Z u).kind=.mixed → dg (Z u).i=D₀ ∧ dg (Z u).l=m₀) ∧
    ((Z u).kind=.wing → dg (Z u).i=D₀) ∧
    ((Z u).kind=.center → J (Z u).i) := by
  have md : m₀<D₀ := Std.lt_trans leaf.2.1.interior.1 leaf.2.1.interior.2
  dsimp only [mark5,sortPair]; repeat' split
  all_goals dsimp only; grind only [hasTop,hasBot,AnySlot]

private theorem slotOn (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    onP Hμ (fun x => dg x=D₀) ∧ onP Bμ J ∧ onP Cμ J := by
  have geom (u : PosSupp w × Bool) := pw T leaf u.1
  have mid (u : PosSupp w × Bool) (mx : (Zs u).kind=.mixed) : J (Zs u).j := by
    have e := symInfo T u
    have s := (finiteMarkLaws T leaf sat a.top u.1).support
    have m : (Z u.1).kind=.mixed := e.1 ▸ mx
    rw [m] at s
    rw [e.2.2.2.2 m]; exact s.2.1
  refine ⟨?_,?_,?_⟩
  all_goals intro f g h; dsimp only [marginal]; apply (σ).mono; intro u
  · have e := symInfo T u; have x := geom u
    cases ek : (Zs u).kind <;>
      simp only [atPart,ek,Kind.b,Kind.Q,Semiring.one_mul,Semiring.zero_mul,
        Semiring.add_zero,AddCommMonoid.zero_add] <;> try exact Std.le_refl _
    · apply h; rw [e.2.1]; exact (x.1 (e.1 ▸ ek)).1
    · apply h; rw [e.2.1]; exact x.2.1 (e.1 ▸ ek)
  · cases ek : (Zs u).kind <;> simp only [atPart,ek,Kind.b,Semiring.one_mul,Semiring.zero_mul] <;> try exact Std.le_refl _
    exact h _ (mid u ek)
  · have e := symInfo T u
    cases ek : (Zs u).kind <;> simp only [atPart,ek,Kind.n,Semiring.one_mul,Semiring.zero_mul] <;> try exact Std.le_refl _
    apply h; rw [e.2.1]; exact (geom u).2.2 (e.1 ▸ ek)

private theorem measuredSpokes (a : ProbePair T) :
    (Hμ).val sp=(physicalInputs T a).hp ∧ (Jμ).val sp=(physicalInputs T a).jp := by
  have s (p : Part) (f : Fin n → R) (h : ∀ u : PosSupp w × Bool,
      atPart p (Zs u) f=atPart p (Z u.1) f) :
      (marginal T p).val f=(ν).val (fun u => atPart p (Z u) f) := by
    dsimp only [marginal]
    rw [funext h]; exact HalfSupportToBands1To8StructuralSections.symmMoment_lift w (fun u => atPart p (Z u) f)
  have ht := s .top sp fun u => by
    have e := symInfo T u; dsimp only [atPart]; rw [e.1,e.2.1]
  have hc := s .cen sp fun u => by
    have e := symInfo T u; dsimp only [atPart]; rw [e.1,e.2.1]
  have hb := s .mixedJ sp fun u => by
    have e := symInfo T u; dsimp only [atPart]; rw [e.1]
    cases ek : (Z u.1).kind <;> first | simp only [Kind.b,Semiring.zero_mul] | skip
    rw [e.2.2.2.2 ek]
  exact ⟨ht,by change (Bμ).val sp+(Cμ).val sp=_; rw [hb,hc,← (ν).add]; rfl⟩

private theorem basicSpokes (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    let p := S; let v := physicalInputs T a; let B := p.b+centerMass T
    0≤r110 v.hp p.a v.lh ∧ 0≤r111 v.jp B v.lj ∧ 0≤r112 (p.m-p.c) v.hp v.jp ∧
    0≤r113 p.a v.hp ∧ 0≤r114 B v.jp ∧
    (Uμ).val sp+(Xμ).val sp≤p.m-p.c-v.hp-v.jp := by
  let f := sp
  obtain ⟨ho,bo,co⟩ := slotOn T leaf sat a
  have jo : onP Jμ J := fun h => OrderedAdd.add_le_add (bo h) (co h)
  let v := physicalInputs T a
  have bp := (bFacts T leaf).2
  have sn := spoke_nonneg T bp
  have su := spoke_le_one T bp
  have mh : (Hμ).mass=(S).a := masses T leaf sat a .top
  have mj : (Jμ).mass=(S).b+centerMass T := by
    change (Bμ).mass+(Cμ).mass=_; rw [masses T leaf sat a,masses T leaf sat a]; rfl
  have hm := ho (f:=fun _ => v.lh) (g:=f) fun i hi => a.leastH i hi
  have jm := jo (f:=fun _ => v.lj) (g:=f) fun i hi => a.leastJ i hi
  have hu := (Hμ).mono su; have ju := (Jμ).mono su
  have ⟨hs,js⟩ := measuredSpokes T a
  change (Hμ).val f=v.hp at hs; change (Jμ).val f=v.jp at js
  rw [Moment.constVal,mh,hs] at hm; rw [Moment.constVal,mj,js] at jm
  change (Hμ).val f≤(Hμ).mass at hu; change (Jμ).val f≤(Jμ).mass at ju
  rw [hs,mh] at hu; rw [js,mj] at ju
  change (Bμ).val f+(Cμ).val f=v.jp at js
  have total := splitPaid T a f
  have topay := (HalfSupportToBands1To8StructuralSections.spoke_graphon_laws T leaf sat).2.1
  have coords := faceState_coords k μ one W β w
  change (Vμ).val (fun i => pr i*f i)=m₀-c₀ at topay
  have val : (Vμ).val (fun i => pr i*f i)=(S).m-(S).c := by
    rw [topay,coords.2.2.2.1,coords.2.2.2.2.2.1]
  rw [val,hs] at total
  have d0 (p : Part) : 0≤(marginal T p).val f := (marginal T p).nonneg sn
  have := d0 .bot; have := d0 .down; have := d0 .up; have := d0 .cup; have := d0 .cdown; have := d0 .rest
  change 0≤r110 v.hp (S).a v.lh ∧ 0≤r111 v.jp ((S).b+centerMass T) v.lj ∧
    0≤r112 ((S).m-(S).c) v.hp v.jp ∧ 0≤r113 (S).a v.hp ∧ 0≤r114 ((S).b+centerMass T) v.jp ∧
    (Uμ).val f+(Xμ).val f≤(S).m-(S).c-v.hp-v.jp
  dsimp only [r110,r111,r112,r113,r114]
  grind only

private theorem bottomRow (leaf : Leaf) (a : ProbePair T) (y : Fin n) :
    (Lμ).val (W y)=(S).b*sp y := by
  have eqslot (u : PosSupp w × Bool) : (Zs u).kind.b*W y (Zs u).l =
      (Zs u).total (onBottom dg m₀ (W y)) := by
    have b := HalfSupportToBands1To8StructuralSections.finiteSymmBottomRoles T leaf u
    have nb {x : Fin n} (h : HalfSupportToBands1To8StructuralSections.bottomLevel k μ W x=false) :
        dg x≠m₀ := of_decide_eq_false h
    have yb {x : Fin n} (h : HalfSupportToBands1To8StructuralSections.bottomLevel k μ W x=true) :
        dg x=m₀ := of_decide_eq_true h
    unfold Mark.total HalfSupportToBands1To8.onBottom
    simp only [nb b.1,nb b.2.1,ite_false]
    cases ek : (Zs u).kind with
    | mixed => simp only [Kind.b,yb (b.2.2.mpr ek),ite_true]; grind only
    | wing | center | flat | ordinary =>
      have no : dg (Zs u).l≠m₀ := fun x => by
        have := b.2.2.mp (decide_eq_true x); grind only
      simp only [Kind.b,no,ite_false]; grind only
  dsimp only [marginal,atPart]
  rw [funext eqslot,show (σ).val (fun u => (Zs u).total (HalfSupportToBands1To8.onBottom dg m₀ (W y)))=
    (Vμ).val (fun x => pr x*HalfSupportToBands1To8.onBottom dg m₀ (W y) x) from
      HalfSupportToBands1To8StructuralSections.finiteSymmPaidMarginal T a.h _ _ rfl]
  have b := bFacts T leaf
  have e : paidTest μ w (onBottom dg m₀ (W y))=bottomMass μ W w m₀*sp y := by
    unfold spoke; rw [← Semiring.mul_assoc,Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt b.2)),Semiring.one_mul]
  rw [← b.1,← e]; exact fsum_congr fun _ => by grind only

private theorem bridgeBudget (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS)
    (sf : strictS) (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r)
    {j : Fin n} (br : J j) :
    let d := jrow S (r==.once) (flatMass T)
    let N := 2*centerMass T-(Xμ).val (W j)-(Yμ).val (W j)
    N+d-eta S≤(S).b*sp j ∧ N+d-(S).Q≤(S).b*sp j := by
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat sf
  have oc : (r==.once)=true → (S).A*((S).D+(S).m)<2*floorH S := by
    intro eq; have e : r=.once := by simpa only [beq_iff_eq] using eq
    subst r; exact guard.2.2.2
  have rs := HalfSupportToBands1To8StructuralSections.finiteBridgeRoles T (h:=a.h) leaf sat ch sf (r==.once) oc br
  let lost (u : PosSupp w × Bool) := (Zs u).kind.Q*(1-W j (Zs u).i)
  let cost (z : Mark (Fin n)) : R := if r==.once then z.kind.w-z.kind.n else 2*(z.kind.w-z.kind.n)+z.kind.φ
  have lη : (σ).val lost≤eta S :=
    HalfSupportToBands1To8StructuralSections.wing_lost_le_eta T leaf q sat ch br
  have lq : (σ).val lost≤(S).Q := by
    rw [← show (σ).val (fun u => (Zs u).kind.Q)=(S).Q from g.wing]
    apply (σ).mono; intro u; have := (T.box j (Zs u).i).1
    dsimp only [lost]; cases (Zs u).kind <;> dsimp only [Kind.Q] <;> grind only
  have bound (u : PosSupp w × Bool) : (Zs u).total (W j) ≤
      ((Zs u).kind.b+(Zs u).kind.Q)+lost u+atPart .bot (Zs u) (W j)+
      atPart .cup (Zs u) (W j)+atPart .cdown (Zs u) (W j)+cost (Zs u) := by
    let z := Zs u
    have bi := T.box j z.i; have bj := T.box j z.j; have bl := T.box j z.l
    change z.total _≤_; change z.total _≤z.kind.b+z.kind.Q+z.kind.Q*(1-W j z.i)+
      z.kind.b*W j z.l+z.kind.n*W j z.j+z.kind.n*W j z.l+cost z
    cases e : z.kind with
    | mixed =>
      have kill := (rs.2.1 u e).1
      dsimp only [z] at e bi bj bl ⊢
      simp only [Mark.total,cost,e,Kind.w,Kind.b,Kind.Q,Kind.φ,Kind.n] <;> split <;> grind only
    | wing =>
      have geo := HalfSupportToBands1To8StructuralSections.bridge_wing_geometry T leaf br u e
      dsimp only [z] at e bi bj bl ⊢
      simp only [Mark.total,cost,e,Kind.w,Kind.b,Kind.Q,Kind.φ,Kind.n] <;> split <;> grind only
    | center =>
      have kill := (rs.2.2.1 u e).1
      dsimp only [z] at e bi bj bl ⊢
      simp only [Mark.total,cost,e,Kind.w,Kind.b,Kind.Q,Kind.φ,Kind.n] <;> split <;> grind only
    | ordinary =>
      by_cases eo : (r==.once)=true
      · have cap := rs.2.2.2.2 eo u (.inl e)
        dsimp only [z] at e bi bj bl ⊢
        simp only [cost,eo,ite_true,e,Kind.w,Kind.b,Kind.Q,Kind.φ,Kind.n]; grind only
      · obtain ⟨x,hx,zero⟩ := rs.2.2.2.1 u (by rw [show (Zs u).kind=.ordinary from e]; rfl)
        dsimp only [z] at e bi bj bl ⊢
        simp only [cost,eo,ite_false,e,Kind.w,Kind.b,Kind.Q,Kind.φ,Kind.n,Mark.total]
        rcases hx with h|h|h <;> subst x <;> grind only
    | flat =>
      by_cases eo : (r==.once)=true
      · have cap := rs.2.2.2.2 eo u (.inr e)
        dsimp only [z] at e bi bj bl ⊢
        simp only [cost,eo,ite_true,e,Kind.w,Kind.b,Kind.Q,Kind.φ,Kind.n]; grind only
      · dsimp only [z] at e bi bj bl ⊢
        simp only [cost,eo,ite_false,e,Kind.w,Kind.b,Kind.Q,Kind.φ,Kind.n,Mark.total]; grind only
  have bound' := (σ).mono bound
  have rw0 : (σ).val (fun u => (Zs u).total (W j))=(S).t-(S).c := by
    rw [show (σ).val (fun u => (Zs u).total (W j))=(Vμ).val (fun x => pr x*W j x) from
        HalfSupportToBands1To8StructuralSections.finiteSymmPaidMarginal T a.h _ _ rfl,
      show (Vμ).val (fun x => pr x*W j x)=dg j-c₀ from HalfSupportToBands1To8StructuralSections.paid_row_eq T j,
      br.1,(faceState_coords k μ one W β w).2.2.1,
      (faceState_coords k μ one W β w).2.2.2.2.2.1]
  rw [rw0] at bound'
  simp only [Moment.add] at bound'
  have mx : (σ).val (fun u => (Zs u).kind.b)=(S).b := g.mixed
  have wi : (σ).val (fun u => (Zs u).kind.Q)=(S).Q := g.wing
  have nt : (σ).val (fun u => (Zs u).kind.w)=(S).w := g.neither
  have ct : (σ).val (fun u => (Zs u).kind.n)=centerMass T := g.center
  have ft : (σ).val (fun u => (Zs u).kind.φ)=flatMass T := g.flat
  have bot : (σ).val (fun u => atPart .bot (Zs u) (W j))=(S).b*sp j := bottomRow T leaf a j
  change (S).t-(S).c≤ _+_+(σ).val lost+_+(Xμ).val (W j)+(Yμ).val (W j)+
    (σ).val (fun u => cost (Zs u)) at bound'
  rw [mx,wi,bot] at bound'
  have mass : (S).a=(S).b+(S).Q := by dsimp only [State.a,State.Q]; grind only
  have cval : (σ).val (fun u => cost (Zs u)) =
      (if r==.once then (S).w-centerMass T else 2*((S).w-centerMass T)+flatMass T) := by
    unfold cost; split <;> rename_i eq
    · simp only [eq,ite_true,Moment.sub,nt,ct]
    · simp only [eq,ite_false,Moment.add,Moment.scale,Moment.sub,nt,ct,ft]
  rw [cval] at bound'
  dsimp only [jrow]
  by_cases eo : (r==.once)=true
  · have nz : centerMass T=0 := once_no_centers T leaf sat q ch (oc eo)
    simp only [eo,ite_true,Moment.sub,nt,ct] at bound' ⊢; grind only
  · simp only [eo,ite_false,Moment.add,Moment.scale,Moment.sub,nt,ct,ft] at bound' ⊢; grind only

private theorem fracSigns (leaf : Leaf) (sat : Sat) (q : 1/2<q₀) (a : ProbePair T)
    (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let p := S; let v := physicalInputs T a
    let m := keptMass p (centerMass T) (flatMass T) (r==.once)
    let pf := (p.e+m)/p.b
    0≤r117 p.b pf p.e m ∧ 0≤r118 p.e m p.b pf ∧ 0≤r119 (v.ah+v.aj-1) pf := by
  have bp := bFacts T leaf
  have e := (finiteUniversalRows T leaf sat q a r guard).2.2.2.2.2.2.2.2.1
  have ab := markedAuxiliaryBounds (finiteGraphonTests T leaf sat a.top)
  have m := finiteRoleMasses T leaf
  have me : roleMass w (Missed k μ W t₀ (r==.once))=keptMass S (centerMass T) (flatMass T) (r==.once) := by
    rw [missed_mass T]
    change (S).w-centerMass T-(if r==.once then 0 else flatMass T)=_
    unfold keptMass; split <;> grind only
  have cap := (a.booked _ (physicalOnceFlat T leaf sat q ⟨a.mid,a.h,a.top,a.hit⟩ guard)).1
  rw [me] at cap
  have m0 : 0≤keptMass S (centerMass T) (flatMass T) (r==.once) := by
    rw [← m.1,← m.2]; unfold keptMass; split <;> grind only
  have x := shared_fraction (b:= (S).b) (ψ:=sp a.h+sp a.j-1) (by grind only) e m0
    (by dsimp only [r101] at cap; grind only)
  exact x.2

private theorem cancel (x : R) {y : R} (p : 0<y) : x/y*y=x := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (Ne.symm (Std.ne_of_lt p)),Semiring.mul_one]
private theorem joinOn (leaf : Leaf) (sat : Sat) (a : ProbePair T) : onP Jμ J := by
  obtain ⟨_,b,c⟩ := slotOn T leaf sat a
  intro f g h; exact OrderedAdd.add_le_add (b h) (c h)
private theorem mJ (leaf : Leaf) (sat : Sat) (a : ProbePair T) : (Jμ).mass=(S).b+centerMass T := by
  change (Bμ).mass+(Cμ).mass=_
  rw [masses T leaf sat a,masses T leaf sat a]; rfl
private theorem dom (a : ProbePair T) (f : Fin n → R) (fn : ∀ i, 0≤f i) :
    (Hμ).val f≤(Vμ).val (fun i => pr i*f i) ∧ (Jμ).val f≤(Vμ).val (fun i => pr i*f i) := by
  rw [splitPaid T a]; dsimp only [plus]
  have p (s : Part) := (marginal T s).nonneg fn
  have := p .top; have := p .mixedJ; have := p .bot; have := p .up; have := p .down
  have := p .cen; have := p .cup; have := p .cdown; have := p .rest
  grind only
private theorem rect (leaf : Leaf) (sat : Sat) {h j : Fin n} (hd : dg h=D₀)
    (jd : dg j=t₀) (hj : 0<W h j) (i : Fin n) :
    0≤exteriorGap μ W m₀ h j i ∧ 0≤(q₀-pr i)*(1-W h i-W j i) := by
  by_cases bot : dg i=m₀
  · simp only [exteriorGap,bot,ite_true,sat i bot]; grind only
  · have mn : m₀≤dg i := argMin_le k dg i
    have dis := (SupportIndexedMarkLawsAndMoments.unconditional_off_bottom_disjoint T.symm T.box T.cap
      (show D₀+t₀+m₀=β by grind only) hd jd (i:=i) (by grind only) hj).2
    have c := ((price_ceiling_and_bottom T leaf sat).1 i).2
    simp only [exteriorGap,bot,ite_false]; exact ⟨by grind only,nn (by grind only) (by grind only)⟩

private theorem missCaps (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS)
    {h j : Fin n} (hd : dg h=D₀) (jt : dg j=t₀) (hj : 0<W h j) :
    (Hμ).val (fun x => 1-W j x)≤eta S ∧ (Jμ).val (fun x => 1-W h x)≤eta S := by
  let g := exteriorGap μ W m₀ h j
  let cg (x : Fin n) := if pr x≤(S).A then g x else 0
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat sf
  have tp : 0<(S).T := by change 0<2*q₀-1; grind only
  have ap : 0<(S).A := (finiteGraphonTests T leaf sat hd).vertex.interior.signs.1
  have pos (x : Fin n) : 0≤cg x := by dsimp only [cg]; split <;> first | exact (rect T leaf sat hd jt hj x).1 | exact Std.le_refl _
  have rate : (S).T*(Vμ).val (fun x => pr x*cg x)≤(S).A*K S := by
    rw [← (Vμ).scale,← show (Vμ).val (fun x => (q₀-pr x)*(1-W h x-W j x))=K S from
      HalfSupportToBand0.deficit_gap T hd jt,← (Vμ).scale]
    apply (Vμ).mono; intro x
    have non := (rect T leaf sat hd jt hj x).2
    have n := nn (Std.le_of_lt ap) non
    dsimp only [cg]; split
    · rename_i cheap
      by_cases bot : dg x=m₀
      · simp only [g,exteriorGap,bot,ite_true]; grind only
      · have ge := (rect T leaf sat hd jt hj x).1
        simp only [g,exteriorGap,bot,ite_false] at ge ⊢
        have hrate : (S).T*pr x≤(S).A*(q₀-pr x) := by
          change (2*q₀-1)*pr x≤(1-q₀)*(q₀-pr x)
          have w := ml cheap (show 0≤q₀ by grind only)
          change q₀*pr x≤q₀*(1-q₀) at w; grind only
        have := mr hrate ge; grind only
    · grind only
  have eb := (forkEtaRows S tp sf).1
  have cap : (Vμ).val (fun x => pr x*cg x)≤eta S := by
    apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_left neg tp
    change (S).T*eta S=(S).A*K S at eb; grind only
  obtain ⟨dh,dj⟩ := dom T a cg pos
  refine ⟨Std.le_trans ?_ (Std.le_trans dh cap),Std.le_trans ?_ (Std.le_trans dj cap)⟩
  · apply (slotOn T leaf sat a).1; intro x hx
    have pc := HalfSupportToBand0.cheap_on_top T leaf sat ch hx
    have high : W h x=0 := (finiteGraphRows T leaf sat hd).vertex.highMiss x
      (by change (S).t<dg x; rw [(faceState_coords k μ one W β w).2.2.1,hx]; exact leaf.2.1.interior.2)
    have notb : dg x≠m₀ := by rw [hx]; exact Ne.symm (Std.ne_of_lt (Std.lt_trans
      (show m₀<t₀ from leaf.2.1.interior.1) (show t₀<D₀ from leaf.2.1.interior.2)))
    simp only [cg,pc,ite_true,g,exteriorGap,notb,ite_false,high]; grind only
  · apply joinOn T leaf sat a; intro x hx
    have pc := HalfSupportToBands1To8StructuralSections.physical_bridge_cheap T leaf sat hx
    have kill := HalfSupportToBand0.bridge_independent T leaf q sat ch sf (show J j from ⟨jt,h,hd,hj⟩) hx
    have nb : dg x≠m₀ := by rw [hx.1]; exact Ne.symm (Std.ne_of_lt (show m₀<t₀ from leaf.2.1.interior.1))
    simp only [cg,pc,ite_true,g,exteriorGap,nb,ite_false,kill]; grind only

private theorem centerBound (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS)
    (sf : strictS) {j x : Fin n} (br : J j) (mx : m₀<dg x) (occ : 0<W j x) :
    (Hμ).val (W x)≤eta S ∧ dg x≤1-(S).a/(S).A+eta S/(S).A ∧
      dg x-(S).c≤3*(S).s-(S).a+eta S := by
  have ⟨jt,h,hd,hj⟩ := br
  have loss := (missCaps T leaf sat a ch sf hd jt hj).1
  have ho : onP Hμ (fun z => dg z=D₀) := (slotOn T leaf sat a).1
  have cap : (Hμ).val (W x)≤eta S := Std.le_trans (ho (fun z hz => by
    have d := (SupportIndexedMarkLawsAndMoments.unconditional_exterior_disjoint T.symm T.box T.cap
      (show β<dg j+dg x+dg z by rw [hz,jt]; grind only) occ).2
    grind only)) loss
  let g (i : Fin n) := if dg i=D₀ then 1-W x i else 0
  have pos (i : Fin n) : 0≤g i := by have := (T.box x i).2; dsimp only [g]; split <;> grind only
  have hb : (Hμ).val (fun i => 1-W x i)≤(Vμ).val (fun i => pr i*g i) :=
    Std.le_trans (ho (fun i hi => by simp only [g,hi,ite_true]; exact Std.le_refl _)) (dom T a g pos).1
  have m : (Hμ).mass=(S).a := masses T leaf sat a .top
  rw [(Hμ).sub] at hb; change (Hμ).mass-(Hμ).val _≤_ at hb; rw [m] at hb
  have ap : 0<(S).A := (finiteGraphonTests T leaf sat hd).vertex.interior.signs.1
  have massV : (Vμ).mass=1 := KKTToSection.vertexMoment_mass μ T.pos one
  have u := (Vμ).mono (f:=fun i => pr i*g i) (g:=fun i => (S).A*(1-W x i)) fun i => by
    have n : 0≤1-W x i := by have := (T.box x i).2; grind only
    dsimp only [g]; split
    · rename_i top; exact mr (HalfSupportToBand0.cheap_on_top T leaf sat ch top) n
    · have := nn (Std.le_of_lt ap) n; grind only
  have v := (Vμ).mono (f:=fun i => pr i*g i) (g:=fun i => pr i-pr i*W x i) fun i => by
    have n : 0≤1-W x i := by have := (T.box x i).2; grind only
    have := nn (T.face.prices i).1 n
    dsimp only [g]; split <;> grind only
  rw [(Vμ).scale,(Vμ).sub] at u; change _≤(S).A*((Vμ).mass-dg x) at u
  rw [massV] at u
  rw [(Vμ).sub,show (Vμ).val (fun i => pr i*W x i)=dg x-c₀ from
    HalfSupportToBands1To8StructuralSections.paid_row_eq T x] at v
  have prmass : (Vμ).val pr=3*(S).s := T.face.balance
  rw [prmass] at v
  have cs : (S).c=c₀ := (faceState_coords k μ one W β w).2.2.2.2.2.1
  refine ⟨cap,?_,by grind only⟩
  apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_right neg ap
  have := cancel (S).a ap; have := cancel (eta S) ap; grind only

private theorem widths (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS) :
    let p := S; let n₁ := centerMass T; let pn := (physicalInputs T a).pn
    0≤r138 n₁ p.A p.D p.m (floorH p) pn ∧ 0≤r139 n₁ (p.a/p.A) (eta p) p.A p.D p.m pn ∧
    0≤r140 n₁ p.c p.s p.a (eta p) p.D p.m pn := by
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat sf
  have g := finiteGraphonTests T leaf sat a.top
  rw [← (finiteRoleMasses T leaf).1]
  apply centered_widths g
  intro u ce
  change (Z u).kind=.center at ce
  have pl := pw T leaf u
  have br := pl.2.2 ce
  have no := ((mark5_kinds k μ W t₀ u (no_bottom_outside_mixed T leaf u)).2.2.1.mp ce).1.2
  have perm := mark5_perm k μ W t₀ u
  unfold SupportIndexedMarkLawsAndMoments.IsSlotPerm at perm
  have lo (x : Fin n) (eq : x=(Z u).j ∨ x=(Z u).l) : m₀<dg x := by
    have z := argMin_le k dg x; change m₀≤dg x at z
    have h : dg x≠m₀ := by unfold hasBot at no; grind only
    grind only
  have ed := mark5_edges T t₀ u
  have fl := HalfSupportToBand0.bridge_neighbor_floor T leaf q sat ch br (lo _ (.inr rfl)) (T.symm .. ▸ ed.2.2)
  have b := centerBound T leaf sat a ch sf br (lo _ (.inl rfl)) ed.1
  exact ⟨by dsimp only [floorH] at fl; change _-(S).A*dg (Z u).l≤_; grind only,b.2⟩
private theorem rawAny (u : PosSupp w) (P : Fin n → Prop) :
    AnySlot u.val P ↔ P (Z u).i ∨ P (Z u).j ∨ P (Z u).l := by
  have h := mark5_perm k μ W t₀ u
  unfold SupportIndexedMarkLawsAndMoments.IsSlotPerm at h
  unfold AnySlot; grind only
private def take (once : Bool) : Kind → R
  | .ordinary => 1 | .flat => if once then 1 else 0 | _ => 0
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
private theorem linSum {X : Type} (m : Moment X R) {n : Nat} (f : Fin n → X → R) :
    m.val (fun x => fsum (fun i => f i x))=fsum (fun i => m.val (f i)) := by
  unfold fsum
  generalize List.finRange n=l
  induction l with
  | nil => change m.val (fun _ => 0)=0; rw [m.constVal,Semiring.zero_mul]
  | cons i l ih =>
    change m.val (fun x => f i x+_)=m.val (f i)+_
    rw [m.add,ih]

private theorem mSwap {N : Nat} (a b : Moment (Fin N) R) (f : Fin N → Fin N → R) :
    a.val (fun x => b.val (f x))=b.val (fun y => a.val (fun x => f x y)) := by
  let δ (v i : Fin N) : R := if v=i then 1 else 0
  have basis (m : Moment (Fin N) R) (g : Fin N → R) :
      m.val g=fsum (fun i => m.val (δ i)*g i) := by
    calc
      _ = m.val (fun x => fsum (fun i => g i*δ i x)) := by
        apply congrArg m.val; funext x
        calc
          _ = fsum (fun i => if x=i then g x else 0) := (fsum_indicator x (g x)).symm
          _ = _ := by
            apply fsum_congr; intro i; by_cases h : x=i
            · subst i; simp only [δ,ite_true,Semiring.mul_one]
            · simp only [δ,h,Ne.symm h,ite_false,Semiring.mul_zero]
      _ = _ := by rw [linSum]; apply fsum_congr; intro i; rw [m.scale,CommSemiring.mul_comm]
  rw [show (fun x => b.val (f x))=(fun x => fsum (fun i => b.val (δ i)*f x i)) from
      funext fun x => basis b (f x),linSum]
  simp only [Moment.scale]
  exact (basis b _).symm


private theorem restEq (leaf : Leaf) (u : PosSupp w × Bool) (no : (Z u.1).kind=.ordinary ∨ (Z u.1).kind=.flat) :
    Zs u=Z u.1 := by
  have kx := (markEq T u.1).1
  dsimp only [HalfSupportToBands1To8StructuralSections.symmMark5]; split
  · rename_i s; have := s.1; grind only
  · have ks := mark5_kinds k μ W t₀ u.1 (no_bottom_outside_mixed T leaf u.1)
    have h : ¬hasTop k μ W u.1.val ∧ ¬AnySlot u.1.val J := by
      rcases no with kd|kd
      · have d := ks.2.2.2.2.mp kd; exact ⟨d.1.1,d.2.1⟩
      · have d := ks.2.2.2.1.mp kd; exact ⟨d.1.1,d.2.1⟩
    simp only [HalfSupportToBands1To8StructuralSections.mark5,mark5,h.1,h.2,false_and,ite_false]

private theorem occupied (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS)
    {h j : Fin n} (hd : dg h=D₀) (jb : J j) (edge : 0<W h j)
    (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let m := keptMass S (centerMass T) (flatMass T) (r==.once)
    (Jμ).val (fun x => 1-W h x)+(Hμ).val (fun x => 1-W j x)+m ≤
      (S).b*(sp h+sp j-1)-(S).e := by
  let g := exteriorGap μ W m₀ h j
  let flag := r==.once
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat sf
  have ng (i : Fin n) : 0≤g i := (rect T leaf sat hd jb.1 edge i).1
  have td : t₀<D₀ := leaf.2.1.interior.2
  have mt : m₀<t₀ := leaf.2.1.interior.1
  have hs : (Hμ).val (fun x => 1-W j x)≤(Hμ).val g := by
    apply (slotOn T leaf sat a).1; intro x hx
    have ze : W h x=0 := (finiteGraphRows T leaf sat hd).vertex.highMiss x
      (by change (S).t<dg x; rw [(faceState_coords k μ one W β w).2.2.1,hx]; exact td)
    have nb : dg x≠m₀ := by grind only
    simp only [g,exteriorGap,nb,ite_false,ze]; grind only
  have js : (Jμ).val (fun x => 1-W h x)≤(Jμ).val g := by
    apply joinOn T leaf sat a; intro x hx
    have kill := HalfSupportToBand0.bridge_independent T leaf q sat ch sf jb hx
    have nb : dg x≠m₀ := by rw [hx.1]; grind only
    simp only [g,exteriorGap,nb,ite_false,kill]; grind only
  have gm := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat hd
  have get : (σ).val (fun u => take flag (Zs u).kind)=keptMass S (centerMass T) (flatMass T) flag := by
    have nw : (σ).val (fun u => (Zs u).kind.w)=(S).w := gm.neither
    have nc : (σ).val (fun u => (Zs u).kind.n)=centerMass T := gm.center
    have nf : (σ).val (fun u => (Zs u).kind.φ)=flatMass T := gm.flat
    cases flag
    · rw [show (fun u => take false (Zs u).kind)=(fun u => (Zs u).kind.w-(Zs u).kind.n-(Zs u).kind.φ)
        from funext fun u => by cases (Zs u).kind <;> dsimp only [take,Kind.w,Kind.n,Kind.φ] <;> grind only,
        (σ).sub,(σ).sub,nw,nc,nf]; rfl
    · rw [show (fun u => take true (Zs u).kind)=(fun u => (Zs u).kind.w-(Zs u).kind.n)
        from funext fun u => by cases (Zs u).kind <;> dsimp only [take,Kind.w,Kind.n] <;> grind only,
        (σ).sub,nw,nc]; rfl
  have rest : keptMass S (centerMass T) (flatMass T) flag≤(Oμ).val g := by
    rw [← get]; dsimp only [marginal,atPart]; apply (σ).mono; intro u
    have vi := ng (Zs u).i; have vj := ng (Zs u).j; have vl := ng (Zs u).l
    by_cases keep : take flag (Zs u).kind=1
    · have eq := (symInfo T u).1
      have no : (Z u.1).kind=.ordinary ∨ (Z u.1).kind=.flat := by
        rw [← eq]; cases e : (Zs u).kind <;> rw [e] at keep <;> first | exact .inl rfl | exact .inr rfl |
          (change (0:R)=1 at keep; grind only)
      have ⟨y,pos,nb,zero1,zero2⟩ := hole T leaf sat hd jb.1 flag (physicalOnceFlat T leaf sat q jb guard) u.1 (eq ▸ keep)
      have yy : g y=1 := by simp only [g,exteriorGap,nb,ite_false,zero1,zero2]; grind only
      have re := restEq T leaf u no
      rw [← re] at pos; rw [keep]; unfold Mark.total
      rw [← eq] at no
      rcases no with kd|kd <;> rw [kd] <;> dsimp only [Kind.w,Kind.n]
      all_goals rcases pos with p|p|p <;> rw [p] at yy <;> grind only
    · by_cases yes : flag=true <;> cases e : (Zs u).kind <;>
        simp only [e,take,yes,ite_true,ite_false,Kind.w,Kind.n,Mark.total] at keep ⊢ <;> grind only
  have split := splitPaid T a g
  have mass := bFacts T leaf
  have paid : (Vμ).val (fun x => pr x*g x)=(S).b*(sp h+sp j-1)-(S).e := by
    have E : (S).e=D₀+t₀-2*c₀-3*totalMarkedMass w := by
      dsimp [faceState,MarkedToLP.state,Leaf4RawBills.State.e,faceBotProfile,MasterGlue.Profile.t]; grind only
    have p := gap_paid T mass.2 h j
    rw [mass.1,hd,jb.1,← E] at p
    exact Eq.trans (fsum_congr fun _ => by dsimp only [g]; grind only) p
  rw [paid] at split
  dsimp only [plus] at js
  have n0 (p : Part) := (marginal T p).nonneg ng
  have := n0 .bot; have := n0 .up; have := n0 .down; have := n0 .cup; have := n0 .cdown
  change _+_+keptMass S (centerMass T) (flatMass T) flag≤_
  dsimp only [plus]
  grind only

private def product (a b : VM (n:=n)) : Moment (Fin n × Fin n) R where
  val f := a.val fun x => b.val fun y => f (x,y)
  add f g := by simp only [Moment.add]
  scale c f := by simp only [Moment.scale]
  mono h := a.mono fun x => b.mono fun y => h (x,y)

private theorem pairedSigns (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS)
    (bl : blindMass T=0) (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let p := S; let v := physicalInputs T a; let B := p.b+centerMass T
    let ψ := v.ah+v.aj-1; let pf := (p.e+keptMass p (centerMass T) (flatMass T) (r==.once))/p.b
    0≤r115 B v.hp p.a v.jp (eta p) ψ ∧ 0≤r116 B v.hp p.a v.jp (eta p) ψ ∧ 0≤r120 B v.hp p.a v.jp pf := by
  let B := (S).b+centerMass T; let A₁ := (S).a; let m := keptMass S (centerMass T) (flatMass T) (r==.once)
  let ψ := sp a.h+sp a.j-1; let pf := ((S).e+m)/(S).b
  let dh (i : Fin n) := (Jμ).val fun j => 1-W i j
  let dj (j : Fin n) := (Hμ).val fun i => 1-W i j
  let pt := product Hμ Jμ
  have hs : onP Hμ (fun x => dg x=D₀) := (slotOn T leaf sat a).1
  have js : onP Jμ J := joinOn T leaf sat a
  have pair {f g : Fin n × Fin n → R} (h : ∀ i j, dg i=D₀ → J j → f (i,j)≤g (i,j)) :
      pt.val f≤pt.val g := hs (fun i hi => js (fun j hj => h i j hi hj))
  have d0 (i : Fin n) : 0≤dh i := (Jμ).nonneg fun j => by have := (T.box i j).2; grind only
  have e0 (j : Fin n) : 0≤dj j := (Hμ).nonneg fun i => by have := (T.box i j).2; grind only
  have eh (i : Fin n) (hi : dg i=D₀) : dh i≤eta S := by
    obtain ⟨j,bj,e⟩ := zeroBlind_neighbors T bl hi; exact (missCaps T leaf sat a ch sf hi bj.1 e).2
  have ej (j : Fin n) (bj : J j) : dj j≤eta S := by
    obtain ⟨jt,i,hi,e⟩ := bj
    have eq : dj j=(Hμ).val (fun x => 1-W j x) := congrArg (Hμ).val (funext fun x => by rw [T.symm x j])
    rw [eq]; exact (missCaps T leaf sat a ch sf hi jt e).1
  have bp : 0<(S).b := (bFacts T leaf).1 ▸ (bFacts T leaf).2
  have pos := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat sf
  have tp : 0<(S).T := by change 0<2*q₀-1; grind only
  have small : 2*eta S≤A₁ := (forkEtaRows S tp sf).2
  have n0 : 0≤centerMass T := (markedAuxiliaryBounds (HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top)).1
  have pfle : pf≤ψ := by
    have f := (fracSigns T leaf sat pos a r guard).2.2; dsimp only [r119] at f
    change 0≤ψ-pf at f; grind only
  have payable := cancel ((S).e+m) bp
  have baseline {i j : Fin n} (hi : dg i=D₀) : ψ≤sp i+sp j := by
    obtain ⟨z,bz,zz⟩ := zeroBlind_neighbors T bl hi
    have min := a.sumMin i z hi bz.1 zz
    have := spoke_le_one T (bFacts T leaf).2 z; have := spoke_nonneg T (bFacts T leaf).2 j
    dsimp only [ψ]; grind only
  have occ {i j : Fin n} (hi : dg i=D₀) (bj : J j) (ed : 0<W i j) :
      1+ψ≤sp i+sp j ∧ dh i+dj j≤(S).b*(sp i+sp j-1-pf) := by
    have min := a.sumMin i j hi bj.1 ed
    have o := occupied T leaf sat a ch sf hi bj ed r guard
    have jE : dj j=(Hμ).val (fun x => 1-W j x) := congrArg (Hμ).val (funext fun x => by rw [T.symm x j])
    change dh i+_+m≤_ at o; rw [jE]; dsimp only [ψ,pf]; grind only
  have first := pair (f:=fun v => ψ+(1-(1-W v.1 v.2))) (g:=fun v => sp v.1+sp v.2) fun i j hi bj => by
    have w := T.box i j; have b := baseline (j:=j) hi
    by_cases ed : 0<W i j <;> first | (have := (occ hi bj ed).1; grind only) | grind only
  have spare := pair (f:=fun v => W v.1 v.2*dh v.1+W v.1 v.2*dj v.2-(S).b*(1-W v.1 v.2))
    (g:=fun v => (S).b*(sp v.1+sp v.2-1-pf)) fun i j hi bj => by
      have w := T.box i j; have h0 := d0 i; have j0 := e0 j
      have loss := nn (Std.le_of_lt bp) (show 0≤1-W i j by grind only)
      by_cases ed : 0<W i j
      · have hk := (occ hi bj ed).2; have := mr w.2 (show 0≤dh i+dj j by grind only); grind only
      · have h := ml (Std.le_trans pfle (baseline (j:=j) hi)) (Std.le_of_lt bp)
        have zero : W i j=0 := by grind only
        change W i j*dh i+W i j*dj j-_≤_; rw [zero]; grind only
  have mh : (Hμ).mass=A₁ := masses T leaf sat a .top
  have mj : (Jμ).mass=B := mJ T leaf sat a
  have sw : (Hμ).val dh=(Jμ).val dj := mSwap _ _ _
  have hpay := (measuredSpokes T a).1; have jpay := (measuredSpokes T a).2
  have hm := hs (f:=dh) (g:=fun _ => eta S) eh
  have jm := js (f:=dj) (g:=fun _ => eta S) ej
  rw [Moment.constVal,mh] at hm; rw [Moment.constVal,mj,← sw] at jm
  have ev (f : Fin n → R) : pt.val (fun v => f v.1)=B*(Hμ).val f := by
    dsimp only [pt,product]; simp only [Moment.constVal,mj,CommSemiring.mul_comm _ B,Moment.scale]
  have evj (f : Fin n → R) : pt.val (fun v => f v.2)=A₁*(Jμ).val f := by
    dsimp only [pt,product]; rw [(Hμ).constVal,mh,CommSemiring.mul_comm]
  have mass : pt.mass=A₁*B := by
    change (Hμ).val (fun _ => (Jμ).mass)=_; rw [mj,Moment.constVal,mh,CommSemiring.mul_comm]
  have intW : pt.val (fun v => 1-W v.1 v.2)=(Hμ).val dh := rfl
  have ih : pt.val (fun v => W v.1 v.2*dh v.1)=(Hμ).val (fun i => (B-dh i)*dh i) := by
    apply congrArg (Hμ).val; funext i
    change (Jμ).val (fun y => W i y*dh i)=(B-dh i)*dh i
    rw [show (fun y => W i y*dh i)=(fun y => dh i*W i y) from funext fun _ => by grind only,(Jμ).scale]
    have d : dh i=B-(Jμ).val (W i) := by dsimp only [dh]; rw [(Jμ).sub]; change (Jμ).mass-_=B-_; rw [mj]
    grind only
  have ij : pt.val (fun v => W v.1 v.2*dj v.2)=(Jμ).val (fun j => (A₁-dj j)*dj j) := by
    change (Hμ).val (fun i => (Jμ).val (fun j => W i j*dj j))=_
    rw [mSwap]; apply congrArg (Jμ).val; funext j
    rw [show (fun i => W i j*dj j)=(fun i => dj j*W i j) from funext fun _ => by grind only,(Hμ).scale]
    dsimp only [dj]; rw [(Hμ).sub]; change _*((Hμ).val _)=(A₁-((Hμ).mass-_))*_
    rw [mh]; grind only
  have fh := hs (f:=fun i => (B-eta S)*dh i) (g:=fun i => (B-dh i)*dh i)
    fun i hi => by have := mr (eh i hi) (d0 i); grind only
  have fj := js (f:=fun j => (A₁-eta S)*dj j) (g:=fun j => (A₁-dj j)*dj j)
    fun j bj => by have := mr (ej j bj) (e0 j); grind only
  rw [Moment.scale,← ih] at fh; rw [Moment.scale,← ij,← sw] at fj
  have bB : (S).b≤B+A₁-2*eta S := by dsimp only [B]; grind only
  have pay := mr bB ((Hμ).nonneg d0)
  have one : pt.val (fun _ => (1:R))=A₁*B := mass
  rw [pt.add,pt.constVal,pt.sub,one,intW,pt.add,ev,evj,hpay,jpay,mass] at first
  rw [pt.sub,pt.add,pt.scale,intW,pt.scale,pt.sub,pt.sub,pt.add,ev,evj,hpay,jpay,
    pt.constVal,pt.constVal,mass] at spare
  change 0≤r115 B _ A₁ _ _ ψ ∧ 0≤r116 B _ A₁ _ _ ψ ∧ 0≤r120 B _ A₁ _ pf
  dsimp only [r115,r116,r120]
  refine ⟨by grind only,by grind only,?_⟩
  apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_left neg bp; grind only

private def cross (a b : VM (n:=n)) := a.val fun i => b.val (W i)
include T in
private theorem crossSwap (a b : VM (n:=n)) :
    cross (W:=W) a b=cross (W:=W) b a := by
  unfold cross; rw [mSwap]; exact congrArg b.val (funext fun j => congrArg a.val (funext fun i => T.symm i j))
include T in
private theorem nonCross (a b : VM (n:=n)) : 0≤cross (W:=W) a b :=
  a.nonneg fun x => b.nonneg fun y => (T.box x y).1
include T in
private theorem boundRow (p : VM (n:=n)) (i : Fin n) : p.val (W i)≤p.mass :=
  p.mono fun j => (T.box i j).2
include T in
private theorem boundCross (p q : VM (n:=n)) : cross (W:=W) p q≤q.mass*p.mass := by
  have h := p.mono (fun x => boundRow T q x); rw [p.constVal] at h; exact h
private theorem rowParts (i : Fin n) (a : ProbePair T) : dg i=c₀+(Hμ).val (W i)+(Jμ).val (W i)+
    (Lμ).val (W i)+(Uμ).val (W i)+(Vq).val (W i)+(Xμ).val (W i)+(Yμ).val (W i)+(Oμ).val (W i) := by
  have s := splitPaid T a (W i)
  have paid : (Vμ).val (fun x => pr x*W i x)=dg i-c₀ := HalfSupportToBands1To8StructuralSections.paid_row_eq T i
  rw [paid] at s; dsimp only [plus]; grind only
private theorem rowCross (p : VM (n:=n)) (a : ProbePair T) : p.val dg=c₀*p.mass+
    cross (W:=W) p Hμ+cross (W:=W) p Jμ+cross (W:=W) p Lμ+
    cross (W:=W) p Uμ+cross (W:=W) p Vq+cross (W:=W) p Xμ+cross (W:=W) p Yμ+cross (W:=W) p Oμ := by
  rw [funext fun i => rowParts T i a]; simp only [Moment.add,Moment.constVal,cross]
private theorem spokeFloor (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS)
    (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let p := S; let v := physicalInputs T a; let d := jrow p (r==.once) (flatMass T)
    0≤r107 p.b v.lj d (eta p) ∧ 0≤r108 p.b v.lj d p.Q ∧
      0≤r125 (p.b*(p.m-p.c-v.hp)-(p.b+centerMass T)*(d-eta p)) := by
  let d := jrow S (r==.once) (flatMass T)
  have bb := bridgeBudget T leaf sat a ch sf r guard a.bridgeMin
  have x := boundRow T Xμ a.jmin; have y := boundRow T Yμ a.jmin
  have xm : (Xμ).mass=centerMass T := masses T leaf sat a .cup
  have ym : (Yμ).mass=centerMass T := masses T leaf sat a .cdown
  rw [xm] at x; rw [ym] at y
  change _+d-eta S≤(S).b*sp a.jmin ∧ _+d-(S).Q≤(S).b*sp a.jmin at bb
  have h := basicSpokes T leaf sat a
  have bp : 0<(S).b := (bFacts T leaf).1 ▸ (bFacts T leaf).2
  have n0 : 0≤centerMass T := (markedAuxiliaryBounds (HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top)).1
  let v := physicalInputs T a
  have lo : d-eta S≤(S).b*v.lj := by change _≤(S).b*sp a.jmin; grind only
  have lq : d-(S).Q≤(S).b*v.lj := by change _≤(S).b*sp a.jmin; grind only
  have floor := h.2.1; have paid := h.2.2.1
  dsimp only [r111,r112] at floor paid
  have res := residual_spokes (b:=(S).b) (B:=(S).b+centerMass T) (hp:=v.hp) (jp:=v.jp)
    (C:=(S).m-(S).c) (Std.le_of_lt bp) (by grind only) (by grind only) (by grind only) lo lq
  exact ⟨by change 0≤(S).b*v.lj-d+eta S; grind only,
    by change 0≤(S).b*v.lj-d+(S).Q; grind only,res.1⟩

private def cutMid (t : R) (f : Fin n → R) (x : Fin n) := if t=2*dg x then f x else 0
private def upPart (cen : Bool) : Part := if cen then .cup else .up
private def dnPart (cen : Bool) : Part := if cen then .cdown else .down
private def pivot (cen : Bool) := if cen then m₀+D₀ else m₀+t₀
private def rootDeg (cen : Bool) := if cen then t₀ else D₀
private theorem wingInfo (leaf : Leaf) (sat : Sat) (a : ProbePair T) (u : PosSupp w × Bool) (cen : Bool)
    (kd : (Zs u).kind=(if cen then .center else .wing)) :
    dg (Zs u).j+dg (Zs u).l=pivot T cen ∧ dg (Zs u).l≤dg (Zs u).j := by
  have g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  have e := (g.marks u).support
  cases cen <;> (try dsimp only at kd) <;> rw [kd] at e
  · exact ⟨e.1.trans (by rw [(faceState_coords k μ one W β w).2.2.2.1,(faceState_coords k μ one W β w).2.2.1]; rfl),e.2.1⟩
  · exact ⟨e.2.1.trans (by rw [(faceState_coords k μ one W β w).2.2.2.1,(faceState_coords k μ one W β w).2.1]; rfl),e.2.2.1⟩
private theorem upperOn (leaf : Leaf) (sat : Sat) (a : ProbePair T) (cen : Bool) :
    onP (marginal T (upPart cen)) (fun x => pivot T cen≤2*dg x) := by
  intro f g h; dsimp only [marginal]; apply (σ).mono; intro u
  have info := wingInfo T leaf sat a u cen
  cases cen <;> cases kd : (Zs u).kind <;>
    simp only [upPart,atPart,kd,Kind.n,Kind.Q,Semiring.one_mul,Semiring.zero_mul] <;> try exact Std.le_refl _
  all_goals apply h; have p := info kd; grind only
private theorem tied (leaf : Leaf) (sat : Sat) (a : ProbePair T) (cen : Bool) (f : Fin n → R) :
    (marginal T (upPart cen)).val (cutMid (μ:=μ) (W:=W) (pivot T cen) f)=
    (marginal T (dnPart cen)).val (cutMid (μ:=μ) (W:=W) (pivot T cen) f) := by
  dsimp only [marginal,HalfSupportToBands1To8StructuralSections.symmMoment]
  apply congrArg (ν).val; funext u
  have geo := wingInfo T leaf sat a (u,false) cen
  change ((atPart (upPart cen) (Zs (u,false)) _+atPart (upPart cen) (Zs (u,true)) _)/2)=_
  have eqF : Zs (u,false)=Za u.val := by simp [HalfSupportToBands1To8StructuralSections.symmMark5]
  rw [eqF] at geo ⊢
  by_cases eq : dg (Za u.val).j=dg (Za u.val).l <;> cases cen <;> cases kd : (Za u.val).kind <;>
    simp [HalfSupportToBands1To8StructuralSections.symmMark5,upPart,dnPart,atPart,kd,Kind.n,Kind.Q,eq,
      Semiring.zero_mul,Semiring.one_mul]
  all_goals first | grind only | (have gi := geo kd; dsimp only [cutMid]; repeat' split <;> grind only)
private theorem spreadVal (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    (physicalInputs T a).pq=(Uμ).val dg-(Vq).val dg ∧
    (physicalInputs T a).pn=(Xμ).val dg-(Yμ).val dg := by
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  have from₁ : (σ).val (fun u => (Zs u).kind.Q*((Zs u).Δ dg))=HalfSupportToBands1To8StructuralSections.wingSpread T := g.wingSpread
  have from₂ : (σ).val (fun u => (Zs u).kind.n*((Zs u).Δ dg))=HalfSupportToBands1To8StructuralSections.centerSpread T := g.centerSpread
  rw [(spreadEq T).1] at from₁; rw [(spreadEq T).2] at from₂
  constructor
  · rw [← show (σ).val (fun u => (Zs u).kind.Q*((Zs u).Δ dg))=(physicalInputs T a).pq from from₁]
    dsimp only [marginal,atPart]; rw [← (σ).sub]; apply congrArg (σ).val; funext u; dsimp [Mark.Δ]; grind only
  · rw [← show (σ).val (fun u => (Zs u).kind.n*((Zs u).Δ dg))=(physicalInputs T a).pn from from₂]
    dsimp only [marginal,atPart]; rw [← (σ).sub]; apply congrArg (σ).val; funext u; dsimp [Mark.Δ]; grind only

private theorem squareBound (leaf : Leaf) (sat : Sat) (a : ProbePair T) (cen : Bool)
    (z : VM (n:=n)) (onZ : onP z (fun x => dg x=rootDeg T cen))
    (zp : 0<z.mass) (mass : (marginal T (upPart cen)).mass≤z.mass) :
    let up := marginal T (upPart cen); let dn := marginal T (dnPart cen)
    cross (W:=W) up up-cross (W:=W) dn dn≤2*(z.mass*up.mass-cross (W:=W) up z) := by
  let u := marginal T (upPart cen); let l := marginal T (dnPart cen)
  let cut := cutMid (μ:=μ) (W:=W) (pivot T cen)
  let f (x y : Fin n) := cut (fun v => cut (W v) y) x
  let miss (x : Fin n) := z.mass-z.val (W x)
  have mn (x : Fin n) : 0≤miss x := by have := boundRow T z x; dsimp only [miss]; grind only
  have tieSquare : u.val (fun x => u.val (f x))=l.val (fun x => l.val (f x)) := by
    have inside (m : VM (n:=n)) (x : Fin n) : m.val (f x)=cut (fun v => m.val (cut (W v))) x := by
      by_cases h : pivot T cen=2*dg x
      · simp only [f,cut,cutMid,h,ite_true]; rfl
      · simp only [f,cut,cutMid,h,ite_false,Moment.constVal,Semiring.zero_mul]
    simp only [inside]
    rw [show ∀ f, u.val (cut f)=l.val (cut f) from tied T leaf sat a cen]
    apply congrArg l.val; funext x; dsimp only [cut,cutMid]; split
    · exact tied T leaf sat a cen (W x)
    · rfl
  have sub (x y : Fin n) : 0≤f x y ∧ f x y≤W x y := by
    dsimp only [f,cut,cutMid]; repeat' split <;> have := (T.box x y).1 <;> grind only
  have lower := l.mono (f:=fun x => l.val (f x)) (g:=fun x => l.val (W x))
    fun x => l.mono fun y => (sub x y).2
  have each {x y : Fin n} (hx : pivot T cen≤2*dg x) (hy : pivot T cen≤2*dg y) :
      z.mass*(W x y-f x y)≤miss x+miss y := by
    have xn := mn x; have yn := mn y
    by_cases sm : pivot T cen=dg x+dg y
    · have a1 : pivot T cen=2*dg x := by grind only
      have a2 : pivot T cen=2*dg y := by grind only
      simp only [f,cut,cutMid,a1,a2,ite_true]; grind only
    · have ds : β<dg x+dg y+rootDeg T cen := by cases cen <;> dsimp only [pivot,rootDeg] at * <;> grind only
      have w := ml (T.box x y).2 (Std.le_of_lt zp)
      have n0 := nn (Std.le_of_lt zp) (sub x y).1
      by_cases ed : 0<W x y
      · have d := onZ (f:=fun i => W x i+W y i) (g:=fun _ => 1) fun i hi =>
          (SupportIndexedMarkLawsAndMoments.unconditional_exterior_disjoint T.symm T.box T.cap
            (by change β<dg x+dg y+dg i; rw [hi]; exact ds) ed).2
        rw [z.add] at d; change _≤z.mass at d
        dsimp only [miss]; grind only
      · have := (T.box x y).1; grind only
  have mon : onP u (fun x => pivot T cen≤2*dg x) := upperOn T leaf sat a cen
  have agg := mon (f:=fun x => u.val (fun y => z.mass*(W x y-f x y)))
    (g:=fun x => u.val (fun y => miss x+miss y)) fun x hx => mon fun _ hy => each hx hy
  simp only [Moment.scale,Moment.sub,Moment.add,Moment.constVal] at agg
  have rev : u.val (fun x => miss x*u.mass)=u.mass*u.val miss := by
    simpa only [CommSemiring.mul_comm u.mass] using u.scale u.mass miss
  rw [rev] at agg
  change _≤cross (W:=W) l l at lower; change z.mass*(cross (W:=W) u u-u.val (fun x => u.val (f x)))≤_ at agg
  have t := mr mass (u.nonneg mn)
  rw [← tieSquare] at lower
  have scale := ml lower (Std.le_of_lt zp)
  have mv : u.val miss=z.mass*u.mass-cross (W:=W) u z := by dsimp only [miss,cross]; rw [u.sub,u.constVal]
  change cross (W:=W) u u-cross (W:=W) l l≤2*(z.mass*u.mass-cross (W:=W) u z)
  rw [← mv]; apply Std.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_left neg zp; grind only

private theorem sEdges (u : PosSupp w × Bool) :
    let z := Zs u; 0<W z.i z.j ∧ 0<W z.j z.l ∧ 0<W z.i z.l := by
  have v := u.1
  obtain ⟨ij,jl,li⟩ := (posSupp_tight T.face u.1).1
  have s1 := (T.symm ..) ▸ ij; have s2 := (T.symm ..) ▸ jl; have s3 := (T.symm ..) ▸ li
  have e : let z := Za u.1.val; 0<W z.i z.j ∧ 0<W z.j z.l ∧ 0<W z.i z.l := by
    dsimp only [HalfSupportToBands1To8StructuralSections.mark5,HalfSupportToBands1To8StructuralSections.sortPair]
    repeat' first | exact ⟨by assumption,by assumption,by assumption⟩ | split
  dsimp only [HalfSupportToBands1To8StructuralSections.symmMark5]; split
  · dsimp only; exact ⟨e.2.2,(T.symm ..) ▸ e.2.1,e.1⟩
  · exact e

private theorem sideCap (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS)
    (bl : blindMass T=0) :
    cross (W:=W) Xμ Hμ≤eta S*centerMass T ∧ cross (W:=W) Uμ Jμ≤eta S*(S).Q ∧
      cross (W:=W) Cμ Uμ≤eta S*centerMass T := by
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  have cr (u : PosSupp w × Bool) (hc : (Zs u).kind=.center) : J (Zs u).i := by
    have e := symInfo T u; rw [e.2.1]; exact (pw T leaf u.1).2.2 (e.1 ▸ hc)
  have ex (u : PosSupp w × Bool) : m₀<dg (Zs u).j := by
    have b := (HalfSupportToBands1To8StructuralSections.finiteSymmBottomRoles T leaf u).2.1
    have n : dg (Zs u).j≠m₀ := of_decide_eq_false b
    have x : m₀≤dg (Zs u).j := argMin_le k dg _; grind only
  have wm : (σ).val (fun u => (Zs u).kind.Q)=(S).Q := g.wing
  have cm : (σ).val (fun u => (Zs u).kind.n)=centerMass T := g.center
  have cmp (p : Part) (f : Fin n → R) (kd : Kind) (sel : ∀ u, atPart p (Zs u) f =
      (if (Zs u).kind=kd then f (Zs u).j else 0))
      (sec : ∀ u, (Zs u).kind=kd → f (Zs u).j≤eta S) :
      (marginal T p).val f≤(σ).val (fun u => if (Zs u).kind=kd then eta S else 0) := by
    dsimp only [marginal]; rw [funext sel]; apply (σ).mono; intro u; split <;> first | exact sec u ‹_› | exact Std.le_refl _
  have centered := cmp .cup (fun x => (Hμ).val (W x)) .center
    (fun u => by cases e : (Zs u).kind <;> simp only [atPart,e,Kind.n,reduceCtorEq,ite_true,ite_false,Semiring.one_mul,Semiring.zero_mul])
    (fun u hc => (centerBound T leaf sat a ch sf (cr u hc) (ex u) (sEdges T u).1).1)
  have wing (u : PosSupp w × Bool) (hw : (Zs u).kind=.wing) : (Jμ).val (W (Zs u).j)≤eta S := by
    have e := symInfo T u
    have t : dg (Zs u).i=D₀ := e.2.1 ▸ (pw T leaf u.1).2.1 (e.1 ▸ hw)
    obtain ⟨j,bj,hj⟩ := zeroBlind_neighbors T bl t
    have loss := (missCaps T leaf sat a ch sf t bj.1 hj).2
    have onJ : onP Jμ J := joinOn T leaf sat a
    have mon := onJ (f:=W (Zs u).j) (g:=fun x => 1-W (Zs u).i x) fun x hx => by
      have geo := (HalfSupportToBands1To8StructuralSections.bridge_wing_geometry T leaf hx u hw).2.2.1
      rw [T.symm x (Zs u).i,T.symm x (Zs u).j] at geo; grind only
    exact Std.le_trans mon loss
  have wup := cmp .up (fun x => (Jμ).val (W x)) .wing
    (fun u => by cases e : (Zs u).kind <;> simp only [atPart,e,Kind.Q,reduceCtorEq,ite_true,ite_false,Semiring.one_mul,Semiring.zero_mul]) wing
  have nη : (σ).val (fun u => if (Zs u).kind=.center then eta S else 0)=eta S*centerMass T := by
    rw [← cm,← (σ).scale]; apply congrArg (σ).val; funext u; cases e : (Zs u).kind <;> simp [Kind.n] <;> grind only
  have qη : (σ).val (fun u => if (Zs u).kind=.wing then eta S else 0)=eta S*(S).Q := by
    rw [← wm,← (σ).scale]; apply congrArg (σ).val; funext u; cases e : (Zs u).kind <;> simp [Kind.Q] <;> grind only
  refine ⟨nη ▸ centered,qη ▸ wup,?_⟩
  rw [← nη]; dsimp only [cross,marginal,atPart]; apply (σ).mono; intro u
  cases e : (Zs u).kind <;> simp only [Kind.n,Kind.Q,reduceCtorEq,ite_true,ite_false,Semiring.zero_mul,Semiring.one_mul] <;> try exact Std.le_refl _
  have br := cr u e
  have cost := HalfSupportToBands1To8StructuralSections.wing_lost_le_eta T leaf
    (HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat sf) sat ch br
  apply Std.le_trans _ cost; apply (σ).mono; intro v
  cases kv : (Zs v).kind <;> simp only [Kind.Q,Semiring.one_mul,Semiring.zero_mul] <;> try exact Std.le_refl _
  have h := (HalfSupportToBands1To8StructuralSections.bridge_wing_geometry T leaf br v kv).2.2.1; grind only

local notation "I[" p "," q "]" => cross (W:=W) p q
local notation "nc" => centerMass T
local notation "fc" => flatMass T
local notation "srcHit" => HalfSupportToBands1To8StructuralSections.signedHit T
private theorem htSplit (i : Fin n) : srcHit i=(Cμ).val (W i)+(Xμ).val (W i)+(Yμ).val (W i)+(Oμ).val (W i) := by
  dsimp only [HalfSupportToBands1To8StructuralSections.signedHit,marginal,atPart]
  repeat' rw [← (σ).add]
  apply congrArg (σ).val; funext u; dsimp only [Mark.total]; grind only
private theorem signedTop (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS) (bl : blindMass T=0) :
    I[Hμ,Cμ]+I[Hμ,Xμ]+I[Hμ,Yμ]+I[Hμ,Oμ]≤(S).a*((S).w-fc) := by
  have co (i : Fin n) (hi : dg i=D₀) : ∃ j, dg j=t₀ ∧ 0<W i j := by
    obtain ⟨j,bj,e⟩ := zeroBlind_neighbors T bl hi; exact ⟨j,bj.1,e⟩
  have sec := HalfSupportToBands1To8StructuralSections.finiteSignedSection T leaf sat ch co sf
  obtain ⟨_,_,_,_,_,top,_,_,_,_⟩ := sec
  have hi : (Hμ).val srcHit≤(Hμ).val (fun _ => (S).w-fc) := by
    dsimp only [marginal,atPart]; apply (σ).mono; intro u
    cases e : (Zs u).kind <;> simp only [Kind.b,Kind.Q,Semiring.one_mul,Semiring.zero_mul,
      Semiring.add_zero,AddCommMonoid.zero_add] <;> try exact Std.le_refl _
    · exact top u (.inl e)
    · exact top u (.inr e)
  have hm : (Hμ).mass=(S).a := masses T leaf sat a .top
  rw [(Hμ).constVal,hm,funext (htSplit T)] at hi
  simp only [Moment.add] at hi
  change _≤(S).a*((S).w-fc); rw [CommSemiring.mul_comm (S).a]; exact hi
private theorem hlPay (leaf : Leaf) (a : ProbePair T) (p : VM (n:=n)) :
    I[p,Lμ]=(S).b*p.val sp := by unfold cross; rw [funext (bottomRow T leaf a),p.scale]
private theorem hjBounds (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS)
    (bl : blindMass T=0) (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let p := S; let B := p.b+nc; let v := physicalInputs T a
    2*p.a*p.Q-I[Hμ,Uμ]-I[Hμ,Vq]≤p.b*v.hp-p.a*(p.α-p.Q+fc) ∧
    2*B*nc-I[Jμ,Xμ]-I[Jμ,Yμ]≤p.b*v.jp-B*(jrow p (r==.once) fc-eta p) := by
  let d := jrow S (r==.once) fc; let B := (S).b+nc
  have s := signedTop T leaf sat a ch sf bl
  have hm : (Hμ).mass=(S).a := masses T leaf sat a .top
  have bm : (Bμ).mass=(S).b := masses T leaf sat a .mixedJ
  have jm : (Jμ).mass=B := mJ T leaf sat a
  have ho : onP Hμ (fun i => dg i=D₀) := (slotOn T leaf sat a).1
  have self : I[Hμ,Hμ]≤0 := by
    have high {x y : Fin n} (hx : dg x=D₀) (hy : dg y=D₀) : W x y=0 :=
      (finiteGraphRows T leaf sat hx).vertex.highMiss y (by
        change (S).t<dg y
        rw [(faceState_coords k μ one W β w).2.2.1,hy]; exact leaf.2.1.interior.2)
    have v := ho (f:=fun i => (Hμ).val (W i)) (g:=fun _ => (Hμ).val (fun _ => 0))
      fun i hi => ho fun j hj => Std.le_of_eq (high hi hj)
    simp only [Moment.constVal,Semiring.zero_mul] at v; exact v
  have dTop : (Hμ).val dg=D₀*(Hμ).mass := by
    rw [← (Hμ).constVal]; apply Std.le_antisymm (ho fun _ hi => Std.le_of_eq hi) (ho fun _ hi => Std.le_of_eq hi.symm)
  have v := rowCross T Hμ a
  have jp : I[Hμ,Jμ]=I[Hμ,Bμ]+I[Hμ,Cμ] := by dsimp only [cross,plus]; rw [(Hμ).add]
  have cap := boundCross T Hμ Bμ
  rw [jp,dTop,hlPay T leaf a,(measuredSpokes T a).1,hm] at v; rw [hm,bm] at cap
  have cc := faceState_coords k μ one W β w
  have Dc : D₀=(S).D := cc.2.1.symm
  have Cs : c₀=(S).c := cc.2.2.2.2.2.1.symm
  have ds : (S).a=(S).s-(S).w := rfl
  have da : (S).α=(S).D-(S).c-(S).s := rfl
  have qq : (S).Q=(S).a-(S).b := rfl
  have onJ : onP Jμ J := joinOn T leaf sat a
  have j := onJ (f:=fun i => 2*nc-(Xμ).val (W i)-(Yμ).val (W i)+d-eta S)
    (g:=fun i => (S).b*sp i) fun i bi => (bridgeBudget T leaf sat a ch sf r guard bi).1
  simp only [Moment.sub,Moment.add,Moment.scale,Moment.constVal] at j
  rw [jm,(measuredSpokes T a).2] at j
  change _-I[Jμ,Xμ]-I[Jμ,Yμ]+_-_≤_ at j
  change _ ∧ 2*B*nc-I[Jμ,Xμ]-I[Jμ,Yμ]≤(S).b*(physicalInputs T a).jp-B*(d-eta S)
  have lin : D₀-c₀-(S).b-((S).w-fc)=(S).α+(S).Q+fc := by grind only
  have ident := congrArg (fun z : R => (S).a*z) lin
  constructor <;> grind only

private theorem joint127 (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS)
    (bl : blindMass T=0) (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let p := S; let v := physicalInputs T a; let B := p.b+nc; let d := jrow p (r==.once) fc
    0≤r127 p.b (p.m-p.c) p.a p.α p.Q fc B d (eta p) (p.w-nc) nc (v.pq+v.pn) := by
  have hm : (Hμ).mass=(S).a := masses T leaf sat a .top
  have jm : (Jμ).mass=(S).b+nc := mJ T leaf sat a
  have um : (Uμ).mass=(S).Q := masses T leaf sat a .up
  have vm : (Vq).mass=(S).Q := masses T leaf sat a .down
  have xm : (Xμ).mass=nc := masses T leaf sat a .cup
  have ym : (Yμ).mass=nc := masses T leaf sat a .cdown
  have om : (Oμ).mass=3*((S).w-nc) := masses T leaf sat a .rest
  have bp : 0<(S).b := (bFacts T leaf).1 ▸ (bFacts T leaf).2
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  have n0 : 0≤nc := (markedAuxiliaryBounds g).1
  have q0 : 0≤(S).Q := by rw [← um]; exact (Uμ).nonneg (fun _ => by grind only)
  have aq : (S).a=(S).b+(S).Q := by dsimp [State.a,State.Q]; grind only
  have hOn : onP Hμ (fun i => dg i=rootDeg T false) := (slotOn T leaf sat a).1
  have jOn : onP Jμ (fun i => dg i=rootDeg T true) := by
    intro f g b; apply joinOn T leaf sat a; intro i hi; exact b i hi.1
  have sq1 := squareBound T leaf sat a false Hμ hOn (by grind only) (show (Uμ).mass≤(Hμ).mass by grind only)
  have sq2 := squareBound T leaf sat a true Jμ jOn (by grind only) (show (Xμ).mass≤(Jμ).mass by grind only)
  change I[Uμ,Uμ]-I[Vq,Vq]≤2*((Hμ).mass*(Uμ).mass-I[Uμ,Hμ]) at sq1
  change I[Xμ,Xμ]-I[Yμ,Yμ]≤2*((Jμ).mass*(Xμ).mass-I[Xμ,Jμ]) at sq2
  rw [hm,um] at sq1; rw [jm,xm] at sq2
  have bot := ml (basicSpokes T leaf sat a).2.2.2.2.2 (Std.le_of_lt bp)
  have b1 := hlPay T leaf a Uμ; have b2 := hlPay T leaf a Xμ
  have u := rowCross T Uμ a; have v := rowCross T Vq a; have x := rowCross T Xμ a; have y := rowCross T Yμ a
  rw [um] at u; rw [vm] at v; rw [xm] at x; rw [ym] at y
  have uo := boundCross T Uμ Oμ; have xo := boundCross T Xμ Oμ; have xu := boundCross T Xμ Uμ
  rw [um,om] at uo; rw [xm,om] at xo; rw [xm,um] at xu
  have c := sideCap T leaf sat a ch sf bl; obtain ⟨capx,capu,_⟩ := c
  have vv := nonCross T Vq Jμ; have vy := nonCross T Vq Yμ; have yb := nonCross T Yμ Lμ
  have vb := nonCross T Vq Lμ; have yh := nonCross T Yμ Hμ; have yo := nonCross T Yμ Oμ
  have vo := nonCross T Vq Oμ
  have mb := hjBounds T leaf sat a ch sf bl r guard
  have spd := spreadVal T leaf sat a
  simp only [crossSwap T] at u v x y sq1 sq2 b1 b2 uo xo xu capx capu vv vy yb vb yh yo vo mb
  dsimp only [r127]; grind only

private theorem outsideBound (leaf : Leaf) (sat : Sat) (a : ProbePair T) (u : PosSupp w × Bool)
    (hd : dg (Zs u).i=D₀) (st : m₀+t₀<2*dg (Zs u).j) :
    (Oμ).val (W (Zs u).i)+(Oμ).val (W (Zs u).j)-(Oμ).val (W (Zs u).l)≤(Oμ).mass := by
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  let z := Zs u
  have each (v : PosSupp w × Bool) (out : (Zs v).kind=.flat ∨ (Zs v).kind=.ordinary) :
      (Zs v).total (W z.i)+(Zs v).total (W z.j)-(Zs v).total (W z.l)≤3 := by
    let y := Zs v
    have eq := (symInfo T v).1
    have ks := mark5_kinds k μ W t₀ v.1 (no_bottom_outside_mixed T leaf v.1)
    have no : ¬hasTop k μ W v.1.val := out.elim (fun h => (ks.2.2.2.1.mp (eq ▸ h)).1.1)
      (fun h => (ks.2.2.2.2.mp (eq ▸ h)).1.1)
    have re : y=Z v.1 := restEq T leaf v (out.elim (fun h => .inr (eq ▸ h)) (fun h => .inl (eq ▸ h)))
    have nt : ¬(dg y.i=D₀ ∨ dg y.j=D₀ ∨ dg y.l=D₀) := by
      rw [re]; exact fun h => no ((rawAny T v.1 (fun i => dg i=D₀)).mpr h)
    have lt (x : Fin n) (e : x=y.i ∨ x=y.j ∨ x=y.l) : dg x<D₀ := by
      have := le_argMax k dg x; change dg x≤D₀ at this
      rcases e with e|e|e <;> subst x <;> grind only
    have i_lt := lt y.i (.inl rfl); have j_lt := lt y.j (.inr (.inl rfl)); have l_lt := lt y.l (.inr (.inr rfl))
    have scr : dg y.i+dg y.j+dg y.l=β := (g.marks v).tight.trans (faceState_coords k μ one W β w).1
    have ed := sEdges T v
    have op (x : Fin n) :
        (0<W x y.i → 0<W x y.j → dg x≤dg y.l) ∧ (0<W x y.j → 0<W x y.l → dg x≤dg y.i) ∧
        (0<W x y.l → 0<W x y.i → dg x≤dg y.j) :=
      ⟨opposite T x _ _ _ ed.1 scr,opposite T x _ _ _ ed.2.1 (by grind only),
        opposite T x _ _ _ (T.symm .. ▸ ed.2.2) (by grind only)⟩
    have dtop : dg z.i=D₀ := hd
    have ti := T.box z.i y.i; have tj := T.box z.i y.j; have tl := T.box z.i y.l
    have ai := T.box z.j y.i; have aj := T.box z.j y.j; have al := T.box z.j y.l
    have li := (T.box z.l y.i).1; have lj := (T.box z.l y.j).1; have ll := (T.box z.l y.l).1
    have hp := op z.i
    have hcap : W z.i y.i+W z.i y.j+W z.i y.l≤1 := by
      by_cases a : 0<W z.i y.i <;> by_cases b : 0<W z.i y.j <;> by_cases c : 0<W z.i y.l <;> grind only
    have kill (x : Fin n) (hx : 0<W z.j x) (le : dg z.j≤dg x) : W z.i x≤0 := by
      apply Std.not_lt.mp; intro bad
      have o := opposite T x z.i z.j z.l (sEdges T u).1 (show dg z.i+dg z.j+dg z.l=β from
        (g.marks u).tight.trans (faceState_coords k μ one W β w).1) (T.symm .. ▸ bad) (T.symm .. ▸ hx)
      have tight : dg z.i+dg z.j+dg z.l=β := (g.marks u).tight.trans (faceState_coords k μ one W β w).1
      change m₀+t₀<2*dg z.j at st; grind only
    have up := op z.j
    change (W z.i y.i+W z.i y.j+W z.i y.l)+(W z.j y.i+W z.j y.j+W z.j y.l)-
      (W z.l y.i+W z.l y.j+W z.l y.l)≤3
    by_cases i : 0<W z.j y.i <;> by_cases j : 0<W z.j y.j <;> by_cases l : 0<W z.j y.l <;> grind only
  dsimp only [marginal,atPart,Moment.mass]
  rw [← (σ).add,← (σ).sub]; apply (σ).mono; intro v
  cases e : (Zs v).kind <;> simp only [e,Kind.w,Kind.n] <;> first | grind only |
    (have h := each v (by first | exact .inl e | exact .inr e)
     dsimp only [Mark.total,z] at h ⊢; grind only)

private theorem signedOutside (leaf : Leaf) (sat : Sat) (a : ProbePair T) :
    I[Hμ,Oμ]+I[Bμ,Oμ]+I[Uμ,Oμ]-I[Lμ,Oμ]-I[Vq,Oμ]≤(S).a*3*((S).w-nc) := by
  let o (x : Fin n) := (Oμ).val (W x)
  let t := pivot T false
  let cut := cutMid (μ:=μ) (W:=W) t o
  have tiedEq : (Uμ).val cut=(Vq).val cut := tied T leaf sat a false o
  have cap (u : PosSupp w × Bool) :
      (atPart .top (Zs u) o+atPart .mixedJ (Zs u) o+atPart .up (Zs u) o-
        atPart .bot (Zs u) o-atPart .down (Zs u) o)-(atPart .up (Zs u) cut-atPart .down (Zs u) cut)
      ≤(Oμ).mass*((Zs u).kind.b+(Zs u).kind.Q) := by
    have info := symInfo T u
    have p := pw T leaf u.1
    have bound := boundRow T Oμ (Zs u).i
    have mt : m₀<t₀ := leaf.2.1.interior.1
    cases kd : (Zs u).kind with
    | mixed =>
      have m := info.1 ▸ kd
      have d := (finiteMarkLaws T leaf sat a.top u.1).support
      have h := p.1 m
      rw [m] at d
      have top : dg (Zs u).i=D₀ := info.2.1 ▸ h.1
      have j : dg (Zs u).j=t₀ := (info.2.2.2.2 m) ▸ d.2.1.1
      have b := outsideBound T leaf sat a u top (by rw [j]; grind only)
      dsimp only [atPart,kd,Kind.b,Kind.Q,o]; grind only
    | wing =>
      have wx := wingInfo T leaf sat a u false kd
      have top : dg (Zs u).i=D₀ := info.2.1 ▸ p.2.1 (info.1 ▸ kd)
      have sm : dg (Zs u).j+dg (Zs u).l=m₀+t₀ := wx.1
      have order := wx.2
      by_cases tie : t=2*dg (Zs u).j
      · have tie₂ : t=2*dg (Zs u).l := by change m₀+t₀=2*dg (Zs u).j at tie; change m₀+t₀=2*dg (Zs u).l; grind only
        simp only [atPart,kd,Kind.b,Kind.Q,cut,cutMid,tie,tie₂,ite_true,o]; grind only
      · have neq : t≠2*dg (Zs u).l := by change m₀+t₀≠2*dg (Zs u).j at tie; change m₀+t₀≠2*dg (Zs u).l; grind only
        have b := outsideBound T leaf sat a u top (by change m₀+t₀≠2*dg (Zs u).j at tie; grind only)
        simp only [atPart,kd,Kind.b,Kind.Q,cut,cutMid,tie,neq,ite_false,o]; grind only
    | center | ordinary | flat => simp only [atPart,kd,Kind.b,Kind.Q]; grind only
  have i := (σ).mono cap
  have g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  have b : (σ).val (fun u => (Zs u).kind.b)=(S).b := g.mixed
  have q : (σ).val (fun u => (Zs u).kind.Q)=(S).Q := g.wing
  simp only [Moment.add,Moment.sub,Moment.scale,b,q] at i
  have om : (Oμ).mass=3*((S).w-nc) := masses T leaf sat a .rest
  change (I[Hμ,Oμ]+I[Bμ,Oμ]+I[Uμ,Oμ]-I[Lμ,Oμ]-I[Vq,Oμ])-((Uμ).val cut-(Vq).val cut)≤_ at i
  rw [om] at i; have aq : (S).a=(S).b+(S).Q := by dsimp [State.a,State.Q]; grind only
  grind only

private theorem joint126 (leaf : Leaf) (sat : Sat) (a : ProbePair T) (ch : cheapS) (sf : strictS)
    (bl : blindMass T=0) (r : MainRole) (guard : StrictRole S (blindMass T) (centerMass T) r) :
    let p := S; let v := physicalInputs T a; let d := jrow p (r==.once) fc
    0≤r126 p.a p.s p.α p.w p.b p.F nc (eta p) v.lj (p.w-nc)
      (p.b*(p.m-p.c-v.hp)-(p.b+nc)*(d-eta p)) (v.pq+v.pn) := by
  have co (i : Fin n) (hi : dg i=D₀) : ∃ j, dg j=t₀ ∧ 0<W i j := by
    obtain ⟨j,bj,e⟩ := zeroBlind_neighbors T bl hi; exact ⟨j,bj.1,e⟩
  obtain ⟨box,rows,pre,net₁,net₂,top₀,mix₀,wings₀,sig,core⟩ :=
    HalfSupportToBands1To8StructuralSections.finiteSignedSection T leaf sat ch co sf
  clear box rows pre net₁ net₂ top₀ mix₀ wings₀
  let g := HalfSupportToBands1To8StructuralSections.finiteSymmGraphonTests T leaf sat a.top
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat sf
  have n0 : 0≤nc := (markedAuxiliaryBounds g).1
  have bp : 0<(S).b := (bFacts T leaf).1 ▸ (bFacts T leaf).2
  have hm : (Hμ).mass=(S).a := masses T leaf sat a .top
  have bm : (Bμ).mass=(S).b := masses T leaf sat a .mixedJ
  have cm : (Cμ).mass=nc := masses T leaf sat a .cen
  have xm : (Xμ).mass=nc := masses T leaf sat a .cup
  have ym : (Yμ).mass=nc := masses T leaf sat a .cdown
  have um : (Uμ).mass=(S).Q := masses T leaf sat a .up
  have om : (Oμ).mass=3*((S).w-nc) := masses T leaf sat a .rest
  have jm : (Jμ).mass=(S).b+nc := mJ T leaf sat a
  have x := rowCross T Xμ a; have y := rowCross T Yμ a
  rw [xm] at x; rw [ym] at y
  have jOn : onP Jμ (fun i => dg i=rootDeg T true) := by intro f g b; apply joinOn T leaf sat a; intro i hi; exact b i hi.1
  have sq := squareBound T leaf sat a true Jμ jOn (by grind only) (show (Xμ).mass≤(Jμ).mass by grind only)
  change I[Xμ,Xμ]-I[Yμ,Yμ]≤2*((Jμ).mass*(Xμ).mass-I[Xμ,Jμ]) at sq; rw [jm,xm] at sq
  have posE : HalfSupportToBands1To8StructuralSections.signedPosInc T =
      (Hμ).val srcHit+(Bμ).val srcHit+(Uμ).val srcHit := by
    dsimp only [marginal,atPart,HalfSupportToBands1To8StructuralSections.signedPosInc]
    rw [← (σ).add,← (σ).add]
  have sh (v : VM (n:=n)) : v.val srcHit=I[v,Cμ]+I[v,Xμ]+I[v,Yμ]+I[v,Oμ] := by
    rw [funext (htSplit T)]; simp only [Moment.add,cross]
  rw [posE,show HalfSupportToBands1To8StructuralSections.signedL T=(Lμ).val srcHit from rfl,
    show HalfSupportToBands1To8StructuralSections.signedV T=(Vq).val srcHit from rfl,
    show HalfSupportToBands1To8StructuralSections.wingSpread T=(physicalInputs T a).pq from (spreadEq T).1] at sig
  simp only [sh] at sig
  have bOn : onP Bμ J := (slotOn T leaf sat a).2.1; have cOn : onP Cμ J := (slotOn T leaf sat a).2.2
  have zero : I[Bμ,Cμ]≤0 := by
    have v := bOn (f:=fun i => (Cμ).val (W i)) (g:=fun _ => (Cμ).val (fun _ => 0))
      fun i bi => cOn fun j bj => Std.le_of_eq (HalfSupportToBand0.bridge_independent T leaf q sat ch sf bi bj)
    simp only [Moment.constVal,Semiring.zero_mul] at v; exact v
  have floor := cOn (f:=fun _ => (physicalInputs T a).lj) (g:=sp) fun j bj => a.leastJ j bj
  rw [(Cμ).constVal,cm] at floor
  have l := ml floor (Std.le_of_lt bp)
  rw [← hlPay T leaf a] at l
  have sides := sideCap T leaf sat a ch sf bl; obtain ⟨xh,_,cu⟩ := sides
  have xy := boundCross T Xμ Uμ; rw [xm,um] at xy
  have hc := boundCross T Hμ Cμ; rw [hm,cm] at hc
  have xo := boundCross T Xμ Oμ; rw [xm,om] at xo
  have xb := boundCross T Xμ Bμ; rw [xm,bm] at xb
  have yb := boundCross T Yμ Bμ; rw [ym,bm] at yb
  have ly := nonCross T Lμ Yμ; have vy := nonCross T Vq Yμ; have vc := nonCross T Vq Cμ; have yo := nonCross T Yμ Oμ
  have zs := signedOutside T leaf sat a
  have spd := (spreadVal T leaf sat a).2
  have rem := (hjBounds T leaf sat a ch sf bl r guard).2
  have pay := (basicSpokes T leaf sat a).2.2.1
  dsimp only [r112] at pay
  have pd := ml (show (physicalInputs T a).hp+(physicalInputs T a).jp≤(S).m-(S).c by grind only) (Std.le_of_lt bp)
  have hj (v : VM (n:=n)) : I[v,Jμ]=I[v,Bμ]+I[v,Cμ] := by unfold cross; dsimp only [plus]; rw [v.add]
  rw [crossSwap T Jμ Xμ,crossSwap T Jμ Yμ,hj,hj] at rem; rw [hj] at sq x y
  simp only [crossSwap T] at sig x y sq zero l xh cu xy hc xo xb yb ly vy vc yo zs rem
  have aq : (S).Q=(S).a-(S).b := rfl
  have ds : (S).a=(S).s-(S).w := rfl
  have al : (S).α=(S).D-(S).c-(S).s := rfl
  have coord : 2*(S).a*(S).a-(S).a*((S).D-(S).c)+(S).a*3*((S).w-nc)+nc*(S).a+
      2*((S).Q*nc)+2*((S).b*nc)=(S).a*((S).s-(S).α+(S).w) := by
    dsimp only [State.Q,State.α,State.a]; grind only
  dsimp only [r126]; grind only

/-- The five shared blocks, at their zero-based positions in the emitted list. -/
def forkSlice (ls : List (Nat × R)) (r : MainRole) : List (Nat × R) :=
  let i := if r=.center then 88 else 85
  (ls.drop (i+6)).take 14 ++ (ls.drop (i+21)).take 2 ++ (ls.drop (i+24)).take 4 ++
  (ls.drop (i+32)).take 1 ++ (ls.drop (i+37)).take 3

private def forkValues (p : State R) (v : Inputs R) (r : MainRole) (n₁ φ : R) : List (Nat × R) :=
  let B := p.b+n₁
  let C := p.m-p.c
  let d := jrow p (r==.once) φ
  let e := eta p
  let m := keptMass p n₁ φ (r==.once)
  let pf := (p.e+m)/p.b
  let ψ := v.ah+v.aj-1
  let w₀ := p.w-n₁
  let uw := upperW p.a p.b p.Q p.w φ w₀ e
  let res := p.b*(C-v.hp)-B*(d-e)
  let both := v.pq+v.pn
  [(107,r107 p.b v.lj d e),(108,r108 p.b v.lj d p.Q),(109,r109 C p.b p.e p.Q v.ah p.w φ v.aj),
   (110,r110 v.hp p.a v.lh),(111,r111 v.jp B v.lj),(112,r112 C v.hp v.jp),(113,r113 p.a v.hp),
   (114,r114 B v.jp),(115,r115 B v.hp p.a v.jp e ψ),(116,r116 B v.hp p.a v.jp e ψ),
   (117,r117 p.b pf p.e m),(118,r118 p.e m p.b pf),(119,r119 ψ pf),(120,r120 B v.hp p.a v.jp pf),
   (122,r122 (basePQ p) uw p.b n₁ v.lj v.pq),(123,r123 (basePQ p) uw p.w p.β p.c n₁ φ v.pq),
   (125,r125 res),(126,r126 p.a p.s p.α p.w p.b p.F n₁ e v.lj w₀ res both),
   (127,r127 p.b C p.a p.α p.Q φ B d e w₀ n₁ both),(128,r128 p.V p.T p.F p.Q p.M n₁ both φ),
   (133,r133 p.T p.Q p.w w₀ p.E),(138,r138 n₁ p.A p.D p.m (floorH p) v.pn),
   (139,r139 n₁ (p.a/p.A) e p.A p.D p.m v.pn),(140,r140 n₁ p.c p.s p.a e p.D p.m v.pn)]

private theorem layout (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    forkSlice (emitted p (physicalBand b) o r v) r =
      forkValues p v r (if r=.center then v.n else 0*p.w)
        (if fork r && !o.toBool then v.phi else 0*p.w) := by
  rw [sameEmitted]; cases r <;> cases o <;> first | contradiction | rfl

theorem emittedForkTags (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    (forkSlice (emitted p (physicalBand b) o r v) r).map Prod.fst =
      [107,108,109,110,111,112,113,114,115,116,117,118,119,120,122,123,125,126,127,128,133,138,139,140] := by
  rw [layout _ _ _ _ _ fr]; rfl

/-- All selected physical signs hold for every minimizing probe pair on this face. -/
theorem emittedForkRows (leaf : Leaf) (sat : Sat) (a : ProbePair T) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) :
    ∀ z ∈ forkSlice (emitted S (physicalBand b) o r (physicalInputs T a)) r, 0≤z.2 := by
  have ch : cheapS := by cases r <;> first | contradiction | exact guard.1
  have sf : strictS := by cases r <;> first | contradiction | exact guard.2.2.1
  have bl : blindMass T=0 := by cases r <;> first | contradiction | exact guard.2.1
  have q := HalfSupportToBands1To8StructuralSections.fork_half_lt_q T leaf sat sf
  have mode := modeEq T leaf sat q a o r fr ord guard
  obtain ⟨h107,h108,h125⟩ := spokeFloor T leaf sat a ch sf r guard
  obtain ⟨h109,h122,h123,h128,h133⟩ := simpleSigns T leaf sat a ch sf bl
  obtain ⟨h110,h111,h112,h113,h114,_⟩ := basicSpokes T leaf sat a
  obtain ⟨h115,h116,h120⟩ := pairedSigns T leaf sat a ch sf bl r guard
  obtain ⟨h117,h118,h119⟩ := fracSigns T leaf sat q a r guard
  have h126 := joint126 T leaf sat a ch sf bl r guard
  have h127 := joint127 T leaf sat a ch sf bl r guard
  obtain ⟨h138,h139,h140⟩ := widths T leaf sat a ch sf
  intro z hz
  rw [layout _ _ _ _ _ fr,mode.1,mode.2] at hz
  simp only [forkValues,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> assumption

/-- These five blocks do not use the contact column. -/
theorem emittedForkRowsWithContact (leaf : Leaf) (sat : Sat) (a : ProbePair T) (b : Fin 8)
    (o : MiddleOrder) (r : MainRole) (fr : fork r=true) (ord : StrictOrder S o)
    (guard : StrictRole S (blindMass T) (centerMass T) r) (contact : R) :
    ∀ z ∈ forkSlice (emitted S (physicalBand b) o r {physicalInputs T a with adj := contact}) r, 0≤z.2 := by
  have e := emittedForkRows T leaf sat a b o r fr ord guard
  rw [layout _ _ _ _ _ fr] at e ⊢
  exact e

open HalfSupportToMasterProfileGlue LexSelectedToCutRemainderAndSelected
open WeaklySafeCarrierAndMomentSelection

/-- The native half-support face supplies saturation and an occupied minimizing pair. -/
theorem halfSupportFace_forkRows (F : HalfSupportFace) (unique : UniqueBottom F)
    (leaf : EndToEndBridgeV2.Leaf4Top F.profile ExtremalPriceCeilingAndBottomLaws.realY0)
    (b : Fin 8) (o : MiddleOrder) (r : MainRole) (fr : fork r=true)
    (ord : StrictOrder (faceState F.hm F.μ F.one F.W F.β F.w) o)
    (guard : StrictRole (faceState F.hm F.μ F.one F.W F.β F.w)
      (blindMass F.equalRowCost) (centerMass F.equalRowCost) r) :
    ∃ a : ProbePair F.equalRowCost, ∀ z ∈ forkSlice
      (emitted (faceState F.hm F.μ F.one F.W F.β F.w) (physicalBand b) o r
        (physicalInputs F.equalRowCost a)) r, 0≤z.2 := by
  obtain ⟨a⟩ := probes_exist F.equalRowCost leaf
  exact ⟨a,emittedForkRows F.equalRowCost leaf
    (HalfSupportToBands1To8StructuralSections.halfSupportFace_bottomSat F unique) a b o r fr ord guard⟩

end Erdos1033.HalfSupportToBands1To8ForkRows107To140
