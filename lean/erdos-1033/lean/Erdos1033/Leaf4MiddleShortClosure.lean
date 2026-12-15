import Erdos1033.MasterProfileToContradiction

/-! Scope and boundary checks for the 3006 middle-score region. The three
score intervals below are the *inputs* to the interval replay, not an
assertion that a replay leaf is an LP refutation. -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace Erdos1033.Leaf4MiddleShortClosure

open Lean.Grind MasterGlue MasterProfileToContradiction
open EndToEndBridgeV3 (realY0)
open UpperCutoffAndLowerStripBridge (MarkedData)
local notation "R" => Real1033
local notation "P" => Profile R

/-- In gap coordinates these are exactly the three closed input ranges
of 3006 v2. Both internal seams are shared. -/
theorem replay_score_domain (x : P) :
    (182/125 ≤ x.β ∧ x.β ≤ 14606/10000) ↔
      let d := (MarkedToLP.state x).d
      (40/1000 ≤ d ∧ d ≤ 44/1000) ∨ (395/10000 ≤ d ∧ d ≤ 400/10000) ∨
        (3940/100000 ≤ d ∧ d ≤ 3950/100000) := by
  dsimp only [MarkedToLP.state]
  grind only

/-- Disjoint mass ranges for the actual `ShortMiddle` predicate. The guard
on the second range is necessary at .027; both guards are necessary at .034. -/
theorem shortMiddle_mass_partition (x : P) :
    ShortMiddle x ↔
      let p := MarkedToLP.state x
      x.w < 27/1000 ∨
      (27/1000 ≤ x.w ∧ x.w < 34/1000 ∧ p.Q < p.α+p.b) ∨
      (34/1000 ≤ x.w ∧ x.w < 495/10000 ∧ p.Q < p.α+p.b ∧ p.β < 3*p.t) := by
  simp only [ShortMiddle]
  grind only

/-- The exact endpoint tests do not require a marked profile. -/
theorem shortMiddle_seams (x : P) :
    let p := MarkedToLP.state x
    (x.β = 182/125 → ¬ 182/125 < x.β) ∧
    (x.β = 14606/10000 → ¬ x.β < 14606/10000) ∧
    (x.w = (3/500)*x.s → (3/500)*x.s ≤ x.w ∧ ¬ x.w < (3/500)*x.s) ∧
    (x.w = 27/1000 → (ShortMiddle x ↔ p.Q < p.α+p.b)) ∧
    (x.w = 34/1000 → (ShortMiddle x ↔ p.Q < p.α+p.b ∧ p.β < 3*p.t)) ∧
    (495/10000 ≤ x.w → ¬ ShortMiddle x) := by
  dsimp only [ShortMiddle]
  repeat' apply And.intro
  all_goals grind only

open AllNineBandsUnifiedStripRefutation in
/-- The actual dispatcher sends the sloping equality to Band 0, the two
internal equalities to the lower neighbor and the final equality to cutoff. -/
theorem master_mass_seams {x : P} (l : Leaf4 x) :
    region x.s ((3/500)*x.s) = .band 0 ∧ region x.s (27/1000) = .band 5 ∧
      region x.s (34/1000) = .band 6 ∧ region x.s (495/10000) = .cutoff := by
  have ⟨sl,su⟩ := l.size
  refine ⟨?_,?_,?_,by rw [region,ite_eq_left (by grind only)]⟩
  all_goals
    rw [region,ite_eq_right (by grind only),ite_eq_right (by grind only)]
    apply congrArg Region.band
    unfold dispatchBand
    repeat' split
    all_goals first | rfl | (exfalso; dsimp only [edge] at *; grind only)

/-- The existing marked bills exclude the half-price face even at middle
scores; the analytic half-price theorem has no top-score lower bound. -/
theorem marked_strict_price {x : P} (d : MarkedData x) (sel : Selected x)
    (c : MasterContext x realY0) (l : Leaf4 x) : 1/2 < x.star.q := by
  have lower : 1/2 ≤ x.star.q := d.graph.vertex.interior.half
  apply Std.not_le.mp
  intro upper
  have eq := Std.le_antisymm upper lower
  have b := NonStripPart2.bandBillsFromMarks d.graph d.marginal d.unit d.rows d.roles
    d.saturated d.near d.bottomIntegral
  have base := UpperCutoffAndLowerStripBridge.markedBase d sel l
  apply NonStrip.refuteLeaf4Half c sel l eq (fun i hi => (d.graph.vertex.price ⟨i,hi⟩).2)
  refine ⟨base.anchor,b.bottom,base.top,?_,b.V₀,b.V⟩
  have e : (NonStrip.upperPoint x).alpha = (MarkedToLP.state x).α :=
    (MarkedToLP.state x).identities.2.2.2.symm
  rw [e]
  exact b.wingTop

private def controlStar (β : R) : Star R where
  V := Bool
  μ := EndToEndBridgeV3.twoAtomMean R
  f i := if i then 0 else 1
  p i := if i then (4-β)/6 else (β-1)/4
  q := 3/5
  oldWindowPrice _ := True

private def control (β w : R) : P where
  β := β
  m := 2/5
  D := 57/100
  s := 1/10
  u := 9/100-w
  q_m := 1/100
  r := 0
  w := w
  star := controlStar β
  degree _ := 57/100
  entry _ _ := 0
  aePair f := ∀ i j, f i j
  measurableCut _ := True
  capacity₀ _ := 0
  capacity₁ _ := 0

private theorem control_selected {β w : R} (lo : 182/125 ≤ β)
    (hi : β ≤ 14606/10000) (wn : 0 ≤ w) (wu : w ≤ 495/10000) :
    Selected (control β w) := by
  constructor
  · refine ⟨trivial,?_,trivial,trivial,trivial,?_,?_,?_⟩
    · intro i _
      change Bool at i
      cases i <;> dsimp [control,controlStar] <;> grind only
    all_goals dsimp [control,controlStar,Profile.c,EndToEndBridgeV3.twoAtomMean]; grind only
  all_goals dsimp [control,Profile.c,Profile.t,Interior,Saturated]
  all_goals grind only

/-- For every score in the closed replay interval and every mass on the
displayed slice (including all mass seams), a selected profile realizes the
scalar guards. It is not marked: its proposed top is larger than `s-w`. -/
theorem middle_controls {β w : R} (lo : 182/125 ≤ β) (hi : β ≤ 14606/10000)
    (wn : 0 ≤ w) (wu : w ≤ 495/10000) :
    ∃ x : P, Selected x ∧ MasterContext x realY0 ∧ Leaf4 x ∧ x.β = β ∧
      x.s = 1/10 ∧ x.w = w ∧ x.star.q = 3/5 ∧
      (ShortMiddle x ↔ w < 495/10000) ∧ ¬ Nonempty (MarkedData x) := by
  let x := control β w
  have sel : Selected x := control_selected lo hi wn wu
  have root := Real1033.decimal_enclosure.1
  have c : MasterContext x realY0 := by
    refine ⟨⟨?_,?_,?_⟩,s2_star_filling sel.starInputs⟩
    · change 263/182 < β; grind only
    · change β < Real1033.rootWitness.y₀; grind only
    · change β ≤ 183/125; grind only
  have leaf : Leaf4 x := by
    constructor <;> dsimp [x,control,Interior,Profile.t] <;> grind only
  refine ⟨x,sel,c,leaf,rfl,rfl,rfl,rfl,?_,?_⟩
  · dsimp [ShortMiddle,x,control,MarkedToLP.state,Profile.t,Leaf4RawBills.State.β,
      Leaf4RawBills.State.t,Leaf4RawBills.State.Q,Leaf4RawBills.State.α,
      Leaf4RawBills.State.D,Leaf4RawBills.State.c]
    grind only
  · rintro ⟨d⟩
    have top := MarkedToLP.topCount d.graph d.marginal
    dsimp [x,control,MarkedToLP.state,Leaf4RawBills.State.α,Leaf4RawBills.State.a,
      Leaf4RawBills.State.D,Leaf4RawBills.State.c,Leaf4RawBills.State.β] at top
    grind only

/-- The literal `ProfileBridges.middleShort` field is not a theorem about
arbitrary profiles, even if its caller additionally supplies `Selected x`.
This says nothing against a refutation using supplied marked data. -/
theorem no_unmarked_middleShort :
    ¬ ∀ x : P, Selected x → MasterContext x realY0 → Leaf4 x →
      182/125 < x.β → x.β < 14606/10000 → (3/500)*x.s ≤ x.w → ShortMiddle x → False := by
  intro close
  obtain ⟨x,sel,c,l,b,s,m,_,short,_⟩ := middle_controls (β:=729/500) (w:=1/50)
    (by grind only) (by grind only) (by grind only) (by grind only)
  exact close x sel c l (by rw [b]; grind only) (by rw [b]; grind only)
    (by rw [s,m]; grind only) (short.mpr (by grind only))

/-! An eight-atom countermodel to the proposed *marked* implication. `H,J,L`
are the representative top, bridge, and bottom. `U,I` are the two wing slots.
The three mark masses sum to `s`, and `μ(i) price(i)` is their summed slot
marginal at each of the eight sites. `MarkedData` tests the top section; it
does not enforce a triangle degree cap for every occupied triple of the kernel. -/

namespace FiniteModel
open Leaf4RawBills MarkedToLP

private inductive Site where
  | H | J | L | U | I | X | Zj | Zh
  deriving DecidableEq
private inductive Tri where
  | mix | wing | other
  deriving DecidableEq

private def β₀ : R := 73/50
private def s₀ : R := 42245/368316
private def b₀ : R := 3479/51942
private def Q₀ : R := 491867/5672066400
private def w₀ : R := 629777/13221600
private def D₀ : R := 20833403/40514760
private def t₀ : R := 20818493/40514760
private def m₀ : R := 152969/354150
private def δ₀ : R := 2816591263/4917195391680
private def q₀ : R := 35/52
private def v₀ : R := 11/39

private def wt : Site → R
  | .H => 34581697/168575400 | .J => 72231237/206036600 | .L => 12922/129855
  | .U => 491867/1854329400 | .I => 27619/389565 | .X => 8187101/56191800
  | .Zj => 288309/4501640 | .Zh => 862513/13504920

private def deg : Site → R
  | .H | .Zj => D₀ | .J | .Zh => t₀ | .L => m₀
  | .U => t₀-δ₀ | .I => m₀+δ₀ | .X => D₀-δ₀

private def pr : Site → R
  | .H | .J | .U | .X => 1-q₀ | .L | .I => q₀ | .Zj | .Zh => 0

private def bot : Site → R
  | .H | .Zj | .Zh => 1 | .J => v₀ | _ => 0

private def hrow : Site → R
  | .J | .L | .U | .Zh => 1 | _ => 0

private def jrow : Site → R
  | .H | .I | .X | .Zj => 1 | .L => v₀ | _ => 0

private def W : Site → Site → R
  | .H, i => hrow i | .J, i => jrow i | .L, i => bot i
  | i, .H => hrow i | i, .J => jrow i | i, .L => bot i
  | .U,.I | .I,.U | .U,.X | .X,.U | .U,.Zj | .Zj,.U | .X,.Zh | .Zh,.X => 1
  | .U,.Zh | .Zh,.U => 135195330785/314044433352
  | .I,.X | .X,.I => 1764557715010222723/10465188690698071616
  | .I,.Zh | .Zh,.I => 7382274080805075385/8257260730920941376
  | .X,.X => 7760990667976690745125/19194838975627023990996
  | .X,.Zj | .Zj,.X => 513195235/1170755443
  | _,_ => 0

private def avg (f : Site → R) : R :=
  wt .H * f .H + wt .J * f .J + wt .L * f .L + wt .U * f .U +
  wt .I * f .I + wt .X * f .X + wt .Zj * f .Zj + wt .Zh * f .Zh

private def νval (f : Tri → R) : R := b₀*f .mix + Q₀*f .wing + w₀*f .other

private theorem wt_pos (i : Site) : 0 < wt i := by cases i <;> dsimp [wt] <;> grind only

private theorem avg_mono {f g : Site → R} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  have z i := OrderedRing.mul_le_mul_of_nonneg_left (h i) (Std.le_of_lt (wt_pos i))
  have := z .H; have := z .J; have := z .L; have := z .U
  have := z .I; have := z .X; have := z .Zj; have := z .Zh
  unfold avg; grind only

private def mean : MasterGlue.Mean Site R where
  val := avg
  integrable _ := True
  typical _ := True
  affine := by
    intro f g z a b k _ _ point
    refine ⟨trivial,?_⟩
    dsimp only [avg]
    rw [point .H trivial,point .J trivial,point .L trivial,point .U trivial,
      point .I trivial,point .X trivial,point .Zj trivial,point .Zh trivial]
    dsimp [wt]; grind only

private def ν : TestIntegral Tri R where
  has f c := νval f = c
  plus := by rintro f g _ _ rfl rfl; unfold νval; grind only
  minus := by rintro f g _ _ rfl rfl; unfold νval; grind only
  times := by rintro c f _ rfl; unfold νval; grind only
  mono := by
    rintro f g _ _ rfl rfl le
    have := OrderedRing.mul_le_mul_of_nonneg_left (le .mix) (show 0 ≤ b₀ by unfold b₀; grind only)
    have := OrderedRing.mul_le_mul_of_nonneg_left (le .wing) (show 0 ≤ Q₀ by unfold Q₀; grind only)
    have := OrderedRing.mul_le_mul_of_nonneg_left (le .other) (show 0 ≤ w₀ by unfold w₀; grind only)
    unfold νval; grind only

private def model : P where
  β := β₀
  m := m₀
  D := D₀
  s := s₀
  u := b₀
  q_m := Q₀
  r := 0
  w := w₀
  star := ⟨Site,mean,pr,bot,q₀,(· = pr)⟩
  degree := deg
  entry := W
  aePair f := ∀ i j, f i j
  measurableCut _ := True
  capacity₀ _ := 0
  capacity₁ _ := 0

private abbrev Ω := Typical model
private def site (i : Site) : Ω := ⟨i,trivial⟩
private def marks : Tri → Mark Ω
  | .mix => ⟨.mixed,site .H,site .J,site .L⟩
  | .wing => ⟨.wing,site .H,site .U,site .I⟩
  | .other => ⟨.ordinary,site .X,site .J,site .I⟩
private def Jset (i : Ω) : Prop := deg i.val = t₀

private abbrev St := MarkedToLP.state model
private abbrev Obs := observed model (site .H) Jset

local macro "tab" : tactic => `(tactic|
  (dsimp [Obs,St,observed,kernel,MarkedToLP.state,State.β,State.D,State.t,State.m,State.c,
    State.Q,State.α,Profile.t,Profile.c,model,site,Jset,mean,avg,νval,marks,Mark.total,
    Mark.Δ,Kind.b,Kind.Q,Kind.n,Kind.w,Kind.φ,W,deg,wt,pr,bot,hrow,jrow,β₀,s₀,b₀,Q₀,w₀,
    D₀,t₀,m₀,δ₀,q₀,v₀] <;> grind only))

private theorem sel : Selected model := by
  constructor
  · refine ⟨rfl,?_,trivial,trivial,trivial,?_,?_,?_⟩
    · intro i _; change Site at i; cases i <;> tab
    all_goals tab
  all_goals dsimp [model,Interior,Profile.t,Profile.c,Saturated,β₀,D₀,m₀,s₀,b₀,Q₀,w₀]
  all_goals grind only

private theorem leaf : Leaf4 model := by
  constructor <;> (try unfold Interior) <;> tab

private theorem ctx : MasterContext model realY0 := by
  refine ⟨⟨?_,?_,?_⟩,s2_star_filling sel.starInputs⟩
  · tab
  · have := Real1033.decimal_enclosure.1
    change (73/50 : R) < Real1033.rootWitness.y₀; grind only
  · tab

private theorem positive : PositiveMean model := fun _ _ _ _ h => avg_mono (fun i => h i trivial)
private abbrev μ := starTests model positive
private def val (f : Ω → R) : R := avg (fun i => f (site i))

private theorem test (f : Ω → R) : μ.has f (val f) :=
  ⟨fun i => f (site i),trivial,rfl,fun _ => rfl⟩

private theorem testEq {f : Ω → R} {z : R} (e : val f = z) : μ.has f z := e ▸ test f

private theorem marginal : PaidMarginal Obs marks μ ν := by
  rintro f z ⟨g,_,hz,hg⟩
  have eq : g = fun i => pr i*f (site i) := funext (fun i => hg (site i))
  rw [eq] at hz
  rw [← hz]
  change νval (fun i => (marks i).total f) = avg (fun i => pr i*f (site i))
  dsimp only [νval,avg,marks,Mark.total,pr,wt,q₀,b₀,Q₀,w₀]
  grind only

private theorem vertex : VertexLaws St Obs := by
  constructor
  · constructor <;> tab
  all_goals rintro ⟨i,_⟩; change Site at i; cases i <;> tab

private theorem mark_ok (i : Tri) : MarkLaws St Obs (marks i) := by
  cases i <;> constructor
  all_goals first | (dsimp only [PairCap]; tab) | tab

private noncomputable def pay := val (fun i => Obs.price i * (Obs.v St i * Obs.r St i))
private def spread : R := Q₀*((t₀-δ₀)-(m₀+δ₀))

private theorem graph : GraphonTests St Obs marks μ ν 0 0 spread 0 pay := by
  apply selectedGraphonTests sel leaf vertex mark_ok marginal
  · apply testEq; unfold val; tab
  · apply testEq; unfold val; tab
  · apply testEq; unfold val; tab
  · apply testEq; unfold val; tab
  · exact test _
  all_goals change νval _ = _
  all_goals first | (unfold spread; tab) | tab

private def isL : Site → Bool | .L => true | _ => false
private theorem bottom_site (i : Site) : bottom model (site i) = isL i := by
  classical
  cases i <;> unfold bottom <;> dsimp only [isL]
  all_goals first | (apply _root_.decide_eq_true; tab) | (apply _root_.decide_eq_false; tab)

private theorem full {Y : Type} {τ : TestIntegral Y R} : NullComplement τ (fun _ => True) := by
  intro f z t
  have e : masked (fun _ : Y => True) f = f := by funext i; simp [masked]
  rw [e]; exact t

private theorem probes : ApproachingProbes St Obs marks μ ν (kernel model) (bottom model) 1 v₀ := by
  intro η ηp
  refine ⟨site .H,site .J,1,v₀,pay,0,0,spread,0,graph,?_,?_,?_,?_,?_,?_,?_,?_,
    fun _ => True,full,?_,?_⟩
  · tab
  · tab
  · tab
  · tab
  · grind only
  · apply testEq; simp only [val,avg,onBottom,bottom_site,isL,↓reduceIte]; tab
  · apply testEq; simp only [val,avg,onBottom,bottom_site,isL,↓reduceIte]; tab
  · apply testEq; unfold val; tab
  · rintro ⟨i,hi⟩ _
    change bottom model (site i) = false → _
    rw [bottom_site i]; cases i <;> simp only [isL] <;> tab
  · refine ⟨fun _ => True,full,?_⟩
    intro i _
    have order : high St = true := by
      simp only [high,decide_eq_true_eq]; tab
    simp only [order,↓reduceIte]
    cases i <;> simp only [marks,Mark.total,offGap,bottom_site,isL,↓reduceIte] <;> tab

private def data : MarkedData model where
  I := Tri
  h := site .H
  J := Jset
  positive := positive
  marks := marks
  ν := ν
  n := 0
  φ := 0
  PQ := spread
  Pn := 0
  paid := pay
  ah := 1
  aj := v₀
  graph := graph
  marginal := marginal
  unit := by
    rintro ⟨i,_⟩ ⟨j,_⟩; change Site at i j; cases i <;> cases j <;> tab
  rows := by
    rintro ⟨i,_⟩; apply testEq; unfold val; change Site at i; cases i <;> tab
  roles := by
    intro i
    cases i <;> simp only [marks,bottom_site,isL] <;> decide
  saturated := by
    rintro ⟨i,t⟩
    change bottom model (site i) = true → _
    rw [bottom_site i]; cases i <;> simp only [isL] <;> tab
  near := probes
  bottomIntegral := ⟨_,test _⟩

/-- This symmetric eight-atom profile satisfies every imported `MarkedData`
field, strictly inside the third short-mass range. An unrestricted paid row
has a positive shortfall, and a distinct occupied triple exceeds the cap. -/
theorem marked_middleShort_counterexample :
    ∃ x : P, Selected x ∧ MasterContext x realY0 ∧ Leaf4 x ∧ Nonempty (MarkedData x) ∧
      x.β = 73/50 ∧ x.s = 42245/368316 ∧ x.w = 629777/13221600 ∧
      182/125 < x.β ∧ x.β < 14606/10000 ∧ (3/500)*x.s ≤ x.w ∧
      34/1000 < x.w ∧ x.w < 495/10000 ∧ 1/2 < x.star.q ∧ ShortMiddle x ∧
      (∀ i j, x.entry i j = x.entry j i) ∧
      (∃ i, x.star.μ.val (fun j => x.entry i j * x.star.p j) + 90076048577/4917195391680 =
        x.degree i-x.c) ∧
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ 0 < x.entry i j ∧ 0 < x.entry j k ∧
        0 < x.entry k i ∧ x.β < x.degree i+x.degree j+x.degree k := by
  refine ⟨model,sel,ctx,leaf,⟨data⟩,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · tab
  · tab
  · tab
  · tab
  · tab
  · tab
  · unfold ShortMiddle; tab
  · intro i j; change Site at i j; cases i <;> cases j <;> rfl
  · exact ⟨Site.U,by tab⟩
  · refine ⟨Site.U,Site.X,Site.Zh,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro e; cases e) | tab

end FiniteModel

/-- In particular, adding the precise imported marked-data input does not
repair the requested implication. No sound numerical tree can prove it. -/
theorem no_marked_middleShort :
    ¬ ∀ x : P, MarkedData x → Selected x → MasterContext x realY0 → Leaf4 x →
      182/125 < x.β → x.β < 14606/10000 → (3/500)*x.s ≤ x.w → ShortMiddle x → False := by
  rintro close
  obtain ⟨x,sel,c,l,⟨d⟩,_,_,_,lo,hi,wl,_,_,_,short,_⟩ :=
    FiniteModel.marked_middleShort_counterexample
  exact close x d sel c l lo hi wl short

/-- Project the actual field, rather than a replacement definition. The
separate `marked` field's guarded geometry obligation is also met here. -/
theorem actual_bridge_obstruction :
    ∃ x : P, Selected x ∧ (∃ d : MarkedData x,
      182/125 ≤ x.β → 495/10000 ≤ x.w → UpperCutoffAndLowerStripBridge.Geometry d) ∧
      ¬ ProfileBridges x := by
  obtain ⟨x,sel,c,l,⟨d⟩,_,_,_,lo,hi,wl,_,wu,_,short,_⟩ :=
    FiniteModel.marked_middleShort_counterexample
  exact ⟨x,sel,⟨d,fun _ large => ((Std.not_le.mpr wu) large).elim⟩,
    fun a => a.middleShort c l lo hi wl short⟩


end Erdos1033.Leaf4MiddleShortClosure
