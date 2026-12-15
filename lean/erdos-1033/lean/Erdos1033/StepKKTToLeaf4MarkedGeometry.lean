import Erdos1033.StepKKTToMasterSelectedBridge
import Erdos1033.SupportIndexedMarkLawsAndMoments
import Erdos1033.SimplexMassMaximizerRowCost
import Erdos1033.Leaf4MiddleShortClosure

/-! The finite section and the fresh cut are different selections. All ordinary
and paid tests below use the original vertex measure and the same mark table.
The last results distinguish this construction from the false statement about
arbitrary master profiles. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Erdos1033.StepKKTToLeaf4MarkedGeometry

open Lean.Grind Classical MasterGlue Leaf4RawBills MarkedToLP
open FiniteGraphToStarLaws ExtremalKKT StepGraphonMaximizationToKKT
open UnconditionalAdmissibleKKT StepKKTToMasterSelectedBridge
open SupportIndexedMarkLawsAndMoments
open UpperCutoffAndLowerStripBridge (MarkedData Geometry PriceTests AnchorInput FreshCutInput)
open EndToEndBridgeV2 (profileToUpperPoint)
open EndToEndBridgeV3 (realY0)

local notation "R" => Real1033
variable {N : Nat} {μ : Fin N → R} {W : Kernel N R} {β : R} {A : Mask N}
  {w : List (R × Triple N)}

private theorem orderSlots (f : Fin N → R) (k : Kind) (t : Triple N) :
    ∃ z : Mark (Fin N), z.kind = k ∧ IsSlotPerm t z ∧ f z.l ≤ f z.j ∧ f z.j ≤ f z.i := by
  obtain ⟨a,b,c⟩ := t
  by_cases ba : f b ≤ f a
  · by_cases cb : f c ≤ f b
    · exact ⟨⟨k,a,b,c⟩,rfl,.inl ⟨rfl,rfl,rfl⟩,cb,ba⟩
    by_cases ca : f c ≤ f a
    · exact ⟨⟨k,a,c,b⟩,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩),by grind only,ca⟩
    exact ⟨⟨k,c,a,b⟩,rfl,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))),ba,by grind only⟩
  · by_cases ca : f c ≤ f a
    · exact ⟨⟨k,b,a,c⟩,rfl,.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)),ca,by grind only⟩
    by_cases cb : f c ≤ f b
    · exact ⟨⟨k,b,c,a⟩,rfl,.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))),by grind only,cb⟩
    exact ⟨⟨k,c,b,a⟩,rfl,.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩)))),by grind only,
      by grind only⟩

private theorem permAny {t : Triple N} {z : Mark (Fin N)} (perm : IsSlotPerm t z)
    (p : Fin N → Prop) :
    (p t.1 ∨ p t.2.1 ∨ p t.2.2) ↔ (p z.i ∨ p z.j ∨ p z.l) := by
  unfold IsSlotPerm at perm
  grind only

variable (hn : 0 < N) (one : fsum μ = 1)
local notation "X" => faceBotProfile hn μ one W β w
local notation "S" => MarkedToLP.state X
local notation "Dg" => degree μ W
local notation "Pr" => price μ w
local notation "B" => botAnchor hn μ W

private def tag (hn : 0 < N) (μ : Fin N → R) (W : Kernel N R) (t : Triple N) : Kind :=
  if hasTop hn μ W t then (if hasBot hn μ W t then .mixed else .wing) else .ordinary

private abbrev ranked (hn : 0 < N) (μ : Fin N → R) (W : Kernel N R) (t : Triple N) :=
  (orderSlots (degree μ W) (tag hn μ W t) t).choose

private abbrev cell (i : Fin N) : Typical X := ⟨i,trivial⟩

/-- Incidence, not a price tie, determines which marks count towards the
profile's mixed and neither masses. Degree ties may be sorted either way. -/
def marks (t : PosSupp w) : Mark (Typical X) :=
  let z := ranked hn μ W t.val
  ⟨z.kind,⟨z.i,trivial⟩,⟨z.j,trivial⟩,⟨z.l,trivial⟩⟩

private abbrev middleSet (i : Typical X) : Prop :=
  (X).degree i.val = (X).t ∧ ∃ a : Fin N, Dg a = (X).D ∧ 0 < W a i.val
private abbrev obs (a : Fin N) := observed X (cell hn one a) (middleSet hn one)
local notation "M" => marks hn one (W := W) (β := β) (w := w)
local notation "O" => obs hn one (W := W) (β := β) (w := w)
local notation "ν" => posSuppTestIntegral w

private theorem starEval (pm : PositiveMean X) (f : Typical X → R) :
    (starTests X pm).has f (mean μ (fun i => f ⟨i,trivial⟩)) :=
  ⟨fun i => f ⟨i,trivial⟩,trivial,rfl,fun _ => rfl⟩

private theorem evalEq (pm : PositiveMean X) {f : Typical X → R} {z : R}
    (e : mean μ (fun i => f ⟨i,trivial⟩) = z) : (starTests X pm).has f z :=
  e ▸ starEval hn one pm f

/-- Every actual marking of this profile has density exactly one half,
independently of prices, the choice of marks, or the branch guards. -/
theorem marked_requires_half (d : MarkedData X) : density μ W = 1/2 := by
  obtain ⟨f,_,v,eq⟩ := d.graph.degree
  have e : f = degree μ W := funext (fun i => eq ⟨i,trivial⟩)
  rw [e] at v
  exact v

/-- The selected star's filling and deficit identity pin its bottom row cost.
Consequently one cannot silently keep an above-half joint optimizer here. -/
theorem context_bottom_cost (hp : ∀ i, 0 < μ i) (ctx : MasterContext X realY0) :
    rowCost μ W Pr B = (X).c := by
  let V := KKTToSection.vertexMoment μ hp
  have pt (i : Fin N) : W B i * (1-Pr i) =
      posPart (1-Pr B-Pr i) + Pr B * W B i := by
    have fill := ctx.star.filling i trivial
    change (Pr i < 1-Pr B → W B i=1) ∧ (1-Pr B < Pr i → W B i=0) at fill
    unfold posPart
    by_cases low : Pr i < 1-Pr B
    · rw [fill.1 low,ite_eq_left (by grind only)]; grind only
    by_cases high : 1-Pr B < Pr i
    · rw [fill.2 high,ite_eq_right (by grind only)]; grind only
    have eq : Pr i = 1-Pr B := by grind only
    rw [eq,ite_eq_left (by grind only)]; grind only
  have g : (X).c - Pr B * Dg B = V.val (fun i => posPart (1-Pr B-Pr i)) := ctx.star.gamma
  change V.val (fun i => W B i*(1-Pr i)) = (X).c
  rw [funext pt,V.add,V.scale]
  change V.val (fun i => posPart (1-Pr B-Pr i)) + Pr B * Dg B = (X).c
  grind only

variable {one}

private theorem bottomImpliesTop (face : FaceKKT μ one W β A w)
    (r0 : massR hn μ W w=0) (t : PosSupp w) (hb : hasBot hn μ W t.val) :
    hasTop hn μ W t.val := by
  apply Classical.byContradiction; intro nt
  let f (a b c : Fin N) : R := weightAt w (a,b,c) *
    (if ¬hasTop hn μ W (a,b,c) ∧ hasBot hn μ W (a,b,c) then 1 else 0)
  have nn (a b c) : 0 ≤ f a b c := by
    dsimp only [f]; split
    · simpa only [Semiring.mul_one] using (face.table (a,b,c)).1
    · simp only [Semiring.mul_zero]; exact Std.le_refl _
  have atom : 0 < f t.val.1 t.val.2.1 t.val.2.2 := by
    dsimp only [f]; rw [ite_eq_left ⟨nt,hb⟩,Semiring.mul_one]; exact t.property
  have pos : 0 < fsum (fun a => fsum (fun b => fsum (f a b))) :=
    (fsum_pos_iff fun a => fsum_nonneg (fun b => fsum_nonneg (nn a b))).mpr
      ⟨_,(fsum_pos_iff fun b => fsum_nonneg (nn _ b)).mpr ⟨_,(fsum_pos_iff (nn _ _)).mpr ⟨_,atom⟩⟩⟩
  change 0 < massR hn μ W w at pos
  rw [r0] at pos; exact Std.lt_irrefl pos

private theorem rankFacts (t : Triple N) :
    let z := ranked hn μ W t
    (hasTop hn μ W t ↔ Dg z.i = maxDeg hn μ W) ∧
    (hasBot hn μ W t ↔ Dg z.l = minDeg hn μ W) := by
  let z := ranked hn μ W t
  have s := (orderSlots Dg (tag hn μ W t) t).choose_spec
  have ord : Dg z.l ≤ Dg z.j ∧ Dg z.j ≤ Dg z.i := s.2.2
  have mx := le_argMax hn Dg z.i
  have mn := argMin_le hn Dg z.l
  change Dg z.i ≤ maxDeg hn μ W at mx
  change minDeg hn μ W ≤ Dg z.l at mn
  have tm : hasTop hn μ W t ↔ (Dg z.i=maxDeg hn μ W ∨ Dg z.j=maxDeg hn μ W ∨
      Dg z.l=maxDeg hn μ W) := permAny s.2.1 (fun i => Dg i=maxDeg hn μ W)
  have bm : hasBot hn μ W t ↔ (Dg z.i=minDeg hn μ W ∨ Dg z.j=minDeg hn μ W ∨
      Dg z.l=minDeg hn μ W) := permAny s.2.1 (fun i => Dg i=minDeg hn μ W)
  exact ⟨tm.trans (by grind only),bm.trans (by grind only)⟩

private theorem finiteRoles (face : FaceKKT μ one W β A w) (l : Leaf4 X) :
    bottomRoles M (bottom X) := by
  intro t
  let z := ranked hn μ W t.val
  have spec := (orderSlots Dg (tag hn μ W t.val) t.val).choose_spec
  have ord : Dg z.l ≤ Dg z.j ∧ Dg z.j ≤ Dg z.i := spec.2.2
  have dt : Dg z.i + Dg z.j + Dg z.l = β :=
    (spec.2.1.total_eq Dg).trans (posSupp_tight face t).2
  have mn := argMin_le hn Dg z.l
  have mx := le_argMax hn Dg z.i
  change minDeg hn μ W ≤ Dg z.l at mn
  change Dg z.i ≤ maxDeg hn μ W at mx
  have inter : minDeg hn μ W < β-minDeg hn μ W-maxDeg hn μ W := l.interior.1
  have ni : Dg z.i ≠ minDeg hn μ W := by grind only
  have nj : Dg z.j ≠ minDeg hn μ W := by grind only
  have rk := rankFacts hn (μ := μ) (W := W) t.val
  have inc := bottomImpliesTop hn face l.bottomOnly t
  change decide (Dg z.i = minDeg hn μ W) = false ∧ decide (Dg z.j = minDeg hn μ W) = false ∧
    (decide (Dg z.l = minDeg hn μ W) = true ↔ z.kind=.mixed)
  refine ⟨decide_eq_false ni,decide_eq_false nj,?_⟩
  rw [decide_eq_true_eq,show z.kind=tag hn μ W t.val from spec.1,← rk.2]
  by_cases a : hasTop hn μ W t.val <;> by_cases b : hasBot hn μ W t.val
  all_goals simp only [tag,a,b,ite_true,ite_false] <;> grind only

private theorem finiteMasses (face : FaceKKT μ one W β A w) (l : Leaf4 X) :
    (ν).has (fun t => (M t).kind.b) (X).u ∧ (ν).has (fun t => (M t).kind.w) (X).w := by
  let b := fun t : Triple N => if hasTop hn μ W t ∧ hasBot hn μ W t then (1:R) else 0
  let e := fun t : Triple N => if ¬hasTop hn μ W t ∧ ¬hasBot hn μ W t then (1:R) else 0
  have eqs (t : PosSupp w) : (M t).kind.b = b t.val ∧ (M t).kind.w = e t.val := by
    have k : (M t).kind = tag hn μ W t.val := (orderSlots Dg _ t.val).choose_spec.1
    have h := bottomImpliesTop hn face l.bottomOnly t
    rw [k]
    by_cases a : hasTop hn μ W t.val <;> by_cases d : hasBot hn μ W t.val
    all_goals simp [tag,b,e,a,d,Kind.b,Kind.w] <;> grind only
  have hb : posSuppIntegral w (fun t => (M t).kind.b) = massU hn μ W w :=
    (congrArg (posSuppIntegral w) (funext fun t => (eqs t).1)).trans
      (posSuppIntegral_lift (fun t => (face.table t).1) b).1
  have hw : posSuppIntegral w (fun t => (M t).kind.w) = massW hn μ W w :=
    (congrArg (posSuppIntegral w) (funext fun t => (eqs t).2)).trans
      (posSuppIntegral_lift (fun t => (face.table t).1) e).1
  first
  | exact ⟨hb,hw⟩
  | simpa only [posSuppTestIntegral,Moment.asTests,posSuppMoment,faceBotProfile] using And.intro hb hw

private theorem finiteMarginal (hp : ∀ i, 0<μ i) (face : FaceKKT μ one W β A w)
    (a : Fin N) (pm : PositiveMean X) : PaidMarginal (O a) M (starTests X pm) ν :=
  faceKKT_paidMarginal_anchorStar hp face (a := B) rfl pm _ _ M
    (fun t => (orderSlots Dg _ t.val).choose_spec.2.1)

private theorem finitePairs (sym : Symmetric W) (face : FaceKKT μ one W β A w)
    (a : Fin N) : PairPrices (O a) M := by
  intro t
  have occ := (orderSlots Dg (tag hn μ W t.val) t.val).choose_spec.2.1.occupied_edges sym
    (posSupp_tight face t).1
  exact ⟨face.signs.occupied _ _ occ.1,face.signs.occupied _ _ occ.2.1,face.signs.occupied _ _ occ.2.2⟩

private theorem finiteLaws (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (sel : Selected X) (l : Leaf4 X)
    (sat : ∀ i, Dg i = (X).m → Pr i = (X).star.q) {a : Fin N} (da : Dg a=(X).D) (t : PosSupp w) :
    MarkLaws S (O a) (M t) := by
  let z := ranked hn μ W t.val
  have s := (orderSlots Dg (tag hn μ W t.val) t.val).choose_spec
  have ord : Dg z.l ≤ Dg z.j ∧ Dg z.j ≤ Dg z.i := s.2.2
  obtain ⟨sb,sd,st,sm,_,_,_⟩ := selectedCoordinates sel l
  have dt : Dg z.i + Dg z.j + Dg z.l = β := (s.2.1.total_eq Dg).trans (posSupp_tight face t).2
  have occ := s.2.1.occupied_edges feas.1 (posSupp_tight face t).1
  have pc {u v : Fin N} (hit : 0<W u v) : PairCap S (O a) (cell hn one u) (cell hn one v) := by
    intro over
    rw [sb,sd] at over
    exact pairCap_at_any_maxDeg hn feas da u v hit over
  refine ⟨dt.trans sb.symm,⟨pc occ.1,pc occ.2.1,pc occ.2.2⟩,?_⟩
  have rk := rankFacts hn (μ := μ) (W := W) t.val
  have mx : Dg z.i ≤ (X).D := le_argMax hn Dg z.i
  have mn : (X).m ≤ Dg z.l := argMin_le hn Dg z.l
  have id : (X).D + (X).t + (X).m = β := by dsimp only [Profile.t, faceBotProfile]; grind only
  have kg : (M t).kind = tag hn μ W t.val := s.1
  by_cases a' : hasTop hn μ W t.val
  · have top : Dg z.i = (X).D := rk.1.mp a'
    by_cases b : hasBot hn μ W t.val
    · have bot : Dg z.l = (X).m := rk.2.mp b
      rw [kg,tag,ite_eq_left a',ite_eq_left b]
      exact ⟨top.trans sd.symm,⟨show Dg z.j = (X).t by grind only,z.i,top,occ.1⟩,sat _ bot⟩
    · rw [kg,tag,ite_eq_left a',ite_eq_right b,sm,st]
      change Dg z.j + Dg z.l = (X).m+(X).t ∧ Dg z.l ≤ Dg z.j ∧ Dg z.j ≤ (X).t
      grind only
  · have nt : Dg z.i ≠ (X).D := fun e => a' (rk.1.mpr e)
    rw [kg,tag,ite_eq_right a',sd]
    change Dg z.i < (X).D ∧ Dg z.j < (X).D ∧ Dg z.l < (X).D
    grind only

variable (one)

/-- The two probe entries are paid bottom averages, not free scalars. -/
def spoke (a : Fin N) : R :=
  mean μ (fun i => onBottom (bottom X) (fun v => Pr v.val * W a v.val) ⟨i,trivial⟩) / (X).u

local notation "sp" => spoke hn one (W := W) (β := β) (w := w)

/-- Only the original pointwise slot payment at a single occupied top/middle
pair is requested. Its rows, averages, disjointness and all tolerances are proved below. -/
def HasProbeFloor : Prop :=
  ∃ a j : Fin N, Dg a=(X).D ∧ Dg j=(X).t ∧ 0<W a j ∧
    SpokeSlotFloor S (O a) M ν (bottom X) (kernel X (cell hn one j))
      (sp a) (sp j) 0

/-- At the least admissible anchor bounds, only the genuine fresh cut is
external. No old-window price test, anchor masses or cutoff law is an input. -/
def FreshSelection (x : Profile R) : Prop :=
  let u := profileToUpperPoint x
  182/125 ≤ x.β → 495/10000 ≤ x.w → u.beta < 3*u.t → u.Q < u.alpha →
    2*u.A*u.K < u.T*u.alpha → ∀ z, Leaf4UpperCutoff.Miss u z →
      (∀ v, Leaf4UpperCutoff.Miss u v → v ≤ z) →
      u.Zt+3*u.K+u.V/u.M < (u.T/u.A)*(u.s+u.b-z) →
      u.Zt+3*u.K+2*u.V/u.M-u.A*u.M < (u.T/u.A)*(u.s+u.b-z) → FreshCutInput u

private theorem full {Y : Type} {τ : TestIntegral Y R} : NullComplement τ (fun _ => True) := by
  intro f v h
  have e : masked (fun _ : Y => True) f = f := by funext i; simp [masked]
  rw [e]; exact h

private theorem smallRow {Y : Type} {p : State R} {o : Observables Y R} {z : Mark Y}
    (vl : VertexLaws p o) (ml : MarkLaws p o z)
    (ord : z.kind = .ordinary) : z.total o.top ≤ 1 := by
  have bounds := ml.support
  rw [ord] at bounds
  have ht := ml.tight
  dsimp only [Mark.total] at ht
  obtain ⟨ij,il,jl⟩ := ml.cap
  obtain ⟨di,dj,dl⟩ := bounds
  have zero {i j : Y} (e : o.top i * o.top j=0) : o.top i=0 ∨ o.top j=0 := by
    by_cases i0 : o.top i=0
    · exact .inl i0
    apply Or.inr
    have ii : 0 < o.top i := by have := (vl.top i).1; grind only
    apply Std.le_antisymm _ (vl.top j).1
    apply Std.not_lt.mp; intro jj
    have := OrderedRing.mul_pos ii jj; grind only
  have u := zero (ij (by grind only)); have v := zero (il (by grind only))
  have s := zero (jl (by grind only))
  have := (vl.top z.i).2; have := (vl.top z.j).2; have := (vl.top z.l).2
  dsimp only [Mark.total]; grind only

variable {one}

private theorem finiteCheap (face : FaceKKT μ one W β A w)
    (pm : PositiveMean X) (root : Fin N) (q : (S).Q < (S).α)
    (all : ∀ a : Fin N, Dg a = (S).D → ∃ n φ pq pn pay : R,
      GraphonTests S (O a) M (starTests X pm) ν n φ pq pn pay)
    (marg : ∀ a : Fin N, PaidMarginal (O a) M (starTests X pm) ν)
    (base : ∀ t, MarkLaws S (O root) (M t)) : TopCheap S (O root) M true := by
  intro t active
  let a := (M t).i.val
  have da : Dg a = (S).D := by
    have supp := (base t).support
    rcases active with e | ⟨_,e⟩ <;> rw [e] at supp
    · exact supp.1
    · have h := (base t).tight; have id := (S).identities.1
      dsimp only [Mark.total] at h; have s := supp.1
      change (O root).deg (M t).i = (S).D; grind only
  obtain ⟨n,φ,pq,pn,pay,g⟩ := all a da
  apply Std.not_lt.mp; intro expensive
  change (S).A < Pr a at expensive
  have cap (u : PosSupp w) :
      (M u).total (O a).top ≤ (M u).kind.b + 2*(M u).kind.Q + (M u).kind.w := by
    let z := M u
    have ml := g.marks u
    have kinds : z.kind=.mixed ∨ z.kind=.wing ∨ z.kind=.ordinary := by
      have e : z.kind = tag hn μ W u.val := (orderSlots Dg _ u.val).choose_spec.1
      rw [e]; unfold tag
      split
      · split
        · exact .inl rfl
        · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    change z.total (O a).top ≤ z.kind.b+2*z.kind.Q+z.kind.w
    change MarkLaws S (O a) z at ml
    rcases kinds with k | k | k
    · have su := ml.support; rw [k] at su
      have noI := g.vertex.highMiss z.i (by rw [su.1]; exact g.vertex.interior.tD)
      have noL : W a z.l.val = 0 := by
        apply Std.le_antisymm _ (g.vertex.top z.l).1
        apply Std.not_lt.mp; intro hit
        have le := face.signs.occupied _ _ hit
        have eq : Pr z.l.val = (S).q := su.2.2
        dsimp only [State.A] at expensive; grind only
      have noL' : (O a).top z.l=0 := noL
      have := (g.vertex.top z.j).2
      dsimp only [Mark.total]; rw [k,noI,noL']; dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
    · have su := ml.support; rw [k] at su
      have h := ml.tight; dsimp only [Mark.total] at h
      have id := (S).identities.1; have e := su.1
      have noI := g.vertex.highMiss z.i (show (S).t < (O a).deg z.i by
        have := g.vertex.interior.tD; grind only)
      have := (g.vertex.top z.j).2; have := (g.vertex.top z.l).2
      dsimp only [Mark.total]; rw [k,noI]; dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
    · have b := smallRow g.vertex ml k
      rw [k]; dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
  have cost := (ν).mono (marg a _ _ g.paidTop)
    ((ν).plus ((ν).plus g.mixed ((ν).times 2 g.wing)) g.neither) cap
  dsimp only [State.α,State.Q] at q cost
  grind only

/-- In the canonical representation, the master's bottom row and the mass
stationarity equation agree only at density one half. -/
theorem context_forces_half (hp : ∀ i, 0<μ i) (ctx : MasterContext X realY0)
    (row : rowCost μ W Pr B = density μ W - β*totalMarkedMass w) : density μ W = 1/2 :=
  (SimplexMassMaximizerRowCost.common_cost_half_iff B row).mp (context_bottom_cost hn one hp ctx)

/-- On the strictly above-half output of finite maximization even the
canonical master context is impossible; the marks alone also fail. -/
theorem above_half_incompatible (hp : ∀ i, 0<μ i) (above : 1/2 < density μ W)
    (row : rowCost μ W Pr B = density μ W - β*totalMarkedMass w) :
    ¬ MasterContext X realY0 ∧ ¬ Nonempty (MarkedData X) := by
  have n : density μ W ≠ 1/2 := (Std.ne_of_lt above).symm
  exact ⟨fun ctx => n (context_forces_half hn hp ctx row),fun ⟨d⟩ => n (marked_requires_half hn one d)⟩

private theorem finiteGraphs (hp : ∀ i, 0<μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (sel : Selected X) (l : Leaf4 X) (pm : PositiveMean X)
    (half : density μ W = 1/2) (hi : β ≤ 183/125) (qh : 1/2 ≤ Pr B)
    (ceil : ∀ i, Pr i ≤ Pr B) (sat : ∀ i, Dg i = (X).m → Pr i = Pr B)
    (rows : ∀ i, rowCost μ W Pr i = (X).c) (a : Fin N) (da : Dg a=(X).D) :
    ∃ n φ pq pn pay : R, GraphonTests S (O a) M (starTests X pm) ν n φ pq pn pay := by
  have root := faceKKT_to_vertexLaws hn hp one feas face l.size.1 (Std.le_of_eq half.symm)
    hi qh ceil l.interior.2
  have ⟨_,_,st,_,_,_,_⟩ := selectedCoordinates sel l
  have opp : 1 ≤ (X).D+(X).t := by
    have h := sel.opposite l.interior l.topOnly l.bottomOnly; grind only
  have vl : VertexLaws S (O a) :=
    ⟨root.interior,root.degree,root.price,fun i => feas.2.1 a i.val,root.bottom,
      fun i h => highMiss_at_any_maxDeg hn hp one feas da opp i.val (by
        change (X).t < Dg i.val; rw [← st]; exact h),
      fun _ h hit => ⟨h.trans st,a,da,hit⟩⟩
  have weights := finiteMasses hn face l
  have ph : mean μ (fun i => Pr i * W a i) = (X).D-(X).c := by
    rw [KKTToSection.paidRow_eq_deg_sub_rowCost,rows a,da]
  let pf := fun i => (O a).price i * ((O a).v S i * (O a).r S i)
  refine ⟨posSuppIntegral w (fun t => (M t).kind.n),posSuppIntegral w (fun t => (M t).kind.φ),
    posSuppIntegral w (fun t => (M t).kind.Q*(M t).Δ (O a).deg),
    posSuppIntegral w (fun t => (M t).kind.n*(M t).Δ (O a).deg),
    mean μ (fun i => pf ⟨i,trivial⟩),?_⟩
  exact selectedGraphonTests sel l vl (finiteLaws hn feas face sel l sat da)
    (finiteMarginal hn hp face a pm) (evalEq hn one pm (f := (O a).deg) half)
    (evalEq hn one pm (f := fun i => (O a).price i*(O a).deg i) face.paid)
    (evalEq hn one pm (f := (O a).top) da)
    (evalEq hn one pm (f := fun i => (O a).price i*(O a).top i) ph) (starEval hn one pm pf)
    weights.1 weights.2 rfl rfl rfl rfl

private theorem finiteNear (hp : ∀ i, 0<μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (sel : Selected X) (l : Leaf4 X) (pm : PositiveMean X)
    (rows : ∀ i, rowCost μ W Pr i=(X).c) (a j : Fin N)
    (da : Dg a=(X).D) (dj : Dg j=(X).t) (hit : 0<W a j)
    {n φ pq pn pay : R} (g : GraphonTests S (O a) M (starTests X pm) ν n φ pq pn pay)
    (floor : SpokeSlotFloor S (O a) M ν (bottom X) (kernel X (cell hn one j))
      (sp a) (sp j) 0) :
    ApproachingProbes S (O a) M (starTests X pm) ν (kernel X) (bottom X)
      (sp a) (sp j) := by
  obtain ⟨_,sd,st,_,sc,_,bp⟩ := selectedCoordinates sel l
  let f (r : Fin N) := onBottom (bottom X) (fun v => Pr v.val * W r v.val)
  let avg (r : Fin N) := mean μ (fun i => f r ⟨i,trivial⟩)
  have test (r : Fin N) : (starTests X pm).has (f r) (avg r) := starEval hn one pm _
  have bottomPaid := bottomPaidFromMarks (p := S) (finiteMarginal hn hp face a pm) _
    (finiteRoles hn face l) g.mixed ⟨_,starEval hn one pm _⟩
  have prod (r : Fin N) : (S).b * spoke hn one (W := W) (β := β) (w := w) r = avg r := by
    change (X).u*(avg r/(X).u)=avg r
    rw [CommSemiring.mul_comm,Field.div_mul_cancel (show (X).u≠0 by exact (Std.ne_of_lt bp).symm)]
  have bounds (r : Fin N) : 0 ≤ spoke hn one (W := W) (β := β) (w := w) r ∧
      spoke hn one (W := W) (β := β) (w := w) r ≤ 1 := by
    have non : 0 ≤ avg r := (KKTToSection.vertexMoment μ hp).nonneg (fun i => by
      unfold f onBottom; split
      · exact OrderedRing.mul_nonneg (face.prices i).1 (feas.2.1 r i).1
      · exact Std.le_refl _)
    have ub := (starTests X pm).mono (test r) bottomPaid (fun i => by
      have h := OrderedRing.mul_le_mul_of_nonneg_left (feas.2.1 r i.val).2 (face.prices i.val).1
      change f r i ≤ onBottom (bottom X) (fun v => Pr v.val) i
      cases e : bottom X i <;> simp only [f,onBottom,e,Bool.false_eq_true,ite_true,ite_false]
      all_goals first | exact Std.le_refl _ | exact (by simpa only [Semiring.mul_one] using h))
    have e := prod r
    constructor <;> apply Std.not_lt.mp <;> intro bad
    · have h := OrderedRing.mul_lt_mul_of_pos_left bad bp; rw [e,Semiring.mul_zero] at h
      exact (Std.not_lt_of_ge non) h
    · have h := OrderedRing.mul_lt_mul_of_pos_left bad bp; rw [e,Semiring.mul_one] at h
      exact (Std.not_lt_of_ge ub) h
  intro η ηp
  refine ⟨cell hn one a,cell hn one j,sp a,sp j,pay,n,φ,pq,pn,g,hit,da.trans sd.symm,dj.trans st.symm,
    ⟨(bounds a).1,(bounds a).2,(bounds j).1,(bounds j).2⟩,
    ⟨by grind only,by grind only,by grind only,by grind only⟩,
    (by rw [prod a]; exact test a),(by rw [prod j]; exact test j),evalEq hn one pm ?_,
    fun _ => True,full,?_,?_⟩
  · change mean μ (fun i => Pr i * W j i) = (S).t-(S).c
    rw [KKTToSection.paidRow_eq_deg_sub_rowCost,rows j,dj,st,sc]
  · intro i _ off
    have ne : Dg i.val ≠ (X).m := of_decide_eq_false off
    have mn : (X).m ≤ Dg i.val := argMin_le hn Dg i.val
    apply (KKTToSection.unconditional_exterior_disjoint μ W β feas.1 feas.2.1 feas.2.2 hit ?_).2
    rw [da,dj]; dsimp only [Profile.t, faceBotProfile] at ne mn ⊢; grind only
  · obtain ⟨keep,nul,h⟩ := floor
    refine ⟨keep,nul,fun t ht => ?_⟩
    refine Std.le_trans ?_ (h t ht)
    grind only

private theorem freshAnchor {x : Profile R} (d : MarkedData x) (fresh : FreshSelection x)
    (lo : 182/125 ≤ x.β) (large : 495/10000 ≤ x.w) :
    let u := profileToUpperPoint x
    u.beta < 3*u.t → u.Q < u.alpha → 2*u.A*u.K < u.T*u.alpha →
      ∀ z, Leaf4UpperCutoff.Miss u z → (∀ v, Leaf4UpperCutoff.Miss u v → v ≤ z) → AnchorInput u z := by
  intro u high cheap cut z miss greatest
  have ap : 0 < u.A := d.graph.vertex.interior.signs.1
  refine ⟨u.T*u.alpha/u.A,(u.T/u.A)*(u.s+u.b-z),?_,Std.le_refl _,
    fun _ => fresh lo large high cheap cut z miss greatest⟩
  apply Std.le_of_eq
  exact (Field.div_mul_cancel (x := u.T*u.alpha) (Std.ne_of_lt ap).symm).symm.trans
    (CommSemiring.mul_comm _ _)

/-- The marked field on the actual finite profile. The only extra selections
are the bottom price ceiling and saturation, a pointwise probe, and a fresh
cut on its narrow guard. No graph test, selected-profile or row-cost-at-half
hypothesis is requested. -/
theorem face_marked (hp : ∀ i, 0<μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w)
    (stationary : ∀ i, rowCost μ W Pr i = density μ W-β*totalMarkedMass w)
    (ceil : ∀ i, Pr i ≤ Pr B) (sat : ∀ i, Dg i=(X).m → Pr i=Pr B)
    (probe : HasProbeFloor hn one (W := W) (β := β) (w := w)) (fresh : FreshSelection X)
    (ctx : MasterContext X realY0) (l : Leaf4 X) :
    ∃ d : MarkedData X, 182/125 ≤ (X).β → 495/10000 ≤ (X).w → Geometry d := by
  have hr := context_bottom_cost hn one hp ctx
  have half := context_forces_half hn hp ctx (stationary B)
  have rows (i : Fin N) : rowCost μ W Pr i = (X).c := by
    rw [stationary i,half]; rfl
  have blk : ∀ i, ¬ Allowed W A B i → 1 ≤ Pr B + Pr i := by
    intro i blocked; apply Std.not_lt.mp; intro low
    have h := (ctx.star.filling i trivial).1
    change (Pr i < 1-Pr B → W B i=1) at h
    exact blocked (.inl (by rw [h (by grind only)]; exact OrderedRing.zero_lt_one))
  have hi : β ≤ 183/125 := ctx.masterHi
  have ext := faceKKTSelectedExtra_of_noBotOnly hn hp one feas face l.size.1 (Std.le_of_eq half.symm)
    hi blk hr ceil (fun eq => ((Std.ne_of_lt l.interior.2) eq).elim) l.bottomOnly
  have sel := faceKKT_to_selected hn hp one feas face l.size.1 half hi ext
  have qh := (faceKKT_q_ge_half_of_botBlockedCheap hn hp one feas.2.1 face l.size.1
    (Std.le_of_eq half.symm) (by grind only) blk ceil).1
  let pm := face_positiveMean hn hp one W β w
  have gs := finiteGraphs hn hp feas face sel l pm half hi qh ceil sat rows
  obtain ⟨a,j,da,dj,hit,floor⟩ := probe
  obtain ⟨n,φ,pq,pn,pay,g⟩ := gs a da
  let d : MarkedData X :=
    { I := PosSupp w, h := cell hn one a, J := middleSet hn one, positive := pm, marks := M,
      «ν» := ν, n := n, φ := φ, PQ := pq, Pn := pn, paid := pay, ah := sp a, aj := sp j,
      graph := g, marginal := finiteMarginal hn hp face a pm, unit := fun i k => feas.2.1 i.val k.val,
      rows := fun _ => starEval hn one pm _, roles := finiteRoles hn face l,
      saturated := fun i h => sat i.val (of_decide_eq_true h),
      near := finiteNear hn hp feas face sel l pm rows a j da dj hit g floor,
      bottomIntegral := ⟨_,starEval hn one pm _⟩ }
  refine ⟨d,fun lo large high cheap => ⟨⟨?_,?_⟩,freshAnchor d fresh lo large high cheap⟩⟩
  · exact ⟨finitePairs hn feas.1 face a,⟨_,starEval hn one pm _⟩,fun _ => ⟨_,starEval hn one pm _⟩⟩
  · have eq : (profileToUpperPoint X).alpha=(S).α := (S).identities.2.2.2.symm
    have cost : (S).Q < (S).α := eq ▸ cheap
    have sd := (selectedCoordinates sel l).2.1
    exact finiteCheap hn face pm a cost (fun k h => gs k (h.trans sd))
      (fun k => finiteMarginal hn hp face k pm) g.marks

/-- Existential wrapper for a genuine joint maximizer. In particular no
different table may be substituted for stationarity after prices are chosen. -/
theorem joint_marked (best : SimplexMassMaximizerRowCost.JointMax β (μ,W)) (hp : ∀ i, 0<μ i)
    (compatible : Compatible μ W β A) :
    ∃ w : List (R × Triple N), FaceKKT μ best.1.1.2 W β A w ∧
      (∀ i, rowCost μ W (price μ w) i = density μ W-β*totalMarkedMass w) ∧
      let x := faceBotProfile hn μ best.1.1.2 W β w
      (∀ i, price μ w i ≤ price μ w B) → (∀ i, Dg i=x.m → price μ w i=price μ w B) →
      HasProbeFloor hn best.1.1.2 (W := W) (β := β) (w := w) → FreshSelection x →
      MasterContext x realY0 → Leaf4 x →
      ∃ d : MarkedData x, 182/125 ≤ x.β → 495/10000 ≤ x.w → Geometry d := by
  obtain ⟨v,f,rows⟩ := SimplexMassMaximizerRowCost.joint_kkt_on_face best hp compatible
  exact ⟨v,f,rows,face_marked hn hp best.1.2 f rows⟩

/-- On an active selected leaf the exact guarded witness is equivalent to
having a marking and missing the large-mass region whenever the score guard
holds. A full positive example with *both* outer guards would contradict
the already checked cutoff, not establish nonvacuity. -/
theorem guarded_witness_iff {x : Profile R} (sel : Selected x) (ctx : MasterContext x realY0)
    (l : Leaf4 x) :
    (∃ d : MarkedData x, 182/125 ≤ x.β → 495/10000 ≤ x.w → Geometry d) ↔
      Nonempty (MarkedData x) ∧ (182/125 ≤ x.β → x.w < 495/10000) := by
  constructor
  · rintro ⟨d,geo⟩
    refine ⟨⟨d⟩,fun lo => Std.not_le.mp (fun large => ?_)⟩
    have eq : (profileToUpperPoint x).beta=x.β := (NonStrip.upperCoordinates sel l).1
    have cut := EndToEndBridgeV3.real1033_sourceUpperCutoff_exact (profileToUpperPoint x)
      (by rw [eq]; exact lo) (by rw [eq]; exact Std.le_of_lt ctx.below)
      (UpperCutoffAndLowerStripBridge.markedLaws d sel l (geo lo large))
    change x.w < 99/2000 at cut
    grind only
  · rintro ⟨⟨d⟩,small⟩
    exact ⟨d,fun lo large => ((Std.not_le.mpr (small lo)) large).elim⟩

/-- At the equality seams both guards really fire. Even the stronger input
`Selected` does not produce a marked witness on an arbitrary master profile. -/
theorem marked_field_counterexample :
    ∃ x : Profile R, Selected x ∧ MasterContext x realY0 ∧ Leaf4 x ∧
      x.β=182/125 ∧ x.w=495/10000 ∧ ¬ Nonempty (MarkedData x) ∧
      ¬ (MasterContext x realY0 → Leaf4 x →
          ∃ d : MarkedData x, 182/125 ≤ x.β → 495/10000 ≤ x.w → Geometry d) ∧
      ¬ MasterProfileToContradiction.ProfileBridges x := by
  obtain ⟨x,sel,ctx,l,b,_,v,_,_,none⟩ := Leaf4MiddleShortClosure.middle_controls
    (β := 182/125) (w := 495/10000) (Std.le_refl _) (by grind only) (by grind only) (Std.le_refl _)
  exact ⟨x,sel,ctx,l,b,v,none,fun h => none ⟨(h ctx l).choose⟩,
    fun h => none ⟨(h.marked ctx l).choose⟩⟩

/-- A sub-three-halves full marked-data control over the actual real field.
This tests the target type, not joint stationarity or the guarded fresh cut. -/
theorem full_marked_control :
    ∃ x : Profile R, Selected x ∧ MasterContext x realY0 ∧ Leaf4 x ∧
      Nonempty (MarkedData x) ∧ x.β=73/50 ∧ x.w=629777/13221600 := by
  obtain ⟨x,sel,ctx,l,d,b,_,mass,_⟩ := Leaf4MiddleShortClosure.FiniteModel.marked_middleShort_counterexample
  exact ⟨x,sel,ctx,l,d,b,mass⟩

open StrictInteriorControl in
/-- The very same sorted marks and paid marginal used above run on the
four-cell positive, sub-three-halves face; no equality on blocked pairs. -/
theorem strict_face_control :
    let x := faceBotProfile (by decide : 0<4) StrictInteriorControl.μ μ_one
      StrictInteriorControl.W StrictInteriorControl.β StrictInteriorControl.w
    let m := marks (by decide : 0<4) μ_one (W := StrictInteriorControl.W)
      (β := StrictInteriorControl.β) (w := StrictInteriorControl.w)
    let o := observed x ⟨(0 : Fin 4),trivial⟩ (fun i => x.degree i.val=x.t ∧
      ∃ a : x.star.V, x.degree a=x.D ∧ 0 < x.entry a i.val)
    StrictInteriorControl.β < 3/2 ∧ Nonempty (PosSupp StrictInteriorControl.w) ∧
      ¬ Complementary StrictInteriorControl.W (price StrictInteriorControl.μ StrictInteriorControl.w) ∧
      PairPrices o m ∧ PaidMarginal o m (starTests x (face_positiveMean (by decide) μ_pos μ_one _ _ _))
        (posSuppTestIntegral StrictInteriorControl.w) := by
  obtain ⟨b,_,face,no,_,non,_⟩ := StrictInteriorControl.control
  exact ⟨b,non,no,finitePairs (by decide) W_symm face 0,finiteMarginal (by decide) μ_pos face 0 _⟩

/-- A genuine joint optimizer has no marking of its canonical star at all.
In particular it cannot be claimed as a full positive section. -/
theorem K3_joint_control :
    let μ := FiniteGraphToStepGraphon.uniform 3
    let W := FiniteGraphToStepGraphon.W (FiniteGraphToStepGraphon.complete 3)
    ∃ (best : SimplexMassMaximizerRowCost.JointMax 2 (μ,W)) (v : List (R × Triple 3)),
      FaceKKT μ best.1.1.2 W 2 (AdmissibleZero μ W 2) v ∧ density μ W=2/3 ∧
      (∀ i, rowCost μ W (price μ v) i=2/3-2*totalMarkedMass v) ∧
      ¬ Nonempty (MarkedData (faceBotProfile (by decide) μ best.1.1.2 W 2 v)) := by
  obtain ⟨best,v,den,f,rows⟩ := SimplexMassMaximizerRowCost.K3Check.global_and_rows
  refine ⟨best,v,f,den,rows,?_⟩
  rintro ⟨d⟩
  have e := marked_requires_half (by decide) best.1.1.2 d
  rw [den] at e; grind only

set_option pp.fullNames true
set_option format.width 240

end Erdos1033.StepKKTToLeaf4MarkedGeometry
