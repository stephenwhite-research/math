import Leaf4MarkedDataToLPRows
import FiniteGraphToStarLaws

/-! Finite tight-triangle measures and ordinary occupied sections. An arbitrary
normalized graph is not a selected Leaf 4 graphon. The counterexamples below
separate the two inputs; a joint slot marginal alone is not a stationary price. -/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.MarkedGraphonToLeaf4Rows
open Lean.Grind FiniteGraphMoments FiniteBridge FiniteGraphToStarLaws
open Leaf4RawBills MarkedToLP

variable {n k : Nat}

def tight (a : NormalizedCandidate) (u v w : Fin a.n) : Prop :=
  0 < a.K.triangleMassAt u v w ∧ a.K.degree u + a.K.degree v + a.K.degree w = a.β

/-- This is a joint measure of actual tight ordered triangles, before the
Leaf 4 role split. We do not give a non-Leaf-4 triangle a spurious role. -/
structure TightLaw (a : NormalizedCandidate) (s : Rat) where
  wt : Fin a.n → Fin a.n → Fin a.n → Rat
  nonneg : ∀ i j l, 0 ≤ wt i j l
  mass : triMass wt = s
  supported : ∀ i j l, 0 < wt i j l → tight a i j l

private def tightBit (a : NormalizedCandidate) (u v w : Fin a.n) : Rat :=
  if 0 < a.K.triangleMassAt u v w ∧ a.K.degree u + a.K.degree v + a.K.degree w = a.β
  then 1 else 0

private theorem bitNonneg (a : NormalizedCandidate) (i j l : Fin a.n) :
    0 ≤ tightBit a i j l := by unfold tightBit; split <;> decide

private theorem tightCountPos (a : NormalizedCandidate) (h : ∃ i j l, tight a i j l) :
    0 < triMass (tightBit a) := by
  obtain ⟨i,j,l,hl⟩ := h
  apply (fsum_pos_iff (fun u => fsum_nonneg (fun v => fsum_nonneg (bitNonneg a u v)))).mpr
  refine ⟨i,(fsum_pos_iff (fun v => fsum_nonneg (bitNonneg a i v))).mpr ?_⟩
  refine ⟨j,(fsum_pos_iff (bitNonneg a i j)).mpr ⟨l,?_⟩⟩
  unfold tight at hl
  simpa only [tightBit,ite_eq_left hl] using (by decide : (0 : Rat) < 1)

/-- Counting measure on *all* ordered tight triples, normalized to the given
mass. Occupied triangles need not have tight score for a general step cap. -/
def uniformTightLaw (a : NormalizedCandidate) (s : Rat) (hs : 0 ≤ s)
    (att : ∃ i j l, tight a i j l) : TightLaw a s where
  wt i j l := (s / triMass (tightBit a)) * tightBit a i j l
  nonneg i j l := by
    apply OrderedRing.mul_nonneg _ (bitNonneg a i j l)
    apply Rat.not_lt.mp; intro neg
    have cp := tightCountPos a att
    have mul := OrderedRing.mul_lt_mul_of_pos_right neg cp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt cp)] at mul; grind only
  mass := by
    unfold triMass
    simp only [fsum_scale]
    exact Rat.div_mul_cancel (Rat.ne_of_gt (tightCountPos a att))
  supported i j l h := by
    by_cases ok : tight a i j l
    · exact ok
    · unfold tight at ok; simp only [tightBit,ite_eq_right ok,Rat.mul_zero] at h; grind only

theorem finiteGraphAttains (G : FinGraph n) (he : n^2 < 4*G.edgeCount) :
    ∃ i j l, tight (finGraphNormalized G he) i j l := by
  obtain ⟨_,ep,tri,_⟩ := mantel_triangle_existence G he
  obtain ⟨i,j,l,hT,eqn⟩ := G.maxTriDegSum_attained tri
  obtain ⟨_,_,supp,_,_,_,deg,_⟩ := thinned_kernel_laws G he
  have cap := (toSimpleGraph G).normalized_cap
    (by rw [toSimpleGraph_edgeCount]; exact (mantel_threshold_iff G).mp he)
  change (finGraphNormalized G he).β = _ at cap
  rw [toSimpleGraph_maxTriDegSum,toSimpleGraph_edgeCount] at cap
  have den : (0 : Rat) < 4*(G.edgeCount : Rat) := by
    have := Rat.natCast_pos.mpr ep; grind only
  refine ⟨i,j,l,(supp i j l).mpr hT,?_⟩
  change (finGraphThinnedKernel G he).degree i + (finGraphThinnedKernel G he).degree j +
    (finGraphThinnedKernel G he).degree l = _
  rw [deg i j l,eqn,← (thinning_bounds G he).2.2.2 den]
  exact cap.symm

def finiteGraphTightLaw (G : FinGraph n) (he : n^2 < 4*G.edgeCount) (s : Rat) (hs : 0 ≤ s) :
    TightLaw (finGraphNormalized G he) s :=
  uniformTightLaw _ s hs (finiteGraphAttains G he)

namespace TightLaw
variable {a : NormalizedCandidate} {s : Rat}

def price (τ : TightLaw a s) := marginalPrice τ.wt

/-- Every vertex test uses the same summed-slot marginal, including the
paid row test `f := a.K.W h`. -/
theorem marginal (τ : TightLaw a s) (f : Fin a.n → Rat) :
    fmean (fun i => τ.price i*f i) = triEval τ.wt (fun i j l => f i+f j+f l) :=
  finite_paid_marginal a.pos τ.wt f

theorem moments (τ : TightLaw a s) :
    fmean τ.price = 3*s ∧ fmean (fun i => τ.price i*a.K.degree i) = a.β*s := by
  exact ⟨(finite_marginal_total a.pos τ.wt).trans (congrArg (3*·) τ.mass),
    (finite_marginal_paid_degree_eq a.pos τ.wt τ.nonneg a.K.degree a.β
      (fun i j l h => (τ.supported i j l h).2)).trans (congrArg (a.β*·) τ.mass)⟩

theorem rows (τ : TightLaw a s) (h : Fin a.n) :
    (finiteVertexRawMoment (F := Rat) a.pos).asTests.has (a.K.W h) (a.K.degree h) ∧
    (finiteVertexRawMoment (F := Rat) a.pos).asTests.has (fun i => τ.price i*a.K.W h i)
      (triEval τ.wt (fun i j l => a.K.W h i+a.K.W h j+a.K.W h l)) :=
  ⟨(stepKernel_degree_eq_fmean _ _).symm,τ.marginal _⟩

end TightLaw

/-- On a finite kernel the paid-degree identity is an equality case: an
ordinary coupling on occupied triangles with those payments is already
supported on the exact cap. No support on maximizers is assumed. -/
theorem finitePaidForcesTight (a : NormalizedCandidate) (w : Fin a.n → Fin a.n → Fin a.n → Rat)
    (nn : ∀ i j l, 0≤w i j l) (occ : ∀ i j l, 0<w i j l → 0<a.K.triangleMassAt i j l)
    (paid : fmean (fun i => marginalPrice w i*a.K.degree i)=a.β*triMass w) :
    ∀ i j l, 0<w i j l → tight a i j l := by
  let score := fun i j l => a.K.degree i+a.K.degree j+a.K.degree l
  let loss := fun i j l => a.β*w i j l-w i j l*score i j l
  have non (i j l) : 0≤loss i j l := by
    by_cases h : 0<w i j l
    · have cap := a.cap i j l (occ i j l h)
      have le := OrderedRing.mul_le_mul_of_nonneg_left cap (nn i j l)
      dsimp only [loss,score]; grind only
    · have z : w i j l=0 := by have := nn i j l; grind only
      simp only [loss,z,Rat.mul_zero,Rat.zero_mul,Rat.sub_self]; exact Rat.le_refl
  have total : triEval w score=a.β*triMass w := (finite_paid_marginal a.pos w a.K.degree).symm.trans paid
  have zero : triMass loss=0 := by
    unfold triMass triEval at total
    unfold triMass
    simp only [loss,fsum_sub,fsum_scale]; grind only
  have each := (fsum_eq_zero_iff (fun i => fsum_nonneg (fun j => fsum_nonneg (non i j)))).mp zero
  intro i j l hit
  have row := (fsum_eq_zero_iff (fun j => fsum_nonneg (non i j))).mp (each i)
  have atom := (fsum_eq_zero_iff (non i j)).mp (row j) l
  refine ⟨occ i j l hit,?_⟩
  dsimp only [loss,score] at atom
  have eqn : w i j l*(a.K.degree i+a.K.degree j+a.K.degree l-a.β)=0 := by grind only
  have nz := Rat.ne_of_gt hit
  have q := (Rat.mul_eq_zero.mp eqn).resolve_left nz
  grind only

def tightLawOfOccupiedCoupling (a : NormalizedCandidate) {s : Rat}
    (w : Fin a.n → Fin a.n → Fin a.n → Rat) (nn : ∀ i j l, 0≤w i j l)
    (mass : triMass w=s) (occ : ∀ i j l, 0<w i j l → 0<a.K.triangleMassAt i j l)
    (paid : fmean (fun i => marginalPrice w i*a.K.degree i)=a.β*s) : TightLaw a s :=
  ⟨w,nn,mass,finitePaidForcesTight a w nn occ (mass ▸ paid)⟩

private theorem pairCap (a : NormalizedCandidate) {u v z : Fin a.n} (uv : 0 < a.K.W u v)
    (over : a.β < a.K.degree z + a.K.degree u + a.K.degree v) :
    a.K.W z u * a.K.W z v = 0 := by
  by_cases zu : 0 < a.K.W z u <;> by_cases zv : 0 < a.K.W z v
  · have m : 0 < a.K.triangleMassAt z u v := by
      unfold StepKernel.triangleMassAt; rw [a.K.symm v z]
      exact OrderedRing.mul_pos (OrderedRing.mul_pos zu uv) zv
    exact False.elim ((Rat.not_le.mpr over) (a.cap z u v m))
  all_goals have := (a.K.box z u).1; have := (a.K.box z v).1; grind only

private theorem occupiedCorners {a : NormalizedCandidate} {i j l : Fin a.n}
    (h : 0<a.K.triangleMassAt i j l) : 0<a.K.W i j ∧ 0<a.K.W i l ∧ 0<a.K.W j l := by
  change 0 < a.K.W i j*a.K.W j l*a.K.W l i at h
  have p {x y t : Rat} (nn : 0 ≤ x) (q : 0 < x*y*t) : 0 < x := by
    apply Rat.not_le.mp; intro hn
    rw [Rat.le_antisymm hn nn] at q; grind only
  have ij := p (a.K.box i j).1 h
  have jl := p (a.K.box j l).1 (show 0 < a.K.W j l*a.K.W l i*a.K.W i j by grind only)
  have li := p (a.K.box l i).1 (show 0 < a.K.W l i*a.K.W i j*a.K.W j l by grind only)
  rw [a.K.symm l i] at li
  exact ⟨ij,li,jl⟩

/-- Finite B1b for all three pairs, with an arbitrary *independent* probe.
This proof uses actual occupancy only on positive atoms of this finite law. -/
theorem finiteB1b {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s)
    {i j l : Fin a.n} (pos : 0 < τ.wt i j l) (z : Fin a.n) :
    (a.β < a.K.degree z+a.K.degree i+a.K.degree j → a.K.W z i*a.K.W z j=0) ∧
    (a.β < a.K.degree z+a.K.degree i+a.K.degree l → a.K.W z i*a.K.W z l=0) ∧
    (a.β < a.K.degree z+a.K.degree j+a.K.degree l → a.K.W z j*a.K.W z l=0) := by
  obtain ⟨ij,li,jl⟩ := occupiedCorners (τ.supported i j l pos).1
  exact ⟨pairCap a ij,pairCap a li,pairCap a jl⟩

theorem TightLaw.priceNonneg {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s) (i : Fin a.n) :
    0 ≤ τ.price i := by
  apply OrderedRing.mul_nonneg (Rat.natCast_nonneg (a := a.n))
  have x := fsum_nonneg (fun j => fsum_nonneg (τ.nonneg i j))
  have y := fsum_nonneg (fun j => fsum_nonneg (fun l => τ.nonneg j i l))
  have z := fsum_nonneg (fun j => fsum_nonneg (fun l => τ.nonneg j l i))
  grind only

/-- Every triangle of a fractional carrier has price `1/2` at each corner.
Testing its marginal detects every paid vertex, not just a typical corner. -/
theorem TightLaw.halfOnIncident {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s)
    (signs : ∀ i j, 0<a.K.W i j → τ.price i+τ.price j=1) {u v : Fin a.n}
    (uv : 0<a.K.W u v) : τ.price u=1/2 := by
  let bad := fun i : Fin a.n => if τ.price i=1/2 then (0 : Rat) else 1
  have each (i j l : Fin a.n) : τ.wt i j l*(bad i+bad j+bad l)=0 := by
    by_cases h : 0<τ.wt i j l
    · obtain ⟨a1,a2,a3⟩ := occupiedCorners (τ.supported i j l h).1
      have h1 := signs _ _ a1; have h2 := signs _ _ a2; have h3 := signs _ _ a3
      have pi : τ.price i=1/2 := by grind only
      have pj : τ.price j=1/2 := by grind only
      have pl : τ.price l=1/2 := by grind only
      simp only [bad,pi,pj,pl,ite_true,Rat.add_zero,Rat.mul_zero]
    · have w : τ.wt i j l=0 := by have := τ.nonneg i j l; grind only
      rw [w,Rat.zero_mul]
  have tot := τ.marginal bad
  simp only [triEval,each,fsum_const,Rat.mul_zero] at tot
  have nn (i : Fin a.n) : 0 ≤ τ.price i*bad i := by
    dsimp only [bad]; split <;> simp only [Rat.mul_one,Rat.mul_zero]
    all_goals first | exact τ.priceNonneg i | decide
  have z := (fmean_eq_zero_iff a.pos nn).mp tot
  have dich (i : Fin a.n) : τ.price i=1/2 ∨ τ.price i=0 := by
    by_cases h : τ.price i=1/2
    · exact .inl h
    · exact .inr (by simpa only [bad,ite_eq_right h,Rat.mul_one] using z i)
  have sum := signs u v uv
  rcases dich u with h|h
  · exact h
  · rcases dich v with g|g <;> grind only

/-- Stronger obstruction than a score-window mismatch. On the *original*
equal-cell thinning all occupied edges are fractional. The original-window
equality on such edges and stationary positive complementary row mass are
incompatible with the strict selected price-mass bound, for **every** graph. -/
theorem noStrictStarOnLiteralThinning (G : FinGraph n) (he : n^2 < 4*G.edgeCount) {s c : Rat}
    (τ : TightLaw (finGraphNormalized G he) s) (cp : 0<c)
    (rows : ∀ u, fmean (fun i => (finGraphThinnedKernel G he).W u i*(1-τ.price i))=c)
    (fractional : ∀ u i, 0<(finGraphThinnedKernel G he).W u i →
      (finGraphThinnedKernel G he).W u i<1 → τ.price u+τ.price i=1) : 3*s=1/2 := by
  let a := finGraphNormalized G he
  have entry := (thinned_kernel_laws G he).2.1
  have lt := (thinning_bounds G he).2.1
  have equal (u i : Fin n) (h : 0<a.K.W u i) : τ.price u+τ.price i=1 := by
    apply fractional _ _ h
    rw [entry]; split <;> first | exact lt | decide
  have half (u : Fin a.n) : τ.price u=1/2 := by
    by_cases ex : ∃ v, 0<a.K.W u v
    · obtain ⟨v,hv⟩ := ex; exact τ.halfOnIncident equal hv
    · have zero (i : Fin n) : (finGraphThinnedKernel G he).W u i*(1-τ.price i)=0 := by
        have non : ¬0<a.K.W u i := fun h => ex ⟨i,h⟩
        have hz : (finGraphThinnedKernel G he).W u i=0 :=
          Rat.le_antisymm (Rat.not_lt.mp non) (a.K.box u i).1
        rw [hz,Rat.zero_mul]
      have eqn := rows u
      rw [fmean_congr zero,fmean_const (mantel_triangle_existence G he).1] at eqn; grind only
  exact τ.moments.1.symm.trans ((fmean_congr half).trans (fmean_const a.pos (1/2)))

theorem fullSection {X : Type} (μ : TestIntegral X Rat) :
    NullComplement μ (fun _ => True) := by
  intro f v hv
  have eqn : masked (fun _ : X => True) f = f := by funext i; simp only [masked,ite_true]
  rw [eqn]; exact hv

/-- On a nonuniform finite measure, a pair's exceptional indices need not
be common to other pairs; zero weight suffices. -/
theorem weightedFullSection (wt : Fin k → Rat) (hw : ∀ i, 0 ≤ wt i)
    (keep : Fin k → Prop) (good : ∀ i, 0 < wt i → keep i) :
    NullComplement (finiteRawMoment wt hw).asTests keep := by
  intro f v hv
  change fsum (fun i => wt i * masked keep f i) = v
  refine (fsum_congr (g := fun i => wt i * f i) ?_).trans hv
  intro i
  by_cases h : keep i
  · simp only [masked,ite_eq_left h]
  · have z : wt i=0 := by have := good i; have := hw i; grind only
    simp only [z,Rat.zero_mul]

/-- For an occupied pair whose degree sum equals `β-m`, the exterior is
the set of vertices of degree strictly greater than `m`. -/
theorem exteriorAt (a : NormalizedCandidate) {h j i : Fin a.n} {m : Rat}
    (occ : 0 < a.K.W h j) (opposite : a.K.degree h+a.K.degree j+m=a.β)
    (hi : m < a.K.degree i) : a.K.W h i+a.K.W j i ≤ 1 := by
  have z := pairCap a occ (z := i) (by grind only)
  rw [a.K.symm i h,a.K.symm i j] at z
  have b := a.K.box h i; have c := a.K.box j i
  by_cases ph : 0 < a.K.W h i <;> by_cases pj : 0 < a.K.W j i <;> try grind only
  have := OrderedRing.mul_pos ph pj; grind only

theorem exteriorSection (a : NormalizedCandidate) {h j : Fin a.n} {m : Rat}
    (occ : 0 < a.K.W h j) (opposite : a.K.degree h+a.K.degree j+m=a.β) :
    ∃ keep : Fin a.n → Prop, NullComplement (finiteVertexRawMoment (F := Rat) a.pos).asTests keep ∧
      ∀ i, keep i → m < a.K.degree i → a.K.W h i+a.K.W j i ≤ 1 :=
  ⟨fun _ => True,fullSection _,fun _ _ => exteriorAt a occ opposite⟩

/-- Pointwise realization on the literal half-open unit square. No diagonal
cell is thrown away, and no continuity at a partition boundary is needed. -/
theorem stepExterior {a : NormalizedCandidate} {h j i : Fin a.n} {m : Rat}
    (occ : 0 < a.K.W h j) (opposite : a.K.degree h+a.K.degree j+m=a.β) (hi : m<a.K.degree i)
    {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {x y z : StepKernel.UnitPoint F} (hx : StepKernel.InCell h x.val)
    (hy : StepKernel.InCell j y.val) (hz : StepKernel.InCell i z.val) :
    a.K.realize a.pos x z + a.K.realize a.pos y z ≤ 1 := by
  rw [a.K.realize_on_cells a.pos hx hz,a.K.realize_on_cells a.pos hy hz]
  exact exteriorAt a occ opposite hi

theorem finitePaidMarginal (hn : 0<n) (mark : Fin k → Mark (Fin n)) (wt : Fin k → Rat)
    (hw : ∀ i, 0 ≤ wt i) (o : Observables (Fin n) Rat)
    (price : ∀ i, o.price i = markMarginalPrice mark wt i) :
    PaidMarginal o mark (finiteVertexRawMoment hn).asTests (finiteRawMoment wt hw).asTests := by
  intro f v hv
  refine (markMarginalPrice_marginal hn mark wt hw f).trans (?_ : _ = v)
  exact (fmean_congr (fun i => congrArg (· * f i) (price i).symm)).trans hv

section OrdinaryLimit
variable {X R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Two null-set consequences of ordinary product measure. Neither mentions
the graphon, distinguished degrees, positive contact, or any LP inequality. -/
structure SectionTransfer (μ : TestIntegral X R) (μ₂ : TestIntegral (X×X) R)
    (μ₃ : TestIntegral ((X×X)×X) R) : Prop where
  project : ∀ S, NullComplement μ S → NullComplement μ₂ (fun q => S q.1 ∧ S q.2)
  slice : ∀ S, NullComplement μ₃ S → NullComplement μ₂ (fun q => NullComplement μ (fun i => S (q,i)))

def regularRow (μ : TestIntegral X R) (W : X → X → R) (d p : X → R) (c : R) (i : X) : Prop :=
  μ.has (W i) (d i) ∧ μ.has (fun z => W i z*(1-p z)) c

def capEvent (W : X → X → R) (d : X → R) (β : R) (v : (X×X)×X) : Prop :=
  0<W v.1.1 v.1.2 → 0<W v.1.1 v.2 → 0<W v.1.2 v.2 → d v.1.1+d v.1.2+d v.2≤β

open Classical in
noncomputable def contactTest (W : X → X → R) (d : X → R) (D t : R) (q : X×X) : R :=
  if d q.1=D ∧ d q.2=t then W q.1 q.2 else 0

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem andFull {μ : TestIntegral X R} {A B : X → Prop}
    (a : NullComplement μ A) (b : NullComplement μ B) : NullComplement μ (fun i => A i ∧ B i) := by
  intro f v hv
  have eqn : masked A (masked B f)=masked (fun i => A i ∧ B i) f := by
    funext i; by_cases s : A i <;> by_cases t : B i <;> simp [masked,s,t]
  exact eqn ▸ a (b hv)

omit [OrderedRing R] in
private theorem positiveOnFull {μ : TestIntegral X R} {A : X → Prop} (full : NullComplement μ A)
    {f : X → R} {v : R} (test : μ.has f v) (pos : 0<v) : ∃ i, A i ∧ 0<f i := by
  apply Classical.byContradiction; intro none
  have zero : μ.has (fun _ => 0) 0 := by simpa only [Semiring.zero_mul] using μ.times 0 test
  apply (Std.not_le.mpr pos) (μ.mono (full test) zero (fun i => ?_))
  by_cases ok : A i
  · simp only [masked,ite_eq_left ok]; exact Std.not_lt.mp (fun h => none ⟨i,ok,h⟩)
  · simp only [masked,ite_eq_right ok]; exact Std.le_refl _

structure OccupiedSection (μ : TestIntegral X R) (W : X → X → R) (d p : X → R)
    (D t m c : R) where
  h : X
  j : X
  high : d h=D
  middle : d j=t
  occupied : 0<W h j
  hrow : μ.has (W h) D
  hpaid : μ.has (fun i => p i*W h i) (D-c)
  jrow : μ.has (W j) t
  jpaid : μ.has (fun i => p i*W j i) (t-c)
  keep : X → Prop
  full : NullComplement μ keep
  exterior : ∀ i, keep i → m<d i → W h i+W j i≤1

/-- Slice the ordinary triple cap before choosing the occupied pair. Its
existence follows from *ordinary* positive contact, not from a mark on a
possibly singular limiting edge. Its own section preserves all four rows. -/
theorem ordinarySectionOfFubini {μ : TestIntegral X R} {μ₂ : TestIntegral (X×X) R}
    {μ₃ : TestIntegral ((X×X)×X) R} (F : SectionTransfer μ μ₂ μ₃)
    (W : X → X → R) (d p : X → R) {β D t m c e : R}
    (unit : ∀ i j, 0≤W i j ∧ W i j≤1) (opposite : D+t+m=β)
    (cap : NullComplement μ₃ (capEvent W d β)) (rows : NullComplement μ (regularRow μ W d p c))
    (contact : μ₂.has (contactTest W d D t) e) (pos : 0<e) :
    Nonempty (OccupiedSection μ W d p D t m c) := by
  obtain ⟨q,⟨⟨rh,rj⟩,full⟩,occ⟩ :=
    positiveOnFull (andFull (F.project _ rows) (F.slice _ cap)) contact pos
  have levels : d q.1=D ∧ d q.2=t := by
    apply Classical.byContradiction; intro no
    simp only [contactTest,ite_eq_right no] at occ; exact Std.lt_irrefl occ
  simp only [contactTest,ite_eq_left levels] at occ
  have paid {i} (r : regularRow μ W d p c i) : μ.has (fun z => p z*W i z) (d i-c) := by
    have eqn : (fun z => W i z-W i z*(1-p z))=(fun z => p z*W i z) := by funext z; grind only
    exact eqn ▸ μ.minus r.1 r.2
  refine ⟨⟨q.1,q.2,levels.1,levels.2,occ,levels.1 ▸ rh.1,levels.1 ▸ paid rh,
    levels.2 ▸ rj.1,levels.2 ▸ paid rj,_,full,?_⟩⟩
  intro i hi exterior
  have hu := unit q.1 i; have ju := unit q.2 i
  by_cases x : 0<W q.1 i <;> by_cases y : 0<W q.2 i <;> try grind only
  have le := hi occ x y; change d q.1+d q.2+d i≤β at le
  rw [levels.1,levels.2] at le; grind only

variable {I : Type} {x : MasterGlue.Profile R} {ν : TestIntegral I R} {positive : PositiveMean x}
def limitDegree (x : MasterGlue.Profile R) (i : Typical x) := x.degree i.val
def limitPrice (x : MasterGlue.Profile R) (i : Typical x) := x.star.p i.val
local notation "V" => Typical x
local notation "μ" => starTests x positive
local notation "DG" => limitDegree x
local notation "PR" => limitPrice x

/-- For a physical limit this reduces R008 to ordinary contact, Fubini,
the almost-everywhere cap and balance, and the original marked marginal.
The bounded positive integral and the window law are separate analytic inputs. -/
theorem selectedR008OfFubini (sel : MasterGlue.Selected x) (leaf : MasterGlue.Leaf4 x)
    (score : MasterGlue.TopScore x.β) (marks : I → Mark V) {μ₂ : TestIntegral (V×V) R}
    {μ₃ : TestIntegral ((V×V)×V) R} (F : SectionTransfer μ μ₂ μ₃) {e : R}
    (unit : ∀ i j : V, 0≤kernel x i j ∧ kernel x i j≤1)
    (cap : NullComplement μ₃ (capEvent (kernel x) DG x.β))
    (rows : NullComplement μ (regularRow μ (kernel x) DG PR x.c))
    (contact : μ₂.has (contactTest (kernel x) DG x.D x.t) e) (pos : 0<e)
    (rangeD : ∀ i : V, x.m≤DG i) (qbox : 1/2≤x.star.q ∧ x.star.q<1)
    (prices : ∀ i : V, 0≤PR i ∧ PR i≤x.star.q) (sat : ∀ i : V, bottom x i=true → PR i=x.star.q)
    (marg : ∀ f v, (μ).has (fun i => PR i*f i) v → ν.has (fun i => (marks i).total f) v)
    (roles : bottomRoles marks (bottom x)) (mix : ν.has (fun i => (marks i).kind.b) x.u)
    (integr : Measured μ (fun i => PR i*onBottom (bottom x) (fun _ => 1) i)) : (7/100)*x.s≤x.u := by
  obtain ⟨z⟩ := ordinarySectionOfFubini F (kernel x) DG PR unit
    (show x.D+x.t+x.m=x.β by dsimp only [MasterGlue.Profile.t]; grind only) cap rows contact pos
  let o := observed x z.h (fun _ => False)
  have m : PaidMarginal o marks μ ν := marg
  have bm := bottomPaidFromMarks (p := state x) m (bottom x) roles mix integr
  refine selectedR008 sel leaf score positive z.h z.j qbox z.keep z.full (fun i _ => prices i)
    z.hrow z.hpaid z.jrow z.jpaid (fun i _ => sat i) bm ?_ (fun i _ => ⟨(unit _ i).2,(unit _ i).2⟩)
  intro i hi no
  have neq : DG i≠x.m := by
    intro eqn; change x.degree i.val=x.m at eqn; simp only [bottom,eqn,decide_true] at no; contradiction
  exact z.exterior i hi (by have := rangeD i; grind only)
end OrdinaryLimit

/-! Role selection is performed on vertices, not on independent scalar
moments. A fair bit reverses equal partners; unequal partners are sorted. -/

structure Slots (X : Type) where
  i : X
  j : X
  l : X

namespace Slots
variable {X : Type}
def rotate (v : Slots X) : Slots X := ⟨v.j,v.l,v.i⟩
def flip (v : Slots X) : Slots X := ⟨v.i,v.l,v.j⟩
def hits (v : Slots X) (p : X → Prop) : Prop := p v.i ∨ p v.j ∨ p v.l
def sum (v : Slots X) (f : X → Rat) : Rat := f v.i+f v.j+f v.l

private inductive Reorder : Slots X → Slots X → Prop where
  | same (v) : Reorder v v
  | cycle (v) : Reorder v v.rotate
  | swap (v) : Reorder v v.flip
  | comp {v w t} : Reorder v w → Reorder w t → Reorder v t

private theorem Reorder.test {u v : Slots X} (perm : Reorder u v) (f : X → Rat) :
    v.sum f=u.sum f := by
  induction perm with
  | comp _ _ h g => exact g.trans h
  | _ => dsimp [sum,rotate,flip] <;> grind only

private theorem Reorder.mem {u v : Slots X} (perm : Reorder u v) (p : X → Prop) :
    v.hits p ↔ u.hits p := by
  induction perm with
  | comp _ _ h g => exact g.trans h
  | _ => dsimp [hits,rotate,flip]; grind only

private theorem Reorder.edges {a : NormalizedCandidate} {u v : Slots (Fin a.n)} (perm : Reorder u v)
    (occ : 0<a.K.W u.i u.j ∧ 0<a.K.W u.i u.l ∧ 0<a.K.W u.j u.l) :
    0<a.K.W v.i v.j ∧ 0<a.K.W v.i v.l ∧ 0<a.K.W v.j v.l := by
  induction perm with
  | same => exact occ
  | cycle w =>
    exact ⟨occ.2.2,a.K.symm w.i w.j ▸ occ.1,a.K.symm w.i w.l ▸ occ.2.1⟩
  | swap w => exact ⟨occ.2.1,occ.1,a.K.symm w.j w.l ▸ occ.2.2⟩
  | comp _ _ h g => exact g (h occ)

open Classical in
private noncomputable def prefer (v : Slots X) (p : X → Prop) : Slots X :=
  if p v.i then v else if p v.j then v.rotate else v.rotate.rotate

private theorem preferInfo (v : Slots X) (p : X → Prop) :
    Reorder v (prefer v p) ∧ (v.hits p → p (prefer v p).i) := by
  unfold prefer; split
  · next h => exact ⟨.same _,fun _ => h⟩
  · next hi =>
    split
    · next hj => exact ⟨.cycle _,fun _ => hj⟩
    · next hj =>
      exact ⟨.comp (.cycle _) (.cycle _),fun h => h.elim (fun f => False.elim (hi f))
        (fun h => h.elim (fun f => False.elim (hj f)) id)⟩

open Classical in
private noncomputable def rootFirst (v : Slots X) (p J : X → Prop) : Slots X :=
  if v.hits p then prefer v p else prefer v J

private theorem rootInfo (v : Slots X) (p J : X → Prop) :
    let r := rootFirst v p J
    Reorder v r ∧ (v.hits p → p r.i) ∧ (¬v.hits p → v.hits J → J r.i) := by
  dsimp only [rootFirst]; split
  · next h => exact ⟨(preferInfo v p).1,(preferInfo v p).2,fun nh => False.elim (nh h)⟩
  · next h => exact ⟨(preferInfo v J).1,fun hp => False.elim (h hp),fun _ => (preferInfo v J).2⟩

private def sortPair (v : Slots X) (d : X → Rat) (tieFlip : Bool) : Slots X :=
  if d v.j<d v.l ∨ (d v.j=d v.l ∧ tieFlip=true) then v.flip else v

private theorem sortInfo (v : Slots X) (d : X → Rat) (tieFlip : Bool) :
    let t := sortPair v d tieFlip
    Reorder v t ∧ t.i=v.i ∧ d t.l≤d t.j := by
  dsimp only [sortPair]; split
  · exact ⟨.swap _,rfl,by dsimp only [flip]; grind only⟩
  · exact ⟨.same _,rfl,by grind only⟩

end Slots

def bridgeSite (a : NormalizedCandidate) (P : State Rat) (j : Fin a.n) : Prop :=
  a.K.degree j=P.t ∧ ∃ h, a.K.degree h=P.D ∧ 0<a.K.W h j

private noncomputable def oriented (a : NormalizedCandidate) (P : State Rat)
    (v : Slots (Fin a.n)) (coin : Bool) : Slots (Fin a.n) :=
  ((v.rootFirst (fun i => a.K.degree i=P.D) (bridgeSite a P)).sortPair a.K.degree coin)

private theorem orientedInfo (a : NormalizedCandidate) (P : State Rat)
    (v : Slots (Fin a.n)) (coin : Bool) :
    let z := oriented a P v coin
    Slots.Reorder v z ∧ a.K.degree z.l ≤ a.K.degree z.j ∧
      (z.hits (fun i => a.K.degree i=P.D) → a.K.degree z.i=P.D) ∧
      (a.K.degree z.i≠P.D → z.hits (bridgeSite a P) → bridgeSite a P z.i) := by
  let H := fun i => a.K.degree i=P.D
  let J := bridgeSite a P
  let r := v.rootFirst H J
  have root := Slots.rootInfo v H J
  have sort := Slots.sortInfo r a.K.degree coin
  let z := oriented a P v coin
  have perm : Slots.Reorder v z := .comp root.1 sort.1
  have first : z.i=r.i := sort.2.1
  refine ⟨perm,sort.2.2,?_,?_⟩
  · intro hit; change H z.i; rw [first]; exact root.2.1 ((perm.mem H).mp hit)
  · intro no hit; change J z.i; rw [first]
    apply root.2.2 _ ((perm.mem J).mp hit)
    exact fun hv => no (first ▸ root.2.1 hv)

open Classical in
private noncomputable def role (a : NormalizedCandidate) (P : State Rat)
    (z : Slots (Fin a.n)) : Kind :=
  if a.K.degree z.i=P.D then (if a.K.degree z.l=P.m then .mixed else .wing)
  else if bridgeSite a P z.i then .center
  else if P.t≤a.K.degree z.i ∧ P.t≤a.K.degree z.j ∧ P.t≤a.K.degree z.l then .flat else .ordinary

noncomputable def label (a : NormalizedCandidate) (P : State Rat) (v : Slots (Fin a.n))
    (coin : Bool) : Mark (Fin a.n) :=
  let z := oriented a P v coin
  ⟨role a P z,z.i,z.j,z.l⟩

theorem labelPreservesSlots (a : NormalizedCandidate) (P : State Rat) (v : Slots (Fin a.n))
    (coin : Bool) (f : Fin a.n → Rat) : (label a P v coin).total f=v.sum f :=
  (orientedInfo a P v coin).1.test f

/-- Every field of `MarkLaws` and the bottom-role test for the *computed*
label. Excluding bottom-only mass is a branch hypothesis, not a labeling
convention. Both applications of the triangle cap use the original kernel. -/
theorem labelLaws (a : NormalizedCandidate) (P : State Rat) (inter : P.Interior)
    (cap : a.β=P.β) (dBox : ∀ i, P.m≤a.K.degree i ∧ a.K.degree i≤P.D)
    (p : Fin a.n → Rat) (sat : ∀ i, a.K.degree i=P.m → p i=P.q)
    (h bot : Fin a.n) (dh : a.K.degree h=P.D) (v : Slots (Fin a.n))
    (ht : tight a v.i v.j v.l)
    (noBottomOnly : v.hits (fun i => a.K.degree i=P.m) → v.hits (fun i => a.K.degree i=P.D))
    (coin : Bool) :
    let o : Observables (Fin a.n) Rat := ⟨a.K.degree,p,a.K.W h,a.K.W bot,bridgeSite a P⟩
    let z := label a P v coin
    MarkLaws P o z ∧ a.K.degree z.i≠P.m ∧ a.K.degree z.j≠P.m ∧
      (a.K.degree z.l=P.m ↔ z.kind=.mixed) := by
  let z := oriented a P v coin
  have info := orientedInfo a P v coin
  have occ := info.1.edges (occupiedCorners ht.1)
  have t : a.K.degree z.i+a.K.degree z.j+a.K.degree z.l=P.β :=
    (info.1.test a.K.degree).trans (ht.2.trans cap)
  have replace (i j : Fin a.n) (ij : 0<a.K.W i j) :
      P.β<P.D+a.K.degree i+a.K.degree j → a.K.W h i*a.K.W h j=0 :=
    fun over => pairCap a ij (by rw [dh,cap]; exact over)
  have price := sat z.l
  have mD := inter.mt; have tD := inter.tD
  have iBox := dBox z.i; have jBox := dBox z.j; have lBox := dBox z.l
  have order : a.K.degree z.l≤a.K.degree z.j := info.2.1
  have B : z.hits (fun i => a.K.degree i=P.m) → z.hits (fun i => a.K.degree i=P.D) :=
    fun hm => (info.1.mem _).mpr (noBottomOnly ((info.1.mem _).mp hm))
  have ident := P.identities.1
  have jn : a.K.degree z.j≠P.m := by intro eqn; have := info.2.2.1 (B (.inr (.inl eqn))); grind only
  have ineq : a.K.degree z.i≠P.m := by intro eqn; have := info.2.2.1 (B (.inl eqn)); grind only
  let o : Observables (Fin a.n) Rat := ⟨a.K.degree,p,a.K.W h,a.K.W bot,bridgeSite a P⟩
  let m := label a P v coin
  have supports : (match role a P z with
    | .mixed => a.K.degree z.i=P.D ∧ bridgeSite a P z.j ∧ p z.l=P.q
    | .wing => a.K.degree z.j+a.K.degree z.l=P.m+P.t ∧ a.K.degree z.l≤a.K.degree z.j ∧ a.K.degree z.j≤P.t
    | .center => a.K.degree z.i=P.t ∧ a.K.degree z.j+a.K.degree z.l=P.m+P.D ∧
        a.K.degree z.l≤a.K.degree z.j ∧ a.K.degree z.j<P.D
    | .ordinary => a.K.degree z.i<P.D ∧ a.K.degree z.j<P.D ∧ a.K.degree z.l<P.D
    | .flat => (P.t≤a.K.degree z.i ∧ P.t≤a.K.degree z.j ∧ P.t≤a.K.degree z.l) ∧
        ¬bridgeSite a P z.i ∧ ¬bridgeSite a P z.j ∧ ¬bridgeSite a P z.l) ∧
      (a.K.degree z.l=P.m ↔ role a P z=.mixed) := by
    by_cases H : a.K.degree z.i=P.D
    · by_cases L : a.K.degree z.l=P.m
      · simp only [role,ite_eq_left H,ite_eq_left L]
        exact ⟨⟨H,⟨by grind only,⟨z.i,H,occ.1⟩⟩,price L⟩,fun _ => trivial,fun _ => L⟩
      · simp only [role,ite_eq_left H,ite_eq_right L]
        grind only
    · have noTop : ¬z.hits (fun i => a.K.degree i=P.D) := fun hit => H (info.2.2.1 hit)
      have noLow : a.K.degree z.l≠P.m := fun hl => noTop (B (.inr (.inr hl)))
      have jD : a.K.degree z.j≠P.D := fun hj => noTop (.inr (.inl hj))
      have lD : a.K.degree z.l≠P.D := fun hl => noTop (.inr (.inr hl))
      by_cases J : bridgeSite a P z.i
      · simp only [role,ite_eq_right H,ite_eq_left J]
        have := J.1; grind only
      · have noBridge : ¬z.hits (bridgeSite a P) := fun hj => J (info.2.2.2 H hj)
        have nj : ¬bridgeSite a P z.j := fun hj => noBridge (.inr (.inl hj))
        have nl : ¬bridgeSite a P z.l := fun hl => noBridge (.inr (.inr hl))
        simp only [role,ite_eq_right H,ite_eq_right J]
        split <;> grind only
  exact ⟨⟨t,⟨replace _ _ occ.1,replace _ _ occ.2.1,replace _ _ occ.2.2⟩,supports.1⟩,ineq,jn,supports.2⟩

abbrev Atom {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s) :=
  {v : Slots (Fin a.n) // 0<τ.wt v.i v.j v.l} × Bool

private def splitAtom {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s) (f : Atom τ → Rat)
    (i j l : Fin a.n) : Rat :=
  if h : 0<τ.wt i j l then (f (⟨⟨i,j,l⟩,h⟩,false)+f (⟨⟨i,j,l⟩,h⟩,true))/2 else 0

private theorem cubeCongr {x y : Fin n → Fin n → Fin n → Rat} (eqn : ∀ i j l, x i j l=y i j l) :
    triMass x=triMass y := fsum_congr fun i => fsum_congr fun j => fsum_congr (eqn i j)

/-- A positive, total finite measure on the actual positive atoms with a
fair orientation bit. Zero-weight triples are absent even from its type. -/
def atomMoment {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s) : Moment (Atom τ) Rat where
  val f := triEval τ.wt (splitAtom τ f)
  add f g := by
    unfold triEval
    simp only [← fsum_add]
    apply cubeCongr; intro i j l
    dsimp only [splitAtom]; split <;> grind only
  scale c f := by
    unfold triEval
    simp only [← fsum_scale]
    apply cubeCongr; intro i j l
    dsimp only [splitAtom]; split <;> grind only
  mono le := by
    apply fsum_mono; intro i; apply fsum_mono; intro j; apply fsum_mono; intro l
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (τ.nonneg i j l)
    dsimp only [splitAtom]; split
    · next h => have := le (⟨⟨i,j,l⟩,h⟩,false); have := le (⟨⟨i,j,l⟩,h⟩,true); grind only
    · exact Rat.le_refl

noncomputable def roleSample {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s) (P : State Rat) :
    Sample (Atom τ) (Fin a.n) Rat :=
  ⟨atomMoment τ,fun idx => label a P idx.1.val idx.2⟩

theorem roleSampleMarginal {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s)
    (P : State Rat) (f : Fin a.n → Rat) :
    (roleSample τ P).ν.val (fun i => ((roleSample τ P).mark i).total f) =
      fmean (fun i => τ.price i*f i) := by
  refine Eq.trans ?_ (τ.marginal f).symm
  apply cubeCongr; intro i j l
  change τ.wt i j l * splitAtom τ _ i j l = _
  dsimp only [splitAtom]; split
  · dsimp only [roleSample]
    rw [labelPreservesSlots,labelPreservesSlots]; dsimp only [Slots.sum]; grind only
  · next h =>
    have nn := τ.nonneg i j l; have z : τ.wt i j l=0 := by grind only
    rw [z,Rat.zero_mul,Rat.zero_mul]

theorem roleSampleMass {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s) (P : State Rat) :
    (roleSample τ P).ν.mass=s := by
  refine Eq.trans ?_ τ.mass
  apply cubeCongr; intro i j l
  change τ.wt i j l * splitAtom τ (fun _ => 1) i j l=τ.wt i j l
  dsimp only [splitAtom]; split
  · grind only
  · next h => have := τ.nonneg i j l; grind only

def bottomLevel (a : NormalizedCandidate) (m : Rat) (i : Fin a.n) : Bool :=
  decide (a.K.degree i=m)

def stepObserved {a : NormalizedCandidate} {s : Rat} (τ : TightLaw a s) (P : State Rat)
    (h bot : Fin a.n) : Observables (Fin a.n) Rat :=
  ⟨a.K.degree,τ.price,a.K.W h,a.K.W bot,bridgeSite a P⟩

/-- Physical hypotheses on an already chosen step representative and its one
joint law. These are not supplied by Mantel. The support branch and the two
coordinates name actual vertex levels and observed marked masses. -/
structure StepPremises (a : NormalizedCandidate) (P : State Rat) (τ : TightLaw a P.s)
    (bot : Fin a.n) : Prop where
  interior : P.Interior
  cap : a.β=P.β
  box : ∀ i, P.m≤a.K.degree i ∧ a.K.degree i≤P.D
  bottom : a.K.degree bot=P.m
  priceCap : ∀ i, τ.price i≤P.q
  saturated : ∀ i, a.K.degree i=P.m → τ.price i=P.q
  stationary : ∀ u, fmean (fun i => a.K.W u i*(1-τ.price i))=P.c
  signs : ∀ i, (0<a.K.W bot i → P.q+τ.price i≤1) ∧ (a.K.W bot i<1 → 1≤P.q+τ.price i)
  noBottomOnly : ∀ v : Slots (Fin a.n), 0<τ.wt v.i v.j v.l →
    v.hits (fun i => a.K.degree i=P.m) → v.hits (fun i => a.K.degree i=P.D)
  mixed : (roleSample τ P).ν.val (fun i => ((roleSample τ P).mark i).kind.b)=P.b
  neither : (roleSample τ P).ν.val (fun i => ((roleSample τ P).mark i).kind.w)=P.w

variable {a : NormalizedCandidate} {P : State Rat} {τ : TightLaw a P.s} {bot : Fin a.n}

/-- Here the row-balance hypothesis is explicit. Price mass and paid degree
are derived from the tight law, not supplied independently. -/
def stepCommonPrice (d : StepPremises a P τ bot) : FiniteCommonPrice a.pos Rat where
  W := a.K.W
  symm := a.K.symm
  box := a.K.box
  meanHalf := by
    rw [← fmean_congr (stepKernel_degree_eq_fmean a.K),← stepKernel_mean_eq_fmean]
    exact a.normalized
  p := τ.price
  pBox i := ⟨τ.priceNonneg i,Std.le_trans (d.priceCap i) (Rat.le_of_lt d.interior.price)⟩
  β := a.β
  s := P.s
  c := P.c
  priceMass := τ.moments.1
  paidDegree := by rw [← fmean_congr (g := fun i => τ.price i*fmean (a.K.W i))
    (fun i => congrArg (τ.price i*·) (stepKernel_degree_eq_fmean a.K i))]; exact τ.moments.2
  rowBalance := d.stationary

theorem stepTopContact (d : StepPremises a P τ bot) (hs : 0<P.s) (below : a.β<3/2)
    {h j : Fin a.n} (dh : a.K.degree h=P.D) (occ : 0<a.K.W h j) : a.K.degree j≤P.t := by
  let C := stepCommonPrice d
  have deg : C.deg=a.K.degree := funext (fun i => (stepKernel_degree_eq_fmean a.K i).symm)
  have cap' (i j l : Fin a.n) (hit : 0<C.W i j*C.W j l*C.W l i) :
      C.deg i+C.deg j+C.deg l≤C.β := by rw [deg]; exact a.cap _ _ _ hit
  have b := C.occupied_pair_degree_sum_le hs below cap' (u := h) (v := j) occ
  rw [deg] at b
  obtain ⟨i,hi⟩ := (fmin_spec a.pos a.K.degree).2
  have min := (d.box i).1; have beta : C.β=P.β := d.cap
  have id := P.identities.1
  grind only

private theorem paidRow (d : StepPremises a P τ bot) (h : Fin a.n) :
    fmean (fun i => τ.price i*a.K.W h i)=a.K.degree h-P.c := by
  have paid := (stepCommonPrice d).paid_row h
  change fmean (fun i => a.K.W h i*τ.price i)=fmean (a.K.W h)-P.c at paid
  rw [← stepKernel_degree_eq_fmean] at paid
  exact (fmean_congr (fun i => Rat.mul_comm _ _)).trans paid

theorem stepGraphonTests (d : StepPremises a P τ bot) (hs : 0<P.s) (below : a.β<3/2)
    (h : Fin a.n) (dh : a.K.degree h=P.D) :
    let μ := finiteVertexRawMoment (F := Rat) a.pos
    let o := stepObserved τ P h bot
    let M := roleSample τ P
    GraphonTests P o M.mark μ.asTests M.ν.asTests M.n M.φ (M.PQ o.deg) (M.Pn o.deg)
      (μ.val (fun i => o.price i*(o.v P i*o.r P i))) ∧
      PaidMarginal o M.mark μ.asTests M.ν.asTests ∧ bottomRoles M.mark (bottomLevel a P.m) := by
  let μ := finiteVertexRawMoment (F := Rat) a.pos
  let o := stepObserved τ P h bot
  let M := roleSample τ P
  have v : VertexLaws P o :=
    ⟨d.interior,d.box,fun i => ⟨τ.priceNonneg _,d.priceCap _⟩,a.K.box h,a.K.box bot,
      fun i hi => by
        have zero := a.K.box h i
        change a.K.W h i=0
        apply Rat.le_antisymm _ zero.1
        exact Rat.not_lt.mp (fun hit => (Rat.not_le.mpr hi) (stepTopContact d hs below dh hit)),
      fun _ eqn hit => ⟨eqn,⟨h,dh,hit⟩⟩⟩
  have H : GraphRows P o μ := {
    vertex := v
    one := finiteVertexRawMoment_mass a.pos
    mean := (stepKernel_mean_eq_fmean a.K).symm.trans a.normalized
    priceMass := τ.moments.1
    paidDegree := τ.moments.2.trans (congrArg (·*P.s) d.cap)
    topDegree := (stepKernel_degree_eq_fmean a.K h).symm.trans dh
    topPaid := (paidRow d h).trans (congrArg (·-P.c) dh)
    bottomDegree := (stepKernel_degree_eq_fmean a.K bot).symm.trans d.bottom
    bottomPaid := (paidRow d bot).trans (congrArg (·-P.c) d.bottom)
    filling := fun i => by
      have fill := MasterGlue.s2_star_pointwise _ _ _ (a.K.box bot i) (d.signs i).1 (d.signs i).2
      exact ⟨fill.1,fill.2.1⟩ }
  have laws (i : Atom τ) := labelLaws a P d.interior d.cap d.box τ.price d.saturated h bot dh i.1.val
    (τ.supported _ _ _ i.1.property) (d.noBottomOnly _ i.1.property) i.2
  have mark : Marking P o μ M := ⟨fun i => (laws i).1,roleSampleMarginal τ P,roleSampleMass τ P,
    d.mixed,d.neither⟩
  refine ⟨graphonTestsOfMoments H mark,fun f _ eqn => (mark.marginal f).trans eqn,?_⟩
  intro i
  obtain ⟨_,ni,nj,iff⟩ := laws i
  exact ⟨decide_eq_false ni,decide_eq_false nj,⟨fun b => iff.mp (of_decide_eq_true b),
    fun m => decide_eq_true (iff.mpr m)⟩⟩

def HJ (a : NormalizedCandidate) (P : State Rat) (h j : Fin a.n) : Prop :=
  a.K.degree h=P.D ∧ a.K.degree j=P.t ∧ 0<a.K.W h j

private theorem kindFacts (v : Slots (Fin a.n)) (coin : Bool) :
    let m := label a P v coin
    (m.kind=.mixed ↔ a.K.degree m.i=P.D ∧ a.K.degree m.l=P.m) ∧
      (m.kind=.mixed ∨ m.kind=.wing ↔ a.K.degree m.i=P.D) := by
  dsimp only [label,role]; repeat' split <;> grind only

private theorem atomEdges (idx : Atom τ) :
    let z := (roleSample τ P).mark idx
    (0<a.K.W z.i z.j ∧ 0<a.K.W z.i z.l ∧ 0<a.K.W z.j z.l) ∧
      z.total a.K.degree=a.β := by
  have t := τ.supported _ _ _ idx.1.property
  exact ⟨(orientedInfo a P idx.1.val idx.2).1.edges (occupiedCorners t.1),
    (labelPreservesSlots a P _ _ _).trans t.2⟩

private theorem atomGeom (d : StepPremises a P τ bot) (idx : Atom τ) :
    let z := (roleSample τ P).mark idx
    (0<a.K.W z.i z.j ∧ 0<a.K.W z.i z.l ∧ 0<a.K.W z.j z.l) ∧ z.total a.K.degree=P.β := by
  have h := atomEdges idx
  exact ⟨h.1,h.2.trans d.cap⟩

theorem finiteMinimumHJ (d : StepPremises a P τ bot) (bp : 0<P.b) :
    ∃ h j, HJ a P h j ∧ ∀ u v, HJ a P u v →
      a.K.W bot h+a.K.W bot j ≤ a.K.W bot u+a.K.W bot v := by
  classical
  let M := roleSample τ P
  have mix : ∃ idx, (M.mark idx).kind=.mixed := by
    apply Classical.byContradiction; intro none
    have eqn (idx : Atom τ) : (M.mark idx).kind.b=(0 : Rat) := by
      cases e : (M.mark idx).kind <;> first | exact False.elim (none ⟨idx,e⟩) | rfl
    have mass := d.mixed
    change M.ν.val _ = P.b at mass
    rw [funext eqn,M.ν.constVal] at mass; grind only
  obtain ⟨idx,knd⟩ := mix
  let z := M.mark idx
  obtain ⟨top,botl⟩ := (kindFacts (P := P) idx.1.val idx.2).1.mp knd
  change a.K.degree z.i=P.D at top
  change a.K.degree z.l=P.m at botl
  have data := atomGeom d idx
  have score : a.K.degree z.i+a.K.degree z.j+a.K.degree z.l=P.β := data.2
  have ok : HJ a P z.i z.j := ⟨top,by have := P.identities.1; grind only,data.1.1⟩
  let cost := fun u v => if HJ a P u v then a.K.W bot u+a.K.W bot v else 3
  let row := fun u => fmin a.pos (cost u)
  obtain ⟨h,hh⟩ := (fmin_spec a.pos row).2
  obtain ⟨j,hj⟩ := (fmin_spec a.pos (cost h)).2
  have least (u v) : cost h j ≤ cost u v := by
    calc cost h j = row h := hj
         _ = fmin a.pos row := hh
         _ ≤ row u := (fmin_spec a.pos row).1 _
         _ ≤ cost u v := (fmin_spec a.pos (cost u)).1 _
  have chosen : HJ a P h j := by
    apply Classical.byContradiction; intro nh
    have b := least z.i z.j
    simp only [cost,ite_eq_right nh,ite_eq_left ok] at b
    have l := (a.K.box bot z.i).2; have r := (a.K.box bot z.j).2; grind only
  exact ⟨h,j,chosen,fun u v huv => by simpa only [cost,ite_eq_left chosen,ite_eq_left huv] using least u v⟩

private theorem omitted {x y z u : Fin a.n} (occ : 0<a.K.W x y)
    (tightScore : a.K.degree x+a.K.degree y+a.K.degree z=a.β)
    (ux : 0<a.K.W u x) (uy : 0<a.K.W u y) : a.K.degree u ≤ a.K.degree z := by
  apply Rat.not_lt.mp; intro neg
  have zero := pairCap a occ (z := u) (by grind only)
  have := OrderedRing.mul_pos ux uy; grind only

private theorem neitherBill (d : StepPremises a P τ bot) (hs : 0<P.s) (below : a.β<3/2)
    {h j : Fin a.n} (hj : HJ a P h j) (min : ∀ u v, HJ a P u v →
      a.K.W bot h+a.K.W bot j≤a.K.W bot u+a.K.W bot v)
    (cost : Fin a.n → Rat) (non : ∀ x, 0≤cost x)
    (spoke : ∀ x, a.K.W bot x≤cost x)
    (miss : ∀ x, P.m<a.K.degree x → ¬0<a.K.W h x → ¬0<a.K.W j x → 1≤cost x)
    (idx : Atom τ) (neither : ¬((roleSample τ P).mark idx).kind=.mixed ∧
      ¬((roleSample τ P).mark idx).kind=.wing) (highScore : P.β<3*P.t) :
    a.K.W bot j ≤ ((roleSample τ P).mark idx).total cost := by
  let z := (roleSample τ P).mark idx
  have ng : a.K.degree z.i≠P.D := fun hi =>
    ((kindFacts (P := P) idx.1.val idx.2).2.mpr hi).elim neither.1 neither.2
  have roots := orientedInfo a P idx.1.val idx.2
  have nt : ¬(oriented a P idx.1.val idx.2).hits (fun x => a.K.degree x=P.D) := fun hit => ng (roots.2.2.1 hit)
  have nj : a.K.degree z.j≠P.D := fun eqn => nt (.inr (.inl eqn))
  have nl : a.K.degree z.l≠P.D := fun eqn => nt (.inr (.inr eqn))
  have nb : ¬(oriented a P idx.1.val idx.2).hits (fun x => a.K.degree x=P.m) := fun hit =>
    nt ((roots.1.mem _).mpr (d.noBottomOnly _ idx.1.property ((roots.1.mem _).mp hit)))
  have ni' : a.K.degree z.i≠P.m := fun eqn => nb (.inl eqn)
  have nj' : a.K.degree z.j≠P.m := fun eqn => nb (.inr (.inl eqn))
  have nl' : a.K.degree z.l≠P.m := fun eqn => nb (.inr (.inr eqn))
  have geom := atomGeom d idx
  have sum : a.K.degree z.i+a.K.degree z.j+a.K.degree z.l=a.β := geom.2.trans d.cap.symm
  have ij {u} := @omitted a z.i z.j z.l u geom.1.1 sum
  have il {u} := @omitted a z.i z.l z.j u geom.1.2.1 (by grind only)
  have jl {u} := @omitted a z.j z.l z.i u geom.1.2.2 (by grind only)
  have bi := d.box z.i; have bj := d.box z.j; have bl := d.box z.l
  have dn := hj.1; have dj := hj.2.1
  have upper := (a.K.box bot j).2
  have cn := non z.i; have cm := non z.j; have cl := non z.l
  apply Rat.not_lt.mp; intro fail
  change cost z.i+cost z.j+cost z.l < a.K.W bot j at fail
  have forced (x) (low : P.m < a.K.degree x) (small : cost x<a.K.W bot j) (no : ¬0<a.K.W j x) :
      0<a.K.W h x ∧ a.K.degree x<P.t := by
    have hit : 0<a.K.W h x := Classical.byContradiction (fun nh => by have := miss x low nh no; grind only)
    have bound := stepTopContact d hs below dn hit
    refine ⟨hit,Rat.not_le.mp (fun rev => ?_)⟩
    have eqn := Rat.le_antisymm bound rev
    have charge := min h x ⟨dn,eqn,hit⟩
    have := spoke x; grind only
  have fi := forced z.i (by grind only) (by grind only)
  have fj := forced z.j (by grind only) (by grind only)
  have fl := forced z.l (by grind only) (by grind only)
  have hij := @ij h; have hil := @il h; have hjl := @jl h
  have jij := @ij j; have jil := @il j; have jjl := @jl j
  have bet := d.cap
  by_cases ai : 0<a.K.W j z.i <;> by_cases aj : 0<a.K.W j z.j <;>
    by_cases al : 0<a.K.W j z.l <;> grind only

/-- C.1 on each constructed atom. A fully covered neither atom has at most
one top hit, and two bridge hits force the opposite degree up to `t`.
We minimize the *sum on occupied pairs*, not either spoke separately. -/
theorem finiteSpokeFloor (d : StepPremises a P τ bot) (hs : 0<P.s) (below : a.β<3/2)
    {h j : Fin a.n} (hj : HJ a P h j) (min : ∀ u v, HJ a P u v →
      a.K.W bot h+a.K.W bot j≤a.K.W bot u+a.K.W bot v) {η : Rat} (ηn : 0≤η) :
    SpokeSlotFloor P (stepObserved τ P h bot) (roleSample τ P).mark (atomMoment τ).asTests
      (bottomLevel a P.m) (a.K.W j) (a.K.W bot h) (a.K.W bot j) η := by
  let L := bottomLevel a P.m
  let cost := fun i => a.K.W bot i+offGap L (a.K.W h) (a.K.W j) i
  have opposite : a.K.degree h+a.K.degree j+P.m=a.β := by rw [hj.1,hj.2.1,d.cap]; exact P.identities.1.symm
  have nonGap (x) : 0≤offGap L (a.K.W h) (a.K.W j) x := by
    unfold offGap; split
    · exact Rat.le_refl
    · next no =>
      have neq : a.K.degree x≠P.m := fun eqn => no (decide_eq_true eqn)
      have := exteriorAt a hj.2.2 opposite (show P.m<a.K.degree x by have := (d.box x).1; grind only)
      grind only
  have spoke (i) : a.K.W bot i≤cost i := by have := nonGap i; dsimp only [cost]; grind only
  have pos (i) : 0≤cost i := Std.le_trans (a.K.box bot i).1 (spoke i)
  have miss (x) (low : P.m<a.K.degree x) (nh : ¬0<a.K.W h x) (nj : ¬0<a.K.W j x) : 1≤cost x := by
    have out : L x=false := decide_eq_false (fun eqn => (Rat.ne_of_gt low) eqn)
    have := a.K.box h x; have := a.K.box j x; have := (a.K.box bot x).1
    dsimp only [cost,offGap]; simp only [out,Bool.false_eq_true,ite_false]; grind only
  refine ⟨fun _ => True,fullSection _,?_⟩
  intro idx _
  let z := (roleSample τ P).mark idx
  change (a.K.W bot h+a.K.W bot j)*z.kind.b+a.K.W bot h*z.kind.Q+
    (if high P then a.K.W bot j else 0)*z.kind.w-η≤z.total cost
  have geom := atomGeom d idx
  have sum : a.K.degree z.i+a.K.degree z.j+a.K.degree z.l=P.β := geom.2
  have ident := P.identities.1
  have i0 := pos z.i; have j0 := pos z.j; have l0 := pos z.l
  by_cases mix : z.kind=.mixed
  · obtain ⟨top,bt⟩ := (kindFacts (P := P) idx.1.val idx.2).1.mp mix
    change a.K.degree z.i=P.D at top
    change a.K.degree z.l=P.m at bt
    have both : HJ a P z.i z.j := ⟨top,by grind only,geom.1.1⟩
    have := min _ _ both; have := spoke z.i; have := spoke z.j
    simp only [mix,Kind.b,Kind.Q,Kind.w,Mark.total]; grind only
  by_cases wing : z.kind=.wing
  · have H := (kindFacts (P := P) idx.1.val idx.2).2.mp (.inr wing)
    change a.K.degree z.i=P.D at H
    have bound : a.K.W bot h≤cost z.i := by
      by_cases ji : 0<a.K.W j z.i
      · rw [a.K.symm j z.i] at ji
        have := min z.i j ⟨H,hj.2.1,ji⟩; have := spoke z.i; grind only
      · have nh : ¬0<a.K.W h z.i := by
          intro hit; have := stepTopContact d hs below hj.1 hit; have := d.interior.tD; grind only
        have low : P.m<a.K.degree z.i := by have := d.interior.mt; have := d.interior.tD; grind only
        exact Std.le_trans (a.K.box bot h).2 (miss _ low nh ji)
    simp only [wing,Kind.b,Kind.Q,Kind.w,Mark.total]; grind only
  have w : (z.kind.b : Rat)=0 ∧ (z.kind.Q : Rat)=0 ∧ (z.kind.w : Rat)=1 := by
    cases e : z.kind <;> simp only [e,Kind.b,Kind.Q,Kind.w] at mix wing ⊢ <;> grind only
  rw [w.1,w.2.1,w.2.2]
  split
  · next hi =>
    have highScore : P.β<3*P.t := @_root_.of_decide_eq_true _ (Classical.propDecidable _) hi
    have := neitherBill d hs below hj min cost pos spoke miss idx ⟨mix,wing⟩ highScore
    change a.K.W bot j≤z.total cost at this; grind only
  · dsimp only [Mark.total]; grind only

/-- In the finite case the joint minimum is attained. Constant probes work
at every accuracy; their bottom integrals use the original vertex measure. -/
theorem stepApproachingProbes (d : StepPremises a P τ bot) (hs : 0<P.s) (below : a.β<3/2)
    {h j : Fin a.n} (hj : HJ a P h j) (min : ∀ u v, HJ a P u v →
      a.K.W bot h+a.K.W bot j≤a.K.W bot u+a.K.W bot v)
    (twins : ∀ l, a.K.degree l=P.m → ∀ u, a.K.W l u=a.K.W bot u) :
    ApproachingProbes P (stepObserved τ P h bot) (roleSample τ P).mark
      (finiteVertexRawMoment (F := Rat) a.pos).asTests (atomMoment τ).asTests a.K.W
      (bottomLevel a P.m) (a.K.W bot h) (a.K.W bot j) := by
  let o := stepObserved τ P h bot
  let M := roleSample τ P
  let μ := finiteVertexRawMoment (F := Rat) a.pos
  let L := bottomLevel a P.m
  obtain ⟨g,marg,roles⟩ := stepGraphonTests d hs below h hj.1
  have bp := bottomPaidFromMarks (p := P) marg L roles g.mixed
    (show Measured μ.asTests _ from ⟨_,rfl⟩)
  have restricted (u) : μ.asTests.has (onBottom L (fun i => τ.price i*a.K.W u i)) (P.b*a.K.W bot u) := by
    have eqn (i) : onBottom L (fun i => τ.price i*a.K.W u i) i =
        a.K.W bot u * onBottom L τ.price i := by
      unfold onBottom; cases b : L i with
      | true =>
        simp only [ite_true]; rw [a.K.symm u i,twins i (of_decide_eq_true b) u,Rat.mul_comm]
      | false => simp only [Bool.false_eq_true,ite_false,Rat.mul_zero]
    change μ.val _ = _
    rw [funext eqn,μ.scale,show μ.val (onBottom L τ.price)=P.b from bp,Rat.mul_comm]
  intro η ηp
  refine ⟨h,j,a.K.W bot h,a.K.W bot j,_,M.n,M.φ,M.PQ o.deg,M.Pn o.deg,g,hj.2.2,hj.1,hj.2.1,
    ⟨(a.K.box bot h).1,(a.K.box bot h).2,(a.K.box bot j).1,(a.K.box bot j).2⟩,by grind only,
    restricted h,restricted j,(paidRow d j).trans (congrArg (·-P.c) hj.2.1),
    fun _ => True,fullSection _,?_,finiteSpokeFloor d hs below hj min (Rat.le_of_lt ηp)⟩
  intro i _ out
  have neq : a.K.degree i≠P.m := of_decide_eq_false out
  exact exteriorAt a hj.2.2 (by rw [hj.1,hj.2.1,d.cap]; exact P.identities.1.symm)
    (by have := (d.box i).1; grind only)

private noncomputable def cutMoment {I : Type} (μ : Moment I Rat) (p : I → Prop) :
    Moment {i // p i} Rat := by
  classical
  exact {
    val := fun f => μ.val (fun i => if h : p i then f ⟨i,h⟩ else 0)
    add := by intro f g; rw [← μ.add]; congr 1; funext i; split <;> grind only
    scale := by intro c f; rw [← μ.scale]; congr 1; funext i; split <;> grind only
    mono := by intro f g le; apply μ.mono; intro i; split <;> first | apply le | exact Rat.le_refl }

private def prodMoment {I J : Type} (μ : Moment I Rat) (ν : Moment J Rat) : Moment (I × J) Rat where
  val f := μ.val (fun i => ν.val (fun j => f (i,j)))
  add f g := by simp only [ν.add,μ.add]
  scale c f := by simp only [ν.scale,μ.scale]
  mono le := μ.mono (fun i => ν.mono (fun j => le (i,j)))

private def lsumRat {I : Type} (f : I → Rat) : List I → Rat
  | [] => 0
  | i::l => f i+lsumRat f l

private theorem sumList (f : Fin n → Rat) : lsumRat f (List.finRange n)=fsum f := by
  unfold fsum; generalize List.finRange n=l; induction l with
  | nil => rfl
  | cons h t ih => exact congrArg (f h+·) ih

private theorem swapSum {I : Type} (μ : Moment I Rat) (f : I → Fin n → Rat) :
    μ.val (fun i => fsum (f i))=fsum (fun j => μ.val (fun i => f i j)) := by
  simp only [← sumList]
  generalize List.finRange n=l
  induction l with
  | nil => rw [show (fun i : I => lsumRat (f i) [])=(fun _ => 0) from rfl,μ.constVal]; grind only [lsumRat]
  | cons j l ih => dsimp only [lsumRat]; rw [μ.add,ih]

private def pushed {I : Type} (μ : Moment I Rat) (p : I → Fin n) (u : Fin n) :=
  μ.val (fun i => if p i=u then (1 : Rat) else 0)

private theorem pushVal {I : Type} (μ : Moment I Rat) (p : I → Fin n) (f : Fin n → Rat) :
    μ.val (fun i => f (p i))=fsum (fun u => pushed μ p u*f u) := by
  have expand (i : I) := (fsum_indicator_mul (p i) f).symm
  rw [funext expand,swapSum]
  apply fsum_congr; intro u
  have comm (i : I) := Rat.mul_comm (if p i=u then (1 : Rat) else 0) (f u)
  rw [funext comm,μ.scale,Rat.mul_comm]; rfl

private theorem swapSlot {I J : Type} (μ : Moment I Rat) (ν : Moment J Rat) (p : I → Fin n)
    (f : Fin n → J → Rat) :
    μ.val (fun i => ν.val (f (p i)))=ν.val (fun j => μ.val (fun i => f (p i) j)) := by
  rw [pushVal μ p (fun u => ν.val (f u))]
  have expand (j : J) := pushVal μ p (fun u => f u j)
  rw [funext expand,swapSum]
  exact fsum_congr (fun u => (ν.scale _ _).symm)

private noncomputable def topMoment {I X : Type} (M : Sample I X Rat) : Moment (TopIx M.mark) Rat :=
  cutMoment M.ν _
private noncomputable def neitherMoment {I X : Type} (M : Sample I X Rat) : Moment (NeitherIx M.mark) Rat :=
  cutMoment M.ν _

private theorem roleSplit {I X : Type} (M : Sample I X Rat) (f : I → Rat) :
    M.ν.val f=(topMoment M).val (fun i => f i.val)+(neitherMoment M).val (fun i => f i.val) := by
  dsimp only [topMoment,neitherMoment,cutMoment]; rw [← M.ν.add]
  congr 1; funext i; split <;> split <;> grind only

private theorem roleMasses (d : StepPremises a P τ bot) :
    (topMoment (roleSample τ P)).mass=P.a ∧ (neitherMoment (roleSample τ P)).mass=P.w := by
  let M := roleSample τ P
  have w : (neitherMoment M).mass=P.w := by
    refine Eq.trans ?_ d.neither
    apply congrArg M.ν.val; funext i
    dsimp only [Moment.mass,neitherMoment,cutMoment]
    split <;> cases e : (M.mark i).kind <;> dsimp only [Kind.w] <;> grind only
  have spl := roleSplit M (fun _ => 1)
  change M.ν.mass=(topMoment M).mass+(neitherMoment M).mass at spl
  rw [roleSampleMass,w] at spl; dsimp only [State.a]; exact ⟨by grind only,w⟩

private def midTest (a : NormalizedCandidate) (P : State Rat) (z : Mark (Fin a.n))
    (f : Fin a.n → Rat) (upper : Bool) : Rat :=
  if (z.kind=.mixed ∨ z.kind=.wing) ∧ a.K.degree z.j=(P.m+P.t)/2 then f (if upper then z.j else z.l) else 0

private theorem flipMid (d : StepPremises a P τ bot) (v : Slots (Fin a.n)) (hit : 0<τ.wt v.i v.j v.l)
    (f : Fin a.n → Rat) (coin : Bool) :
    midTest a P (label a P v coin) f true=midTest a P (label a P v (!coin)) f false := by
  let r := v.rootFirst (fun i => a.K.degree i=P.D) (bridgeSite a P)
  have alt (c b : Bool) :
      midTest a P (label a P v c) f b =
        if a.K.degree r.i=P.D ∧ a.K.degree (r.sortPair a.K.degree c).j=(P.m+P.t)/2
        then f (if b then (r.sortPair a.K.degree c).j else (r.sortPair a.K.degree c).l) else 0 := by
    have top := (kindFacts (P := P) v c).2
    have first : (label a P v c).i=r.i := (Slots.sortInfo r _ c).2.1
    unfold midTest
    simp only [top,first]
    rfl
  rw [alt,alt]
  have sc := (Slots.rootInfo v (fun i => a.K.degree i=P.D) (bridgeSite a P)).1.test a.K.degree
  have sum : a.K.degree r.i+a.K.degree r.j+a.K.degree r.l=P.β :=
    sc.trans ((τ.supported _ _ _ hit).2.trans d.cap)
  have ident := P.identities.1
  cases coin <;> dsimp only [Slots.sortPair,Slots.flip,Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false] <;> repeat' split <;> grind only

private theorem midIntegral (d : StepPremises a P τ bot) (h : Fin a.n) (f : Fin a.n → Rat) :
    let M := roleSample τ P
    let o := stepObserved τ P h bot
    let T := topMoment M
    T.val (fun i => if tied P o (M.mark i.val) then f (M.mark i.val).j else 0) =
    T.val (fun i => if tied P o (M.mark i.val) then f (M.mark i.val).l else 0) := by
  let M := roleSample τ P
  let o := stepObserved τ P h bot
  have cut (b : Bool) :
      (topMoment M).val (fun i => if tied P o (M.mark i.val) then
        f (if b then (M.mark i.val).j else (M.mark i.val).l) else 0) =
      M.ν.val (fun i => midTest a P (M.mark i) f b) := by
    apply congrArg M.ν.val; funext i
    dsimp only [topMoment,cutMoment,midTest,tied]
    split
    · next top =>
      by_cases eqn : a.K.degree (M.mark i).j=(P.m+P.t)/2 <;> simp [top,eqn,o,stepObserved]
    · next no => simp [no]
  have swap : M.ν.val (fun i => midTest a P (M.mark i) f true)=
      M.ν.val (fun i => midTest a P (M.mark i) f false) := by
    apply cubeCongr; intro i j l
    change τ.wt i j l*splitAtom τ _ i j l=τ.wt i j l*splitAtom τ _ i j l
    dsimp only [splitAtom]; split
    · next hit =>
      have one := flipMid d ⟨i,j,l⟩ hit f false; have two := flipMid d ⟨i,j,l⟩ hit f true
      change τ.wt i j l*((midTest a P (label a P ⟨i,j,l⟩ false) f true+
        midTest a P (label a P ⟨i,j,l⟩ true) f true)/2)=_
      rw [one,two,Rat.add_comm]; rfl
    · rfl
  exact (cut true).trans (swap.trans (cut false).symm)

private theorem crossGeometry (d : StepPremises a P τ bot) (h : Fin a.n)
    (x : TopIx (roleSample τ P).mark) (v : NeitherIx (roleSample τ P).mark) :
    let M := roleSample τ P; let o := stepObserved τ P h bot
    let z := M.mark x.val; let y := M.mark v.val
    y.total (a.K.W z.i) ≤ 1 ∧ forwardCap P o a.K.W z.j y ∧ reverseCap P o a.K.W z y := by
  let M := roleSample τ P; let z := M.mark x.val; let y := M.mark v.val
  have top : a.K.degree z.i=P.D := (kindFacts (P := P) x.val.1.val x.val.2).2.mp x.property
  have nt : a.K.degree y.i≠P.D := fun hit =>
    ((kindFacts (P := P) v.val.1.val v.val.2).2.mpr hit).elim v.property.1 v.property.2
  have no : ¬(oriented a P v.val.1.val v.val.2).hits (fun i => a.K.degree i=P.D) :=
    fun hit => nt ((orientedInfo a P _ _).2.2.1 hit)
  have nj : a.K.degree y.j≠P.D := fun eqn => no (.inr (.inl eqn))
  have nl : a.K.degree y.l≠P.D := fun eqn => no (.inr (.inr eqn))
  have geom := atomGeom d v.val
  have sum : a.K.degree y.i+a.K.degree y.j+a.K.degree y.l=a.β := geom.2.trans d.cap.symm
  have ij := @omitted a y.i y.j y.l z.i geom.1.1 sum
  have il := @omitted a y.i y.l y.j z.i geom.1.2.1 (by grind only)
  have jl := @omitted a y.j y.l y.i z.i geom.1.2.2 (by grind only)
  have single : y.total (a.K.W z.i)≤1 := by
    have := (d.box y.i).2; have := (d.box y.j).2; have := (d.box y.l).2
    have := a.K.box z.i y.i; have := a.K.box z.i y.j; have := a.K.box z.i y.l
    dsimp only [Mark.total]; by_cases x1 : 0<a.K.W z.i y.i <;> by_cases x2 : 0<a.K.W z.i y.j <;>
      by_cases x3 : 0<a.K.W z.i y.l <;> grind only
  have cap (u v' k) (e : 0<a.K.W u v') (over : P.β<a.K.degree k+a.K.degree u+a.K.degree v') :=
    pairCap a e (z := k) (by rw [d.cap]; exact over)
  refine ⟨single,⟨cap _ _ _ geom.1.1,cap _ _ _ geom.1.2.1,cap _ _ _ geom.1.2.2⟩,?_⟩
  intro k _ over
  change P.β<a.K.degree k+P.D+a.K.degree z.j at over
  rw [← top] at over
  have r := cap _ _ k (atomGeom d x.val).1.1 over
  rw [a.K.symm k z.i,a.K.symm k z.j] at r; exact r

/-- The two product measures are honest restrictions and products of the
same atomic measure. The midpoint cancellation uses the orientation bit
after integration, not equality of rows of two equal-degree vertices. -/
theorem stepProductTests (d : StepPremises a P τ bot) (hs : 0<P.s) (below : a.β<3/2)
    (bp : 0<P.b) (h : Fin a.n) (dh : a.K.degree h=P.D) :
    ProductTests P (stepObserved τ P h bot) (roleSample τ P).mark (atomMoment τ).asTests a.K.W := by
  let M := roleSample τ P; let o := stepObserved τ P h bot
  let T := topMoment M; let N := neitherMoment M
  let tt := prodMoment T T; let tw := prodMoment T N
  let X := TopIx M.mark
  let Y := NeitherIx M.mark
  let z := fun x : X => M.mark x.val
  let y := fun v : Y => M.mark v.val
  let H := fun x => (z x).i; let U := fun x => (z x).j; let L := fun x => (z x).l
  let W := a.K.W
  have dt (x : X) : a.K.degree (H x)=P.D :=
    (kindFacts (P := P) x.val.1.val x.val.2).2.mp x.property
  have hh (i j : X) : W (H i) (H j)=0 := by
    apply Rat.le_antisymm _ (a.K.box _ _).1
    apply Rat.not_lt.mp; intro hit
    exact (Rat.not_le.mpr d.interior.tD) ((dt j) ▸ stepTopContact d hs below (dt i) hit)
  have masses := roleMasses d
  have mt : T.mass=P.a := masses.1
  have mn : N.mass=P.w := masses.2
  have tests := (stepGraphonTests d hs below h dh).1
  have ap : 0<P.a := by have q := (wingRows tests).1; dsimp only [State.Q,State.a] at q ⊢; grind only
  let cross := fun (q : X×X) => crossHU W (z q.1) (z q.2)+W (U q.1) (U q.2)-W (L q.1) (L q.2)
  let signed := fun (e : Mark (Fin a.n)) (v : Mark (Fin a.n)) => v.total (W e.i)+v.total (W e.j)-v.total (W e.l)
  let other := fun (q : X×Y) => signed (z q.1) (y q.2)
  have symmetry (f g : X → Fin a.n) :
      tt.val (fun q => W (f q.1) (g q.2))=tt.val (fun q => W (g q.1) (f q.2)) := by
    refine (swapSlot T T f (fun u j => W u (g j))).trans ?_
    change T.val _ = T.val (fun j => T.val (fun i => W (g j) (f i)))
    apply congrArg T.val; funext i; apply congrArg T.val; funext j; exact a.K.symm _ _
  have reduced : tt.val (fun q => signed (z q.1) (z q.2)) = tt.val cross := by
    change tt.val (fun q => (W (H q.1) (H q.2)+W (H q.1) (U q.2)+W (H q.1) (L q.2))+
      (W (U q.1) (H q.2)+W (U q.1) (U q.2)+W (U q.1) (L q.2))-
      (W (L q.1) (H q.2)+W (L q.1) (U q.2)+W (L q.1) (L q.2))) =
      tt.val (fun q => W (H q.1) (U q.2)+W (U q.1) (H q.2)+W (U q.1) (U q.2)-W (L q.1) (L q.2))
    simp only [hh,tt.sub,tt.add,tt.constVal,Rat.zero_mul]
    rw [symmetry H L,symmetry U L]; grind only
  have paid (u) : M.ν.val (fun i => (M.mark i).total (W u))=a.K.degree u-P.c :=
    (roleSampleMarginal τ P _).trans (paidRow d u)
  have rows (x : X) : M.ν.val (fun i => signed (z x) (M.mark i)) =
      a.K.degree (H x)-P.c+a.K.degree (U x)-a.K.degree (L x) := by
    simp only [signed,M.ν.sub,M.ν.add,paid]; dsimp only [H,U,L]; grind only
  have splitRows : M.ν.val (fun i => signedTest o P (M.mark i)) = tt.val cross+tw.val other := by
    have cut : M.ν.val (fun i => signedTest o P (M.mark i)) =
        T.val (fun x => a.K.degree (H x)-P.c+a.K.degree (U x)-a.K.degree (L x)) := by
      apply congrArg M.ν.val; funext i
      dsimp only [T,topMoment,cutMoment,signedTest,o,stepObserved,H,U,L,z]
      split <;> cases e : (M.mark i).kind <;> simp only [Kind.b,Kind.Q] <;> grind only
    rw [cut,← funext rows]
    have split (x : X) := roleSplit M (fun i => signed (z x) (M.mark i))
    rw [funext split,T.add]
    exact congrArg (·+tw.val other) reduced
  let A := fun u => T.val (fun x => W u (H x))
  let Δ := fun u => 1-A u/P.a
  have area (u) : P.a*Δ u=P.a-A u := by
    have := Rat.div_mul_cancel (a := A u) (Rat.ne_of_gt ap); dsimp only [Δ]; grind only
  have db (u) : 0≤Δ u := by
    have lo := T.mono (f := fun x => W u (H x)) (g := fun _ => 1) (fun x => (a.K.box _ _).2)
    change A u≤T.mass at lo; rw [mt] at lo
    apply Rat.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_left neg ap; have := area u; grind only
  have off (x v : X) (guard : (tied P o (z x) && tied P o (z v))=false) :
      W (U x) (U v)≤Δ (U x)+Δ (U v) := by
    have mid (i : X) : P.m+P.t≤2*a.K.degree (U i) := by
      have order : a.K.degree (L i)≤a.K.degree (U i) := (orientedInfo a P i.val.1.val i.val.2).2.1
      have sum : a.K.degree (H i)+a.K.degree (U i)+a.K.degree (L i)=P.β := (atomGeom d i.val).2
      rw [dt] at sum; have := P.identities.1; grind only
    have strict : a.β<P.D+a.K.degree (U x)+a.K.degree (U v) := by
      apply Rat.not_le.mp; intro small
      have xlo := mid x; have vlo := mid v; have id := P.identities.1; rw [d.cap] at small
      have xeq : o.deg (z x).j=(P.m+P.t)/2 := (by change a.K.degree (U x)=_; grind only)
      have veq : o.deg (z v).j=(P.m+P.t)/2 := (by change a.K.degree (U v)=_; grind only)
      simp only [tied,xeq,veq,decide_true,Bool.and_self] at guard; contradiction
    by_cases occ : 0<W (U x) (U v)
    · have cover (i : X) : W (U x) (H i)+W (U v) (H i)≤1 := by
        have zero := pairCap a occ (z := H i) (by rw [dt]; exact strict)
        rw [a.K.symm (H i) (U x),a.K.symm (H i) (U v)] at zero
        have := a.K.box (U x) (H i); have := a.K.box (U v) (H i)
        change a.K.W (U x) (H i)+a.K.W (U v) (H i)≤1
        by_cases e1 : 0<a.K.W (U x) (H i) <;> by_cases e2 : 0<a.K.W (U v) (H i) <;> try grind only
        have := OrderedRing.mul_pos e1 e2; grind only
      have total := T.mono cover; rw [T.add] at total
      change A (U x)+A (U v)≤T.mass at total; rw [mt] at total
      have one : 1≤Δ (U x)+Δ (U v) := by
        apply Rat.not_lt.mp; intro neg; have := OrderedRing.mul_lt_mul_of_pos_left neg ap
        have := area (U x); have := area (U v); grind only
      exact Rat.le_trans (a.K.box _ _).2 one
    · have := db (U x); have := db (U v); grind only
  have anchor :
      tt.val (fun q => crossHU W (z q.1) (z q.2)+Δ (U q.1)+Δ (U q.2))=2*P.a*P.a := by
    have row (x : X) : A (U x)+P.a*Δ (U x)=P.a := by have := area (U x); grind only
    have average := congrArg T.val (funext row)
    rw [T.add,T.scale,T.constVal,mt] at average
    have fst : tt.val (fun q => Δ (U q.1))=P.a*T.val (fun x => Δ (U x)) := by
      change T.val (fun i => T.val (fun _ => Δ (U i)))=_
      simp only [T.constVal,mt]; rw [← T.scale]; congr 1; funext i; exact Rat.mul_comm _ _
    have snd : tt.val (fun q => Δ (U q.2))=P.a*T.val (fun x => Δ (U x)) := by
      change T.val (fun _ => T.val (fun i => Δ (U i)))=_
      rw [T.constVal,mt,Rat.mul_comm]
    change tt.val (fun q => (W (H q.1) (U q.2)+W (U q.1) (H q.2))+Δ (U q.1)+Δ (U q.2))=_
    rw [tt.add,tt.add,tt.add,fst,snd,symmetry H U]
    change T.val (fun x => A (U x))+T.val (fun x => A (U x))+_+_=_
    grind only
  let tie := fun x : X => tied P o (z x)
  have mid (f : Fin a.n → Rat) : T.val (fun x => if tie x then f (U x) else 0)=
      T.val (fun x => if tie x then f (L x) else 0) := midIntegral d h f
  have square (f : X → Fin a.n) :
      tt.val (fun q => if tie q.1 && tie q.2 then W (f q.1) (f q.2) else 0) =
      T.val (fun x => if tie x then T.val (fun v => if tie v then W (f x) (f v) else 0) else 0) := by
    change T.val (fun x => T.val (fun v => if tie x && tie v then W (f x) (f v) else 0))=_
    apply congrArg T.val; funext x; cases tie x <;> simp [T.constVal]
  have tiedSq : tt.val (fun q => if tie q.1 && tie q.2 then W (U q.1) (U q.2) else 0)=
      tt.val (fun q => if tie q.1 && tie q.2 then W (L q.1) (L q.2) else 0) := by
    rw [square,square]
    have inner (u : Fin a.n) := mid (W u)
    simp only [inner]; exact mid (fun u => T.val (fun v => if tie v then W u (L v) else 0))
  have midOther (f : X → Fin a.n) :
      tw.val (fun q => if tie q.1 then (y q.2).total (W (f q.1)) else 0)=
      T.val (fun x => if tie x then N.val (fun v => (y v).total (W (f x))) else 0) := by
    change T.val (fun x => N.val (fun v => if tie x then (y v).total (W (f x)) else 0))=_
    apply congrArg T.val; funext x; cases tie x <;> simp [N.constVal]
  have tiedW : tw.val (fun q => if tie q.1 then (y q.2).total (W (U q.1)) else 0)=
      tw.val (fun q => if tie q.1 then (y q.2).total (W (L q.1)) else 0) := by
    rw [midOther,midOther]; exact mid (fun u => N.val (fun v => (y v).total (W u)))
  exact ⟨X×X,X×Y,tt.asTests,tw.asTests,Prod.fst,Prod.snd,Prod.fst,Prod.snd,Δ,tt.val cross,tw.val other,
    _,_,db,splitRows,rfl,anchor,rfl,tiedSq.symm,fun q => off q.1 q.2,
    (show tw.val (fun _ => 1)=P.a*P.w by
      change T.val (fun _ => N.mass)=_; rw [T.constVal,mt,mn,Rat.mul_comm]),
    rfl,rfl,tiedW.symm,fun q => crossGeometry d h q.1 q.2⟩

/-- The finite row assembler separates the ordinary branch assumptions from
the independent-pair integration needed by the spread row. -/
theorem stepRowsOfProducts (d : StepPremises a P τ bot) (hs : 0<P.s) (bp : 0<P.b)
    (score : MasterGlue.TopScore P.β) (band : Band) (membership : InBand band P.s P.w)
    (twins : ∀ l, a.K.degree l=P.m → ∀ u, a.K.W l u=a.K.W bot u)
    (edgePrices : ∀ u v, 0<a.K.W u v → τ.price u+τ.price v≤1)
    (cheap : Bool) (cheapTop : cheap=true → ∀ u, a.K.degree u=P.D → τ.price u≤P.A)
    (products : ∀ h, a.K.degree h=P.D →
      ProductTests P (stepObserved τ P h bot) (roleSample τ P).mark (atomMoment τ).asTests a.K.W) :
    ((if band=.b0 then 3/500 else 1/100)*P.s≤P.w ∧ (band=.b0 → P.w≤(1/100)*P.s)) ∧
      ∃ h j, HJ a P h j ∧ UniversalRows P cheap (a.K.W bot h) (a.K.W bot j)
        ((roleSample τ P).PQ a.K.degree) (fmean (lowDensity P (stepObserved τ P h bot))) := by
  obtain ⟨h,j,hj,min⟩ := finiteMinimumHJ d bp
  let μ := finiteVertexRawMoment (F := Rat) a.pos
  let M := roleSample τ P
  let o := stepObserved τ P h bot
  let L := bottomLevel a P.m
  have below : a.β<3/2 := by rw [d.cap]; have := score.2; grind only
  obtain ⟨g,marg,roles⟩ := stepGraphonTests d hs below h hj.1
  have measured (f : Fin a.n → Rat) : Measured μ.asTests f := ⟨_,rfl⟩
  have low : μ.asTests.has (lowDensity P o) (fmean (lowDensity P o)) := rfl
  have bm := bottomPaidFromMarks (p := P) marg L roles g.mixed (measured _)
  have near := stepApproachingProbes d hs below hj min twins
  have sat (i) (eqn : L i=true) : o.price i=P.q := d.saturated i (of_decide_eq_true eqn)
  have pairs : PairPrices o M.mark := fun i =>
    let e := (atomGeom d i).1
    ⟨edgePrices _ _ e.1,edgePrices _ _ e.2.1,edgePrices _ _ e.2.2⟩
  have mixed (i) (k : (M.mark i).kind=.mixed) : o.deg (M.mark i).j=P.t ∧ o.price (M.mark i).j≤P.A ∧
      o.price (M.mark i).i≤P.A := by
    let z := M.mark i
    obtain ⟨ht,bt⟩ := (kindFacts (P := P) i.1.val i.2).1.mp k
    change a.K.degree z.i=P.D at ht
    change a.K.degree z.l=P.m at bt
    have sc : a.K.degree z.i+a.K.degree z.j+a.K.degree z.l=P.β := (atomGeom d i).2
    have p := pairs i; change _ ∧ o.price z.i+o.price z.l≤1 ∧ o.price z.j+o.price z.l≤1 at p
    have bl : o.price z.l=P.q := d.saturated _ bt
    have id := P.identities.1
    change a.K.degree z.j=P.t ∧ o.price z.j≤P.A ∧ o.price z.i≤P.A
    dsimp only [State.A]; grind only
  have topCheap : TopCheap P o M.mark cheap := by
    intro i hit
    rcases hit with mix|⟨guard,wing⟩
    · exact (mixed i mix).2.2
    · exact cheapTop guard _ ((kindFacts (P := P) i.1.val i.2).2.mp (.inr wing))
  have opp : a.K.degree h+a.K.degree j+P.m=a.β := by rw [hj.1,hj.2.1,d.cap]; exact P.identities.1.symm
  have pay := occupiedPayments (p := P) (o := o) g.one g.price (fun _ => True) (fullSection _)
    (fun i _ => g.vertex.price i) g.top g.paidTop (a.K.W j)
    ((stepKernel_degree_eq_fmean a.K j).symm.trans hj.2.1)
    ((paidRow d j).trans (congrArg (·-P.c) hj.2.1)) L (fun i _ => sat i) bm
    (fun i _ no => exteriorAt a hj.2.2 opp (by
      have ni : a.K.degree i≠P.m := of_decide_eq_false no
      have := (d.box i).1; grind only))
    (fun i _ => ⟨(a.K.box h i).2,(a.K.box j i).2⟩)
  have dlo := score.1; have dhi := score.2; dsimp only [State.β] at dlo dhi
  obtain ⟨r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r20,r21⟩ :=
    physicalRows g marg (by grind only) (by grind only) pay.1 pay.2
  obtain ⟨r15,r16,r17,r18⟩ := densityRows g
  obtain ⟨r22,r23,r25⟩ := gammaRows g
  obtain ⟨uv,r30,r31,r32⟩ := spokeLimitRows g marg a.K.W L (fun i hi => (roles i).2.2.mpr hi) bm near
  obtain ⟨r26,r27,r28,r29⟩ := spokeConsequences g uv r30 r31 r32
  obtain ⟨r35,r36,r37⟩ := ordinaryLimitRows g marg cheap topCheap pairs (fun i k => (mixed i k).2.1) a.K.W L
    roles (fun _ b => of_decide_eq_true b) sat bm low near (measured _) (measured _) (fun _ => measured _)
  have wing (i) (_ : (M.mark i).kind=.wing) := (pairs i).2.2
  have r39 := spreadFromProducts g (fun i k => (mixed i k).1) a.K.W a.K.box (products h hj.1)
  have all := fullClipRows g
  have bands := bandRows band membership
  exact ⟨⟨bands.1,bands.2.1⟩,h,j,hj,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,
    (middleRow P).1,r20,r21,r22,r23,excessRow g,r25,r26,r27,r28,r29,r30,r31,r32,(lowRows g low).2.1,
    missRateRow g marg pairs cheap topCheap low (measured _),r35,r36,r37,(wingRows g).2.2,r39,wingDeficitRow g wing,
    rawWingRow g marg low (measured _) (fun i hi => ⟨(mixed i hi).1,(mixed i hi).2.1⟩) wing,(halfClipRows g).2,
    all.2.1,all.2.2,spreadClipRow g r39⟩

/-- On one selected finite step kernel, all measures, product tests,
regular sections, and joint probe coordinates are produced, not supplied. -/
theorem stepUniversalRows (d : StepPremises a P τ bot) (hs : 0<P.s) (bp : 0<P.b)
    (score : MasterGlue.TopScore P.β) (band : Band) (membership : InBand band P.s P.w)
    (twins : ∀ l, a.K.degree l=P.m → ∀ u, a.K.W l u=a.K.W bot u)
    (edgePrices : ∀ u v, 0<a.K.W u v → τ.price u+τ.price v≤1)
    (cheap : Bool) (cheapTop : cheap=true → ∀ u, a.K.degree u=P.D → τ.price u≤P.A) :
    ((if band=.b0 then 3/500 else 1/100)*P.s≤P.w ∧ (band=.b0 → P.w≤(1/100)*P.s)) ∧
      ∃ h j, HJ a P h j ∧ UniversalRows P cheap (a.K.W bot h) (a.K.W bot j)
        ((roleSample τ P).PQ a.K.degree) (fmean (lowDensity P (stepObserved τ P h bot))) := by
  have below : a.β<3/2 := by rw [d.cap]; have := score.2; grind only
  exact stepRowsOfProducts d hs bp score band membership twins edgePrices cheap cheapTop
    (stepProductTests d hs below bp)

/-- In the finite selected branch the positive mixed count produces the
ordinary H--J edge: no pair, conull set, four row integrals, paid bottom
mass, `GraphonTests`, or LP inequality is an input. Stationarity, role
selection and price saturation are separate from mere graph density. -/
theorem finiteMarkedR008 (a : NormalizedCandidate) (P : State Rat)
    (mark : Fin k → Mark (Fin a.n)) (wt : Fin k → Rat) (hw : ∀ i, 0 ≤ wt i)
    (mass : (finiteRawMoment wt hw).mass=P.s)
    (mixed : (finiteRawMoment wt hw).val (fun i => (mark i).kind.b)=P.b)
    (bpos : 0<P.b) (cap : a.β=P.β) (minimum : ∀ i, P.m ≤ a.K.degree i)
    (roles : bottomRoles mark (bottomLevel a P.m))
    (mixedEdge : ∀ i, 0<wt i → (mark i).kind=.mixed →
      0<a.K.W (mark i).i (mark i).j ∧ a.K.degree (mark i).i=P.D ∧ a.K.degree (mark i).j=P.t)
    (qbox : 1/2 ≤ P.q ∧ P.q<1) (score : 35/1000 ≤ P.d)
    (prices : ∀ i, 0 ≤ markMarginalPrice mark wt i ∧ markMarginalPrice mark wt i ≤ P.q)
    (sat : ∀ i, a.K.degree i=P.m → markMarginalPrice mark wt i=P.q)
    (stationary : ∀ u, fmean (fun i => a.K.W u i*(1-markMarginalPrice mark wt i))=P.c) :
    0 ≤ P.A*P.g-2*P.d*P.s ∧ P.e≤P.b ∧ (7/100)*P.s≤P.b := by
  let ν := finiteRawMoment wt hw
  let μ := finiteVertexRawMoment (F := Rat) a.pos
  let p := markMarginalPrice mark wt
  let L := bottomLevel a P.m
  have posSum : 0 < fsum (fun i => wt i * (mark i).kind.b) := by
    change 0 < (finiteRawMoment wt hw).val _; rw [mixed]; exact bpos
  have bn (i : Fin k) : 0 ≤ wt i*(mark i).kind.b := by
    cases e : (mark i).kind <;> simp only [Kind.b,Rat.mul_one,Rat.mul_zero]
    all_goals first | exact hw i | decide
  obtain ⟨idx,pos⟩ := (fsum_pos_iff bn).mp posSum
  have km : (mark idx).kind = .mixed := by
    cases e : (mark idx).kind <;> simp only [e,Kind.b,Rat.mul_zero] at pos <;> grind only
  have wi : 0<wt idx := by simpa only [km,Kind.b,Rat.mul_one] using pos
  obtain ⟨occ,dh,dj⟩ := mixedEdge idx wi km
  let h := (mark idx).i
  let j := (mark idx).j
  let o : Observables (Fin a.n) Rat := ⟨a.K.degree,p,a.K.W h,
    a.K.W (Classical.choose (fmin_spec a.pos a.K.degree).2),
    fun v => a.K.degree v=P.t ∧ ∃ u, a.K.degree u=P.D ∧ 0<a.K.W u v⟩
  have marg : PaidMarginal o mark μ.asTests ν.asTests := finitePaidMarginal a.pos mark wt hw o (fun _ => rfl)
  have bm := bottomPaidFromMarks (p := P) marg L roles mixed
    (show Measured μ.asTests _ from ⟨_,rfl⟩)
  have pr : μ.asTests.has o.price (3*P.s) :=
    (markMarginalPrice_mass a.pos mark wt hw).trans (congrArg (3*·) mass)
  have ord (u : Fin a.n) : μ.asTests.has (a.K.W u) (a.K.degree u) :=
    (stepKernel_degree_eq_fmean _ _).symm
  have paid (u : Fin a.n) : μ.asTests.has (fun i => p i*a.K.W u i) (a.K.degree u-P.c) := by
    have eqn := stationary u
    rw [fmean_congr (g := fun i => a.K.W u i-p i*a.K.W u i) (fun i => by dsimp [p]; grind only),
      fmean_sub,← stepKernel_degree_eq_fmean] at eqn
    change fmean _ = _; grind only
  have dh' : a.K.degree h=P.D := dh
  have dj' : a.K.degree j=P.t := dj
  have hd := ord h; have hp := paid h; have jd := ord j; have jp := paid j
  rw [dh'] at hd hp; rw [dj'] at jd jp
  have payments := occupiedPayments (p := P) (o := o) (μ := μ.asTests) (finiteVertexRawMoment_mass a.pos)
    pr (fun _ => True) (fullSection _) (fun i _ => prices i) hd hp (a.K.W j) jd jp L
    (fun i _ hi => sat i (of_decide_eq_true hi)) bm
    (fun i _ hi => exteriorAt a occ (by rw [dh,dj,cap]; exact P.identities.1.symm)
      (by have neq : a.K.degree i≠P.m := of_decide_eq_false hi; have := minimum i; grind only))
    (fun i _ => ⟨(a.K.box h i).2,(a.K.box j i).2⟩)
  have sn : 0 ≤ P.s := by
    rw [← mass]; apply fsum_nonneg; intro i; simpa only [Rat.mul_one] using hw i
  have ds := OrderedRing.mul_nonneg (show 0 ≤ P.d by grind only) sn
  have gn : 0 ≤ P.g := by
    apply Rat.not_lt.mp; intro neg
    have ag := OrderedRing.mul_lt_mul_of_pos_left neg (show 0<P.A by dsimp [State.A]; grind only)
    grind only
  have half := OrderedRing.mul_le_mul_of_nonneg_right
    (show P.A ≤ 1/2 by dsimp [State.A]; grind only) gn
  have floor := OrderedRing.mul_le_mul_of_nonneg_right score sn
  dsimp only [State.e] at payments ⊢; grind only

def threeGraph : FinGraph 3 where
  adj i j := decide (i ≠ j)
  symm i j := by simp only [ne_comm]
  loopless i := by simp

private theorem threeAbove : 3^2 < 4*threeGraph.edgeCount := by decide +kernel

abbrev threeCandidate := finGraphNormalized threeGraph threeAbove
def threeLaw : TightLaw threeCandidate (1/6) := finiteGraphTightLaw threeGraph threeAbove _ (by decide +kernel)

theorem threeValues : threeGraph.edgeCount=3 ∧ threeCandidate.β=3/2 ∧
    (∀ i, threeCandidate.K.degree i=1/2) ∧ (∀ i, threeLaw.price i=1/2) := by
  decide +kernel

def threePrice : FiniteCommonPrice (n := 3) (by decide) Rat where
  W := threeCandidate.K.W
  symm := threeCandidate.K.symm
  box := threeCandidate.K.box
  meanHalf := by decide +kernel
  p := threeLaw.price
  pBox := fun i => by rw [threeValues.2.2.2 i]; decide +kernel
  β := threeCandidate.β
  s := 1/6
  c := 1/4
  priceMass := threeLaw.moments.1
  paidDegree := by decide +kernel
  rowBalance := by change ∀ i : Fin 3, _; decide +kernel

def threeWindow (p : Fin 3 → Rat) : Prop :=
  ∀ f : Fin 3 → Rat, fmean (fun i => p i*f i)=triEval threeLaw.wt (fun i j l => f i+f j+f l)

/-- A nonzero actual joint law, its stationary marginal, and the imported
`StarLaws`. Its window is the marginal identity of that very triangle law. -/
theorem threeStar : MasterGlue.StarLaws (threePrice.toMasterStar 0 (1/2) threeWindow)
    (threePrice.deg 0) threePrice.c threePrice.s :=
  threePrice.toMasterStarLaws 0 (1/2) threeWindow threeLaw.marginal (by
    intro v; rw [show threePrice.p v=1/2 from threeValues.2.2.2 v]; constructor <;> intro _ <;> decide +kernel)

/-- R006 alone fails on this literal dense graph: at positive mass it needs
`0.035 s ≤ D-1/2`, whereas every actual normalized row has degree `1/2`. -/
theorem notAllFiniteGraphsHaveRows :
    3^2 < 4*threeGraph.edgeCount ∧ ¬ MasterGlue.TopScore threeCandidate.β ∧
    ∀ (P : State Rat), P.D=threeCandidate.K.degree (0 : Fin 3) → 0<P.s →
      ∀ cheap ah aj pq low, ¬ UniversalRows P cheap ah aj pq low := by
  refine ⟨threeAbove,?_,?_⟩
  · rw [threeValues.2.1]; unfold MasterGlue.TopScore; decide +kernel
  · intro P hd hs cheap ah aj pq low rows
    have r6 := rows.2.2.2.1
    have mid : P.D=1/2 := hd.trans (threeValues.2.2.1 (0 : Fin 3))
    dsimp only [State.D] at mid
    have pos := OrderedRing.mul_pos (by decide +kernel : (0 : Rat)<35/1000) hs
    grind only

private def threeWeight (i j : Fin 3) : Rat :=
  if i=j then 0 else if i+j=1 then 1 else if i+j=2 then 3/4 else 1/2

private def markedThreeKernel : StepKernel 3 where
  W := threeWeight
  symm := by decide +kernel
  box := by decide +kernel

abbrev markedThree : NormalizedCandidate where
  n := 3
  pos := by decide
  K := markedThreeKernel
  normalized := by decide +kernel
  positiveTriangleMass := by decide +kernel
  β := 3/2
  cap := by decide +kernel

def markedThreeState : State Rat := ⟨0,1/6,1/2,1/12,1/12,1/6,0⟩

def markedThreeLaw : TightLaw markedThree markedThreeState.s :=
  uniformTightLaw _ _ (by decide +kernel) ⟨0,1,2,by unfold tight; decide +kernel⟩

/-- Every field of the computed mark law holds on every positive atom in
this strict three-level example. Its actual H--J pair has nonempty exterior.
It is a support/marking witness, not a stationary or subtarget example. -/
theorem markedThreeWitness :
    let M := roleSample markedThreeLaw markedThreeState
    let O := stepObserved markedThreeLaw markedThreeState 0 2
    M.ν.mass=1/6 ∧ (∀ f, M.ν.val (fun i => (M.mark i).total f)=
      fmean (fun i => markedThreeLaw.price i*f i)) ∧
    (∀ i, MarkLaws markedThreeState O (M.mark i) ∧ (M.mark i).kind=.mixed) ∧
    (∀ i, markedThreeLaw.price i=1/2) ∧ HJ markedThree markedThreeState 0 1 ∧
    markedThreeState.m<markedThree.K.degree 0 ∧
    ∃ keep, NullComplement (finiteVertexRawMoment (F := Rat) markedThree.pos).asTests keep ∧
      ∀ i, keep i → markedThreeState.m<markedThree.K.degree i →
        markedThree.K.W 0 i+markedThree.K.W 1 i≤1 := by
  let P := markedThreeState
  have top : markedThree.K.degree 0=P.D := by decide +kernel
  have allTop : ∀ i j l : Fin 3, 0<markedThreeLaw.wt i j l →
      markedThree.K.degree i=P.D ∨ markedThree.K.degree j=P.D ∨ markedThree.K.degree l=P.D := by decide +kernel
  have allBot : ∀ i j l : Fin 3, 0<markedThreeLaw.wt i j l →
      markedThree.K.degree i=P.m ∨ markedThree.K.degree j=P.m ∨ markedThree.K.degree l=P.m := by decide +kernel
  have box : ∀ i, P.m≤markedThree.K.degree i ∧ markedThree.K.degree i≤P.D := by decide +kernel
  have sat : ∀ i, markedThree.K.degree i=P.m → markedThreeLaw.price i=P.q := by decide +kernel
  have inter : P.Interior := ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  refine ⟨roleSampleMass _ _,roleSampleMarginal _ _,?_,by decide +kernel,by unfold HJ; decide +kernel,by decide +kernel,
    exteriorSection markedThree (by decide +kernel) (m := P.m) (by decide +kernel)⟩
  intro i
  let v := i.1.val
  have hit : 0<markedThreeLaw.wt v.i v.j v.l := i.1.property
  have th := markedThreeLaw.supported _ _ _ hit
  have info := orientedInfo markedThree P v i.2
  let z := oriented markedThree P v i.2
  have lo : z.hits (fun k => markedThree.K.degree k=P.m) :=
    (info.1.mem _).mpr (allBot _ _ _ hit)
  have laws := labelLaws markedThree P inter (by decide +kernel) box markedThreeLaw.price sat
    0 2 top v th (fun _ => allTop _ _ _ hit) i.2
  have low : markedThree.K.degree z.l=P.m := lo.elim (fun h => False.elim (laws.2.1 h))
    (fun e => e.elim (fun h => False.elim (laws.2.2.1 h)) id)
  exact ⟨laws.1,laws.2.2.2.mp low⟩

private theorem initialRootUpper (j : Nat) : (rootBox j).hi ≤ FiniteBridge.rootStart.hi := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih =>
    have ord := (root_signs j).1
    simp only [rootBox]; split <;> dsimp only <;> grind only

/-- Countermodel to the *typed boundary*, not an extremal graphon. Even a
candidate named by a valid `extractLimit` witness can be active, selected,
in Leaf 4 and in a checker band, yet fail R008. The boundary only compares
scores; its fields do not say that the profile realizes a kernel or a law. -/
theorem compactnessBoundaryInsufficient :
    ∃ (y : Rat) (B : AnalyticCompactnessBoundary Rat y) (c : B.Cand),
      (B.profile c).β ≤ scalar Rat threeCandidate.β ∧ MasterGlue.Active (B.profile c) y ∧
      MasterGlue.Selected (B.profile c) ∧ MasterGlue.Leaf4 (B.profile c) ∧
      MasterGlue.TopScore (B.profile c).β ∧ InBand .b7 (B.profile c).s (B.profile c).w ∧
      PositiveMean (B.profile c) ∧ (B.profile c).u < (7/100)*(B.profile c).s := by
  obtain ⟨x,sel,leaf,score,positive,_,u,s,bad⟩ := selectedAloneDoesNotImplyR008
  let z := {x with q_m := 59/1000, w := 1/25}
  have sp : x.s=1/10 := by grind only
  have sz : MasterGlue.Selected z := by
    refine ⟨sel.starInputs,sel.twoBottom,sel.bottomRoot,sel.priceMass,sel.minRow,sel.saturation,
      ?_,?_,?_⟩
    · intro _; dsimp only [z]; rw [sp,u,leaf.bottomOnly]; decide +kernel
    · intro _ _ hr; exact (Rat.not_lt.mpr (Std.le_of_eq leaf.bottomOnly)) hr
    · intros; exact sel.opposite leaf.interior leaf.topOnly leaf.bottomOnly
  have lz : MasterGlue.Leaf4 z := by
    refine ⟨leaf.interior,(by decide +kernel : (0 : Rat)<59/1000),leaf.bottomOnly,leaf.size,?_,leaf.floor⟩
    change 0 ≤ (1/25 : Rat) ∧ 1/25 < x.s; rw [sp]; decide +kernel
  have band : InBand .b7 z.s z.w := by
    change InBand .b7 x.s (1/25 : Rat); rw [sp]; unfold InBand window pivot; decide +kernel
  let upper : Rat := 1463878/1000000
  let hi := scalar Rat FiniteBridge.rootStart.hi
  have hr : hi < upper := by decide +kernel
  have ht : z.β < upper := score.2
  let y := ((if z.β ≤ hi then hi else z.β)+upper)/2
  have lim : z.β < y ∧ hi < y ∧ y < upper := by
    dsimp only [y]; split <;> grind only
  let pf := fun a : NormalizedCandidate =>
    if z.β ≤ scalar Rat a.β then z else {z with β := min 0 (scalar Rat a.β)}
  let B : AnalyticCompactnessBoundary Rat y := {
    Cand := NormalizedCandidate
    profile := pf
    rootLower := fun j => Rat.le_of_lt (Std.lt_trans (scalar_lt (Std.lt_of_lt_of_le
      (root_signs j).1 (initialRootUpper j))) lim.2.1)
    rootUpper := lim.2.2
    extractLimit := fun a => ⟨a,by
      dsimp only [pf]; split
      · assumption
      · exact Std.min_le_right⟩
    selected := fun a act => by
      change MasterGlue.Selected (pf a)
      dsimp only [pf] at act ⊢
      split at act
      · rename_i h; simpa only [ite_eq_left h] using sz
      · rename_i h
        have lo := act.above
        have cap : min 0 (scalar Rat a.β) ≤ 0 := Std.min_le_left
        dsimp only at lo; grind only }
  have step : z.β ≤ scalar Rat threeCandidate.β := by
    have h : upper < scalar Rat threeCandidate.β := by decide +kernel
    exact Rat.le_of_lt (Std.lt_trans ht h)
  have hit : B.profile threeCandidate=z := ite_eq_left step
  refine ⟨y,B,threeCandidate,?_⟩
  rw [hit]
  have sc : MasterGlue.TopScore z.β := score
  exact ⟨step,⟨by have := sc.1; grind only,lim.1,by have := sc.2; grind only⟩,
    sz,lz,sc,band,positive,bad⟩


end Erdos1033.MarkedGraphonToLeaf4Rows
