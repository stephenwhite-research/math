import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws
import Erdos1033.StepKKTToLeaf4MarkedGeometry

/-! The selected bottom row and the paid average of all bottom rows need not
be the same observable. Keep the kernel, its support, and its multiplier table
fixed throughout. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace Erdos1033.HalfSupportToMarkedInputsBridge
open Lean.Grind Classical MasterGlue Leaf4RawBills MarkedToLP
open FiniteGraphToStarLaws ExtremalKKT StepGraphonMaximizationToKKT
open UnconditionalAdmissibleKKT SimplexMassMaximizerRowCost
open StepKKTToMasterSelectedBridge SupportIndexedMarkLawsAndMoments
open StepKKTToLeaf4MarkedGeometry (HasProbeFloor FreshSelection spoke marks)
open UpperCutoffAndLowerStripBridge (MarkedData Geometry FilledAnchors FreshCutInput)
open EndToEndBridgeV2 (profileToUpperPoint)
open EndToEndBridgeV3 (realY0)

local notation "R" => Real1033
variable {N : Nat} {μ : Fin N → R} {W : Kernel N R} {β : R} {A : Mask N}
  {w : List (R × Triple N)} {one : fsum μ = 1}
variable (hn : 0 < N)
local notation "X" => faceBotProfile hn μ one W β w
local notation "B" => botAnchor hn μ W
local notation "dg" => degree μ W
local notation "pr" => price μ w
local notation "sp" => spoke hn one (W := W) (β := β) (w := w)
local notation "D" => maxDeg hn μ W
local notation "m₀" => minDeg hn μ W
local notation "t₀" => (β - m₀ - D)

/-- On the canonical face, the half-density support equations are exactly
enough to instantiate `EqualRowCostFaceKKT`. -/
theorem equalRowFace (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (half : density μ W = 1/2) (face : FaceKKT μ one W β (AdmissibleZero μ W β) w)
    (pos : 0 < totalMarkedMass w)
    (rows : ∀ i, rowCost μ W pr i = 1/2 - β*totalMarkedMass w) :
    ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ one W β
      (AdmissibleZero μ W β) w (1/2 - β*totalMarkedMass w) :=
  ⟨pos_of_fsum_one one,hp,feas.1,feas.2.1,feas.2.2,Std.le_of_eq half.symm,
    admissible_compatible μ W β,face,pos,rows⟩

private theorem mean_zero_point {f : Fin N → R} (hp : ∀ i, 0 < μ i)
    (nn : ∀ i, 0 ≤ f i) (z : mean μ f = 0) (i : Fin N) : f i = 0 := by
  have e := (fsum_eq_zero_iff fun k => OrderedRing.mul_nonneg (Std.le_of_lt (hp k)) (nn k)).mp z i
  apply Std.le_antisymm _ (nn i)
  exact Std.not_lt.mp fun lt => (Std.ne_of_lt (OrderedRing.mul_pos (hp i) lt)) e.symm

/-- Any price above the named anchor price belongs to another minimum,
indeed to a cell having precisely the anchor's row. -/
theorem expensive_is_bottom_twin (hp : ∀ i, 0 < μ i) (box : Box W)
    (face : FaceKKT μ one W β A w) (ctx : MasterContext X realY0)
    {i : Fin N} (expensive : pr B < pr i) :
    dg i = m₀ ∧ W i = W B := by
  let V := KKTToSection.vertexMoment μ hp
  have le (k : Fin N) : W i k ≤ W B k := by
    by_cases hit : 0 < W i k
    · have h := face.signs.occupied _ _ hit
      have fill := (ctx.star.filling k trivial).1
      change (pr k < 1-pr B → W B k = 1) at fill
      rw [fill (by grind only)]; exact (box i k).2
    · exact Std.le_trans (Std.not_lt.mp hit) (box B k).1
  have mn : m₀ ≤ dg i := argMin_le hn dg i
  have eq : dg i = m₀ := Std.le_antisymm (V.mono le) mn
  refine ⟨eq,funext fun k => ?_⟩
  have z : V.val (fun z => W B z-W i z) = 0 := by
    rw [V.sub]; change m₀-dg i=0; rw [eq]; grind only
  have := mean_zero_point hp (fun v => show 0 ≤ W B v-W i v by have := le v; grind only) z k
  grind only

/-- Thus the two price requests reduce to constancy of price
on the minimum level, not to the unrelated bound `maxPrice < 1`. -/
theorem ceiling_of_bottom_saturation (hp : ∀ i, 0 < μ i) (box : Box W)
    (face : FaceKKT μ one W β A w) (ctx : MasterContext X realY0)
    (sat : ∀ i, dg i=m₀ → pr i=pr B) (i : Fin N) : pr i ≤ pr B :=
  Std.not_lt.mp fun gt => (Std.ne_of_lt gt) (sat i (expensive_is_bottom_twin hn hp box face ctx gt).1).symm

/-- Every minimum row is forced to coincide with the named row off the
single price tie, even without price saturation or twin hypotheses. -/
theorem bottom_filling_off_tie (hp : ∀ i, 0 < μ i) (box : Box W)
    (rows : ∀ i, rowCost μ W pr i = (X).c) (ctx : MasterContext X realY0)
    {i : Fin N} (bot : dg i=m₀) (k : Fin N) :
    (pr k < 1-pr B → W i k=1) ∧ (1-pr B < pr k → W i k=0) := by
  let V := KKTToSection.vertexMoment μ hp
  let g (a v : Fin N) := W a v*(1-pr v)-pr B*W a v
  have val (a : Fin N) : V.val (g a)=(X).c-pr B*dg a := by
    dsimp only [g]; rw [V.sub,V.scale]; change rowCost μ W pr a-pr B*dg a=_
    rw [rows a]
  have fill (v : Fin N) : (pr v < 1-pr B → W B v=1) ∧ (1-pr B < pr v → W B v=0) :=
    ctx.star.filling v trivial
  have alg (v : Fin N) : g B v-g i v=(1-pr B-pr v)*(W B v-W i v) := by dsimp [g]; grind only
  have nn (v : Fin N) : 0 ≤ g B v-g i v := by
    rw [alg]; rcases Std.lt_trichotomy (pr v) (1-pr B) with lo | eq | hi
    · rw [(fill v).1 lo]; exact OrderedRing.mul_nonneg (by grind only) (by have := (box i v).2; grind only)
    · rw [eq]; grind only
    · rw [(fill v).2 hi]
      have := OrderedRing.mul_nonneg (show 0 ≤ pr v-(1-pr B) by grind only) (box i v).1
      grind only
  have z : V.val (fun v => g B v-g i v)=0 := by
    rw [V.sub,val,val,bot]; change (X).c-pr B*m₀-((X).c-pr B*m₀)=0; grind only
  have eq := mean_zero_point hp nn z k
  rw [alg] at eq
  constructor
  · intro lo; rw [(fill k).1 lo] at eq
    apply Std.le_antisymm (box i k).2; apply Std.not_lt.mp; intro lt
    have := OrderedRing.mul_pos (show 0 < 1-pr B-pr k by grind only) (show 0 < 1-W i k by grind only)
    grind only
  · intro hi; rw [(fill k).2 hi] at eq
    apply Std.le_antisymm _ (box i k).1; apply Std.not_lt.mp; intro pos
    have := OrderedRing.mul_pos (show 0 < pr k-(1-pr B) by grind only) pos
    grind only

/-- A fractional entry in a minimum row identifies its price. Thus any
remaining individually unsaturated minima must have completely binary rows. -/
theorem bottom_price_of_fractional (hp : ∀ i, 0 < μ i) (box : Box W)
    (face : FaceKKT μ one W β A w) (ctx : MasterContext X realY0)
    (rows : ∀ i, rowCost μ W pr i = (X).c)
    {i k : Fin N} (bot : dg i=m₀) (lo : 0<W i k) (hi : W i k<1) : pr i=pr B := by
  have h := bottom_filling_off_tie hn hp box rows ctx bot k
  have e := face.signs.fractional lo hi
  rcases Std.lt_trichotomy (pr k) (1-pr B) with a | b | c
  · exact ((Std.ne_of_lt hi) (h.1 a)).elim
  · grind only
  · exact ((Std.ne_of_lt lo) (h.2 c).symm).elim

private theorem bottom_price_pos (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (half : density μ W=1/2)
    (ctx : MasterContext X realY0) (leaf : Leaf4 X) : 0 < pr B := by
  apply Std.not_le.mp; intro low
  have full : W B = fun _ => 1 := funext fun i => by
    have h := (ctx.star.filling i trivial).1
    change (pr i < 1-pr B → W B i=1) at h
    have := faceKKT_price_lt_one hp face i
    exact h (by grind only)
  have small := (faceKKT_minDeg_lt_half_lt_maxDeg hn hp one feas.2.1 face leaf.size.1
    (Std.le_of_eq half.symm) (show β<3/2 by have a : β≤183/125 := ctx.masterHi; grind only)).1
  change mean μ (W B) < 1/2 at small
  rw [full] at small
  have mass := KKTToSection.vertexMoment_mass μ hp one
  change mean μ (fun _ => 1)=1 at mass
  rw [mass] at small; grind only

private def raw (z : PosSupp w) : Mark (Fin N) :=
  let a := marks hn one (W := W) (β := β) z
  ⟨a.kind,a.i.val,a.j.val,a.l.val⟩

private theorem raw_spec (z : PosSupp w) :
    let k : Kind := if hasTop hn μ W z.val then
      (if hasBot hn μ W z.val then .mixed else .wing) else .ordinary
    let a := raw hn (one := one) (W := W) (β := β) z
    a.kind=k ∧ IsSlotPerm z.val a ∧ dg a.l≤dg a.j ∧ dg a.j≤dg a.i := by
  intro k a
  -- The specification fixes the existential proposition, not a particular
  -- sorting algorithm: proofs of that same proposition are interchangeable.
  have ex : ∃ v : Mark (Fin N), v.kind=k ∧ IsSlotPerm z.val v ∧ dg v.l≤dg v.j ∧ dg v.j≤dg v.i := by
    let i := z.val.1; let j := z.val.2.1; let l := z.val.2.2
    rcases Std.le_total (a:=dg j) (b:=dg i) with ji | ij
    · rcases Std.le_total (a:=dg l) (b:=dg j) with lj | jl
      · exact ⟨⟨k,i,j,l⟩,rfl,.inl ⟨rfl,rfl,rfl⟩,lj,ji⟩
      rcases Std.le_total (a:=dg l) (b:=dg i) with li | il
      · exact ⟨⟨k,i,l,j⟩,rfl,.inr (.inl ⟨rfl,rfl,rfl⟩),jl,li⟩
      exact ⟨⟨k,l,i,j⟩,rfl,.inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))),ji,il⟩
    · rcases Std.le_total (a:=dg l) (b:=dg i) with li | il
      · exact ⟨⟨k,j,i,l⟩,rfl,.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)),li,ij⟩
      rcases Std.le_total (a:=dg l) (b:=dg j) with lj | jl
      · exact ⟨⟨k,j,l,i⟩,rfl,.inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))),il,lj⟩
      exact ⟨⟨k,l,j,i⟩,rfl,.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩)))),ij,jl⟩
  exact ex.choose_spec

private theorem level_facts (z : PosSupp w) :
    let a := raw hn (one := one) (W := W) (β := β) z
    (hasTop hn μ W z.val ↔ dg a.i=D) ∧ (hasBot hn μ W z.val ↔ dg a.l=m₀) := by
  intro a
  obtain ⟨_,perm,lj,ji⟩ := raw_spec hn (one := one) (W := W) (β := β) z
  have top : dg a.i≤D := le_argMax hn dg _
  have bot : m₀≤dg a.l := argMin_le hn dg _
  change IsSlotPerm z.val a at perm
  change dg a.l≤dg a.j at lj
  change dg a.j≤dg a.i at ji
  unfold hasTop hasBot IsSlotPerm at *
  grind only

private theorem positive_role {test : Triple N → Prop} [DecidablePred test]
    (face : FaceKKT μ one W β A w) :
    0 < tripleIntegral (weightAt w) (fun u => if test u then 1 else 0) ↔
      ∃ z : PosSupp w, test z.val := by
  let f (i j k : Fin N) := weightAt w (i,j,k)*(if test (i,j,k) then 1 else 0)
  have nn (i j k) : 0≤f i j k := by
    dsimp only [f]; split
    · simpa only [Semiring.mul_one] using (face.table (i,j,k)).1
    · simp only [Semiring.mul_zero]; exact Std.le_refl _
  change 0<fsum (fun i => fsum (fun j => fsum (f i j))) ↔ _
  rw [fsum_pos_iff fun i => fsum_nonneg (fun j => fsum_nonneg (nn i j))]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (fsum_pos_iff fun j => fsum_nonneg (nn i j)).mp hi
    obtain ⟨k,hk⟩ := (fsum_pos_iff (nn i j)).mp hj
    by_cases t : test (i,j,k)
    · simp only [f,t,ite_true,Semiring.mul_one] at hk; exact ⟨⟨_,hk⟩,t⟩
    · simp only [f,t,ite_false,Semiring.mul_zero] at hk; exact (Std.lt_irrefl hk).elim
  · rintro ⟨⟨⟨i,j,k⟩,hw⟩,ht⟩
    exact ⟨i,(fsum_pos_iff fun j => fsum_nonneg (nn i j)).mpr ⟨j,(fsum_pos_iff (nn i j)).mpr
      ⟨k,by simpa only [f,ht,ite_true,Semiring.mul_one] using hw⟩⟩⟩

private abbrev HJ (i j : Fin N) : Prop := dg i=D ∧ dg j=t₀ ∧ 0<W i j

/-- An occupied top/middle pair always exists on the active half-support
leaf. The minimum is over *all* occupied pairs, not just marked pairs. -/
theorem least_occupied_probe (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (half : density μ W=1/2)
    (ctx : MasterContext X realY0) (leaf : Leaf4 X) (f : Fin N → R) :
    ∃ a j, HJ hn (β := β) (μ := μ) (W := W) a j ∧
      ∀ u v, HJ hn (β := β) (μ := μ) (W := W) u v → f a+f j ≤ f u+f v := by
  have sep : m₀<t₀ := leaf.interior.1
  have pos := faceKKT_massU_pos_of_noBotOnly hn hp face (by grind only) leaf.bottomOnly
    (bottom_price_pos hn hp feas face half ctx leaf)
  obtain ⟨z,ht,hb⟩ := (positive_role (test := fun t => hasTop hn μ W t ∧ hasBot hn μ W t) face).mp pos
  let r := raw hn (one := one) (W := W) (β := β) z
  have spec := raw_spec hn (one := one) (W := W) (β := β) z
  have lev := level_facts hn (one := one) (W := W) (β := β) z
  have top : dg r.i=D := lev.1.mp ht
  have bot : dg r.l=m₀ := lev.2.mp hb
  have occ := spec.2.1.occupied_edges feas.1 (posSupp_tight face z).1
  have sc : dg r.i+dg r.j+dg r.l=β := (spec.2.1.total_eq dg).trans (posSupp_tight face z).2
  have hj : HJ hn (β:=β) (μ:=μ) (W:=W) r.i r.j := ⟨top,by grind only,occ.1⟩
  let cost (i j : Fin N) := if HJ hn (β:=β) (μ:=μ) (W:=W) i j then f i+f j else f r.i+f r.j+1
  let near i := argMinAux N hn (cost i)
  let a := argMinAux N hn (fun i => cost i (near i))
  have least (i j : Fin N) : cost a (near a) ≤ cost i j :=
    Std.le_trans (argMin_le hn (fun k => cost k (near k)) i) (argMin_le hn (cost i) j)
  have good : HJ hn (β:=β) (μ:=μ) (W:=W) a (near a) := by
    apply Classical.byContradiction; intro no
    have h := least r.i r.j
    simp only [cost,ite_eq_right no,ite_eq_left hj] at h; grind only
  exact ⟨a,near a,good,fun u v huv => by simpa only [cost,ite_eq_left good,ite_eq_left huv] using least u v⟩

private theorem paid_bottom (hp : ∀ i, 0 < μ i) (face : FaceKKT μ one W β A w) (leaf : Leaf4 X) :
    mean μ (fun i => if dg i=m₀ then pr i else 0)=(X).u := by
  have sep : m₀<t₀ := leaf.interior.1
  have h := faceKKT_bottomPaid_eq_massU_add_massR hn hp face (by grind only)
  have zero : massR hn μ W w=0 := leaf.bottomOnly
  rw [zero,Semiring.add_zero] at h; exact h

/-- Agreement is needed only for the two probed degree levels. It follows
from identical bottom rows on those columns, in particular from a unique minimum. -/
theorem spoke_eq_of_column_twins (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (half : density μ W=1/2)
    (ctx : MasterContext X realY0) (leaf : Leaf4 X) (k : Fin N)
    (twins : ∀ i, dg i=m₀ → W i k=W B k) : sp k = W B k := by
  let V := KKTToSection.vertexMoment μ hp
  let f (i : Fin N) := if dg i=m₀ then pr i else 0
  have budget : V.val f=(X).u := paid_bottom hn hp face leaf
  have sep : m₀<t₀ := leaf.interior.1
  have pos : 0<(X).u := faceKKT_massU_pos_of_noBotOnly hn hp face (by grind only) leaf.bottomOnly
    (bottom_price_pos hn hp feas face half ctx leaf)
  have point (i : Fin N) : onBottom (bottom X) (fun v => pr v.val*W k v.val) ⟨i,trivial⟩ = W B k*f i := by
    change (if decide (dg i=m₀)=true then pr i*W k i else 0)=_
    by_cases b : dg i=m₀
    · simp only [b,decide_true,ite_true,f]; rw [feas.1 k i,twins i b]; grind only
    · simp only [b,decide_false,Bool.false_eq_true,ite_false,f,Semiring.mul_zero]
  change V.val _ / (X).u=_
  rw [funext point,V.scale,budget,Field.div_eq_mul_inv,Semiring.mul_assoc,
    Field.mul_inv_cancel (Std.ne_of_lt pos).symm,Semiring.mul_one]

private theorem full {Y : Type} (ν : TestIntegral Y R) : NullComplement ν (fun _ => True) := by
  intro f v h; have eq : masked (fun _ : Y => True) f=f := by funext i; simp [masked]
  rw [eq]; exact h

/-- Finite minimum-spoke argument. A one-sided comparison, only on top and
middle cells, is sufficient; no old-window tests or pointwise slot bills are inputs. -/
theorem probe_of_spoke_domination (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (half : density μ W=1/2)
    (ctx : MasterContext X realY0) (leaf : Leaf4 X)
    (dom : ∀ i, dg i=D ∨ dg i=t₀ → sp i≤W B i) :
    HasProbeFloor hn one (W:=W) (β:=β) (w:=w) := by
  obtain ⟨a,j,⟨da,dj,edge⟩,least⟩ := least_occupied_probe hn hp feas face half ctx leaf sp
  have opp := faceKKT_opposite_unconditional hn hp one feas face leaf.size.1 (Std.le_of_eq half.symm)
    (show β<3/2 by have h : β≤183/125 := ctx.masterHi; grind only)
  have mt : m₀<t₀ := leaf.interior.1
  have td : t₀<D := leaf.interior.2
  have topHit (u : Fin N) (hit : 0<W a u) : dg u≤t₀ := Std.not_lt.mp fun hi => by
    have z := highMiss_at_any_maxDeg hn hp one feas da (by grind only) u hi
    exact (Std.ne_of_lt hit) z.symm
  let cost (u : Fin N) := W B u + (if dg u=m₀ then 0 else 1-W a u-W j u)
  have bnd (u : Fin N) : W B u≤cost u := by
    dsimp only [cost]; split
    · grind only
    · next ne =>
      have mn : m₀≤dg u := argMin_le hn dg u
      have := (KKTToSection.unconditional_exterior_disjoint μ W β feas.1 feas.2.1 feas.2.2 edge
        (i:=u) (by grind only)).2
      grind only
  have non (u : Fin N) : 0≤cost u := Std.le_trans (feas.2.1 B u).1 (bnd u)
  have miss (u : Fin N) (out : dg u≠m₀) (nh : ¬0<W a u) (nj : ¬0<W j u) : 1≤cost u := by
    dsimp only [cost]; rw [ite_eq_right out]; have := (feas.2.1 B u).1; grind only
  have ah1 := Std.le_trans (dom a (.inl da)) (feas.2.1 B a).2
  have aj1 := Std.le_trans (dom j (.inr dj)) (feas.2.1 B j).2
  refine ⟨a,j,da,dj,edge,fun _ => True,full _,?_⟩
  intro idx _
  let z := raw hn (one:=one) (W:=W) (β:=β) idx
  have spec := raw_spec hn (one:=one) (W:=W) (β:=β) idx
  have levels := level_facts hn (one:=one) (W:=W) (β:=β) idx
  have occ := spec.2.1.occupied_edges feas.1 (posSupp_tight face idx).1
  have score : dg z.i+dg z.j+dg z.l=β := (spec.2.1.total_eq dg).trans (posSupp_tight face idx).2
  have ki : z.kind = (if hasTop hn μ W idx.val then
      (if hasBot hn μ W idx.val then .mixed else .wing) else .ordinary) := spec.1
  have c1 := non z.i; have c2 := non z.j; have c3 := non z.l
  change (sp a+sp j)*z.kind.b+sp a*z.kind.Q+
    (if high (state X) then sp j else 0)*z.kind.w-0 ≤ _
  have rep (u : Typical X) :
      (X).star.f u.val+offGap (bottom X) (fun i => W a i.val) (fun i => W j i.val) u=cost u.val := by
    change W B u.val+(if decide (dg u.val=m₀)=true then 0 else _) = _
    simp only [cost,decide_eq_true_eq]
  change _ ≤ ((X).star.f _+offGap (bottom X) (fun i => W a i.val) (fun i => W j i.val) _) +
    ((X).star.f _+offGap (bottom X) (fun i => W a i.val) (fun i => W j i.val) _) +
    ((X).star.f _+offGap (bottom X) (fun i => W a i.val) (fun i => W j i.val) _)
  simp only [rep]
  change _ ≤ cost z.i+cost z.j+cost z.l
  by_cases ht : hasTop hn μ W idx.val
  · have top : dg z.i=D := levels.1.mp ht
    by_cases hb : hasBot hn μ W idx.val
    · have bot : dg z.l=m₀ := levels.2.mp hb
      have mid : dg z.j=t₀ := by grind only
      have := least z.i z.j ⟨top,mid,occ.1⟩
      have := Std.le_trans (dom z.i (.inl top)) (bnd z.i)
      have := Std.le_trans (dom z.j (.inr mid)) (bnd z.j)
      rw [ki,ite_eq_left ht,ite_eq_left hb]; dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
    · have ap : sp a≤cost z.i := by
        by_cases hit : 0<W j z.i
        · have e := least z.i j ⟨top,dj,feas.1 j z.i ▸ hit⟩
          have := Std.le_trans (dom z.i (.inl top)) (bnd z.i); grind only
        · exact Std.le_trans ah1 (miss z.i (by grind only) (fun h => by have := topHit z.i h; grind only) hit)
      rw [ki,ite_eq_left ht,ite_eq_right hb]; dsimp only [Kind.b,Kind.Q,Kind.w]; grind only
  · rw [ki,ite_eq_right ht]; dsimp only [Kind.b,Kind.Q,Kind.w]
    by_cases high' : (state X).β<3*(state X).t
    · simp only [high,high',decide_true,ite_true]
      have coord := faceState_coords hn μ one W β w
      have highScore : β<3*t₀ := by
        change (faceState hn μ one W β w).β<3*(faceState hn μ one W β w).t at high'
        rw [coord.1,coord.2.2.1] at high'; exact high'
      have nb : ¬hasBot hn μ W idx.val := fun hb => by
        have h := (positive_role (test:=fun t => ¬hasTop hn μ W t ∧ hasBot hn μ W t) face).mpr ⟨idx,ht,hb⟩
        change 0 < (X).r at h
        rw [leaf.bottomOnly] at h; exact Std.lt_irrefl h
      have off : dg z.l≠m₀ := fun eq => nb (levels.2.mpr eq)
      have mn : m₀≤dg z.l := argMin_le hn dg _
      have ord : dg z.l≤dg z.j ∧ dg z.j≤dg z.i := spec.2.2
      have nt : dg z.i≠D := fun eq => ht (levels.1.mpr eq)
      have mx : dg z.i≤D := le_argMax hn dg _
      have replace (x y v r : Fin N) (xy : 0<W x y) (sc : dg x+dg y+dg v=β)
          (rx : 0<W r x) (ry : 0<W r y) : dg r≤dg v := by
        have h := feas.2.2 (r,x,y) ⟨rx,xy,feas.1 r y ▸ ry⟩
        change dg r+dg x+dg y≤β at h; grind only
      apply Std.not_lt.mp; intro fail
      have fail' : cost z.i+cost z.j+cost z.l<sp j := by grind only
      have force (x : Fin N) (out : dg x≠m₀) (sm : cost x<sp j) (no : ¬0<W j x) :
          0<W a x ∧ dg x<t₀ := by
        have hit : 0<W a x := Classical.byContradiction fun n => by have := miss x out n no; grind only
        have up := topHit x hit
        refine ⟨hit,Std.lt_of_le_of_ne up fun eq => ?_⟩
        have := least a x ⟨da,eq,hit⟩
        have := Std.le_trans (dom x (.inr eq)) (bnd x); grind only
      have fi := force z.i (by grind only) (by grind only)
      have fj := force z.j (by grind only) (by grind only)
      have fl := force z.l off (by grind only)
      have ij := replace z.i z.j z.l a occ.1 score
      have il := replace z.i z.l z.j a occ.2.1 (by grind only)
      have jl := replace z.j z.l z.i a occ.2.2 (by grind only)
      have u := replace z.i z.j z.l j occ.1 score
      have v := replace z.i z.l z.j j occ.2.1 (by grind only)
      have s := replace z.j z.l z.i j occ.2.2 (by grind only)
      by_cases ji : 0<W j z.i <;> by_cases jj : 0<W j z.j <;> by_cases jl' : 0<W j z.l <;> grind only
    · simp only [high,high',decide_false,Bool.false_eq_true,ite_false]; grind only

/-- In the zero-deficit case the actual two occupied rows supply the
requested filled anchors. At a positive deficit *no* repricing with the
prescribed totals could supply them. -/
theorem filled_anchors_iff_zero (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (ctx : MasterContext X realY0)
    (rows : ∀ i, rowCost μ W pr i=(X).c)
    (sat : ∀ i, dg i=m₀ → pr i=pr B) {a j : Fin N}
    (pair : HJ hn (β:=β) (μ:=μ) (W:=W) a j) :
    FilledAnchors (profileToUpperPoint X) ↔ (profileToUpperPoint X).K=0 := by
  refine ⟨UpperCutoffAndLowerStripBridge.filledAnchorsZero,?_⟩
  intro zero
  obtain ⟨da,dj,hit⟩ := pair
  let V := KKTToSection.vertexMoment μ hp
  let u := profileToUpperPoint X
  let gap (i : Fin N) := (pr B-pr i)*(1-W a i-W j i)
  have ceil := ceiling_of_bottom_saturation hn hp feas.2.1 face ctx sat
  have paid (v : Fin N) : V.val (fun i => pr i*W v i)=dg v-(X).c := by
    change mean μ _=_; rw [KKTToSection.paidRow_eq_deg_sub_rowCost,rows]
  have mv : V.mass=1 := KKTToSection.vertexMoment_mass μ hp one
  have bal : V.val pr=3*totalMarkedMass w := face.balance
  have ud : u.D=D := by dsimp [u,profileToUpperPoint,Leaf4UpperCutoff.Point.D,faceBotProfile]; grind only
  have ut : u.t=t₀ := by
    dsimp [u,profileToUpperPoint,Leaf4UpperCutoff.Point.t,Profile.t,faceBotProfile]; grind only
  have uc : u.c=(X).c := by
    dsimp [u,profileToUpperPoint,Leaf4UpperCutoff.Point.c,Leaf4UpperCutoff.Point.beta,Profile.c]; grind only
  have alg (i) : gap i=(pr B-pr B*W a i-pr B*W j i)-(pr i-pr i*W a i-pr i*W j i) := by
    dsimp only [gap]; grind only
  have sum : V.val gap = u.K := by
    rw [funext alg,V.sub,V.sub,V.sub,V.sub,V.sub,V.constVal,mv,V.scale,V.scale,paid,paid,bal]
    change pr B*1-pr B*dg a-pr B*dg j-(3*totalMarkedMass w-(dg a-(X).c)-(dg j-(X).c))=_
    rw [da,dj]; dsimp [u,profileToUpperPoint,Leaf4UpperCutoff.Point.K,Leaf4UpperCutoff.Point.A,
      Profile.t,Profile.c,faceBotProfile,anchorStar]; grind only
  have disj (i : Fin N) (ne : dg i≠m₀) : W a i+W j i≤1 := by
    have mn : m₀≤dg i := argMin_le hn dg i
    exact (KKTToSection.unconditional_exterior_disjoint μ W β feas.1 feas.2.1 feas.2.2 hit
      (by grind only)).2
  have nn (i : Fin N) : 0≤gap i := by
    dsimp only [gap]; by_cases b : dg i=m₀
    · rw [sat i b]; grind only
    · exact OrderedRing.mul_nonneg (by have := ceil i; grind only) (by have := disj i b; grind only)
  refine ⟨Fin N,V.asTests,pr,W a,W j,mv,bal,da.trans ud.symm,dj.trans ut.symm,
    ?_,?_,fun _ => True,full _,fun i _ => ⟨ceil i,?_⟩⟩
  · change V.val _=u.D-u.c; rw [paid,ud,uc,da]
  · change V.val _=u.t-u.c; rw [paid,ut,uc,dj]
  · intro sub
    change pr i<pr B at sub
    have ne : dg i≠m₀ := fun b => (Std.ne_of_lt sub) (sat i b)
    have val := mean_zero_point hp nn (sum.trans zero) i
    change (pr B-pr i)*(1-W a i-W j i)=0 at val
    apply Std.le_antisymm (disj i ne); apply Std.not_lt.mp; intro fail
    have := OrderedRing.mul_pos (show 0<pr B-pr i by grind only) (show 0<1-W a i-W j i by grind only)
    grind only

/-- The strict cut guards are unchanged. What is still needed on that
branch is a zero deficit and the two *original* conditional cut outputs. -/
def CutRemainder (x : Profile R) : Prop :=
  let u := profileToUpperPoint x
  182/125≤x.β → 495/10000≤x.w → u.beta<3*u.t → u.Q<u.alpha →
    2*u.A*u.K<u.T*u.alpha → ∀ z, Leaf4UpperCutoff.Miss u z →
    (∀ v, Leaf4UpperCutoff.Miss u v → v≤z) →
    u.Zt+3*u.K+u.V/u.M<(u.T/u.A)*(u.s+u.b-z) →
    u.Zt+3*u.K+2*u.V/u.M-u.A*u.M<(u.T/u.A)*(u.s+u.b-z) →
    u.K=0 ∧ (u.c<u.q*u.t → UpperCutoffAndLowerStripBridge.FreshPrices u) ∧
      (u.c<u.q*u.t → 0<u.cheap → u.q*u.g<u.b → UpperCutoffAndLowerStripBridge.ShoreWidths u)

theorem fresh_selection_iff (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (half : density μ W=1/2)
    (ctx : MasterContext X realY0) (leaf : Leaf4 X)
    (rows : ∀ i, rowCost μ W pr i=(X).c) (sat : ∀ i, dg i=m₀ → pr i=pr B) :
    FreshSelection X ↔ CutRemainder X := by
  obtain ⟨a,j,ok,_⟩ := least_occupied_probe hn hp feas face half ctx leaf (fun _ => 0)
  have eq := filled_anchors_iff_zero hn hp feas face ctx rows sat ok
  constructor <;> intro f lo large high cheap cut z miss greatest test₁ test₂
  · obtain ⟨filled,rest⟩ := f lo large high cheap cut z miss greatest test₁ test₂
    exact ⟨eq.mp filled,rest⟩
  · obtain ⟨zero,rest⟩ := f lo large high cheap cut z miss greatest test₁ test₂
    exact ⟨eq.mpr zero,rest⟩

/-- Same-table consumer: saturation supplies the entire price ceiling,
the measured column comparison supplies the probe, and the zero-deficit
construction supplies actual filled anchors. -/
theorem face_marked_reduced (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (half : density μ W=1/2)
    (rows : ∀ i, rowCost μ W pr i=(X).c) (ctx : MasterContext X realY0) (leaf : Leaf4 X)
    (sat : ∀ i, dg i=m₀ → pr i=pr B) (dom : ∀ i, dg i=D ∨ dg i=t₀ → sp i≤W B i)
    (cut : CutRemainder X) :
    ∃ d : MarkedData X, 182/125≤(X).β → 495/10000≤(X).w → Geometry d := by
  apply StepKKTToLeaf4MarkedGeometry.face_marked hn hp feas face _ (ceiling_of_bottom_saturation hn hp feas.2.1 face ctx sat)
    sat (probe_of_spoke_domination hn hp feas face half ctx leaf dom)
    ((fresh_selection_iff hn hp feas face half ctx leaf rows sat).mpr cut) ctx leaf
  intro i; rw [half]; exact rows i

/-- With a single minimum-degree cell all three old-window inputs are
theorems. No assertion that the minimum of a general support is unique. -/
theorem unique_bottom_marked (hp : ∀ i, 0 < μ i) (feas : FeasibleStep N μ β W)
    (face : FaceKKT μ one W β A w) (half : density μ W=1/2)
    (rows : ∀ i, rowCost μ W pr i=(X).c) (ctx : MasterContext X realY0) (leaf : Leaf4 X)
    (unique : ∀ i, dg i=m₀ → i=B) (cut : CutRemainder X) :
    ∃ d : MarkedData X, 182/125≤(X).β → 495/10000≤(X).w → Geometry d :=
  face_marked_reduced hn hp feas face half rows ctx leaf
    (fun i b => congrArg pr (unique i b))
    (fun k _ => Std.le_of_eq (spoke_eq_of_column_twins hn hp feas face half ctx leaf k
      (fun i b => congrArg (fun v => W v k) (unique i b)))) cut

/-- Unpacks the actual positive support, retaining its embedding, half
density, low cell, mass bounds, joint optimum, canonical face and one table.
The conditional conclusion is about that table, not a second KKT extraction. -/
theorem half_support_to_marked_inputs {n : Nat} {β b : R} {Y : Step n}
    (supp : HalfDensityMaximizerBridge.HalfSupport β b Y) :
    ∃ (k : Nat) (e : Fin k → Fin n), (∀ i j, e i=e j → i=j) ∧
      (∀ i, 0<Y.1 i ↔ ∃ j, e j=i) ∧
      let μ := fun i => Y.1 (e i)
      let W := fun i j => Y.2 (e i) (e j)
      ∃ (best : JointMax β (μ,W)) (v : List (R × Triple k)),
        let hn := pos_of_fsum_one best.1.1.2
        let x := faceBotProfile hn μ best.1.1.2 W β v
        density μ W=1/2 ∧ (∃ i, degree μ W i≤β/3) ∧ 0<(1/2-b/3)/b ∧
        (1/2-b/3)/b≤totalMarkedMass v ∧ totalMarkedMass v≤1/6 ∧
        ExtremalPriceCeilingAndBottomLaws.EqualRowCostFaceKKT μ best.1.1.2 W β
          (AdmissibleZero μ W β) v x.c ∧ (∀ i, price μ v i<1) ∧
        (MasterContext x realY0 → Leaf4 x →
          (∀ i, degree μ W i=x.m → price μ v i=x.star.q) →
          (∀ i, degree μ W i=x.D ∨ degree μ W i=x.t →
            spoke hn best.1.1.2 (W:=W) (β:=β) (w:=v) i≤x.star.f i) → CutRemainder x →
          ∃ d : MarkedData x, 182/125≤x.β → 495/10000≤x.w → Geometry d) := by
  obtain ⟨k,e,inj,sur,best,v,hp,half,low,face,rows,pos,lower,cap⟩ := supp
  let hn := pos_of_fsum_one best.1.1.2
  have eq := equalRowFace hp best.1.2 half face (Std.lt_of_lt_of_le pos lower) rows
  exact ⟨k,e,inj,sur,best,v,half,low,pos,lower,cap,eq,
    ExtremalPriceCeilingAndBottomLaws.price_lt_one eq,
    fun ctx leaf sat dom cut => face_marked_reduced hn hp best.1.2 face half rows ctx leaf sat dom cut⟩

private theorem swap_mean (μ : Fin N → R) (f : Fin N → Fin N → R) :
    mean μ (fun i => mean μ (f i))=mean μ (fun j => mean μ (fun i => f i j)) := by
  unfold mean
  rw [fsum_congr (fun i => (fsum_scale (μ i) (fun j => μ j*f i j)).symm),fsum_swap]
  apply fsum_congr; intro j; rw [← fsum_scale]; apply fsum_congr; intro i; grind only

/-- Real finite-step repricing on *any compatible face* of this optimizer.
Symmetry forces its total price and every paid row to agree with the old
table. No pointwise or degree-band agreement of the two prices is asserted. -/
theorem reprice_on_compatible_face (best : JointMax β (μ,W)) (hp : ∀ i, 0<μ i)
    (half : density μ W=1/2) (below : β<3/2)
    (old : FaceKKT μ best.1.1.2 W β A w)
    (rows : ∀ i, rowCost μ W pr i=1/2-β*totalMarkedMass w)
    {C : Mask N} (ok : Compatible μ W β C) :
    ∃ v, FaceKKT μ best.1.1.2 W β C v ∧ totalMarkedMass v=totalMarkedMass w ∧
      ∀ i, mean μ (fun k => price μ v k*W i k)=mean μ (fun k => pr k*W i k) := by
  obtain ⟨v,f,rv⟩ := joint_kkt_on_face best hp ok
  let V := KKTToSection.vertexMoment μ hp
  have mv := KKTToSection.vertexMoment_mass μ hp best.1.1.2
  have pair (x y : Fin N → R) (s c : R) (mass : mean μ x=3*s)
      (row : ∀ i, rowCost μ W y i=c) :
      mean μ (fun i => mean μ (fun k => (1-x i)*(W i k*(1-y k))))=c*(1-3*s) := by
    have inner (i) : V.val (fun k => (1-x i)*(W i k*(1-y k)))=c*(1-x i) := by
      rw [V.scale]; change (1-x i)*rowCost μ W y i=_; rw [row]; grind only
    change V.val (fun i => V.val _)=_
    rw [funext inner,V.scale,V.sub,V.constVal,mv]; change _*(1*1-mean μ x)=_; rw [mass]; grind only
  have common (i) : rowCost μ W (price μ v) i=1/2-β*totalMarkedMass v := (rv i).trans (congrArg (·-β*totalMarkedMass v) half)
  have left := pair pr (price μ v) _ _ old.balance common
  have right := pair (price μ v) pr _ _ f.balance rows
  rw [swap_mean] at left
  have flip (i k) : (1-pr k)*(W k i*(1-price μ v i))=(1-price μ v i)*(W i k*(1-pr k)) := by
    rw [show W k i=W i k from best.1.2.1 k i]; grind only
  rw [show (fun j => mean μ (fun i => (1-pr i)*(W i j*(1-price μ v j)))) =
    (fun j => mean μ (fun i => (1-price μ v j)*(W j i*(1-pr i)))) from
      funext fun j => congrArg (mean μ) (funext (flip j))] at left
  have bal := left.symm.trans right
  have zero : (3/2-β)*(totalMarkedMass v-totalMarkedMass w)=0 := by grind only
  have nz : 3/2-β≠0 := by grind only
  have eq : totalMarkedMass v=totalMarkedMass w := by
    have cancel := congrArg (fun r : R => (3/2-β)⁻¹*r) zero
    change (3/2-β)⁻¹*((3/2-β)*(totalMarkedMass v-totalMarkedMass w))=(3/2-β)⁻¹*0 at cancel
    rw [← Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.one_mul,Semiring.mul_zero] at cancel
    grind only
  exact ⟨v,f,eq,fun i => by rw [KKTToSection.paidRow_eq_deg_sub_rowCost,
    KKTToSection.paidRow_eq_deg_sub_rowCost,common,rows,eq]⟩

/-- No positive finite mark can be removed by the null-complement clause. -/
theorem keep_every_mark {keep : PosSupp w → Prop} (all : NullComplement (posSuppTestIntegral w) keep)
    (z : PosSupp w) : keep z := by
  apply Classical.byContradiction; intro no
  let f (t : PosSupp w) : R := if t.val=z.val then 1 else 0
  let g (t : Triple N) := weightAt w t*(if h : 0<weightAt w t then f ⟨t,h⟩ else 0)
  have nn (t : Triple N) : 0≤g t := by
    dsimp only [g,f]; split
    · next h => split <;> grind only
    · grind only
  have gz : 0<g z.val := by
    dsimp only [g]; rw [dite_eq_left z.property]
    change 0<weightAt w z.val*(if z.val=z.val then (1:R) else 0)
    rw [ite_eq_left (Eq.refl z.val),Semiring.mul_one]; exact z.property
  have pos : 0<posSuppIntegral w f :=
    (fsum_pos_iff fun i => fsum_nonneg (fun j => fsum_nonneg (fun k => nn (i,j,k)))).mpr
      ⟨_,(fsum_pos_iff fun j => fsum_nonneg (fun k => nn (z.val.1,j,k))).mpr
        ⟨_,(fsum_pos_iff fun k => nn (z.val.1,z.val.2.1,k)).mpr ⟨_,gz⟩⟩⟩
  have h := all (show (posSuppTestIntegral w).has f (posSuppIntegral w f) from rfl)
  change posSuppIntegral w (masked keep f)=posSuppIntegral w f at h
  have off : masked keep f=fun _ => 0 := by
    funext t; by_cases e : t=z
    · subst t; simp only [masked,no,ite_false]
    · have ne : t.val≠z.val := fun same => e (Subtype.ext same)
      simp [masked,f,ne]
  rw [off] at h
  have zero := (posSuppMoment w).constVal 0
  change posSuppIntegral w (fun _ => 0)=_ at zero
  rw [zero,Semiring.zero_mul] at h; exact (Std.ne_of_lt pos) h

namespace SplitBottom

def mass (i : Fin 4) : R := match i.val with
  | 0 | 1 => 1/8 | 2 => 1/3 | _ => 5/12

def graph (i j : Fin 4) : R := match i.val,j.val with
  | 0,2 | 2,0 => 7/24 | 1,2 | 2,1 => 17/24
  | 0,3 | 3,0 => 5/6 | 1,3 | 3,1 => 1/2
  | 2,3 | 3,2 => 1 | _,_ => 0

def table : List (R × Triple 4) := [(1/32,(2,3,0)),(1/32,(2,3,1))]

private theorem four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  rcases i with ⟨_ | _ | _ | _ | n,h⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · omega

private theorem vals : (0 : Fin 4).val=0 ∧ (1 : Fin 4).val=1 ∧ (2 : Fin 4).val=2 ∧ (3 : Fin 4).val=3 :=
  ⟨rfl,rfl,rfl,rfl⟩
private theorem mp (i : Fin 4) : 0<mass i := by
  rcases four i with rfl|rfl|rfl|rfl <;> simp only [mass,vals] <;> grind only
theorem normalized : fsum mass=1 := by
  change (1/8:R)+(1/8+(1/3+(5/12+0)))=1; grind only
private theorem av (f : Fin 4 → R) : mean mass f=(1/8)*f 0+((1/8)*f 1+((1/3)*f 2+((5/12)*f 3+0))) := rfl
private theorem degrees (i : Fin 4) : degree mass graph i=(match i.val with
    | 0 | 1 => 4/9 | 2 => 13/24 | _ => 1/2) := by
  unfold degree; rw [av]; rcases four i with rfl|rfl|rfl|rfl <;> simp only [graph,vals] <;> grind only
private theorem prices (i : Fin 4) : price mass table i=(match i.val with
    | 0 | 1 => 1/4 | 2 => 3/16 | _ => 3/20) := by
  have h := marginal_test mass mp table (fun j => if j=i then (1:R) else 0)
  rw [av] at h
  rcases four i with rfl|rfl|rfl|rfl <;>
    simp only [Fin.isValue,Fin.reduceEq,ite_true,ite_false,table,atoms,List.foldr_cons,List.foldr_nil,slots,vals] at h ⊢ <;>
    grind only

local notation "h4" => (by decide : 0<4)
local notation "x₄" => faceBotProfile h4 mass normalized graph (107/72) table

private theorem bottom_anchor : botAnchor h4 mass graph=0 := by
  have first : argMinAux 2 (by decide) (fun i => degree mass graph i.castSucc.castSucc)=0 := by
    change (if degree mass graph 1<degree mass graph 0 then (1:Fin 2) else 0)=0
    simp only [degrees,vals,ite_eq_right (Std.lt_irrefl : ¬(4/9:R)<4/9)]
  have two : argMinAux 3 (by decide) (fun i => degree mass graph i.castSucc)=0 := by
    change (if degree mass graph 2<degree mass graph (argMinAux 2 _ (fun i => degree mass graph i.castSucc.castSucc)).castSucc.castSucc
      then (2:Fin 3) else (argMinAux 2 _ (fun i => degree mass graph i.castSucc.castSucc)).castSucc)=0
    rw [first]; change (if degree mass graph 2<degree mass graph 0 then (2:Fin 3) else 0)=0
    rw [ite_eq_right (by simp only [degrees,vals]; grind only)]
  unfold botAnchor
  change (if degree mass graph 3<degree mass graph (argMinAux 3 _ (fun i => degree mass graph i.castSucc)).castSucc
    then (3:Fin 4) else (argMinAux 3 _ (fun i => degree mass graph i.castSucc)).castSucc)=0
  rw [two]; change (if degree mass graph 3<degree mass graph 0 then (3:Fin 4) else 0)=0
  rw [ite_eq_right (by simp only [degrees,vals]; grind only)]

private theorem coord : (x₄).m=4/9 ∧ (x₄).D=13/24 ∧ (x₄).t=1/2 := by
  have m : (x₄).m=4/9 := by change degree mass graph (botAnchor h4 mass graph)=_; rw [bottom_anchor,degrees]; rfl
  have hi : (x₄).D=13/24 := by
    apply Std.le_antisymm
    · change degree mass graph (topAnchor h4 mass graph)≤_
      rcases four (topAnchor h4 mass graph) with e|e|e|e <;> rw [e,degrees] <;> simp only [vals] <;> grind only
    · have h : degree mass graph 2≤(x₄).D := le_argMax h4 (degree mass graph) 2
      simpa only [degrees,vals] using h
  refine ⟨m,hi,?_⟩; unfold Profile.t; rw [m,hi]; change (107/72:R)-4/9-13/24=1/2; grind only

private theorem both (b : Fin 4) (bb : b=0 ∨ b=1) :
    hasTop h4 mass graph (2,3,b) ∧ hasBot h4 mass graph (2,3,b) := by
  refine ⟨.inl ?_,.inr (.inr ?_)⟩
  · change degree mass graph 2=(x₄).D; rw [coord.2.1,degrees]; rfl
  · change degree mass graph b=(x₄).m; rw [coord.1]; rcases bb with rfl|rfl <;> rw [degrees] <;> rfl

private theorem mixed_mass : (x₄).u=1/16 := by
  change massU h4 mass graph table=_; unfold massU; rw [table_test]
  simp only [table,atoms,List.foldr_cons,List.foldr_nil,ite_eq_left (both 0 (.inl rfl)),
    ite_eq_left (both 1 (.inr rfl))]; grind only

private theorem overlaps (i : Fin 4) : spoke h4 normalized (W:=graph) (β:=107/72) (w:=table) i =
    ((1/8)*(1/4*graph i 0)+(1/8)*(1/4*graph i 1))/(1/16) := by
  change mean mass (fun v => if decide (degree mass graph v=(x₄).m)=true then price mass table v*graph i v else 0)/(x₄).u=_
  rw [av,mixed_mass,coord.1]
  simp only [degrees,prices,vals,decide_eq_true_eq,ite_true,
    ite_eq_right (by grind only : (13/24:R)≠4/9),ite_eq_right (by grind only : (1/2:R)≠4/9)]
  grind only

private theorem failure : ¬HasProbeFloor h4 normalized (W:=graph) (β:=107/72) (w:=table) := by
  rintro ⟨a,j,da,dj,_,keep,all,bill⟩
  rw [coord.2.1] at da; rw [coord.2.2] at dj
  have a2 : a=2 := by rcases four a with rfl|rfl|rfl|rfl <;> simp only [degrees,vals] at da <;> first | rfl | (exfalso; grind only)
  have j3 : j=3 := by rcases four j with rfl|rfl|rfl|rfl <;> simp only [degrees,vals] at dj <;> first | rfl | (exfalso; grind only)
  subst a; subst j
  have wt : 0<weightAt table (2,3,0) := by simp [weightAt,table,atoms]; grind only
  let idx : PosSupp table := ⟨(2,3,0),wt⟩
  let z := raw h4 (one:=normalized) (β:=107/72) (W:=graph) idx
  have spec := raw_spec h4 (one:=normalized) (β:=107/72) (W:=graph) idx
  have kk : z.kind=.mixed := by
    have k := spec.1
    change z.kind=(if hasTop h4 mass graph (2,3,0) then
      (if hasBot h4 mass graph (2,3,0) then .mixed else .wing) else .ordinary) at k
    rw [ite_eq_left (both 0 (.inl rfl)).1,ite_eq_left (both 0 (.inl rfl)).2] at k; exact k
  let cost (i : Fin 4) := graph 0 i+(if degree mass graph i=(x₄).m then 0 else 1-graph 2 i-graph 3 i)
  have test := bill idx (keep_every_mark all idx)
  change (spoke h4 normalized (W:=graph) (β:=107/72) (w:=table) 2+spoke h4 normalized (W:=graph) (β:=107/72) (w:=table) 3)*z.kind.b+
    _*z.kind.Q+_*z.kind.w-0≤_ at test
  rw [kk] at test; simp only [Kind.b,Kind.Q,Kind.w,Semiring.mul_one,Semiring.mul_zero,
    Semiring.add_zero] at test
  have eval (v : Typical x₄) : (x₄).star.f v.val+offGap (bottom x₄)
      (fun i => graph 2 i.val) (fun i => graph 3 i.val) v=cost v.val := by
    change graph (botAnchor h4 mass graph) v.val + (if decide (degree mass graph v.val=(x₄).m)=true then 0 else _)=_
    simp only [cost,bottom_anchor,decide_eq_true_eq]
  change _ ≤ ((x₄).star.f _+offGap (bottom x₄) (fun i => graph 2 i.val) (fun i => graph 3 i.val) _) +
    ((x₄).star.f _+offGap (bottom x₄) (fun i => graph 2 i.val) (fun i => graph 3 i.val) _) +
    ((x₄).star.f _+offGap (bottom x₄) (fun i => graph 2 i.val) (fun i => graph 3 i.val) _) at test
  simp only [eval] at test
  change _≤z.total cost at test
  have total : z.total cost=cost 2+cost 3+cost 0 := spec.2.1.total_eq cost
  rw [total,overlaps,overlaps] at test
  simp only [cost,coord.1,degrees,graph,vals,ite_true,
    ite_eq_right (by grind only : (13/24:R)≠4/9),ite_eq_right (by grind only : (1/2:R)≠4/9)] at test
  grind only

/-- A half-density capped kernel with both price conditions, strict degree
separation, actual mixed marks and no probe floor. This is a control for the
averaging argument, not a joint maximizer or an active master profile. -/
theorem four_cell_obstruction :
    FeasibleStep 4 mass (107/72) graph ∧ density mass graph=1/2 ∧
    (∀ i, price mass table i≤(x₄).star.q) ∧
    (∀ i, degree mass graph i=(x₄).m → price mass table i=(x₄).star.q) ∧
    (x₄).m<(x₄).t ∧ (x₄).t<(x₄).D ∧ (x₄).u=1/16 ∧
    ¬HasProbeFloor h4 normalized (W:=graph) (β:=107/72) (w:=table) := by
  have q : (x₄).star.q=1/4 := by change price mass table (botAnchor h4 mass graph)=_; rw [bottom_anchor,prices]; rfl
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,by rw [coord.1,coord.2.2]; grind only,
    by rw [coord.2.2,coord.2.1]; grind only,mixed_mass,failure⟩
  · intro i j; rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;> rfl
  · intro i j; rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
      simp only [graph,vals] <;> constructor <;> grind only
  · rintro ⟨i,j,k⟩ ⟨u,v,z⟩
    rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
      rcases four k with rfl|rfl|rfl|rfl <;> simp only [graph,vals] at u v z <;>
      first | exact (Std.lt_irrefl u).elim | exact (Std.lt_irrefl v).elim | exact (Std.lt_irrefl z).elim |
        (simp only [slots,degrees,vals]; grind only)
  · unfold density; rw [av]; simp only [degrees,vals]; grind only
  · intro i; rw [q]; rcases four i with rfl|rfl|rfl|rfl <;> simp only [prices,vals] <;> grind only
  · intro i h; rw [coord.1] at h; rw [q]
    rcases four i with rfl|rfl|rfl|rfl <;> simp only [prices,degrees,vals] at h ⊢ <;> grind only

end SplitBottom

end Erdos1033.HalfSupportToMarkedInputsBridge
