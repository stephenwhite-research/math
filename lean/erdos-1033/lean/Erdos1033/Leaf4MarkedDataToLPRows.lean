import Erdos1033.MasterGlueExhaustion
import Erdos1033.B1AndSharpControls
import Erdos1033.Leaf3AndForcedInvariants
import Leaf4RawBillsAndSeams

/-! Physical (unscaled) inputs of 3051. The selected candidate is never
replaced by a rational approximation. `TestIntegral` only needs the displayed
integrable tests; no measure on all subsets of an atomless space is required. -/

set_option autoImplicit false
namespace Erdos1033.MarkedToLP
open Lean.Grind MasterGlue Leaf4RawBills

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def state (x : MasterGlue.Profile R) : State R :=
  ⟨3/2-x.β, x.s, x.star.q, x.D+x.t-1, x.D-1/2, x.u, x.w⟩

abbrev Typical (x : MasterGlue.Profile R) := {i : x.star.V // x.star.μ.typical i}

def kernel (x : MasterGlue.Profile R) (i j : Typical x) : R := x.entry i.val j.val

def observed (x : MasterGlue.Profile R) (h : Typical x) (J : Typical x → Prop) :
    Observables (Typical x) R :=
  ⟨fun i => x.degree i.val, fun i => x.star.p i.val, fun i => x.entry h.val i.val,
    fun i => x.star.f i.val, J⟩

theorem selectedCoordinates {x : MasterGlue.Profile R} (sel : Selected x) (leaf : Leaf4 x) :
    (state x).β=x.β ∧ (state x).D=x.D ∧ (state x).t=x.t ∧ (state x).m=x.m ∧
    (state x).c=x.c ∧ (state x).Q=x.q_m ∧ 0 < (state x).b := by
  obtain ⟨ub,_,_,_,sum⟩ := sel.masses leaf.interior
  have zero := leaf.bottomOnly
  dsimp [state,State.β,State.D,State.t,State.m,State.c,State.Q,
    MasterGlue.Profile.t,MasterGlue.Profile.c]; grind only

/-- The selected `Mean` only asserts affine linearity. Positivity on its
integrable functions is an additional graph-measure law, not part of `StarLaws`. -/
def PositiveMean (x : MasterGlue.Profile R) : Prop :=
  ∀ f g : x.star.V → R, x.star.μ.integrable f → x.star.μ.integrable g →
    (∀ i, x.star.μ.typical i → f i ≤ g i) → x.star.μ.val f ≤ x.star.μ.val g

def starTests (x : MasterGlue.Profile R) (positive : PositiveMean x) :
    TestIntegral (Typical x) R where
  has f c := ∃ g : x.star.V → R, x.star.μ.integrable g ∧ x.star.μ.val g=c ∧
    ∀ i : Typical x, g i.val=f i
  plus := by
    rintro f g c d ⟨u,iu,hu,ru⟩ ⟨v,iv,hv,rv⟩
    obtain ⟨i,e⟩ := x.star.μ.affine (h := fun k => u k+v k) 1 1 0 iu iv
      (fun _ _ => by grind only)
    exact ⟨_,i,by grind only,fun k => by rw [ru k,rv k]⟩
  minus := by
    rintro f g c d ⟨u,iu,hu,ru⟩ ⟨v,iv,hv,rv⟩
    obtain ⟨i,e⟩ := x.star.μ.affine (h := fun k => u k-v k) 1 (-1) 0 iu iv
      (fun _ _ => by grind only)
    exact ⟨_,i,by grind only,fun k => by rw [ru k,rv k]⟩
  times := by
    rintro c f d ⟨u,iu,hu,ru⟩
    obtain ⟨i,e⟩ := x.star.μ.affine (h := fun k => c*u k) c 0 0 iu iu
      (fun _ _ => by grind only)
    exact ⟨_,i,by grind only,fun k => by rw [ru k]⟩
  mono := by
    rintro f g c d ⟨u,iu,hu,ru⟩ ⟨v,iv,hv,rv⟩ le
    rw [← hu,← hv]
    exact positive u v iu iv (fun k hk => by
      have a := ru ⟨k,hk⟩; have b := rv ⟨k,hk⟩; have t := le ⟨k,hk⟩; grind only)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem renameTest {X : Type} {μ : TestIntegral X R} {f g : X → R} {x y : R}
    (h : μ.has f x) (fg : ∀ i, f i=g i) (xy : x=y) : μ.has g y :=
  (funext fg) ▸ xy ▸ h

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem constTest {X : Type} {μ : TestIntegral X R} (one : μ.has (fun _ => 1) 1)
    (k : R) : μ.has (fun _ => k) k := by simpa only [Semiring.mul_one] using μ.times k one

private theorem nn {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b :=
  OrderedRing.mul_nonneg ha hb

private theorem scale {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c*a ≤ c*b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc

private theorem cancel (a : R) {b : R} (hb : 0 < b) : a/b*b=a := by
  rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (show b ≠ 0 by grind only),
    Semiring.mul_one]

/-- These ordinary, paid and deficit tests all use the original window price
on the full-measure set of the master, not the later cut price. -/
theorem selectedStarTests {x : MasterGlue.Profile R} (sel : Selected x) (posμ : PositiveMean x)
    (h : Typical x) (J : Typical x → Prop) :
    let μ := starTests x posμ
    let o := observed x h J
    μ.has (fun _ => 1) 1 ∧ μ.has o.price (3*x.s) ∧ μ.has o.bottom x.m ∧
      μ.has (fun i => o.price i*o.bottom i) (x.m-x.c) ∧
      μ.has (fun i => pos ((1-x.star.q)-o.price i)) (x.c-x.star.q*x.m) := by
  let z := sel.starInputs
  have law := s2_star_filling z
  obtain ⟨iOne,vOne⟩ := x.star.μ.affine (h := fun _ => 1) 0 0 1 z.intP z.intP
    (fun _ _ => by grind only)
  let paid := fun i => x.star.p i*x.star.f i
  obtain ⟨iPaid,vPaid⟩ := x.star.μ.affine (h := paid) 1 (-1) 0 z.intF z.intRow
    (fun _ _ => by dsimp [paid]; grind only)
  let deficit := fun i => MasterGlue.posPart (1-x.star.q-x.star.p i)
  obtain ⟨iDef,_⟩ := x.star.μ.affine (h := deficit) 1 (-x.star.q) 0 z.intRow z.intF
    (fun i hi => by
      have eqn := (s2_star_pointwise (x.star.p i) x.star.q (x.star.f i)
        (z.spoke i hi).1 (z.spoke i hi).2.1 (z.spoke i hi).2.2).2.2
      dsimp [deficit]; grind only)
  refine ⟨⟨_,iOne,by grind only,fun _ => rfl⟩,⟨_,z.intP,z.total,fun _ => rfl⟩,
    ⟨_,z.intF,z.degree,fun _ => rfl⟩,⟨_,iPaid,?_,fun _ => rfl⟩,
    ⟨_,iDef,law.gamma.symm,fun _ => rfl⟩⟩
  rw [z.degree,z.row] at vPaid; grind only

open Classical in
noncomputable def masked {Y : Type} (keep : Y → Prop) (f : Y → R) (i : Y) : R :=
  if keep i then f i else 0

/-- A pair-specific null complement: deleting it preserves each already
integrable test and its original integral, including the two ordinary and
two price-weighted rows. This never requires a common set for all pairs. -/
def NullComplement {Y : Type} (μ : TestIntegral Y R) (keep : Y → Prop) : Prop :=
  ∀ {f a}, μ.has f a → μ.has (masked keep f) a

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem monoOn {Y : Type} {μ : TestIntegral Y R} {keep : Y → Prop}
    (full : NullComplement μ keep) {f g a b} (hf : μ.has f a) (hg : μ.has g b)
    (le : ∀ i, keep i → f i ≤ g i) : a ≤ b := by
  apply μ.mono (full hf) (full hg)
  intro i; unfold masked; split
  · next hi => exact le i hi
  · exact Std.le_refl _

/-- Integrate the two actual rows of an occupied H--J pair. On `L`, the
lambda density vanishes; outside `L` the rows have disjoint support. The
paid overlap on `L` is bounded by its entire paid mass, even for fractional
entries: no bottom-twin or infimum-attainment assumption is needed. -/
theorem occupiedPayments {X : Type} {p : State R} {o : Observables X R}
    {μ : TestIntegral X R} (one : μ.has (fun _ => 1) 1)
    (pr : μ.has o.price (3*p.s)) (keep : X → Prop) (full : NullComplement μ keep)
    (prices : ∀ i, keep i → 0 ≤ o.price i ∧ o.price i ≤ p.q)
    (ht : μ.has o.top p.D) (hp : μ.has (fun i => o.price i*o.top i) (p.D-p.c))
    (j : X → R) (jt : μ.has j p.t) (jp : μ.has (fun i => o.price i*j i) (p.t-p.c))
    (L : X → Bool) (sat : ∀ i, keep i → L i=true → o.price i=p.q)
    (bm : μ.has (fun i => if L i then o.price i else 0) p.b)
    (off : ∀ i, keep i → L i=false → o.top i+j i ≤ 1) (edge : ∀ i, keep i → o.top i ≤ 1 ∧ j i ≤ 1) :
    2*p.d*p.s ≤ p.A*p.g ∧ p.e ≤ p.b := by
  have K := monoOn full (μ.plus (μ.minus (μ.times p.q ht) hp) (μ.minus (μ.times p.q jt) jp))
    (μ.minus (constTest one p.q) pr) (fun i hi => by
      cases e : L i with
      | true => rw [sat i hi e]; grind only
      | false =>
        have s := scale (off i hi e) (show 0 ≤ p.q-o.price i by have := (prices i hi).2; grind only)
        grind only)
  have E := monoOn full (μ.minus (μ.plus hp jp) pr) bm (fun i hi => by
    cases e : L i with
    | true =>
      simp only [ite_true]
      have s := scale (show o.top i+j i-1 ≤ 1 by have := edge i hi; grind only) (prices i hi).1
      grind only
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have s := scale (off i hi e) (prices i hi).1; grind only)
  dsimp [State.D,State.t,State.c,State.β,State.A,State.e] at *; grind only

private theorem anchorBounds {p : State R} (inter : p.Interior) (ss : 0 ≤ p.s)
    (dlo : 35/1000 ≤ p.d) (k : 2*p.d*p.s ≤ p.A*p.g) (e : p.e ≤ p.b) :
    4*p.d*p.s ≤ p.g ∧ 2*p.d*p.s ≤ p.x ∧ 2*p.d*p.s ≤ p.e ∧
    (7/100)*p.s ≤ p.b := by
  have ds := nn (show 0 ≤ p.d by grind only) ss
  have dmin := OrderedRing.mul_le_mul_of_nonneg_right dlo ss
  have gn : 0 ≤ p.g := Std.not_lt.mp fun n => by
    have neg := OrderedRing.mul_lt_mul_of_pos_left n inter.signs.1; grind only
  have aq := OrderedRing.mul_le_mul_of_nonneg_right
    (show p.A ≤ 1/2 by have := inter.half; dsimp [State.A]; grind only) gn
  have dt := inter.signs.2.2.2.2.1
  have id := p.identities.2.2.1
  dsimp [State.e] at *; grind only

open Classical in
noncomputable def bottom (x : MasterGlue.Profile R) (i : Typical x) : Bool :=
  decide (x.degree i.val=x.m)

/-- R008 for the actual selected `x.u`, with the two regular occupied
rows evaluated against `x.star.μ` on the same vertex space. The analytic
task is to produce the H--J pair, its row identities and exterior cap. -/
theorem selectedR008 {x : MasterGlue.Profile R} (sel : Selected x) (leaf : Leaf4 x)
    (score : TopScore x.β) (posμ : PositiveMean x) (h j : Typical x)
    (qbox : 1/2 ≤ x.star.q ∧ x.star.q < 1)
    (keep : Typical x → Prop) (full : NullComplement (starTests x posμ) keep)
    (prices : ∀ i : Typical x, keep i → 0 ≤ x.star.p i.val ∧ x.star.p i.val ≤ x.star.q)
    (hd : (starTests x posμ).has (fun i => x.entry h.val i.val) x.D)
    (hp : (starTests x posμ).has (fun i => x.star.p i.val*x.entry h.val i.val) (x.D-x.c))
    (jd : (starTests x posμ).has (fun i => x.entry j.val i.val) x.t)
    (jp : (starTests x posμ).has (fun i => x.star.p i.val*x.entry j.val i.val) (x.t-x.c))
    (sat : ∀ i : Typical x, keep i → bottom x i=true → x.star.p i.val=x.star.q)
    (bm : (starTests x posμ).has (fun i => if bottom x i then x.star.p i.val else 0) x.u)
    (off : ∀ i : Typical x, keep i → bottom x i=false → x.entry h.val i.val+x.entry j.val i.val ≤ 1)
    (edge : ∀ i : Typical x, keep i → x.entry h.val i.val ≤ 1 ∧ x.entry j.val i.val ≤ 1) :
    (7/100)*x.s ≤ x.u := by
  let J := fun i : Typical x => x.degree i.val=x.t ∧ 0 < x.entry h.val i.val
  obtain ⟨_,D,t,m,c,_,_⟩ := selectedCoordinates sel leaf
  have inter : (state x).Interior :=
    ⟨qbox.1,qbox.2,by rw [m,t]; exact leaf.interior.1,by rw [t,D]; exact leaf.interior.2⟩
  have basics := selectedStarTests sel posμ h J
  rw [← D] at hd hp; rw [← t] at jd jp; rw [← c] at hp jp
  obtain ⟨K,e⟩ := occupiedPayments (p := state x) (o := observed x h J)
    basics.1 basics.2.1 keep full prices hd hp (fun i => x.entry j.val i.val) jd jp
    (bottom x) sat bm off edge
  exact (anchorBounds inter (Std.le_of_lt leaf.size.1)
    (by have := score.2; dsimp [state]; grind only) K e).2.2.2

variable {X I : Type} {p : State R} {o : Observables X R} {mark : I → Mark X}
  {μ : TestIntegral X R} {ν : TestIntegral I R} {n φ PQ Pn paid : R}

/-- B1a on integrable tests, with the *sum* of the three marginals. -/
def PaidMarginal (o : Observables X R) (mark : I → Mark X)
    (μ : TestIntegral X R) (ν : TestIntegral I R) : Prop :=
  ∀ (f : X → R) (v : R), μ.has (fun i => o.price i*f i) v →
    ν.has (fun i => (mark i).total f) v

section Selection
variable {x : MasterGlue.Profile R} {h : Typical x} {J : Typical x → Prop}
  {posμ : PositiveMean x} {marks : I → Mark (Typical x)}
local notation "S" => state x
local notation "O" => observed x h J
local notation "Mμ" => starTests x posμ

/-- An explicit constructor into the imported marked graphon API. Its
ordinary tests are on the selected mean and its marked tests use one law.
The wing mass is deduced rather than postulated. -/
theorem selectedGraphonTests (sel : Selected x) (leaf : Leaf4 x)
    (v : VertexLaws S O) (laws : ∀ i, MarkLaws S O (marks i))
    (marg : PaidMarginal O marks Mμ ν)
    (mean : (Mμ).has (O).deg (1/2)) (paidD : (Mμ).has (fun i => (O).price i*(O).deg i) (x.β*x.s))
    (top : (Mμ).has (O).top x.D) (paidH : (Mμ).has (fun i => (O).price i*(O).top i) (x.D-x.c))
    (payment : (Mμ).has (fun i => (O).price i*((O).v S i*(O).r S i)) paid)
    (mixed : ν.has (fun i => (marks i).kind.b) x.u)
    (neither : ν.has (fun i => (marks i).kind.w) x.w)
    (center : ν.has (fun i => (marks i).kind.n) n) (flat : ν.has (fun i => (marks i).kind.φ) φ)
    (spreadQ : ν.has (fun i => (marks i).kind.Q*(marks i).Δ (O).deg) PQ)
    (spreadN : ν.has (fun i => (marks i).kind.n*(marks i).Δ (O).deg) Pn) :
    GraphonTests S O marks Mμ ν n φ PQ Pn paid := by
  obtain ⟨β,D,_,m,c,_,_⟩ := selectedCoordinates sel leaf
  obtain ⟨one,pr,bot,pbot,_⟩ := selectedStarTests sel posμ h J
  have p1 := marg (fun _ => 1) (3*x.s) (by simpa only [Semiring.mul_one] using pr)
  have mass : ν.has (fun _ => 1) x.s :=
    renameTest (ν.times (1/3) p1) (fun _ => by dsimp [Mark.total]; grind only) (by grind only)
  have wing : ν.has (fun i => (marks i).kind.Q) (S).Q :=
    renameTest (ν.minus (ν.minus mass neither) mixed)
      (fun i => by cases (marks i).kind <;> dsimp [Kind.w,Kind.b,Kind.Q] <;> grind only) rfl
  have zero : ν.has (fun _ => 0) 0 :=
    renameTest (ν.minus mass mass) (fun _ => by grind only) (by grind only)
  have fill := (s2_star_filling sel.starInputs).filling
  refine ⟨v,laws,one,pr,mean,?_,?_,?_,?_,?_,fun i => fill i.val i.property,payment,
    marg _ _ payment,marg _,zero,mixed,wing,neither,center,flat,spreadQ,spreadN⟩
  · rw [β]; exact paidD
  · rw [D]; exact top
  · rw [D,c]; exact paidH
  · rw [m]; exact bot
  · rw [m,c]; exact pbot
end Selection

private theorem deficitTest (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    μ.has (fun i => pos (p.A-o.price i)) p.Γ :=
  renameTest (μ.minus (μ.times p.A g.bottom) g.paidBottom) (fun i => by
    by_cases h : o.price i < p.A
    · rw [(g.filling i).1 h]; unfold pos; split <;> grind only
    by_cases h' : p.A < o.price i
    · rw [(g.filling i).2 h']; unfold pos; split <;> grind only
    have eqn : o.price i=p.A := by grind only
    rw [eqn]; unfold pos; split <;> grind only) (by dsimp [State.Γ,State.A]; grind only)

/-- R015--R018: all four expressions are ordinary same-price integrals
of nonnegative densities. -/
theorem densityRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ p.N ∧ 0 ≤ p.Z ∧ 0 ≤ p.V ∧ 0 ≤ p.V₀ := by
  have z := constTest g.one 0
  have N := μ.minus (constTest g.one p.q) g.price
  have Z := μ.minus (μ.times p.q g.top) g.paidTop
  have V₀ := μ.minus (μ.times p.D N) (μ.minus (μ.times p.q g.degree) g.paidDegree)
  have V := μ.minus V₀ (μ.times p.k Z)
  have nz (i : X) : 0 ≤ p.q-o.price i := by have := (g.vertex.price i).2; grind only
  have hn := μ.mono z N nz
  have hz := μ.mono z Z (fun i => by have := nn (nz i) (g.vertex.top i).1; grind only)
  have hv := μ.mono z V (fun i => by
    have := nn (nz i) (reducedRange g.vertex i).1
    dsimp [Observables.v] at *; grind only)
  have hv₀ := μ.mono z V₀ (fun i => by
    have := nn (nz i) (show 0 ≤ p.D-o.deg i by have := (g.vertex.degree i).2; grind only)
    grind only)
  dsimp [State.V,State.V₀,State.N,State.Z,State.A,State.D,State.c,State.β,State.k,
    State.t] at *; grind only

/-- R022, R023 and R025. The upper chord and the mixed degree/price
moment are proved pointwise before applying monotonicity. -/
theorem gammaRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ p.Γ ∧ p.Γ ≤ p.A*(1-3*p.s/p.q) ∧
      0 ≤ p.M*p.Γ-p.A*(1/2-p.m)+p.s*(p.β-3*p.m) := by
  have γ := deficitTest g
  have non (i : X) : 0 ≤ pos (p.A-o.price i) := by unfold pos; split <;> grind only
  have gnn := μ.mono (constTest g.one 0) γ non
  have ch := μ.mono (μ.times p.q γ) (μ.times p.A (μ.minus (constTest g.one p.q) g.price))
    (fun i => by
      have h := g.vertex.price i
      have aq : 0 ≤ p.q-p.A := by have := g.vertex.interior.half; dsimp [State.A]; grind only
      have n₁ := nn aq h.1
      have n₂ := nn (Std.le_of_lt g.vertex.interior.signs.1) (show 0 ≤ p.q-o.price i by grind only)
      unfold pos; split <;> grind only)
  have moment := μ.mono (μ.minus (μ.times p.A (μ.minus g.degree (constTest g.one p.m)))
      (μ.minus g.paidDegree (μ.times p.m g.price))) (μ.times p.M γ) (fun i => by
    have box := g.vertex.degree i
    have h₁ := scale (show p.A-o.price i ≤ pos (p.A-o.price i) by unfold pos; split <;> grind only)
      (show 0 ≤ o.deg i-p.m by grind only)
    have h₂ := scale (show o.deg i-p.m ≤ p.M by dsimp [State.M]; grind only) (non i)
    grind only)
  refine ⟨gnn,?_,by grind only⟩
  apply Std.not_lt.mp; intro opp
  have big := OrderedRing.mul_lt_mul_of_pos_right opp g.vertex.interior.signs.2.1
  have eqn := congrArg (p.A * ·) (cancel (3*p.s) g.vertex.interior.signs.2.1)
  grind only

open Classical in
noncomputable def lowDensity (p : State R) (o : Observables X R) (i : X) : R :=
  if o.deg i ≤ p.t then pos (p.A-o.price i) else 0

/-- R033 and V11; the auxiliary is the actual restricted positive-part
integral, not a free number fitted to the box. -/
theorem lowRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid) {low : R}
    (measured : μ.has (lowDensity p o) low) :
    0 ≤ low ∧ low ≤ p.Γ ∧ low ≤ 1/2 := by
  have nnP (i : X) : 0 ≤ pos (p.A-o.price i) := by unfold pos; split <;> grind only
  have l := μ.mono (constTest g.one 0) measured (fun i => by
    unfold lowDensity; split <;> first | exact nnP i | grind only)
  have u := μ.mono measured (deficitTest g) (fun i => by
    unfold lowDensity; split <;> first | exact nnP i | grind only)
  have v := μ.mono (deficitTest g) (constTest g.one p.A) (fun i => by
    have := (g.vertex.price i).1; have := g.vertex.interior.signs.1
    unfold pos; split <;> grind only)
  have := g.vertex.interior.half; dsimp [State.A] at v; grind only

/-- R024: the mixed bottom slot contributes the *reserved* `T b/q`
to all excess. Every other slot contributes a nonnegative amount. -/
theorem excessRow (g : GraphonTests p o mark μ ν n φ PQ Pn paid) : 0 ≤ p.E := by
  have ep (i : X) := priceIdentities g.vertex.interior.signs.1
    (show p.A+p.q=1 by dsimp [State.A]; grind only)
    (show p.A ≤ p.q by have := g.vertex.interior.half; dsimp [State.A]; grind only)
    (g.vertex.price i).1 (g.vertex.price i).2
  have exc : μ.has (fun i => o.price i*o.G p i) (3*p.s-p.A+p.Γ) :=
    renameTest (μ.minus (μ.plus (deficitTest g) g.price) (constTest g.one p.A))
      (fun i => by
        have eqn := (ep i).2.2.2.2
        change o.price i*o.G p i=pos (o.price i-p.A) at eqn
        rw [eqn]; unfold pos; split <;> split <;> grind only) (by grind only)
  have bottomRate := priceAtBottom g.vertex.interior.signs.1
    (show p.A+p.q=1 by dsimp [State.A]; grind only)
    (show p.A ≤ p.q by have := g.vertex.interior.half; dsimp [State.A]; grind only)
  have le := ν.mono (ν.times (p.T/p.q) g.mixed) (g.excessMarginal _ exc) (fun i => by
    have f (v : X) : 0 ≤ o.G p v := (ep v).2.1
    have a := f (mark i).i; have b := f (mark i).j; have c := f (mark i).l
    have supp := (g.marks i).support
    cases e : (mark i).kind <;> simp only [e,Kind.b,Mark.total] at *
    · have eqn : o.G p (mark i).l=p.T/p.q := by
        simp only [Observables.G,supp.2.2,bottomRate,State.T]
      grind only
    all_goals grind only)
  dsimp [State.E]; simp only [Field.div_eq_mul_inv] at *; grind only

private theorem flatMiss {i : X} (v : VertexLaws p o) (hi : p.t ≤ o.deg i)
    (notJ : ¬o.bridge i) : o.top i=0 := by
  by_cases eqn : o.deg i=p.t
  · have := v.tieBridge i eqn; have := (v.top i).1; grind only
  · exact v.highMiss i (by grind only)

private theorem oneHit {z : Mark X} (v : VertexLaws p o) (l : MarkLaws p o z)
    (di : o.deg z.i < p.D) (dj : o.deg z.j < p.D) (dl : o.deg z.l < p.D) :
    z.total o.top ≤ 1 := by
  have ds := l.tight; dsimp [Mark.total] at ds
  have zero {i j : X} (h : o.top i*o.top j=0) : o.top i=0 ∨ o.top j=0 := by
    by_cases zi : o.top i=0
    · exact .inl zi
    · refine .inr (Std.le_antisymm (Std.not_lt.mp (fun pos => ?_)) (v.top j).1)
      have neg := OrderedRing.mul_pos (show 0 < o.top i by have := (v.top i).1; grind only) pos
      grind only
  have a := zero (l.cap.1 (by grind only)); have b := zero (l.cap.2.1 (by grind only))
  have c := zero (l.cap.2.2 (by grind only))
  have := (v.top z.i).2; have := (v.top z.j).2; have := (v.top z.l).2
  dsimp [Mark.total]; grind only

private theorem atomTop {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z) :
    z.total o.top ≤ z.kind.b*(1+o.top z.l)+2*z.kind.Q+z.kind.w := by
  have u := (v.top z.j).2; have l := (v.top z.l).2
  have supp := s.support
  cases e : z.kind with
  | mixed =>
    rw [e] at supp
    have miss := v.highMiss z.i (by rw [supp.1]; exact v.interior.tD)
    dsimp [Mark.total,Kind.b,Kind.Q,Kind.w]; grind only
  | wing =>
    rw [e] at supp
    have d := s.tight; dsimp [Mark.total] at d
    have id := p.identities.1
    have miss := v.highMiss z.i (by have := supp.1; have := v.interior.tD; grind only)
    dsimp [Mark.total,Kind.b,Kind.Q,Kind.w]; grind only
  | center =>
    rw [e] at supp
    have bnd := oneHit v s (by rw [supp.1]; exact v.interior.tD) supp.2.2.2
      (by have := supp.2.2.1; have := supp.2.2.2; grind only)
    dsimp [Kind.b,Kind.Q,Kind.w]; grind only
  | ordinary =>
    rw [e] at supp
    have bnd := oneHit v s supp.1 supp.2.1 supp.2.2
    dsimp [Kind.b,Kind.Q,Kind.w]; grind only
  | flat =>
    rw [e] at supp
    obtain ⟨⟨a,b,c⟩,i,j,k⟩ := supp
    have := flatMiss v a i; have := flatMiss v b j; have := flatMiss v c k
    dsimp [Mark.total,Kind.b,Kind.Q,Kind.w]; grind only

/-- R020 is a paid top count on the three *slots* of the original
triangles. Projection overlap is harmless; no noncheap split is made. -/
theorem topCount (g : GraphonTests p o mark μ ν n φ PQ Pn paid) (marg : PaidMarginal o mark μ ν) :
    p.α ≤ p.a := by
  have h := ν.mono (marg _ _ g.paidTop)
    (ν.plus (ν.plus (ν.times 2 g.mixed) (ν.times 2 g.wing)) g.neither) (fun i => by
      have x := atomTop g.vertex (g.marks i)
      have ub := (g.vertex.top (mark i).l).2
      cases e : (mark i).kind <;> simp only [e,Kind.b,Kind.Q,Kind.w] at x ⊢ <;> grind only)
  dsimp [State.α,State.a,State.Q] at *; grind only

/-- R009 and R038, including the lower bound on the same measured spread. -/
theorem wingRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ p.Q ∧ 0 ≤ PQ ∧ PQ ≤ p.F*p.Q := by
  have point (i : I) : 0 ≤ (mark i).kind.Q*(mark i).Δ o.deg ∧
      (mark i).kind.Q*(mark i).Δ o.deg ≤ p.F*(mark i).kind.Q := by
    have supp := (g.marks i).support
    have lim := (g.vertex.degree (mark i).l).1
    cases e : (mark i).kind <;> simp only [e,Kind.Q] at *
    all_goals dsimp [Mark.Δ,State.F]; grind only
  exact ⟨ν.mono g.zero g.wing (fun i => by cases (mark i).kind <;> dsimp [Kind.Q] <;> grind only),
    ν.mono g.zero g.wingSpread (fun i => (point i).1),
    ν.mono g.wingSpread (ν.times p.F g.wing) (fun i => (point i).2)⟩

/-- The two optional ratio rows and the absolute `w` box use *band
membership*, not graphon stationarity. Band 0 uses .006; bands 1--8 use .01. -/
theorem bandRows (k : Band) {s w : R} (domain : InBand k s w) :
    (if k=.b0 then 3/500 else 1/100)*s ≤ w ∧
    (k=.b0 → w ≤ (1/100)*s) ∧ (window k).1 ≤ w ∧ w ≤ (window k).2 := by
  cases k <;> simp only [InBand,window,lower,pivot] at domain ⊢ <;> grind only

open Classical in
noncomputable def high (p : State R) : Bool := decide (p.β < 3*p.t)

theorem middleRow (p : State R) :
    0 ≤ (if high p then 3*p.t-p.β else p.β-3*p.t) ∧
      (3*p.t=p.β → high p=false) := by
  unfold high; by_cases h : p.β < 3*p.t <;> simp only [h,decide_true,decide_false,
    Bool.false_eq_true,ite_true,ite_false] <;> grind only

private theorem markedMassSigns (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ p.b ∧ 0 ≤ p.w := by
  exact ⟨ν.mono g.zero g.mixed (fun i => by cases (mark i).kind <;> dsimp [Kind.b] <;> grind only),
    ν.mono g.zero g.neither (fun i => by cases (mark i).kind <;> dsimp [Kind.w] <;> grind only)⟩

/-- R003--R014, R020--R021 (R008 included). The last two inputs are
exactly the outputs of `occupiedPayments`, not a numerical strip test.
`q=.5` is included throughout. -/
theorem physicalRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid) (marg : PaidMarginal o mark μ ν)
    (dlo : 35/1000 ≤ p.d) (dhi : p.d ≤ 394/10000)
    (K : 2*p.d*p.s ≤ p.A*p.g) (pay : p.e ≤ p.b) :
    p.w ≤ p.s/2 ∧ (7/100)*p.s ≤ p.g ∧ p.g ≤ (111/100)*p.s ∧
    (35/1000)*p.s ≤ p.x ∧ p.x ≤ (555/1000)*p.s ∧ (7/100)*p.s ≤ p.b ∧
    0 ≤ p.Q ∧ 0 ≤ p.A*p.g-2*p.d*p.s ∧ 0 ≤ p.e ∧
    0 ≤ p.k ∧ 0 ≤ p.F ∧ 0 ≤ p.M ∧ p.α ≤ p.a ∧ p.e ≤ p.b := by
  have ⟨bn,wn⟩ := markedMassSigns g
  have Qn := (wingRows g).1
  have ss : 0 ≤ p.s := by dsimp [State.Q] at Qn; grind only
  obtain ⟨gl,xl,el,bl⟩ := anchorBounds g.vertex.interior ss dlo K pay
  have lo := OrderedRing.mul_le_mul_of_nonneg_right dlo ss
  have hi := OrderedRing.mul_le_mul_of_nonneg_right dhi ss
  have tc := topCount g marg
  have id := p.identities
  have signs := g.vertex.interior.signs
  have t := tc; dsimp [State.a] at t
  grind only

/-- Absolute boxes V03--V06 and V10, from the same marked witness.
No numerical 3024 strip result is called to establish its input domain. -/
theorem rootBoxes (g : GraphonTests p o mark μ ν n φ PQ Pn paid) (marg : PaidMarginal o mark μ ν)
    (dlo : 35/1000 ≤ p.d) (dhi : p.d ≤ 394/10000)
    (slo : 23/1000 ≤ p.s) (shi : p.s ≤ 1/6)
    (K : 2*p.d*p.s ≤ p.A*p.g) (pay : p.e ≤ p.b) :
    (1/2 ≤ p.q ∧ p.q ≤ 94/100) ∧ (161/100000 ≤ p.g ∧ p.g ≤ 185001/1000000) ∧
    (805/1000000 ≤ p.x ∧ p.x ≤ 92501/1000000) ∧
    (161/100000 ≤ p.b ∧ p.b ≤ 1666667/10000000) ∧ (0 ≤ PQ ∧ PQ ≤ 5/100) := by
  obtain ⟨_,gl,gh,xl,xh,bl,Qn,_,_,_,_,_,_,_⟩ := physicalRows g marg dlo dhi K pay
  have qh := g.vertex.interior.half
  have qcap : p.q ≤ 94/100 := Std.not_lt.mp (fun neg => by
    have ag := OrderedRing.mul_le_mul_of_nonneg_right (show p.A ≤ 6/100 by dsimp [State.A]; grind only)
      (show 0 ≤ p.g by grind only)
    have ds := OrderedRing.mul_le_mul_of_nonneg_right dlo (show 0 ≤ p.s by grind only)
    grind only)
  have wn := (markedMassSigns g).2
  have wr := wingRows g
  have Fcap : p.F ≤ 3169/10000 := by
    have id := p.identities.2.2.1; have kpos := g.vertex.interior.signs.2.2.2.2.1
    dsimp [State.F,State.m,State.t] at *; grind only
  have Qcap : p.Q ≤ 155/1000 := by dsimp [State.Q]; grind only
  have prod := OrderedRing.mul_le_mul_of_nonneg_right Fcap Qn
  have qb := scale Qcap (show (0:R) ≤ 3169/10000 by grind only)
  have sumb := Qn; dsimp [State.Q] at sumb
  grind only

theorem selectedScoreMassBox {x : MasterGlue.Profile R} {y₀ : R} (ctx : MasterContext x y₀)
    (leaf : Leaf4 x) (top : TopScore x.β) (root : y₀ ≤ 1463877226962/1000000000000) :
    (361227/10000000 ≤ (state x).d ∧ (state x).d ≤ 394/10000) ∧
    (23/1000 ≤ (state x).s ∧ (state x).s ≤ 1666667/10000000) := by
  have d := topScoreBox top.1 ctx.below root
  have := leaf.floor; have := leaf.size.2; dsimp [state]; grind only

/-- Mere integrability of the stated observable. The value is not supplied
by an LP row. This is weaker than a total linear functional on all functions. -/
def Measured {Y : Type} (τ : TestIntegral Y R) (f : Y → R) : Prop := ∃ v, τ.has f v

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem rawMoment (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    μ.has (fun i => (p.q-o.price i)*(p.D-o.deg i)) p.V₀ :=
  renameTest (μ.minus (μ.times p.D (μ.minus (constTest g.one p.q) g.price))
    (μ.minus (μ.times p.q g.degree) g.paidDegree)) (fun _ => by grind only)
    (by dsimp [State.V₀,State.D,State.N,State.β]; grind only)

private theorem priceFacts (v : VertexLaws p o) (i : X) :
    0 ≤ o.r p i ∧ 0 ≤ o.G p i ∧ p.A*o.r p i+p.q*o.G p i=p.T ∧
    o.price i*o.r p i ≤ p.q-o.price i ∧ o.price i*o.G p i=pos (o.price i-p.A) :=
  priceIdentities v.interior.signs.1 (by dsimp [State.A]; grind only)
    (by have := v.interior.half; dsimp [State.A]; grind only) (v.price i).1 (v.price i).2

private theorem reducedPayment (g : GraphonTests p o mark μ ν n φ PQ Pn paid) : paid ≤ p.V := by
  have v : μ.has (fun i => (p.q-o.price i)*o.v p i) p.V :=
    renameTest (μ.minus (rawMoment g) (μ.times p.k (μ.minus (μ.times p.q g.top) g.paidTop)))
      (fun i => by dsimp [Observables.v]; grind only) (by dsimp [State.V,State.Z,State.A]; grind only)
  exact μ.mono g.reducedPrice v (fun i => by
    have x := scale (priceFacts g.vertex i).2.2.2.1 (reducedRange g.vertex i).1; grind only)

open Classical in
noncomputable def clippedPrice (p : State R) (o : Observables X R) (i : X) : R :=
  if o.price i ≤ p.A then p.A else o.price i

private theorem clipPriceFacts (v : VertexLaws p o) (i : X) :
    0 < clippedPrice p o i ∧ o.price i ≤ clippedPrice p o i ∧ clippedPrice p o i ≤ p.q ∧
    o.r p i=p.q/clippedPrice p o i-1 := by
  have := v.interior.signs.1
  have aq : p.A ≤ p.q := by have := v.interior.half; dsimp [State.A]; grind only
  have := (v.price i).2
  unfold clippedPrice Observables.r rate
  split <;> grind only

private theorem pairCosts (v : VertexLaws p o) {i j : X} (pair : o.price i+o.price j ≤ 1) :
    4 ≤ 1/clippedPrice p o i+1/clippedPrice p o j ∧ 2*p.T ≤ o.r p i+o.r p j := by
  let a := clippedPrice p o i
  let b := clippedPrice p o j
  have ha := clipPriceFacts v i; have hb := clipPriceFacts v j
  have ap : 0 < a := ha.1; have bp : 0 < b := hb.1
  have sum : a+b ≤ 1 := by
    have := (v.price i).2; have := (v.price j).2; have := v.interior.half
    by_cases ci : o.price i ≤ p.A <;> by_cases cj : o.price j ≤ p.A <;>
      simp only [a,b,clippedPrice,ci,cj,ite_true,ite_false] <;> dsimp [State.A] at * <;> grind only
  have sq : 0 ≤ (a-b)*(a-b) := by
    by_cases h : a ≤ b
    · have := nn (show 0 ≤ b-a by grind only) (show 0 ≤ b-a by grind only); grind only
    · exact nn (by grind only) (by grind only)
  have sm := scale sum (show 0 ≤ a+b by grind only)
  have ia := congrArg (· * b) (cancel 1 ap)
  have ib := congrArg (· * a) (cancel 1 bp)
  have inv : 4 ≤ 1/a+1/b := Std.not_lt.mp (fun neg => by
    have := OrderedRing.mul_lt_mul_of_pos_right neg (OrderedRing.mul_pos ap bp)
    grind only)
  refine ⟨inv,?_⟩
  have qinv := scale inv (Std.le_of_lt v.interior.signs.2.1)
  rw [ha.2.2.2,hb.2.2.2]
  dsimp [a,b] at qinv
  dsimp [State.T]; simp only [Field.div_eq_mul_inv] at *; grind only

private theorem rateSplit (v : VertexLaws p o) (i : X) :
    o.price i*o.r p i+(p.q/p.A)*pos (p.A-o.price i)=p.q-o.price i := by
  by_cases cheap : o.price i ≤ p.A
  · have := cancel p.q v.interior.signs.1
    have nnA : 0 ≤ p.A-o.price i := by grind only
    simp only [Observables.r,rate,cheap,ite_true,pos,nnA]; grind only
  · have pi : 0 < o.price i := by have := v.interior.signs.1; grind only
    have := cancel p.q pi
    have neg : ¬0 ≤ p.A-o.price i := by grind only
    simp only [Observables.r,rate,cheap,ite_false,pos,neg]; grind only

private theorem wingPayment {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (wing : z.kind=.wing) (pair : o.price z.j+o.price z.l ≤ 1)
    {k u l : R} (kn : 0 ≤ k) (uj : k+p.t-o.deg z.j ≤ u) (ll : k+p.t-o.deg z.l ≤ l) :
    p.T*(2*k+p.F-z.Δ o.deg) ≤ u*o.r p z.j+l*o.r p z.l := by
  have supp := s.support; rw [wing] at supp
  have minN : 0 ≤ k+p.t-o.deg z.j := by have := supp.2.2; grind only
  have lo := scale (pairCosts v pair).2 minN
  have x := OrderedRing.mul_le_mul_of_nonneg_right uj (priceFacts v z.j).1
  have y := OrderedRing.mul_le_mul_of_nonneg_right
    (show k+p.t-o.deg z.j ≤ l by have := supp.2.1; grind only) (priceFacts v z.l).1
  have eqn : 2*(k+p.t-o.deg z.j)=2*k+p.F-z.Δ o.deg := by
    have := supp.1; dsimp [State.F,Mark.Δ]; grind only
  have eqn' := congrArg (p.T * ·) eqn
  grind only

/-- R040 from the wing pair-price cap in B1b; both wings belong to the
same marked triangle. All other payments can be discarded. -/
theorem wingDeficitRow (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (pairs : ∀ i, (mark i).kind=.wing → o.price (mark i).j+o.price (mark i).l ≤ 1) :
    p.T*(p.F*p.Q-PQ) ≤ p.V := by
  let f := fun i => o.v p i*o.r p i
  have nPay (i : X) : 0 ≤ f i := nn (reducedRange g.vertex i).1 (priceFacts g.vertex i).1
  have h := ν.mono (ν.times p.T (ν.minus (ν.times p.F g.wing) g.wingSpread))
    g.reducedMarginal (fun i => by
      let z := mark i
      have a := nPay z.i; have b := nPay z.j; have c := nPay z.l
      change p.T*(p.F*z.kind.Q-z.kind.Q*z.Δ o.deg) ≤ z.total f
      by_cases hw : z.kind=.wing
      · have wing := wingPayment g.vertex (g.marks i) hw (pairs i hw) (k := 0)
          (u := o.v p z.j) (l := o.v p z.l) (Std.le_refl _)
          (by have := (reducedRange g.vertex z.j).2.2; grind only)
          (by have := (reducedRange g.vertex z.l).2.2; grind only)
        dsimp [Mark.total,f] at *; simp only [hw,Kind.Q]; grind only
      · cases e : z.kind <;> simp only [e,Kind.Q,Mark.total] at * <;> grind only)
  exact Std.le_trans h (reducedPayment g)

/-- R041. The only extra integration request is the raw rate test; no
value or lower bound for it is postulated. The low-price density and marked
mixed/wing bills are different summands and are not double-counted. -/
theorem rawWingRow (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (marg : PaidMarginal o mark μ ν) {low : R} (hlow : μ.has (lowDensity p o) low)
    (integr : Measured μ (fun i => o.price i*((p.D-o.deg i)*o.r p i)))
    (mix : ∀ i, (mark i).kind=.mixed → o.deg (mark i).j=p.t ∧ o.price (mark i).j ≤ p.A)
    (pairs : ∀ i, (mark i).kind=.wing → o.price (mark i).j+o.price (mark i).l ≤ 1) :
    p.k*(p.q*low/p.A+p.T*(p.b/p.A+2*p.Q))+p.T*(p.F*p.Q-PQ) ≤ p.V₀ := by
  let f := fun i => (p.D-o.deg i)*o.r p i
  obtain ⟨cost,meas⟩ := integr
  have pn (i : X) : 0 ≤ f i := nn (by have := (g.vertex.degree i).2; grind only) (priceFacts g.vertex i).1
  have sg := g.vertex.interior.signs
  have qa : 0 ≤ p.q/p.A := Std.not_lt.mp fun nlt => by
    have ne := OrderedRing.mul_lt_mul_of_pos_right nlt sg.1; have := cancel p.q sg.1; grind only
  have budget := μ.mono (μ.plus meas (μ.times (p.k*(p.q/p.A)) hlow)) (rawMoment g) (fun i => by
    have defn := rateSplit g.vertex i
    have eqn := congrArg ((p.D-o.deg i) * ·) defn
    have ch : 0 ≤ (p.q/p.A)*pos (p.A-o.price i) :=
      nn qa (by unfold pos; split <;> grind only)
    unfold lowDensity
    split
    · rename_i h
      have le := scale (show p.k ≤ p.D-o.deg i by dsimp [State.k]; grind only) ch
      grind only
    · have le := nn ch (show 0 ≤ p.D-o.deg i by have := (g.vertex.degree i).2; grind only)
      grind only)
  have b := ν.mono (ν.plus (ν.times (p.k*(p.T/p.A)) g.mixed)
      (ν.times p.T (ν.minus (ν.times (2*p.k+p.F) g.wing) g.wingSpread)))
    (marg _ _ meas) (fun i => by
      let z := mark i
      have a := pn z.i; have b := pn z.j; have c := pn z.l
      change _ ≤ z.total f
      cases e : (mark i).kind with
      | mixed =>
        obtain ⟨deg,cheap⟩ := mix i e
        have r : o.r p z.j=p.T/p.A := by
          change rate p.A p.q (o.price (mark i).j)=_
          simp only [rate,cheap,ite_true]; have := cancel p.A sg.1
          have eqn : p.T=p.q-p.A := by dsimp [State.A,State.T]; grind only
          rw [eqn]; simp only [Field.div_eq_mul_inv] at *; grind only
        have eqn : f z.j=p.k*(p.T/p.A) := by
          dsimp [f]; rw [r]; change (p.D-o.deg (mark i).j)*_= _; rw [deg]; rfl
        simp only [Kind.b,Kind.Q,Mark.total]; grind only
      | wing =>
        have wing := wingPayment g.vertex (g.marks i) e (pairs i e) (k := p.k) (Std.le_of_lt sg.2.2.2.2.1)
          (u := p.D-o.deg z.j) (l := p.D-o.deg z.l) (by dsimp [State.k]; grind only)
          (by dsimp [State.k]; grind only)
        dsimp [f,z,Mark.total] at *; simp only [Kind.b,Kind.Q]; grind only
      | _ => simp only [Kind.b,Kind.Q,Mark.total]; grind only)
  simp only [Field.div_eq_mul_inv] at *; grind only

def onBottom (L : X → Bool) (f : X → R) (i : X) := if L i then f i else 0
def offGap (L : X → Bool) (h j : X → R) (i : X) := if L i then 0 else 1-h i-j i
noncomputable def charged (p : State R) : R := if high p then p.w else 0

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem markMass (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    ν.has (fun _ => 1) p.s :=
  renameTest (ν.plus (ν.plus g.mixed g.wing) g.neither)
    (fun i => by cases (mark i).kind <;> dsimp [Kind.b,Kind.Q,Kind.w] <;> grind only)
    (by dsimp [State.Q]; grind only)

/-- Local form of 3115 §4.2: an ordinary near-infimum probe pays on each
marked triple, *before* integration. In low middle there is no neither charge. -/
def SpokeSlotFloor (p : State R) (o : Observables X R) (mark : I → Mark X)
    (ν : TestIntegral I R) (L : X → Bool) (j : X → R) (u v η : R) : Prop :=
  ∃ keep : I → Prop, NullComplement ν keep ∧ ∀ i, keep i → (u+v)*(mark i).kind.b+u*(mark i).kind.Q+
    (if high p then v else 0)*(mark i).kind.w-η ≤
      (mark i).total (fun k => o.bottom k+offGap L o.top j k)

/-- R030--R032 before taking the limit. The only C.1-specific additional
inequality is on *individual* marked triples, not their aggregate. -/
theorem spokeBillsAt (g : GraphonTests p o mark μ ν n φ PQ Pn paid) (marg : PaidMarginal o mark μ ν)
    (L : X → Bool) (j : X → R) {u v η : R}
    (mixedL : ∀ i, (mark i).kind=.mixed → L (mark i).l=true)
    (bp : μ.has (onBottom L o.price) p.b)
    (ph : μ.has (onBottom L (fun i => o.price i*o.top i)) (p.b*u))
    (pj : μ.has (onBottom L (fun i => o.price i*j i)) (p.b*v))
    (jt : μ.has (fun i => o.price i*j i) (p.t-p.c))
    (keep : X → Prop) (full : NullComplement μ keep) (disj : ∀ i, keep i → L i=false → o.top i+j i ≤ 1)
    (floor : SpokeSlotFloor p o mark ν L j u v η) :
    p.e ≤ p.b*(u+v-1) ∧ p.α-p.Q ≤ p.b*u ∧
      p.b+p.e+p.Q*u+charged p*v ≤ p.m-p.c+p.s*η := by
  have gap : μ.has (fun i => o.price i*offGap L o.top j i) (p.b*(u+v-1)-p.e) :=
    renameTest (μ.minus (μ.minus (μ.minus g.price g.paidTop) jt) (μ.minus (μ.minus bp ph) pj))
      (fun i => by cases e : L i <;> simp only [onBottom,offGap,e,Bool.false_eq_true,ite_true,ite_false]
                    <;> grind only)
      (by dsimp [State.e,State.D,State.t,State.c,State.β]; grind only)
  have gapN := monoOn full (constTest g.one 0) gap (fun i hi => by
    cases e : L i <;> simp only [offGap,e,ite_true,Bool.false_eq_true,ite_false]
    · exact nn (g.vertex.price i).1 (by have := disj i hi e; grind only)
    · grind only)
  have bill := marg (fun i => o.bottom i+offGap L o.top j i) _
    (renameTest (μ.plus g.paidBottom gap) (fun _ => by grind only) rfl)
  obtain ⟨_,fullMark,slots⟩ := floor
  have hi := monoOn fullMark (ν.minus (ν.plus (ν.plus (ν.times (u+v) g.mixed) (ν.times u g.wing))
    (ν.times (if high p then v else 0) g.neither)) (ν.times η (markMass g))) bill
      (fun i hi => by simpa only [Semiring.mul_one] using slots i hi)
  have restricted := marg (onBottom L o.top) _ (renameTest ph (fun i => by
    cases e : L i <;> simp only [onBottom,e,ite_true,Bool.false_eq_true,ite_false] <;> grind only) rfl)
  have ht := ν.mono (marg _ _ g.paidTop)
    (ν.plus (ν.plus (ν.plus g.mixed (ν.times 2 g.wing)) g.neither) restricted) (fun i => by
      have h := atomTop g.vertex (g.marks i)
      have non (k : X) : 0 ≤ onBottom L o.top k := by
        unfold onBottom; split <;> first | exact (g.vertex.top k).1 | grind only
      have a := non (mark i).i; have b := non (mark i).j; have c := non (mark i).l
      dsimp only [Mark.total]
      cases e : (mark i).kind <;> simp only [e,Kind.b,Kind.Q,Kind.w] at h ⊢
      · have ll : onBottom L o.top (mark i).l=o.top (mark i).l := by
          simp only [onBottom,mixedL i e,ite_true]
        dsimp [Mark.total] at h; grind only
      all_goals dsimp [Mark.total] at h; grind only)
  have chargedEq : (if high p then v else 0)*p.w=charged p*v := by
    unfold charged; split <;> grind only
  rw [chargedEq] at hi
  dsimp [State.α,State.Q] at hi ht ⊢; grind only

private theorem vanishingError {x y k : R} (kn : 0 ≤ k) (h : ∀ d : R, 0 < d → x ≤ y+k*d) :
    x ≤ y := Std.not_lt.mp (fun neg => by
  have kp : 0 < k+1 := by grind only
  let δ := (x-y)/(k+1)
  have mul : δ*(k+1)=x-y := cancel _ kp
  have dp : 0 < δ := Std.not_le.mp (fun hn => by
    have := scale hn (Std.le_of_lt kp); grind only)
  have := h δ dp; grind only)

/-- A single *pair* of limits for all spoke rows. Each accuracy asks for
an actual occupied pair in the selected kernel, its measured average
spokes on `L`, B1a/B1b on this top section and the pointwise C.1 floor.
No exact minimizer or compactness of an arbitrary ordered field is assumed. -/
def ApproachingProbes (p : State R) (o : Observables X R) (mark : I → Mark X)
    (μ : TestIntegral X R) (ν : TestIntegral I R) (W : X → X → R) (L : X → Bool)
    (ah aj : R) : Prop :=
  ∀ η : R, 0 < η → ∃ h j : X, ∃ u v pay : R,
    let oh := {o with top := W h}
    ∃ n φ pq pn : R, GraphonTests p oh mark μ ν n φ pq pn pay ∧
      0 < W h j ∧ o.deg h=p.D ∧ o.deg j=p.t ∧
      (0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1) ∧
      (ah-η ≤ u ∧ u ≤ ah+η ∧ aj-η ≤ v ∧ v ≤ aj+η) ∧
      μ.has (onBottom L (fun i => o.price i*W h i)) (p.b*u) ∧
      μ.has (onBottom L (fun i => o.price i*W j i)) (p.b*v) ∧
      μ.has (fun i => o.price i*W j i) (p.t-p.c) ∧
      ∃ keep : X → Prop, NullComplement μ keep ∧
        (∀ i, keep i → L i=false → W h i+W j i ≤ 1) ∧ SpokeSlotFloor p oh mark ν L (W j) u v η

theorem spokeLimitRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (marg : PaidMarginal o mark μ ν) (W : X → X → R) (L : X → Bool) {ah aj : R}
    (mixedL : ∀ i, (mark i).kind=.mixed → L (mark i).l=true)
    (bp : μ.has (onBottom L o.price) p.b)
    (near : ApproachingProbes p o mark μ ν W L ah aj) :
    (0 ≤ ah ∧ ah ≤ 1 ∧ 0 ≤ aj ∧ aj ≤ 1) ∧
    p.e ≤ p.b*(ah+aj-1) ∧ p.α-p.Q ≤ p.b*ah ∧
    p.b+p.e+p.Q*ah+charged p*aj ≤ p.m-p.c := by
  have bn := (markedMassSigns g).1; have wn := (markedMassSigns g).2
  have Qn := (wingRows g).1
  have sn : 0 ≤ p.s := by dsimp [State.Q] at Qn; grind only
  have cn : 0 ≤ charged p := by unfold charged; split <;> grind only
  have each (η : R) (ηp : 0 < η) :
      (0 ≤ ah+η ∧ ah ≤ 1+η ∧ 0 ≤ aj+η ∧ aj ≤ 1+η) ∧
      p.e ≤ p.b*(ah+aj-1)+(2*p.b)*η ∧ p.α-p.Q ≤ p.b*ah+p.b*η ∧
      p.b+p.e+p.Q*ah+charged p*aj ≤ p.m-p.c+(p.s+p.Q+charged p)*η := by
    obtain ⟨h,j,u,v,pay,n',φ',pq,pn,tests,_,_,_,uv,close,ph,pj,jt,keep,full,off,slot⟩ := near η ηp
    obtain ⟨e,α,bill⟩ := spokeBillsAt tests marg L (W j) mixedL bp ph pj jt keep full off slot
    obtain ⟨lu,uu,lv,uv'⟩ := close
    have db := scale uu bn; have dj := scale uv' bn
    have dq := scale lu Qn; have dw := scale lv cn
    grind only
  have one : (0:R) ≤ 1 := by grind only
  refine ⟨⟨vanishingError (k := 1) one (fun d hd => by have := (each d hd).1; grind only),
    vanishingError (k := 1) one (fun d hd => by have := (each d hd).1; grind only),
    vanishingError (k := 1) one (fun d hd => by have := (each d hd).1; grind only),
    vanishingError (k := 1) one (fun d hd => by have := (each d hd).1; grind only)⟩,
    vanishingError (by grind only) (fun d hd => (each d hd).2.1),
    vanishingError bn (fun d hd => (each d hd).2.2.1),
    vanishingError (by grind only) (fun d hd => (each d hd).2.2.2)⟩

/-- R026--R029 use the same `ah,aj` as R030--R032. In high middle all
neither mass is charged; in low middle none is. No `w ≤ Q` is needed. -/
theorem spokeConsequences (g : GraphonTests p o mark μ ν n φ PQ Pn paid) {ah aj : R}
    (uv : 0 ≤ ah ∧ ah ≤ 1 ∧ 0 ≤ aj ∧ aj ≤ 1)
    (overlap : p.e ≤ p.b*(ah+aj-1)) (top : p.α-p.Q ≤ p.b*ah)
    (floor : p.b+p.e+p.Q*ah+charged p*aj ≤ p.m-p.c) :
    0 ≤ p.m-p.c-p.b-p.e ∧
    p.e*(if high p then p.s else p.a) ≤ p.b*(p.m-p.c-p.b) ∧
    p.Q*p.e ≤ p.b*(p.m-p.c-p.b-p.e) ∧
    p.Q*(p.α-p.Q) ≤ p.b*(p.m-p.c-p.b-p.e) := by
  have bn := (markedMassSigns g).1; have wn := (markedMassSigns g).2; have Qn := (wingRows g).1
  have cn : 0 ≤ charged p := by unfold charged; split <;> grind only
  have uh := scale uv.2.1 bn; have uj := scale uv.2.2.2 bn
  have eh : p.e ≤ p.b*ah := by grind only
  have ej : p.e ≤ p.b*aj := by grind only
  have id : (if high p then p.s else p.a) = p.b+p.Q+charged p := by
    unfold charged; split <;> dsimp [State.a,State.Q] <;> grind only
  have bh := scale floor bn; have qh := scale eh Qn; have wj := scale ej cn
  have qu := nn Qn uv.1; have wu := nn cn uv.2.2.1; have wbu := nn bn wu
  have f := scale top Qn
  rw [id]; grind only

def PairPrices (o : Observables X R) (mark : I → Mark X) : Prop :=
  ∀ i, let z := mark i
       o.price z.i+o.price z.j ≤ 1 ∧ o.price z.i+o.price z.l ≤ 1 ∧ o.price z.j+o.price z.l ≤ 1

def TopCheap (p : State R) (o : Observables X R) (mark : I → Mark X) (cheap : Bool) : Prop :=
  ∀ i, ((mark i).kind=.mixed ∨ (cheap=true ∧ (mark i).kind=.wing)) → o.price (mark i).i ≤ p.A

def bottomRoles (mark : I → Mark X) (L : X → Bool) : Prop :=
  ∀ i, L (mark i).i=false ∧ L (mark i).j=false ∧ (L (mark i).l=true ↔ (mark i).kind=.mixed)

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- B1a and the actual bottom roles determine the paid bottom mass; it is
not an extra scalar assumption. This works even if the vertex price is zero
elsewhere and if distinct triangle slots project to the same vertex. -/
theorem bottomPaidFromMarks (marg : PaidMarginal o mark μ ν) (L : X → Bool)
    (roles : bottomRoles mark L) (mix : ν.has (fun i => (mark i).kind.b) p.b)
    (int : Measured μ (fun i => o.price i*onBottom L (fun _ => 1) i)) :
    μ.has (onBottom L o.price) p.b := by
  have count (i : I) : (mark i).total (onBottom L (fun _ => (1:R)))=(mark i).kind.b := by
    obtain ⟨a,b,c⟩ := roles i
    cases e : (mark i).kind <;> cases f : L (mark i).l <;>
      simp only [Mark.total,onBottom,a,b,f,e,Kind.b,ite_true,Bool.false_eq_true,ite_false] at c ⊢ <;> grind only
  obtain ⟨v,hv⟩ := int
  have v₁ := marg _ _ hv
  have v₂ := renameTest v₁ count rfl
  have eqn := Std.le_antisymm (ν.mono v₂ mix fun _ => Std.le_refl _) (ν.mono mix v₂ fun _ => Std.le_refl _)
  exact renameTest hv (fun i => by cases e : L i <;>
    simp only [onBottom,e,Bool.false_eq_true,ite_false,ite_true] <;> grind only) eqn

section OccupiedSelection
variable {x : MasterGlue.Profile R} {h : Typical x} {J : Typical x → Prop}
  {posμ : PositiveMean x} {marks : I → Mark (Typical x)}
local notation "S" => state x
local notation "O" => observed x h J
local notation "Mμ" => starTests x posμ

/-- Selected R010, R021 and R008 from B1a, actual bottom roles and one
ordinary Fubini-regular occupied H--J section. The ordinary triangle cap
produces the exterior disjointness; the marked marginal produces `π(L)=x.u`.
No assumption asserts either payment, any LP row, or positivity of a
limiting marked edge. -/
theorem selectedMarkedR008 (sel : Selected x) (leaf : Leaf4 x) (score : TopScore x.β)
    (g : GraphonTests S O marks Mμ ν n φ PQ Pn paid) (marg : PaidMarginal O marks Mμ ν)
    (roles : bottomRoles marks (bottom x))
    (integr : Measured Mμ (fun i => (O).price i*onBottom (bottom x) (fun _ => 1) i))
    (j : Typical x) (dh : x.degree h.val=x.D) (dj : x.degree j.val=x.t)
    (occ : 0 < x.entry h.val j.val)
    (keep : Typical x → Prop) (full : NullComplement Mμ keep)
    (sat : ∀ i : Typical x, keep i → bottom x i=true → x.star.p i.val=x.star.q)
    (jrow : (Mμ).has (fun i => x.entry j.val i.val) (x.degree j.val) ∧
      (Mμ).has (fun i => x.star.p i.val*x.entry j.val i.val) (x.degree j.val-x.c))
    (jbox : ∀ i : Typical x, keep i → 0 ≤ x.entry j.val i.val ∧ x.entry j.val i.val ≤ 1)
    (sectionCap : ∀ i : Typical x, keep i → 0 < x.entry h.val j.val → 0 < x.entry h.val i.val →
      0 < x.entry j.val i.val → x.degree h.val+x.degree j.val+x.degree i.val ≤ x.β) :
    0 ≤ (S).A*(S).g-2*(S).d*x.s ∧ (S).e ≤ x.u ∧ (7/100)*x.s ≤ x.u := by
  obtain ⟨_,_,t,m,c,_,_⟩ := selectedCoordinates sel leaf
  have bm := bottomPaidFromMarks (p := S) marg (bottom x) roles g.mixed integr
  have off (i : Typical x) (hi : keep i) (out : bottom x i=false) : (O).top i+x.entry j.val i.val ≤ 1 := by
    have neq : x.degree i.val≠x.m := by intro eqn; simp only [bottom,eqn,decide_true] at out; contradiction
    have deg := (g.vertex.degree i).1
    change (S).m ≤ x.degree i.val at deg
    rw [m] at deg
    have hbox := g.vertex.top i; change 0 ≤ x.entry h.val i.val ∧ x.entry h.val i.val ≤ 1 at hbox
    have jb := jbox i hi
    change x.entry h.val i.val+x.entry j.val i.val ≤ 1
    by_cases a : 0 < x.entry h.val i.val <;> by_cases b : 0 < x.entry j.val i.val <;> try grind only
    have cap := sectionCap i hi occ a b
    rw [dh,dj] at cap; dsimp [MasterGlue.Profile.t] at cap; grind only
  rw [dj,← t,← c] at jrow
  have pay := occupiedPayments (p := S) (o := O) g.one g.price keep full (fun i _ => g.vertex.price i) g.top g.paidTop
    (fun i => x.entry j.val i.val) jrow.1 jrow.2 (bottom x) sat bm off
    (fun i hi => ⟨(g.vertex.top i).2,(jbox i hi).2⟩)
  have anchor := anchorBounds g.vertex.interior (Std.le_of_lt leaf.size.1)
    (by have := score.2; dsimp [state]; grind only) pay.1 pay.2
  exact ⟨by have := pay.1; change 0 ≤ (S).A*(S).g-2*(S).d*(S).s; grind only,pay.2,anchor.2.2.2⟩
end OccupiedSelection

def topPaidFloor (p : State R) (cheap : Bool) := if cheap then p.a else p.b
def topOrdFloor (p : State R) (cheap : Bool) := if cheap then p.a/p.A else p.b/p.A+p.Q/p.q

private theorem mixedWingTop {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (h : z.kind=.mixed ∨ z.kind=.wing) : o.deg z.i=p.D ∧ o.top z.i=0 := by
  have supp := s.support
  have eqn : o.deg z.i=p.D := by
    rcases h with m | w
    · rw [m] at supp; exact supp.1
    · rw [w] at supp; have := supp.1; have := p.identities.1
      have ds := s.tight; dsimp [Mark.total] at ds; grind only
  exact ⟨eqn,v.highMiss _ (by rw [eqn]; exact v.interior.tD)⟩

private theorem missThree {u v w a b c k : R} (h : u+v+w ≤ 1)
    (un : 0 ≤ u) (vn : 0 ≤ v) (wn : 0 ≤ w) (an : 0 ≤ a)
    (ab : k ≤ a+b) (ac : k ≤ a+c) (bc : k ≤ b+c) :
    k ≤ (1-u)*a+(1-v)*b+(1-w)*c := by
  have s₀ := scale (show k ≤ a+b+c by grind only) (show 0 ≤ 1-u-v-w by grind only)
  have s₁ := scale bc un; have s₂ := scale ac vn; have s₃ := scale ab wn; grind only

private theorem neitherMiss {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z)
    (m : z.kind≠.mixed) (w : z.kind≠.wing) (f : X → R) {k : R}
    (pos : ∀ i, 0 ≤ f i) (pairs : k ≤ f z.i+f z.j ∧ k ≤ f z.i+f z.l ∧ k ≤ f z.j+f z.l) :
    k ≤ z.total (fun i => (1-o.top i)*f i) := by
  have tot := atomTop v s
  have one : z.total o.top ≤ 1 := by
    cases e : z.kind <;> simp only [e,Kind.b,Kind.Q,Kind.w] at * <;> grind only
  exact missThree one (v.top _).1 (v.top _).1 (v.top _).1 (pos _)
    pairs.1 pairs.2.1 pairs.2.2

private theorem cheapRate (v : VertexLaws p o) {i : X} (hc : o.price i ≤ p.A) :
    o.r p i=p.T/p.A := by
  have inv := cancel 1 v.interior.signs.1
  have eqn := congrArg (· * p.A⁻¹) (show p.T=p.q-p.A by dsimp [State.A,State.T]; grind only)
  simp only [Observables.r,rate,hc,ite_true,Field.div_eq_mul_inv,Semiring.one_mul] at inv ⊢
  grind only

/-- R034: the paid top-slot rate and the high-degree cheap density are
separately paid. This does not substitute lambda(H) for its rate part. -/
theorem missRateRow (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (marg : PaidMarginal o mark μ ν) (pairs : PairPrices o mark) (cheap : Bool)
    (tc : TopCheap p o mark cheap) {low : R} (hlow : μ.has (lowDensity p o) low)
    (integr : Measured μ (fun i => o.price i*((1-o.top i)*o.r p i))) :
    0 ≤ low-p.Γ-p.A*(p.T*topPaidFloor p cheap/p.A+2*p.T*p.w-p.N+p.Z)/p.q := by
  let f := fun i => (1-o.top i)*o.r p i
  obtain ⟨cost,meas⟩ := integr
  have sg := g.vertex.interior.signs
  have fn (i : X) : 0 ≤ f i := nn (by have := (g.vertex.top i).2; grind only) (priceFacts g.vertex i).1
  have upper := μ.mono (μ.plus meas (μ.times (p.q/p.A) (μ.minus (deficitTest g) hlow)))
    (μ.minus (μ.minus (constTest g.one p.q) g.price) (μ.minus (μ.times p.q g.top) g.paidTop))
    (fun i => by
      have spl := rateSplit g.vertex i
      have pay := scale (priceFacts g.vertex i).2.2.2.1
        (show 0 ≤ 1-o.top i by have := (g.vertex.top i).2; grind only)
      unfold lowDensity
      split
      · grind only
      · rename_i h; rw [g.vertex.highMiss i (by grind only)]
        simp only [Field.div_eq_mul_inv] at spl ⊢; grind only)
  have lower := ν.mono (ν.plus (ν.plus (ν.times (p.T/p.A) g.mixed)
      (ν.times (if cheap then p.T/p.A else 0) g.wing)) (ν.times (2*p.T) g.neither))
    (marg _ _ meas) (fun i => by
      let z := mark i
      change (p.T/p.A)*z.kind.b+(if cheap then p.T/p.A else 0)*z.kind.Q+
        (2*p.T)*z.kind.w ≤ z.total f
      have a := fn z.i; have b := fn z.j; have c := fn z.l
      by_cases m : z.kind=.mixed
      · have price := cheapRate g.vertex (tc i (.inl m))
        have miss := (mixedWingTop g.vertex (g.marks i) (.inl m)).2
        have val : f z.i=p.T/p.A := by dsimp [f,z]; rw [miss,price]; grind only
        simp only [m,Kind.b,Kind.Q,Kind.w,Mark.total]; grind only
      by_cases w : z.kind=.wing
      · have miss := (mixedWingTop g.vertex (g.marks i) (.inr w)).2
        cases ch : cheap with
        | false => simp only [w,Kind.b,Kind.Q,Kind.w,Mark.total]; grind only
        | true =>
          have price := cheapRate g.vertex (tc i (.inr ⟨ch,w⟩))
          have val : f z.i=p.T/p.A := by dsimp [f,z]; rw [miss,price]; grind only
          simp only [w,Kind.b,Kind.Q,Kind.w,Mark.total]; grind only
      · obtain ⟨ij,il,jl⟩ := pairs i
        have pay := neitherMiss g.vertex (g.marks i) m w (o.r p) (fun k => (priceFacts g.vertex k).1)
          ⟨(pairCosts g.vertex ij).2,(pairCosts g.vertex il).2,(pairCosts g.vertex jl).2⟩
        change 2*p.T ≤ z.total f at pay
        cases e : z.kind <;> simp only [e,Kind.b,Kind.Q,Kind.w] at * <;> grind only)
  have eqn : (p.T/p.A)*p.b+(if cheap then p.T/p.A else 0)*p.Q=p.T*topPaidFloor p cheap/p.A := by
    cases cheap <;> dsimp [topPaidFloor,State.a,State.Q] <;> simp only [Field.div_eq_mul_inv] <;> grind only
  rw [eqn] at lower
  have eqA := cancel p.q sg.1
  have eqQ := cancel (p.A*(p.T*topPaidFloor p cheap/p.A+2*p.T*p.w-p.N+p.Z)) sg.2.1
  have c₁ := congrArg (· * (p.Γ-low)) eqA
  have nz : p.q-3*p.s-(p.q*p.D-(p.D-p.c))=p.N-p.Z := by
    dsimp [State.N,State.Z,State.A]; grind only
  rw [nz] at upper
  have up : p.T*topPaidFloor p cheap/p.A+2*p.T*p.w+(p.q/p.A)*(p.Γ-low) ≤ p.N-p.Z := by grind only
  have scaled := scale up (Std.le_of_lt sg.1)
  apply Std.not_lt.mp; intro neg
  have neg' := OrderedRing.mul_lt_mul_of_pos_right neg sg.2.1; grind only

def outside (L : X → Bool) (f : X → R) (i : X) := if L i then 0 else f i

open Classical in
noncomputable def highCheap (p : State R) (o : Observables X R) (i : X) : R :=
  if p.t < o.deg i ∧ o.price i ≤ p.A then 1 else 0

noncomputable def invPrice (p : State R) (o : Observables X R) (i : X) := 1/clippedPrice p o i

private theorem invFacts (v : VertexLaws p o) (i : X) :
    0 ≤ invPrice p o i ∧ o.price i*invPrice p o i ≤ 1 ∧ 1/p.q ≤ invPrice p o i := by
  have cl := clipPriceFacts v i
  have sg := v.interior.signs
  have e : invPrice p o i*clippedPrice p o i=1 := cancel 1 cl.1
  have q := cancel 1 sg.2.1
  have n : 0 ≤ invPrice p o i := Std.not_lt.mp (fun h => by
    have := OrderedRing.mul_lt_mul_of_pos_right h cl.1; grind only)
  have nq : 0 ≤ 1/p.q := Std.not_lt.mp (fun h => by
    have := OrderedRing.mul_lt_mul_of_pos_right h sg.2.1; grind only)
  have pc := scale cl.2.1 n; have qc := scale cl.2.2.1 nq
  refine ⟨n,by grind only,Std.not_lt.mp (fun h => ?_)⟩
  have := OrderedRing.mul_lt_mul_of_pos_right h cl.1; grind only

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem invCheap {i : X} (h : o.price i ≤ p.A) : invPrice p o i=1/p.A := by
  simp only [invPrice,clippedPrice,h,ite_true]

private theorem ordinaryBottom {L : X → Bool} (v : VertexLaws p o)
    (sat : ∀ i, L i=true → o.price i=p.q) (bp : μ.has (onBottom L o.price) p.b)
    {u : R} (ph : μ.has (onBottom L (fun i => o.price i*o.top i)) (p.b*u)) :
    μ.has (onBottom L (fun _ => 1)) (p.b/p.q) ∧
    μ.has (onBottom L (fun i => 1-o.top i)) ((p.b/p.q)*(1-u)) := by
  have inv := cancel 1 v.interior.signs.2.1
  refine ⟨renameTest (μ.times (1/p.q) bp) (fun i => ?_) (by simp only [Field.div_eq_mul_inv]; grind only),
    renameTest (μ.times (1/p.q) (μ.minus bp ph)) (fun i => ?_)
      (by simp only [Field.div_eq_mul_inv]; grind only)⟩
  · cases e : L i <;> simp only [onBottom,e,Bool.false_eq_true,ite_true,ite_false] <;> grind only
  · cases e : L i <;> simp only [onBottom,e,Bool.false_eq_true,ite_true,ite_false] <;> grind only

/-- R035 using the capped price above t. Only a paid *indicator* test
is requested, not its value or its comparison with the cheap top mass. -/
theorem ordinaryCheapAt (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (marg : PaidMarginal o mark μ ν) (cheap : Bool) (tc : TopCheap p o mark cheap)
    (L : X → Bool) (botDeg : ∀ i, L i=true → o.deg i=p.m)
    (sat : ∀ i, L i=true → o.price i=p.q) (bp : μ.has (onBottom L o.price) p.b)
    {u low : R} (ph : μ.has (onBottom L (fun i => o.price i*o.top i)) (p.b*u))
    (hlow : μ.has (lowDensity p o) low) (integ : Measured μ (fun i => o.price i*highCheap p o i)) :
    0 ≤ low-p.Γ+p.A*(1-p.D-(p.b/p.q)*(1-u))-topPaidFloor p cheap := by
  obtain ⟨cost,meas⟩ := integ
  have b := (ordinaryBottom g.vertex sat bp ph).2
  have upper := μ.mono meas (μ.minus (μ.times p.A (μ.minus (μ.minus g.one g.top) b))
    (μ.minus (deficitTest g) hlow)) (fun i => by
      have top := g.vertex.top i; have pr := g.vertex.price i
      have sg := g.vertex.interior.signs
      have mt := g.vertex.interior.mt
      have nnA := nn (Std.le_of_lt sg.1) (show 0 ≤ 1-o.top i by grind only)
      by_cases highD : p.t < o.deg i
      · have out : L i=false := by cases e : L i <;> first | rfl | have := botDeg i e; grind only
        have miss := g.vertex.highMiss i highD
        have notL : ¬o.deg i ≤ p.t := by grind only
        by_cases c : o.price i ≤ p.A <;> simp only [highCheap,highD,c,lowDensity,notL,onBottom,
            out,Bool.false_eq_true,ite_false,ite_true,miss,true_and] <;>
          unfold pos <;> split <;> grind only
      · have lo : o.deg i ≤ p.t := by grind only
        cases e : L i <;> simp only [highCheap,highD,false_and,lowDensity,lo,onBottom,e,
          Bool.false_eq_true,ite_false,ite_true] <;> grind only)
  have lower := ν.mono (ν.plus g.mixed (ν.times (if cheap then 1 else 0) g.wing)) (marg _ _ meas)
    (fun i => by
      let z := mark i
      have n (j : X) : 0 ≤ highCheap p o j := by unfold highCheap; split <;> grind only
      have a := n z.i; have b := n z.j; have c := n z.l
      have hit (hw : z.kind=.mixed ∨ (cheap=true ∧ z.kind=.wing)) : highCheap p o z.i=1 := by
        have top := mixedWingTop g.vertex (g.marks i) (hw.imp_right And.right)
        have de : p.t < o.deg z.i := by rw [top.1]; exact g.vertex.interior.tD
        exact ite_eq_left (And.intro de (tc i hw))
      change z.kind.b+(if cheap then 1 else 0)*z.kind.Q ≤ z.total (highCheap p o)
      cases e : z.kind with
      | mixed => have := hit (.inl e); dsimp [Mark.total,Kind.b,Kind.Q]; grind only
      | wing =>
        cases ch : cheap with
        | false => dsimp [Mark.total,Kind.b,Kind.Q]; grind only
        | true => have := hit (.inr ⟨ch,e⟩); dsimp [Mark.total,Kind.b,Kind.Q]; grind only
      | _ => dsimp [Mark.total,Kind.b,Kind.Q]; grind only)
  cases cheap <;> dsimp [topPaidFloor,State.a,State.Q] at lower ⊢ <;> grind only

/-- R036 and R037 from ordinary missed capacity and ordinary vertex mass,
respectively. The required inverse is `1/max(A,price)`, bounded even at a
zero-price vertex. Pair prices are used only on the jointly marked slots. -/
theorem ordinarySlotsAt (g : GraphonTests p o mark μ ν n φ PQ Pn paid) (marg : PaidMarginal o mark μ ν)
    (cheap : Bool) (tc : TopCheap p o mark cheap) (pairs : PairPrices o mark)
    (bridgeCheap : ∀ i, (mark i).kind=.mixed → o.price (mark i).j ≤ p.A)
    (L : X → Bool) (roles : bottomRoles mark L) (sat : ∀ i, L i=true → o.price i=p.q)
    (bp : μ.has (onBottom L o.price) p.b) {u : R}
    (ph : μ.has (onBottom L (fun i => o.price i*o.top i)) (p.b*u))
    (ints : Measured μ (fun i => o.price i*outside L (fun z => (1-o.top z)*invPrice p o z) i) ∧
      Measured μ (fun i => o.price i*outside L (invPrice p o) i)) :
    0 ≤ 1-p.D-topOrdFloor p cheap-4*p.w-(p.b/p.q)*(1-u) ∧
    0 ≤ 1-p.b/p.q-topOrdFloor p cheap-p.b/p.A-4*p.Q := by
  let f := outside L (fun i => (1-o.top i)*invPrice p o i)
  let k := outside L (invPrice p o)
  obtain ⟨⟨miss,hm⟩,⟨mass,hk⟩⟩ := ints
  have bl := ordinaryBottom g.vertex sat bp ph
  have upper₁ := μ.mono hm (μ.minus (μ.minus g.one g.top) bl.2) (fun i => by
    have pay := scale (invFacts g.vertex i).2.1 (show 0 ≤ 1-o.top i by have := (g.vertex.top i).2; grind only)
    cases e : L i <;> simp only [outside,onBottom,e,Bool.false_eq_true,ite_true,ite_false] <;> grind only)
  have upper₂ := μ.mono hk (μ.minus g.one bl.1) (fun i => by
    have pay := (invFacts g.vertex i).2.1
    cases e : L i <;> simp only [outside,onBottom,e,Bool.false_eq_true,ite_true,ite_false] <;> grind only)
  let H := if cheap then 1/p.A else 1/p.q
  have point (i : I) :
      (1/p.A)*(mark i).kind.b+H*(mark i).kind.Q+4*(mark i).kind.w ≤ (mark i).total f ∧
      (2/p.A)*(mark i).kind.b+(H+4)*(mark i).kind.Q ≤ (mark i).total k := by
    let z := mark i
    obtain ⟨ni,nj,bot⟩ := roles i
    change (1/p.A)*z.kind.b+H*z.kind.Q+4*z.kind.w ≤ z.total f ∧
      (2/p.A)*z.kind.b+(H+4)*z.kind.Q ≤ z.total k
    have non (x : X) : 0 ≤ f x ∧ 0 ≤ k x := by
      have n := (invFacts g.vertex x).1
      have m := nn (show 0 ≤ 1-o.top x by have := (g.vertex.top x).2; grind only) n
      dsimp [f,k,outside]; split <;> grind only
    have ai := non z.i; have aj := non z.j; have al := non z.l
    by_cases mix : z.kind=.mixed
    · have h := (mixedWingTop g.vertex (g.marks i) (.inl mix)).2
      have a := invCheap (tc i (.inl mix)); have b := invCheap (bridgeCheap i mix)
      have eqn : 2/p.A=1/p.A+1/p.A := by simp only [Field.div_eq_mul_inv]; grind only
      dsimp [Mark.total,f,k,z,outside] at *; simp only [mix,Kind.b,Kind.Q,Kind.w,ni,nj,
        Bool.false_eq_true,ite_false,h,a,b] at *; grind only
    have nl : L z.l=false := by cases e : L z.l <;> first | rfl | exact False.elim (mix (bot.1 e))
    change L (mark i).l=false at nl
    obtain ⟨ij,il,jl⟩ := pairs i
    by_cases wing : z.kind=.wing
    · have h := (mixedWingTop g.vertex (g.marks i) (.inr wing)).2
      have pay : H ≤ invPrice p o z.i := by
        cases ch : cheap with
        | false => simpa only [H,ch,Bool.false_eq_true,ite_false] using (invFacts g.vertex z.i).2.2
        | true =>
          have eqn : invPrice p o z.i=1/p.A := invCheap (tc i (.inr ⟨ch,wing⟩))
          simp only [H,ch,ite_true,eqn]; exact Std.le_refl _
      have pair : 4 ≤ invPrice p o z.j+invPrice p o z.l := (pairCosts g.vertex jl).1
      dsimp [Mark.total,f,k,z,outside] at *; simp only [wing,Kind.b,Kind.Q,Kind.w,ni,nj,
        nl,Bool.false_eq_true,ite_false,h] at *; grind only
    · have ne := neitherMiss g.vertex (g.marks i) mix wing (invPrice p o)
          (fun r => (invFacts g.vertex r).1) ⟨(pairCosts g.vertex ij).1,
          (pairCosts g.vertex il).1,(pairCosts g.vertex jl).1⟩
      have same : z.total f=z.total (fun i => (1-o.top i)*invPrice p o i) := by
        dsimp [Mark.total,f,z,outside]; simp only [ni,nj,nl,Bool.false_eq_true,ite_false]
      cases e : z.kind <;> simp only [e,Kind.b,Kind.Q,Kind.w] at * <;> dsimp [Mark.total] at * <;> grind only
  have lo₁ := ν.mono (ν.plus (ν.plus (ν.times (1/p.A) g.mixed) (ν.times H g.wing)) (ν.times 4 g.neither))
    (marg _ _ hm) (fun i => (point i).1)
  have lo₂ := ν.mono (ν.plus (ν.times (2/p.A) g.mixed) (ν.times (H+4) g.wing))
    (marg _ _ hk) (fun i => (point i).2)
  cases cheap <;> dsimp [State.a,State.Q,topOrdFloor,H] at lo₁ lo₂ ⊢ <;>
    simp only [Field.div_eq_mul_inv] at * <;> grind only

/-- R035--R037 at the very same pair of limiting coordinates as R030--R032.
Only existence, not the values, of the additional bounded tests is used. -/
theorem ordinaryLimitRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (marg : PaidMarginal o mark μ ν) (cheap : Bool) (tc : TopCheap p o mark cheap)
    (pairs : PairPrices o mark) (bridgeCheap : ∀ i, (mark i).kind=.mixed → o.price (mark i).j ≤ p.A)
    (W : X → X → R) (L : X → Bool) (roles : bottomRoles mark L)
    (botDeg : ∀ i, L i=true → o.deg i=p.m) (sat : ∀ i, L i=true → o.price i=p.q)
    (bp : μ.has (onBottom L o.price) p.b) {low ah aj : R}
    (hlow : μ.has (lowDensity p o) low) (near : ApproachingProbes p o mark μ ν W L ah aj)
    (hc : Measured μ (fun i => o.price i*highCheap p o i))
    (inv : Measured μ (fun i => o.price i*outside L (invPrice p o) i))
    (miss : ∀ h, Measured μ (fun i => o.price i*outside L (fun k => (1-W h k)*invPrice p o k) i)) :
    0 ≤ low-p.Γ+p.A*(1-p.D-(p.b/p.q)*(1-ah))-topPaidFloor p cheap ∧
    0 ≤ 1-p.D-topOrdFloor p cheap-4*p.w-(p.b/p.q)*(1-ah) ∧
    0 ≤ 1-p.b/p.q-topOrdFloor p cheap-p.b/p.A-4*p.Q := by
  have qpos := g.vertex.interior.signs.2.1
  have ell : 0 ≤ p.b/p.q := Std.not_lt.mp (fun h => by
    have := OrderedRing.mul_lt_mul_of_pos_right h qpos; have := cancel p.b qpos
    have := (markedMassSigns g).1; grind only)
  have eA := nn (Std.le_of_lt g.vertex.interior.signs.1) ell
  have each (d : R) (dp : 0 < d) :
      0 ≤ (low-p.Γ+p.A*(1-p.D-(p.b/p.q)*(1-ah))-topPaidFloor p cheap)+(p.A*(p.b/p.q))*d ∧
      0 ≤ (1-p.D-topOrdFloor p cheap-4*p.w-(p.b/p.q)*(1-ah))+(p.b/p.q)*d ∧
      0 ≤ 1-p.b/p.q-topOrdFloor p cheap-p.b/p.A-4*p.Q := by
    obtain ⟨h,j,u,v,pay,n',φ',pq,pn,tests,_,_,_,_,close,ph,_,_,_,_⟩ := near d dp
    have a := ordinaryCheapAt tests marg cheap tc L botDeg sat bp ph hlow hc
    have b := ordinarySlotsAt tests marg cheap tc pairs bridgeCheap L roles sat bp ph ⟨miss h,inv⟩
    have h₁ := scale close.2.1 ell; have h₂ := scale close.2.1 eA
    grind only
  exact ⟨vanishingError eA (fun d dp => (each d dp).1),
    vanishingError ell (fun d dp => (each d dp).2.1),(each 1 (by grind only)).2.2⟩

theorem markedAuxiliaryBounds (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ n ∧ 0 ≤ φ ∧ n+φ ≤ p.w ∧ 0 ≤ Pn ∧ Pn ≤ p.M*n := by
  have f (i : I) : 0 ≤ ((mark i).kind.n : R) ∧ 0 ≤ ((mark i).kind.φ : R) ∧
      (mark i).kind.n+(mark i).kind.φ ≤ ((mark i).kind.w : R) := by
    cases (mark i).kind <;> dsimp [Kind.n,Kind.φ,Kind.w] <;> grind only
  have d (i : I) : 0 ≤ (mark i).kind.n*(mark i).Δ o.deg ∧
      (mark i).kind.n*(mark i).Δ o.deg ≤ p.M*(mark i).kind.n := by
    have supp := (g.marks i).support
    have := (g.vertex.degree (mark i).j).2; have := (g.vertex.degree (mark i).l).1
    cases e : (mark i).kind <;> simp only [e,Kind.n] at * <;> dsimp [Mark.Δ,State.M] <;> grind only
  exact ⟨ν.mono g.zero g.center (fun i => (f i).1),ν.mono g.zero g.flat (fun i => (f i).2.1),
    ν.mono (ν.plus g.center g.flat) g.neither (fun i => (f i).2.2),
    ν.mono g.zero g.centerSpread (fun i => (d i).1),
    ν.mono g.centerSpread (ν.times p.M g.center) (fun i => (d i).2)⟩

/-- Strip off only the centered spread in `graphonBills`: `Pn ≤ M n`
retains the *flat* bonus (R129), then dropping it gives R042. -/
theorem halfClipRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ 2*p.A*p.V+p.q*p.F*p.E-p.T*(p.F*(2*p.Q+p.w+2*φ)-PQ) ∧
    0 ≤ 2*p.A*p.V+p.q*p.F*p.E-p.T*(p.F*(2*p.Q+p.w)-PQ) := by
  have strong := (graphonBills g).2.2
  have ⟨_,φn,_,_,pm⟩ := markedAuxiliaryBounds g
  have sg := g.vertex.interior.signs
  have cost := scale pm (nn sg.2.2.1 (Std.le_of_lt sg.2.2.2.1))
  have base : 0 ≤ 2*p.A*p.V+p.q*p.F*p.E-p.T*(p.F*(2*p.Q+p.w+2*φ)-PQ) :=
    Std.not_lt.mp (fun h => by
      have neg := OrderedRing.mul_lt_mul_of_pos_left h sg.2.2.2.2.2; grind only)
  have fee := nn (nn sg.2.2.1 (Std.le_of_lt sg.2.2.2.1)) φn
  exact ⟨base,by grind only⟩

private theorem integratedExcess (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    ν.has (fun i => (mark i).total (o.G p)) p.Eall :=
  g.excessMarginal _ (renameTest (μ.minus (μ.plus (deficitTest g) g.price) (constTest g.one p.A))
    (fun i => by
      rw [(priceFacts g.vertex i).2.2.2.2]; unfold pos; split <;> split <;> grind only)
    (by dsimp [State.Eall]; grind only))

private theorem clipAtoms {z : Mark X} (v : VertexLaws p o) (s : MarkLaws p o z) :
    p.F*(z.kind.Q+z.kind.w+2*z.kind.φ) ≤ z.kept (fun i => clip (o.v p i) p.F) := by
  have sg := v.interior.signs
  have fk := p.identities.2.1; have beta := p.identities.1
  have point (i : X) : 0 ≤ clip (o.v p i) p.F ∧ p.t-o.deg i ≤ clip (o.v p i) p.F := by
    have := reducedRange v i; have := (v.degree i).1
    unfold clip; split <;> dsimp [State.F] at * <;> grind only
  by_cases m : z.kind=.mixed
  · simp only [Mark.kept,m,Kind.Q,Kind.w,Kind.φ]; grind only
  by_cases w : z.kind=.wing
  · have supp := s.support; rw [w] at supp
    have a := (point z.j).2; have b := (point z.l).2
    have eqn : (p.t-o.deg z.j)+(p.t-o.deg z.l)=p.F := by have := supp.1; dsimp [State.F]; grind only
    simp only [Mark.kept,w,Kind.Q,Kind.w,Kind.φ]; grind only
  by_cases fl : z.kind=.flat
  · have F := (flatTrianglePayment v s fl).1
    have cl (a : R) (h : p.F ≤ a) : clip a p.F=p.F := by unfold clip; split <;> grind only
    simp only [fl,Mark.kept,Kind.Q,Kind.w,Kind.φ,Mark.total,cl _ F.1,cl _ F.2.1,cl _ F.2.2]; grind only
  have top := atomTop v s
  have one : z.total o.top ≤ 1 := by cases e : z.kind <;>
    simp only [e,Kind.b,Kind.Q,Kind.w] at * <;> grind only
  have row := scale one (Std.le_of_lt sg.2.2.2.2.1)
  have degree := s.tight
  have sum : p.F ≤ z.total (o.v p) := by
    dsimp [Mark.total,Observables.v,State.k,State.F] at row degree ⊢
    have := v.interior.tD; grind only
  have hh (i : X) : clip (o.v p i) p.F=o.v p i ∨ clip (o.v p i) p.F=p.F := by
    unfold clip; split <;> grind only
  have a := point z.i; have b := point z.j; have c := point z.l
  have e₁ := hh z.i; have e₂ := hh z.j; have e₃ := hh z.l
  cases e : z.kind <;> simp only [e,Kind.w,Kind.Q,Kind.φ,Mark.kept,Mark.total] at * <;> grind only

/-- R043 and the stronger R130 from the endpoint F, plus R044 from the
imported graphon theorem. Every integral here is a partial test. -/
theorem fullClipRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+2*φ)) ∧
    0 ≤ p.A*p.V+p.F*(p.q*p.Eall-p.T*p.s) ∧
    0 ≤ p.A*p.V+p.q*p.M*p.E-p.T*(p.F*p.Q+p.M*p.w) := by
  let cost := fun i => o.v p i*o.r p i
  let cl := fun i => clip (o.v p i) p.F
  have sg := g.vertex.interior.signs
  have cpos (i : X) : 0 ≤ cost i := nn (reducedRange g.vertex i).1 (priceFacts g.vertex i).1
  have epos (i : X) : 0 ≤ o.G p i := (priceFacts g.vertex i).2.1
  have pt (i : X) : p.T*cl i ≤ p.A*cost i+(p.q*p.F)*o.G p i := by
    have price := priceFacts g.vertex i
    have id := congrArg (· * cl i) price.2.2.1
    have lim : cl i ≤ o.v p i ∧ cl i ≤ p.F := by dsimp [cl,clip]; split <;> grind only
    have a := scale lim.1 (nn (Std.le_of_lt sg.1) price.1)
    have b := scale lim.2 (nn (Std.le_of_lt sg.2.1) price.2.1)
    dsimp [cost]; grind only
  have low := ν.mono (ν.times p.T (ν.times p.F (ν.plus (ν.plus g.wing g.neither) (ν.times 2 g.flat))))
    (ν.plus (ν.times p.A g.reducedMarginal)
      (ν.times (p.q*p.F) (ν.minus (integratedExcess g) (ν.times (p.T/p.q) g.mixed))))
    (fun i => by
      let z := mark i
      have pay := scale (clipAtoms g.vertex (g.marks i)) sg.2.2.1
      change p.T*(p.F*(z.kind.Q+z.kind.w+2*z.kind.φ)) ≤
        p.A*z.total cost+(p.q*p.F)*(z.total (o.G p)-(p.T/p.q)*z.kind.b)
      have pp := pt z.i; have pj := pt z.j; have pl := pt z.l
      have ci := cpos z.i; have cj := cpos z.j; have ck := cpos z.l
      have gi := epos z.i; have gj := epos z.j; have gl := epos z.l
      have qF := nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.1)
      have npc := scale (show 0 ≤ cost z.i+cost z.j+cost z.l by grind only) (Std.le_of_lt sg.1)
      have ng := scale (show 0 ≤ o.G p z.i+o.G p z.j by grind only) qF
      have ni := nn (Std.le_of_lt sg.1) ci
      have ngi := nn qF gi
      change p.T*(p.F*(z.kind.Q+z.kind.w+2*z.kind.φ)) ≤ p.T*z.kept cl at pay
      cases e : z.kind with
      | mixed =>
        have s := (g.marks i).support
        change (mark i).kind=.mixed at e
        rw [e] at s
        have bot : o.G p z.l=p.T/p.q := by
          dsimp [Observables.G,z]; rw [s.2.2]; exact priceAtBottom sg.1 (by dsimp [State.A]; grind only)
            (by have := g.vertex.interior.half; dsimp [State.A]; grind only)
        simp only [Kind.Q,Kind.w,Kind.φ,Kind.b,Mark.total,bot]; grind only
      | _ => simp only [Mark.kept,e,Mark.total,Kind.Q,Kind.w,Kind.φ,Kind.b] at pay ⊢ <;> grind only)
  have up := scale (reducedPayment g) (Std.le_of_lt sg.1)
  have rb := congrArg (· * (p.F*p.b)) (cancel p.T sg.2.1)
  have flat := nn (nn sg.2.2.1 (Std.le_of_lt sg.2.2.2.1)) (markedAuxiliaryBounds g).2.1
  refine ⟨?_,?_,(graphonBills g).1⟩
  all_goals dsimp [State.Q] at low; grind only

abbrev TopIx (mark : I → Mark X) := {i : I // (mark i).kind=.mixed ∨ (mark i).kind=.wing}
abbrev NeitherIx (mark : I → Mark X) := {i : I // (mark i).kind≠.mixed ∧ (mark i).kind≠.wing}
open Classical in
noncomputable def tied (p : State R) (o : Observables X R) (z : Mark X) : Bool :=
  decide (o.deg z.j=(p.m+p.t)/2)
def crossHU (W : X → X → R) (z y : Mark X) := W z.i y.j+W z.j y.i
def signedTest (o : Observables X R) (p : State R) (z : Mark X) :=
  (z.kind.b+z.kind.Q)*(o.deg z.i-p.c+o.deg z.j-o.deg z.l)

def forwardCap (p : State R) (o : Observables X R) (W : X → X → R) (x : X) (y : Mark X) : Prop :=
  (p.β < o.deg x+o.deg y.i+o.deg y.j → W x y.i*W x y.j=0) ∧
  (p.β < o.deg x+o.deg y.i+o.deg y.l → W x y.i*W x y.l=0) ∧
  (p.β < o.deg x+o.deg y.j+o.deg y.l → W x y.j*W x y.l=0)

def reverseCap (p : State R) (o : Observables X R) (W : X → X → R) (z y : Mark X) : Prop :=
  ∀ k, (k=y.i ∨ k=y.j ∨ k=y.l) → p.β < o.deg k+p.D+o.deg z.j → W z.i k*W z.j k=0

private theorem offMid {u v m t : R} (sum : u+v=m+t) (order : v ≤ u)
    (neq : u≠(m+t)/2) : m+t < 2*u := by
  have mid : (m+t)/2*2=m+t := cancel _ (by grind only)
  apply Std.not_le.mp; intro le
  apply neq; apply Std.le_antisymm <;> grind only

private theorem productCount {z y : Mark X} (W : X → X → R) (unit : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1)
    (strict : p.β < p.D+2*o.deg z.j) (tight : y.total o.deg=p.β) (one : y.total (W z.i) ≤ 1)
    (forward : forwardCap p o W z.j y) (back : reverseCap p o W z y) :
    y.total (W z.i)+y.total (W z.j)-y.total (W z.l) ≤ 3 := by
  have a := unit z.j y.i; have b := unit z.j y.j; have c := unit z.j y.l
  have d := (unit z.l y.i).1; have e := (unit z.l y.j).1; have f := (unit z.l y.l).1
  dsimp [Mark.total] at tight one ⊢
  by_cases ai : 0 < W z.j y.i <;> by_cases aj : 0 < W z.j y.j <;>
    by_cases al : 0 < W z.j y.l <;> try grind only
  have ij := OrderedRing.mul_pos ai aj; have il := OrderedRing.mul_pos ai al; have jl := OrderedRing.mul_pos aj al
  obtain ⟨ij₀,il₀,jl₀⟩ := forward
  have floor : o.deg z.j ≤ o.deg y.i ∧ o.deg z.j ≤ o.deg y.j ∧ o.deg z.j ≤ o.deg y.l := by grind only
  have kill (k : X) (which : k=y.i ∨ k=y.j ∨ k=y.l) (u : 0 < W z.j k) (v : o.deg z.j ≤ o.deg k) :
      W z.i k ≤ 0 := Std.not_lt.mp (fun h => by
    have := OrderedRing.mul_pos h u; have := back k which (by grind only); grind only)
  have := kill y.i (.inl rfl) ai floor.1; have := kill y.j (.inr (.inl rfl)) aj floor.2.1
  have := kill y.l (.inr (.inr rfl)) al floor.2.2; grind only

/- Product disintegration on typical top×top and top×neither samples.
There is a single value for each pair of tied marginals, not pointwise
equality. The degree, marks and actual kernel stay fixed. -/
def ProductTests (p : State R) (o : Observables X R) (mark : I → Mark X) (ν : TestIntegral I R)
    (W : X → X → R) : Prop :=
  ∃ (U V : Type) (tt : TestIntegral U R) (tw : TestIntegral V R)
    (i₁ i₂ : U → TopIx mark) (i₃ : V → TopIx mark) (i₄ : V → NeitherIx mark)
    (Δ : X → R) (sTT sTW midSq midW : R), (∀ i, 0 ≤ Δ i) ∧
    ν.has (fun i => signedTest o p (mark i)) (sTT+sTW) ∧
    tt.has (fun k => let z := mark (i₁ k).val; let y := mark (i₂ k).val
      crossHU W z y+W z.j y.j-W z.l y.l) sTT ∧
    tt.has (fun k => let z := mark (i₁ k).val; let y := mark (i₂ k).val
      crossHU W z y+Δ z.j+Δ y.j) (2*p.a*p.a) ∧
    tt.has (fun k => let z := mark (i₁ k).val; let y := mark (i₂ k).val
      if tied p o z && tied p o y then W z.j y.j else 0) midSq ∧
    tt.has (fun k => let z := mark (i₁ k).val; let y := mark (i₂ k).val
      if tied p o z && tied p o y then W z.l y.l else 0) midSq ∧
    (∀ k, let z := mark (i₁ k).val; let y := mark (i₂ k).val
      (tied p o z && tied p o y)=false → W z.j y.j ≤ Δ z.j+Δ y.j) ∧
    tw.has (fun _ => 1) (p.a*p.w) ∧
    tw.has (fun k => let z := mark (i₃ k).val; let y := mark (i₄ k).val
      y.total (W z.i)+y.total (W z.j)-y.total (W z.l)) sTW ∧
    tw.has (fun k => let z := mark (i₃ k).val; let y := mark (i₄ k).val
      if tied p o z then y.total (W z.j) else 0) midW ∧
    tw.has (fun k => let z := mark (i₃ k).val; let y := mark (i₄ k).val
      if tied p o z then y.total (W z.l) else 0) midW ∧
    ∀ k, let z := mark (i₃ k).val; let y := mark (i₄ k).val
      y.total (W z.i) ≤ 1 ∧ forwardCap p o W z.j y ∧ reverseCap p o W z y

/-- R039 from product disintegration, midpoint marginal equality and
two-direction section caps, not a scalar spread ceiling. -/
theorem spreadFromProducts (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (mix : ∀ i, (mark i).kind=.mixed → o.deg (mark i).j=p.t)
    (W : X → X → R) (unit : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) (geometry : ProductTests p o mark ν W) :
    PQ ≤ p.a*(p.s-p.α+p.w)-p.b*p.F := by
  obtain ⟨U,V,tt,tw,i₁,i₂,i₃,i₄,Δ,sTT,sTW,midSq,midW,dn,splitRows,squareRows,anchorMean,
    tiedU,tiedL,squareCap,massTW,crossRows,midU,midL,caps⟩ := geometry
  have ttCap := tt.mono squareRows (tt.minus (tt.plus anchorMean tiedU) tiedL) (fun k => by
    let z := mark (i₁ k).val; let y := mark (i₂ k).val
    change crossHU W z y+W z.j y.j-W z.l y.l ≤ (crossHU W z y+Δ z.j+Δ y.j+
      (if tied p o z && tied p o y then W z.j y.j else 0))-(if tied p o z && tied p o y then W z.l y.l else 0)
    have := dn z.j; have := dn y.j; have := (unit z.l y.l).1
    cases h : tied p o z && tied p o y with
    | true => simp only [ite_true]; grind only
    | false => have := squareCap k h; simp only [Bool.false_eq_true,ite_false]; grind only)
  have twCap := tw.mono crossRows (tw.minus (tw.plus (tw.times 3 massTW) midU) midL) (fun k => by
    let z := mark (i₃ k).val; let y := mark (i₄ k).val
    obtain ⟨one,front,back⟩ := caps k
    change y.total (W z.i)+y.total (W z.j)-y.total (W z.l) ≤
      (3*1+(if tied p o z then y.total (W z.j) else 0))-(if tied p o z then y.total (W z.l) else 0)
    cases tie : tied p o z with
    | true => simp only [ite_true]; grind only
    | false =>
      have neq : o.deg z.j≠(p.m+p.t)/2 := by
        intro same
        simp only [tied,same,decide_true] at tie
        contradiction
      have id := p.identities.1
      have strict : p.β < p.D+2*o.deg z.j := by
        rcases (i₃ k).property with m | w
        · have := mix _ m; have := g.vertex.interior.mt; dsimp [z]; grind only
        · have supp := (g.marks (i₃ k).val).support; rw [w] at supp
          obtain ⟨sum,order,_⟩ := supp
          have strictW := offMid sum order neq
          dsimp only [z]; grind only
      have t := productCount W unit strict (g.marks (i₄ k).val).tight one front back
      simp only [Bool.false_eq_true,ite_false]; grind only)
  have eqTest : ν.has (fun i => signedTest o p (mark i)) (p.a*(p.D-p.c)+p.b*p.F+PQ) :=
    renameTest (ν.plus (ν.plus (ν.times (p.D-p.c) (ν.plus g.mixed g.wing)) (ν.times p.F g.mixed)) g.wingSpread)
      (fun i => by
        let z := mark i
        have s := g.marks i; have supp := s.support; have tight := s.tight; have id := p.identities.1
        cases e : (mark i).kind with
        | mixed =>
          rw [e] at supp; have d := mix i e
          have l : o.deg (mark i).l=p.m := by dsimp [Mark.total] at tight; grind only
          simp only [signedTest,e,Kind.b,Kind.Q,State.F]; grind only
        | wing =>
          have d := (mixedWingTop g.vertex s (.inr e)).1
          simp only [signedTest,e,Kind.b,Kind.Q,Mark.Δ]; grind only
        | _ => simp only [signedTest,e,Kind.b,Kind.Q]; grind only)
      (by dsimp [State.a,State.Q]; grind only)
  have bound := ν.mono eqTest splitRows (fun _ => Std.le_refl _)
  dsimp [State.a,State.α] at ttCap twCap bound ⊢; grind only

/-- Exact cancellation in C1342, with no division by T at half price. -/
theorem spreadClipRow (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (spread : PQ ≤ p.a*(p.s-p.α+p.w)-p.b*p.F) :
    0 ≤ 2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w) := by
  have h := (halfClipRows g).2
  have s := scale spread g.vertex.interior.signs.2.2.1
  have eqn := congrArg (· * (p.F*p.T)) (cancel p.b g.vertex.interior.signs.2.1)
  dsimp [State.E,State.Eall,State.a,State.Q] at h s ⊢; simp only [Field.div_eq_mul_inv] at *; grind only

def b1Base (p : State Rat) : B1.Base := ⟨p.β,p.q,p.D,p.t,p.m⟩

/-- In checker order, R003--R045. An inequality written `a ≤ b` encodes
`b-a ≥ 0`; `charged p` is the high/low coefficient, not a new variable. -/
def UniversalRows (p : State R) (cheap : Bool) (ah aj PQ low : R) : Prop :=
  p.w ≤ p.s/2 ∧ (7/100)*p.s ≤ p.g ∧ p.g ≤ (111/100)*p.s ∧
  (35/1000)*p.s ≤ p.x ∧ p.x ≤ (555/1000)*p.s ∧ (7/100)*p.s ≤ p.b ∧
  0 ≤ p.Q ∧ 0 ≤ p.A*p.g-2*p.d*p.s ∧ 0 ≤ p.e ∧ 0 ≤ p.k ∧ 0 ≤ p.F ∧ 0 ≤ p.M ∧
  0 ≤ p.N ∧ 0 ≤ p.Z ∧ 0 ≤ p.V ∧ 0 ≤ p.V₀ ∧
  0 ≤ (if high p then 3*p.t-p.β else p.β-3*p.t) ∧ p.α ≤ p.a ∧ p.e ≤ p.b ∧
  0 ≤ p.Γ ∧ p.Γ ≤ p.A*(1-3*p.s/p.q) ∧ 0 ≤ p.E ∧ 0 ≤ p.M*p.Γ-p.A*(1/2-p.m)+p.s*(p.β-3*p.m) ∧
  0 ≤ p.m-p.c-p.b-p.e ∧ p.e*(if high p then p.s else p.a) ≤ p.b*(p.m-p.c-p.b) ∧
  p.Q*p.e ≤ p.b*(p.m-p.c-p.b-p.e) ∧ p.Q*(p.α-p.Q) ≤ p.b*(p.m-p.c-p.b-p.e) ∧
  p.e ≤ p.b*(ah+aj-1) ∧ p.α-p.Q ≤ p.b*ah ∧ p.b+p.e+p.Q*ah+charged p*aj ≤ p.m-p.c ∧
  low ≤ p.Γ ∧ 0 ≤ low-p.Γ-p.A*(p.T*topPaidFloor p cheap/p.A+2*p.T*p.w-p.N+p.Z)/p.q ∧
  0 ≤ low-p.Γ+p.A*(1-p.D-(p.b/p.q)*(1-ah))-topPaidFloor p cheap ∧
  0 ≤ 1-p.D-topOrdFloor p cheap-4*p.w-(p.b/p.q)*(1-ah) ∧
  0 ≤ 1-p.b/p.q-topOrdFloor p cheap-p.b/p.A-4*p.Q ∧ PQ ≤ p.F*p.Q ∧
  PQ ≤ p.a*(p.s-p.α+p.w)-p.b*p.F ∧ p.T*(p.F*p.Q-PQ) ≤ p.V ∧
  p.k*(p.q*low/p.A+p.T*(p.b/p.A+2*p.Q))+p.T*(p.F*p.Q-PQ) ≤ p.V₀ ∧
  0 ≤ 2*p.A*p.V+p.q*p.F*p.E-p.T*(p.F*(2*p.Q+p.w)-PQ) ∧
  0 ≤ p.A*p.V+p.F*(p.q*p.Eall-p.T*p.s) ∧ 0 ≤ p.A*p.V+p.q*p.M*p.E-p.T*(p.F*p.Q+p.M*p.w) ∧
  0 ≤ 2*p.A*p.V+p.F*(p.q*p.Eall-p.T*(p.s+p.a))+p.T*p.a*(p.s-p.α+p.w)

section Combined
variable {x : MasterGlue.Profile R} {h : Typical x} {J : Typical x → Prop}
  {posμ : PositiveMean x} {marks : I → Mark (Typical x)}
local notation "S" => state x
local notation "O" => observed x h J
local notation "Mμ" => starTests x posμ
local notation "W" => kernel x
local notation "L" => bottom x

/-- One candidate, original price, kernel, marked law, low integral, spread
integral, and pair of spoke limits for *all* checker input rows R001--045.
The first two are guarded by the selected band. The `ProductTests` and
`ApproachingProbes` inputs are section and integral facts, not LP rows. -/
theorem selectedUniversalRows (sel : Selected x) (leaf : Leaf4 x) (score : TopScore x.β)
    (band : Band) (membership : InBand band x.s x.w) (cheap : Bool)
    (g : GraphonTests S O marks Mμ ν n φ PQ Pn paid) (marg : PaidMarginal O marks Mμ ν)
    (unit : ∀ i j : Typical x, 0 ≤ W i j ∧ W i j ≤ 1)
    (rows : ∀ i : Typical x, (Mμ).has (W i) (x.degree i.val))
    (roles : bottomRoles marks L) (sat : ∀ i, L i=true → (O).price i=(S).q)
    (tc : TopCheap S O marks cheap) (pairs : PairPrices O marks)
    (mix : ∀ i, (marks i).kind=.mixed → (O).deg (marks i).j=(S).t ∧ (O).price (marks i).j ≤ (S).A)
    {ah aj low : R} (near : ApproachingProbes S O marks Mμ ν W L ah aj)
    (products : ProductTests S O marks ν W) (lowTest : (Mμ).has (lowDensity S O) low)
    (botInt : Measured Mμ (fun i => (O).price i*onBottom L (fun _ => 1) i))
    (rateInt : Measured Mμ (fun i => (O).price i*((1-(O).top i)*(O).r S i)))
    (rawInt : Measured Mμ (fun i => (O).price i*(((S).D-(O).deg i)*(O).r S i)))
    (cheapInt : Measured Mμ (fun i => (O).price i*highCheap S O i))
    (invInt : Measured Mμ (fun i => (O).price i*outside L (invPrice S O) i))
    (missInt : ∀ k, Measured Mμ (fun i => (O).price i*outside L (fun j => (1-W k j)*invPrice S O j) i)) :
    ((if band=.b0 then 3/500 else 1/100)*x.s ≤ x.w ∧ (band=.b0 → x.w ≤ (1/100)*x.s)) ∧
    UniversalRows S cheap ah aj PQ low := by
  have bands := bandRows band membership
  have bm := bottomPaidFromMarks (p := S) marg L roles g.mixed botInt
  have kp : 2*(S).d*(S).s ≤ (S).A*(S).g ∧ (S).e ≤ (S).b := by
    obtain ⟨ht,j,u,v,pr,n',φ',pq,pn,tests,_,_,dj,_,_,_,_,pj,keep,full,off,_⟩ := near 1 (by grind only)
    have jr := rows j; change (Mμ).has (W j) ((O).deg j) at jr; rw [dj] at jr
    exact occupiedPayments (p := S) tests.one tests.price keep full (fun i _ => tests.vertex.price i)
      tests.top tests.paidTop (W j) jr pj L (fun i _ => sat i) bm off (fun i _ => ⟨(unit ht i).2,(unit j i).2⟩)
  have sc := score
  obtain ⟨r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r20,r21⟩ := physicalRows g marg
    (by have := sc.2; dsimp [state]; grind only) (by have := sc.1; dsimp [state]; grind only) kp.1 kp.2
  obtain ⟨r15,r16,r17,r18⟩ := densityRows g
  obtain ⟨r22,r23,r25⟩ := gammaRows g
  obtain ⟨uv,r30,r31,r32⟩ := spokeLimitRows g marg W L (fun i hi => ((roles i).2.2).2 hi) bm near
  obtain ⟨r26,r27,r28,r29⟩ := spokeConsequences g uv r30 r31 r32
  have m := (selectedCoordinates sel leaf).2.2.2.1
  have bd (i : Typical x) (bi : L i=true) : (O).deg i=(S).m := by
    rw [m]; change x.degree i.val=x.m
    by_cases eqn : x.degree i.val=x.m
    · exact eqn
    · simp only [bottom,eqn,decide_false] at bi; contradiction
  obtain ⟨r35,r36,r37⟩ := ordinaryLimitRows g marg cheap tc pairs (fun i hi => (mix i hi).2) W L
    roles bd sat bm lowTest near cheapInt invInt missInt
  have wing (i) (_ : (marks i).kind=.wing) := (pairs i).2.2
  have r39 := spreadFromProducts g (fun i hi => (mix i hi).1) W unit products
  have all := fullClipRows g
  exact ⟨⟨bands.1,bands.2.1⟩,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,
    (middleRow S).1,r20,r21,r22,r23,excessRow g,r25,r26,r27,r28,r29,r30,r31,r32,(lowRows g lowTest).2.1,
    missRateRow g marg pairs cheap tc lowTest rateInt,r35,r36,r37,(wingRows g).2.2,r39,wingDeficitRow g wing,
    rawWingRow g marg lowTest rawInt mix wing,(halfClipRows g).2,all.2.1,all.2.2,spreadClipRow g r39⟩
end Combined

/-- R046 drops only the nonnegative neither payment in R042. R047
instead caps excess *on the wing pair*, never the total excess E. -/
theorem wingExcessRows (g : GraphonTests p o mark μ ν n φ PQ Pn paid) (pairs : PairPrices o mark) :
    0 ≤ 2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*p.E+p.T*PQ ∧
    0 ≤ 2*p.A*p.V-2*p.T*p.F*p.Q+p.q*p.F*(2*p.T*p.Q)+p.T*PQ := by
  have sg := g.vertex.interior.signs
  let cost := fun i => o.v p i*o.r p i
  have non (i) : 0 ≤ cost i := nn (reducedRange g.vertex i).1 (priceFacts g.vertex i).1
  have bill := ν.mono (ν.minus (ν.times p.T (ν.minus (ν.times (2*p.F) g.wing) g.wingSpread))
    (ν.times (p.q*p.F*(2*p.T)) g.wing)) (ν.times (2*p.A) g.reducedMarginal) (fun i => by
      let z := mark i
      change p.T*(2*p.F*z.kind.Q-z.kind.Q*z.Δ o.deg)-p.q*p.F*(2*p.T)*z.kind.Q ≤ 2*p.A*z.total cost
      have ci := non z.i; have cj := non z.j; have ck := non z.l
      by_cases w : z.kind=.wing
      · have supp := (g.marks i).support
        change (mark i).kind=.wing at w; rw [w] at supp
        obtain ⟨sum,ord,_⟩ := supp
        have j := priceFacts g.vertex z.j; have l := priceFacts g.vertex z.l
        have sumR := (pairCosts g.vertex (pairs i).2.2).2
        have sc := scale sumR (Std.le_of_lt sg.1)
        have tid : p.A+p.q=1 := by dsimp [State.A]; grind only
        have eps : o.G p z.j+o.G p z.l ≤ 2*p.T := Std.not_lt.mp (fun h => by
          have := OrderedRing.mul_lt_mul_of_pos_left h sg.2.1
          have := congrArg (· * (2*p.T)) tid; grind only)
        have jq := nn (Std.le_of_lt sg.2.1) j.2.1
        have lA := nn (Std.le_of_lt sg.1) l.1
        have slack := nn (show 0 ≤ o.deg z.j-o.deg z.l by dsimp only [z]; grind only)
          (show 0 ≤ p.T+p.q*o.G p z.j-p.q*o.G p z.l by grind only)
        have rawJ := congrArg (2*(p.t-o.deg z.j)* ·) j.2.2.1
        have rawL := congrArg (2*(p.t-o.deg z.l)* ·) l.2.2.1
        have upper := scale eps (nn (Std.le_of_lt sg.2.1) (Std.le_of_lt sg.2.2.2.1))
        have vj := OrderedRing.mul_le_mul_of_nonneg_right (reducedRange g.vertex z.j).2.2 j.1
        have vl := OrderedRing.mul_le_mul_of_nonneg_right (reducedRange g.vertex z.l).2.2 l.1
        have paidRows := scale (OrderedAdd.add_le_add vj vl) (show 0 ≤ 2*p.A by grind only)
        have ai := nn (show 0 ≤ 2*p.A by grind only) ci
        have factor := congrArg (· * (p.q*(o.G p z.j+o.G p z.l))) sum
        have factorT := congrArg (· * p.T) sum
        change z.kind=.wing at w
        simp only [w,Kind.Q,Mark.Δ,Mark.total]
        dsimp only [cost,State.F] at upper ci cj ck ai ⊢
        dsimp only [z] at *; grind only
      · have pay := nn (show 0 ≤ 2*p.A by grind only) (show 0 ≤ z.total cost by dsimp [Mark.total]; grind only)
        cases e : z.kind <;> simp only [e,Kind.Q] at * <;> grind only)
  have up := scale (reducedPayment g) (show 0 ≤ 2*p.A by grind only)
  have r := (halfClipRows g).2
  have drop := nn (nn sg.2.2.1 (Std.le_of_lt sg.2.2.2.1)) (markedMassSigns g).2
  grind only

/-- R048--R051 are opposite signs of these two identities. -/
theorem alternateFactors (p : State R) :
    p.V=2*p.x*(p.A*p.x-p.d*p.s)+p.g*p.Z-p.d*p.s ∧
    p.Eall=(3/2)*p.s+p.d*p.s+p.q*p.g+p.q*p.d-p.A/2 := by
  dsimp [State.V,State.V₀,State.N,State.Z,State.k,State.D,State.t,State.A,State.Eall,State.Γ,
    State.c,State.β,State.m]; grind only

/-- In the cheap case substituting the measured top rate in R034 gives
R052 exactly, before any polynomial lifting or relaxation. -/
theorem cheapMissRewrite (g : GraphonTests p o mark μ ν n φ PQ Pn paid) (marg : PaidMarginal o mark μ ν)
    (pairs : PairPrices o mark) (tc : TopCheap p o mark true) {low : R} (hlow : μ.has (lowDensity p o) low)
    (int : Measured μ (fun i => o.price i*((1-o.top i)*o.r p i))) :
    0 ≤ low-p.Γ-p.a+p.A*(1-p.D-4*p.w-(p.a-p.α)/p.q) := by
  have r := missRateRow g marg pairs true tc hlow int
  have sg := g.vertex.interior.signs
  have q := cancel 1 sg.2.1; have a := cancel 1 sg.1
  have h₁ := congrArg (· * (p.T*p.a/p.q)) a
  have h₂ := congrArg (· * (p.a+p.A*(p.D-1+4*p.w))) q
  dsimp [topPaidFloor,State.N,State.Z,State.α,State.D,State.a,State.A,State.T] at *
  simp only [Field.div_eq_mul_inv] at *; grind only

/-- R131, retaining the additional raw middle gap on flat triples. -/
theorem flatMRow (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ p.A*p.V+p.q*p.M*p.E-p.T*(p.F*p.Q+p.M*p.w+p.k*φ) := by
  let cost := fun i => o.v p i*o.r p i
  let fund := fun i => p.A*cost i+(p.q*p.M)*o.G p i
  have sg := g.vertex.interior.signs
  have pt (i) : p.T*o.v p i ≤ fund i := by
    have a := priceFacts g.vertex i
    have lim := scale (reducedRange g.vertex i).2.1 (nn (Std.le_of_lt sg.2.1) a.2.1)
    have id := congrArg (· * o.v p i) a.2.2.1; dsimp [fund,cost]; grind only
  have nnf (i) : 0 ≤ fund i := Std.le_trans (nn sg.2.2.1 (reducedRange g.vertex i).1) (pt i)
  have hi := ν.mono (ν.times p.T (ν.plus (ν.plus (ν.times p.F g.wing) (ν.times p.M g.neither))
      (ν.times p.k g.flat))) (ν.plus (ν.times p.A g.reducedMarginal)
        (ν.times (p.q*p.M) (ν.minus (integratedExcess g) (ν.times (p.T/p.q) g.mixed)))) (fun i => by
    let z := mark i
    change p.T*(p.F*z.kind.Q+p.M*z.kind.w+p.k*z.kind.φ) ≤
      p.A*z.total cost+(p.q*p.M)*(z.total (o.G p)-(p.T/p.q)*z.kind.b)
    have tight := (g.marks i).tight; have sup := (g.marks i).support
    have id := p.identities.1
    have point := pt z.i; have point' := pt z.j; have point'' := pt z.l
    have ge := nnf z.i; have ge' := nnf z.j; have ge'' := nnf z.l
    have hit := atomTop g.vertex (g.marks i)
    have kd := g.vertex.interior.signs.2.2.2.2.1
    have obs : z.total (o.v p)=3*p.D-p.β-p.k*z.total o.top := by
      dsimp [Mark.total,Observables.v] at tight ⊢; dsimp only [z]; grind only
    cases e : z.kind with
    | mixed =>
      change (mark i).kind=.mixed at e; rw [e] at sup
      have bl : o.G p z.l=p.T/p.q := by
        dsimp [Observables.G,z]; rw [sup.2.2]; exact priceAtBottom sg.1 (by dsimp [State.A]; grind only)
          (by have := g.vertex.interior.half; dsimp [State.A]; grind only)
      have cc := nn (Std.le_of_lt sg.1) (nn (reducedRange g.vertex z.l).1 (priceFacts g.vertex z.l).1)
      simp only [Kind.Q,Kind.b,Kind.w,Kind.φ,Mark.total,bl]
      dsimp only [fund,cost] at ge ge' ⊢; grind only
    | wing =>
      have upper := (reducedRange g.vertex z.j).2.2; have lower := (reducedRange g.vertex z.l).2.2
      change (mark i).kind=.wing at e; rw [e] at sup
      have sum := sup.1
      have val : p.F ≤ o.v p z.j+o.v p z.l := by dsimp only [State.F,z] at *; grind only
      have pay := scale val sg.2.2.1
      simp only [Kind.Q,Kind.b,Kind.w,Kind.φ,Mark.total]; dsimp only [fund] at *; grind only
    | center | ordinary | flat =>
      change (mark i).kind=_ at e
      have v : p.M+p.k*(z.kind.φ : R) ≤ z.total (o.v p) := by
        by_cases flat : z.kind=.flat
        · change (mark i).kind=.flat at flat; rw [flat] at sup
          obtain ⟨⟨a,b,c⟩,i',j',l'⟩ := sup
          have zi := flatMiss g.vertex a i'; have zj := flatMiss g.vertex b j'; have zl := flatMiss g.vertex c l'
          change z.kind=.flat at flat; rw [flat]; dsimp [Kind.φ,State.M,State.k,Mark.total,z] at obs ⊢
          rw [zi,zj,zl] at obs; grind only
        · simp only [z,e,Kind.Q,Kind.b,Kind.w,Kind.φ] at hit ⊢
          have ch := scale (show (mark i).total o.top ≤ 1 by grind only) (Std.le_of_lt kd)
          dsimp [State.M,State.k,z] at obs ch ⊢; grind only
      have pay := scale v sg.2.2.1
      simp only [z,e,Kind.Q,Kind.b,Kind.w,Kind.φ,Mark.total] at pay ⊢; dsimp only [fund,z] at *; grind only)
  have up := scale (reducedPayment g) (Std.le_of_lt sg.1)
  dsimp [State.E,State.Eall] at *; simp only [Field.div_eq_mul_inv] at *; grind only

/-- R083--R085 are definitional fork quantities, *only* for T>0. -/
theorem forkEtaRows (p : State R) (posT : 0 < p.T)
    (fork : 2*p.A*(p.A*p.g-2*p.d*p.s) < p.T*p.a) :
    let η := p.A*(p.A*p.g-2*p.d*p.s)/p.T
    p.T*η=p.A*(p.A*p.g-2*p.d*p.s) ∧ 2*η ≤ p.a := by
  dsimp only
  have id := cancel (p.A*(p.A*p.g-2*p.d*p.s)) posT
  exact ⟨by grind only,Std.not_lt.mp (fun h => by
    have := OrderedRing.mul_lt_mul_of_pos_right h posT; grind only)⟩

/-- The original rational B1 marked-triangle API gives the same `Q` and
wing bound when its three measured masses agree; no free spread is chosen. -/
theorem b1MarkedWingRows (p : State Rat) (inter : p.Interior) (τ : B1.Moment (B1.Triangle (b1Base p)))
    (mass : τ.mass=p.s) (mixed : τ.eval (fun j => j.role.b)=p.b) (neither : τ.eval (fun j => j.role.w)=p.w) :
    let z := B1.markedProfile (b1Base p) τ
    z.Q=p.Q ∧ 0 ≤ z.PQ ∧ z.PQ ≤ p.F*p.Q := by
  have valid : (b1Base p).Valid := ⟨inter.half,inter.price,inter.mt,inter.tD,p.identities.1.symm⟩
  have part := (B1.mass_partition (b1Base p) τ).1
  change τ.mass=τ.eval (fun j => j.role.b)+τ.eval (fun j => j.role.Q)+τ.eval (fun j => j.role.w) at part
  rw [mass,mixed,neither] at part
  have q : (B1.markedProfile (b1Base p) τ).Q=p.Q := by
    change τ.eval (fun j => j.role.Q)=p.s-p.w-p.b; grind only
  have s := B1.sharp_wing_range valid τ
  change 0 ≤ (B1.markedProfile (b1Base p) τ).PQ ∧
    (B1.markedProfile (b1Base p) τ).PQ ≤ p.F*(B1.markedProfile (b1Base p) τ).Q at s
  rw [q] at s
  exact ⟨q,s⟩

def stripPoint (p : State Rat) : SlotBounds.Point := ⟨p.d,p.s,p.q,p.x/p.s,p.g/p.s,p.b/p.s,p.w/p.s⟩

/-- Exactly where the original rational 3024 calculation can be used.
`Domain` and `StripRows` are its *inputs*, not consequences of the three
strict outputs. This is not a rational approximation of an ordered-field
profile. The `K` in the conclusion is the physical `A*g-2*d*s`. -/
theorem forced3024OnState (p : State Rat) (sp : 0 < p.s)
    (box : SlotBounds.Numeric.Domain (stripPoint p) SlotBounds.Numeric.stripBox)
    (rows : SlotBounds.Numeric.StripRows (stripPoint p))
    (lo : p.s/100 ≤ p.w) (hi : p.w ≤ 475/10000) :
    p.Q < p.α ∧ 2*(p.A*p.g-2*p.d*p.s) < p.T*p.a/p.A ∧ 1/100 < p.T := by
  have ident : (stripPoint p).w=p.w ∧ (stripPoint p).a=p.a ∧ (stripPoint p).Q=p.Q ∧
      (stripPoint p).α=p.α ∧ (stripPoint p).K=p.A*p.g-2*p.d*p.s := by
    have := cancel p.w sp; have := cancel p.b sp; have := cancel p.x sp; have := cancel p.g sp
    dsimp [stripPoint,SlotBounds.Point.w,SlotBounds.Point.a,SlotBounds.Point.U,SlotBounds.Point.Q,
      SlotBounds.Point.J,SlotBounds.Point.α,SlotBounds.Point.Y,SlotBounds.Point.K,SlotBounds.Point.k,
      SlotBounds.Point.A,State.a,State.Q,State.α,State.D,State.c,State.β,State.A]
    grind only
  obtain ⟨w,a,Q,α,K⟩ := ident
  have out := SlotBounds.Numeric.forcedInvariants3024 box rows (by rw [w]; exact lo) (by rwa [w])
  rw [Q,α,K,a] at out
  exact out

private def twoSite : MasterGlue.Mean Bool Rat where
  val f := (1769/5000)*f false+(3231/5000)*f true
  integrable _ := True
  typical _ := True
  affine := by
    intro f g h a b k _ _ eqn
    have l := eqn false trivial; have r := eqn true trivial
    exact ⟨trivial,by grind only⟩

private def counter : MasterGlue.Profile Rat where
  β := 731/500
  m := 1769/5000
  D := 57/100
  s := 1/10
  u := 1/1000
  q_m := 59/1000
  r := 0
  w := 1/25
  star := ⟨Bool,twoSite,(fun i => if i then 500/1077 else 0),(fun i => if i then 0 else 1),3/5,fun _ => True⟩
  degree i := if i then 57/100 else 1769/5000
  entry _ _ := 0
  aePair f := ∀ i j, f i j
  measurableCut _ := True
  capacity₀ _ := 0
  capacity₁ _ := 0

/-- The stronger obstruction: even the actual `Selected`, its `StarLaws`,
an honest positive normalized mean and the right interior/score do not imply
R008 without the missing graphon coupling. Its null edge kernel is *not*
claimed to realize its stored degrees. -/
theorem selectedAloneDoesNotImplyR008 :
    ∃ x : MasterGlue.Profile Rat, Selected x ∧ Leaf4 x ∧ TopScore x.β ∧ PositiveMean x ∧
      StarLaws x.star x.m x.c x.s ∧ x.u=1/1000 ∧ (7/100)*x.s=7/1000 ∧ x.u < (7/100)*x.s := by
  have si : StarInputs counter.star counter.m counter.c counter.s := by
    refine ⟨trivial,?_,trivial,trivial,trivial,?_,?_,?_⟩
    · intro i _; cases i <;> decide +kernel
    all_goals decide +kernel
  have sel : Selected counter := by
    refine ⟨si,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro bad; exact False.elim ((by decide +kernel : counter.t≠counter.D) bad)
    · intro _; decide +kernel
    · intro _ _ bad; exact (by decide +kernel : ¬0 < counter.r) bad
    · intros; decide +kernel
  have leaf : Leaf4 counter := by constructor <;> first | (unfold MasterGlue.Interior; decide +kernel) | decide +kernel
  have posμ : PositiveMean counter := by
    intro f g _ _ le
    have l := le false trivial; have r := le true trivial
    change (1769/5000)*f false+(3231/5000)*f true ≤ (1769/5000)*g false+(3231/5000)*g true
    grind only
  exact ⟨counter,sel,leaf,by unfold TopScore; decide +kernel,posμ,s2_star_filling si,by decide +kernel,
    by decide +kernel,by decide +kernel⟩


end Erdos1033.MarkedToLP
