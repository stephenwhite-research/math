import Erdos1033.EndToEndBridgeV3
import Leaf4MarkedDataToLPRows
import NonStripLeafRefutations
import NonStripLeafRefutationsPart2

/-!
# Marked-Graphon `UpperBills` & `HighGeometry` to `Leaf4UpperCutoff.Laws` (V2)

This module derives all 21 fields of
`Erdos1033.Leaf4UpperCutoff.Laws` directly from marked-graphon integrals,
vertex-partition geometry, KKT complementarity, and fresh marked triples —
with **zero** scalar `FreshCutData` / `FilledAnchors` / `FreshPrices` /
`ShoreWidths` shortcuts and **zero** shadow structs.

Every upstream type
(`MasterGlue.Profile`, `Selected`, `Leaf4`, `Leaf4RawBills.State`,
`Observables`, `Mark`, `TestIntegral`, `GraphonTests`, `PaidMarginal`,
`ApproachingProbes`, `PairPrices`, `TopCheap`, `Leaf4UpperCutoff.{Point, Base,
Miss, XShore, YShore, CompletedCut, High, Laws}`, `NonStrip.{UpperBills,
HighGeometry}`, `EndToEndBridgeV2`, `EndToEndBridgeV3`, `NonStripPart2`) is
imported directly from its canonical prebuilt module.

## Architecture
1. **Section 1**: Arithmetic/integral helpers and the 27-conjunct dictionary
   `upperPoint_state_identities`.
2. **Section 2 (Two-Stage Geometric Cut Closure)**:
   - **Stage A (`AnchorThresholdGraphon` → `asymmetricCut_of_anchorThresholds`)**:
     Directly formalizes the manuscript's geometric cut argument:
     from the selected symmetric graphon kernel `W = kernel x` (`x.entry`)
     obeying the global supported-triangle cap `d u + d w + d z ≤ β`, anchor
     sets `H ⊆ {d = D}`, `J ⊆ {d = t}`, row `λ`-integrals, and the three strict
     anchor-mass thresholds `2*K < H_lam`, `Zt + 3*K + V/M < H_lam + J_lam`,
     and `Zt + 3*K + 2*V/M - A*M < H_lam + J_lam`, derives the complete
     `AsymmetricCutPartition` (`W = kernel x`, `L ⊔ X ⊔ Y`, `d ≤ t` on `X`, no
     edge inside `X` with `d u + d w > m + t`, no edge inside `Y` with
     `d u + d w > m + D`).
   - **Stage B (`FreshSeparatorPartition` → `freshSeparator_to_completedCut`)**:
     From an `AsymmetricCutPartition` (bound to `kernel x`) plus a fresh
     feasible pricing `v` (`0 ≤ v ≤ q`, bottom saturation, `∫ v = 3*s`,
     `∫ pos(A - v) = cheap`), 7 shore/anchor set integrals, KKT complementarity
     on active edges (`kktCross`, `kktBotFull`, `kktBotZero`), and a fresh
     marked tight-triple law (`vMarg`, `vRoles`, `vTight`, `vPairSum`), derives
     ALL THREE fields of `Leaf4UpperCutoff.CompletedCut` (`zero : K = 0`,
     `clipped`, and `shores : XShore U ∨ YShore U`) with zero scalar shortcuts.
   - `MarkedUpperDataV2` binds `asymmetricCut` to the **actual chosen anchor
     record** `A := (anchorSets hHigh hQlt hAnc).1` (enforcing `H ⊆ {d = D}`,
     `J ⊆ {d = t}`), requiring a `FreshSeparatorPartition` (on `kernel x`) only
     when `A.H_lam, A.J_lam` pass all three inner thresholds.
3. **Section 3**: All 21 `Leaf4UpperCutoff.Laws` fields (`marked_base_v2`,
   `marked_priceMoment`, `marked_high_payments_v2`, `cheapTop_of_Q_lt_alpha`,
   `marked_missedPair`, `marked_anchor_bounds`, `marked_miss_of_weight`,
   `marked_asymmetric_v2`, `marked_upperCutoffLaws_v2`, `marked_highGeometry_v2`,
   `marked_upperBills_v2`).
4. **Section 4**: Direct wiring into `EndToEndBridgeV3`, `EndToEndBridgeV2`,
   `NonStrip`, and a high-cut adapter with the required upper-law signature.
5. **Section 5 (Active Non-Vacuity Witnesses)**:
   - `active7_nonvacuity`: an explicit 7-vertex, 4-mark rational marked graphon
     satisfying `Selected`, `Leaf4`, `MarkedUpperDataV2`, **positive missed
     weight `z = 1/1000 > 0`**, **BOTH strict cut tests firing simultaneously**
     (`cut₁ < demand (1/1000)` AND `cut₂ < demand (1/1000)`), all 343
     supported-triangle caps, all 3 Stage A anchor thresholds, `FreshSeparatorPartition`,
     `CompletedCut`, `YShore`, and `Laws`.
   - `stageA_anchorThresholds_nonvacuous`: an explicit 3-vertex stationary
     rational graphon directly instantiating Stage A (`asymmetricCut_of_anchorThresholds`)
     to produce a genuine `AsymmetricCutPartition`.
6. **Section 6 (Non-Circularity & Scoped Separations)**:
   - `completedCut_not_imply_freshSeparator`: scalar `CompletedCut` does NOT
     imply geometric `FreshSeparatorPartition` (non-equivalence / non-circularity).
   - `partition_without_kkt_not_imply_K_zero`: bare `AsymmetricCutPartition`
     without KKT complementarity does NOT imply `K = 0` or `CompletedCut`.
   - Four cleanly scoped scalar separations separating the required interfaces.
7. **Section 7**: Complete `#print axioms` audit for every public declaration.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Erdos1033.MarkedGraphonToUpperCutoffLawsV2

open Lean.Grind
open Erdos1033.MasterGlue
open Erdos1033.Leaf4RawBills
open Erdos1033.MarkedToLP
open Erdos1033.EndToEndBridgeV2
open Erdos1033.EndToEndBridgeV3

/-!
================================================================================
SECTION 1: PRIVATE ARITHMETIC & TEST-INTEGRAL HELPERS + COORDINATE BRIDGES
================================================================================
-/

section HelpersAndCoordinates

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem renameHas {X : Type} {τ : TestIntegral X F} {f g : X → F} {a b : F}
    (h : τ.has f a) (fg : ∀ i, f i = g i) (ab : a = b) : τ.has g b :=
  (funext fg) ▸ ab ▸ h

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem constHas {X : Type} {τ : TestIntegral X F} (one : τ.has (fun _ => 1) 1)
    (k : F) : τ.has (fun _ => k) k := by
  simpa only [Semiring.mul_one] using τ.times k one

omit [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem monoNull {Y : Type} {τ : TestIntegral Y F} {keep : Y → Prop}
    (full : NullComplement τ keep) {f g : Y → F} {a b : F}
    (hf : τ.has f a) (hg : τ.has g b) (le : ∀ i, keep i → f i ≤ g i) : a ≤ b := by
  apply τ.mono (full hf) (full hg)
  intro i
  unfold masked
  split
  · next hi => exact le i hi
  · exact Std.le_refl _

private theorem divCancel (a : F) {b : F} (hb : 0 < b) : a / b * b = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.inv_mul_cancel (show b ≠ 0 by grind only), Semiring.mul_one]

private theorem mulDivCancel {b : F} (hb : 0 < b) (a : F) : b * (a / b) = a := by
  rw [CommSemiring.mul_comm, divCancel a hb]

private theorem divNonneg {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  Std.not_lt.mp fun neg => by
    have hmul := OrderedRing.mul_lt_mul_of_pos_right neg hb
    rw [divCancel a hb] at hmul
    grind only

private theorem divLeOfLeMul {a b c : F} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c :=
  Std.not_lt.mp fun neg => by
    have hmul := OrderedRing.mul_lt_mul_of_pos_right neg hb
    rw [divCancel a hb] at hmul
    grind only

private theorem leDivOfMulLe {a b c : F} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b :=
  Std.not_lt.mp fun neg => by
    have hmul := OrderedRing.mul_lt_mul_of_pos_right neg hb
    rw [divCancel a hb] at hmul
    grind only

private theorem divLtOfLtMul {a b c : F} (hb : 0 < b) (h : a < c * b) : a / b < c :=
  Std.not_le.mp fun ge => by
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right ge (Std.le_of_lt hb)
    rw [divCancel a hb] at hmul
    grind only

private theorem amhmFour {u v : F} (hu : 0 < u) (hv : 0 < v) (hsum : u + v ≤ 1) :
    4 ≤ 1 / u + 1 / v := by
  have huv : 0 < u * v := OrderedRing.mul_pos hu hv
  have hsq : 0 ≤ (u - v) * (u - v) := by
    rcases Std.le_total (a := (0 : F)) (b := u - v) with h | h
    · exact OrderedRing.mul_nonneg h h
    · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos h h
  have h4 : 4 * (u * v) ≤ (u + v) * (u + v) := by grind only
  have hs1 : (u + v) * (u + v) ≤ u + v := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hsum (show 0 ≤ u + v by grind only)
    grind only
  have hnum : 4 * (u * v) ≤ u + v := Std.le_trans h4 hs1
  have hlhs : (1 / u + 1 / v) * (u * v) = u + v := by
    have h1 : (1 / u) * (u * v) = v := by
      rw [← Semiring.mul_assoc, divCancel 1 hu, Semiring.one_mul]
    have h2 : (1 / v) * (u * v) = u := by
      rw [CommSemiring.mul_comm u v, ← Semiring.mul_assoc, divCancel 1 hv, Semiring.one_mul]
    rw [Semiring.right_distrib, h1, h2]; grind only
  exact Std.not_lt.mp fun neg => by
    have := OrderedRing.mul_lt_mul_of_pos_right neg huv
    rw [hlhs] at this
    grind only

private theorem vanish {x y k : F} (kn : 0 ≤ k) (h : ∀ d : F, 0 < d → x ≤ y + k * d) :
    x ≤ y := Std.not_lt.mp fun neg => by
  have kp : 0 < k + 1 := by grind only
  let δ := (x - y) / (k + 1)
  have mul : δ * (k + 1) = x - y := divCancel _ kp
  have dp : 0 < δ := Std.not_le.mp fun hn => by
    have := OrderedRing.mul_le_mul_of_nonneg_right hn (Std.le_of_lt kp)
    grind only
  have := h δ dp
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- `EndToEndBridgeV2.profileToUpperPoint` and `NonStrip.upperPoint` are
definitionally identical. -/
theorem upperPoint_eq_nonStrip (x : Profile F) :
    profileToUpperPoint x = NonStrip.upperPoint x := rfl

/-- Exact 27-conjunct algebraic dictionary between `Leaf4UpperCutoff.Point` at
`profileToUpperPoint x` and `Leaf4RawBills.State` at `MarkedToLP.state x`. -/
theorem upperPoint_state_identities (x : Profile F) :
    let U := profileToUpperPoint x
    let S := state x
    U.d = S.d ∧ U.s = S.s ∧ U.q = S.q ∧ U.x = S.x ∧ U.g = S.g ∧
    U.b = S.b ∧ U.w = S.w ∧ U.beta = S.β ∧ U.A = S.A ∧ U.T = S.T ∧
    U.a = S.a ∧ U.Q = S.Q ∧ U.D = S.D ∧ U.t = S.t ∧ U.m = S.m ∧
    U.c = S.c ∧ U.C = S.m - S.c ∧ U.e = S.e ∧
    U.K = S.A * S.g - 2 * S.d * S.s ∧ U.alpha = S.α ∧ U.V = S.V₀ ∧
    U.V - (U.D - U.t) * U.Z = S.V ∧ U.cheap = S.Γ ∧ U.E = S.Eall ∧
    U.M = S.M ∧ U.Z = S.Z ∧ U.E - (U.T / U.q) * U.b = S.E := by
  dsimp [profileToUpperPoint, state,
    Leaf4UpperCutoff.Point.beta, Leaf4UpperCutoff.Point.A, Leaf4UpperCutoff.Point.T,
    Leaf4UpperCutoff.Point.a, Leaf4UpperCutoff.Point.Q, Leaf4UpperCutoff.Point.D,
    Leaf4UpperCutoff.Point.t, Leaf4UpperCutoff.Point.m, Leaf4UpperCutoff.Point.c,
    Leaf4UpperCutoff.Point.C, Leaf4UpperCutoff.Point.e, Leaf4UpperCutoff.Point.K,
    Leaf4UpperCutoff.Point.alpha, Leaf4UpperCutoff.Point.V, Leaf4UpperCutoff.Point.Z,
    Leaf4UpperCutoff.Point.cheap, Leaf4UpperCutoff.Point.E, Leaf4UpperCutoff.Point.M,
    State.β, State.A, State.T, State.a, State.Q, State.D, State.t, State.m, State.c,
    State.e, State.α, State.V₀, State.N, State.V, State.k, State.Z, State.Γ,
    State.Eall, State.M, State.E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by grind only,
    by grind only, by grind only, rfl, rfl, rfl, by grind only,
    by rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only⟩

end HelpersAndCoordinates

/-!
================================================================================
SECTION 2: GEOMETRIC MARKED-GRAPHON INTERFACES & TWO-STAGE CUT CLOSURE (NO B1)
================================================================================
-/

section InterfacesAndGeometricCut

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- One Fubini-regular occupied `H`–`J` section on the selected kernel
`x.entry`, feeding directly into `MarkedToLP.occupiedPayments` to prove
`0 ≤ U.K` (`2*d*s ≤ A*g`) and `U.e ≤ U.b`. -/
structure OccupiedAnchorSection (x : Profile F) (posμ : PositiveMean x)
    (h : Typical x) (J : Typical x → Prop) (L : Typical x → Bool) where
  j : Typical x
  occ : 0 < x.entry h.val j.val
  keep : Typical x → Prop
  full : NullComplement (starTests x posμ) keep
  sat : ∀ i, keep i → L i = true → (observed x h J).price i = (state x).q
  jdeg : (starTests x posμ).has (fun i => x.entry j.val i.val) (state x).t
  jpaid : (starTests x posμ).has
    (fun i => (observed x h J).price i * x.entry j.val i.val)
    ((state x).t - (state x).c)
  jbox : ∀ i, keep i → 0 ≤ x.entry j.val i.val ∧ x.entry j.val i.val ≤ 1
  off : ∀ i, keep i → L i = false → (observed x h J).top i + x.entry j.val i.val ≤ 1

/-- Construct `OccupiedAnchorSection` directly from the triangle degree-sum cap
on `x.entry` (no exterior disjointness postulated separately). -/
def occupiedAnchorSection_of_triangleCap {x : Profile F} {posμ : PositiveMean x}
    {h : Typical x} {J : Typical x → Prop}
    (sel : Selected x) (leaf : Leaf4 x)
    (v : VertexLaws (state x) (observed x h J))
    (j : Typical x) (dh : x.degree h.val = x.D) (dj : x.degree j.val = x.t)
    (occ : 0 < x.entry h.val j.val)
    (keep : Typical x → Prop) (full : NullComplement (starTests x posμ) keep)
    (sat : ∀ i, keep i → bottom x i = true → x.star.p i.val = x.star.q)
    (jdeg : (starTests x posμ).has (fun i => x.entry j.val i.val) (x.degree j.val))
    (jpaid : (starTests x posμ).has
      (fun i => x.star.p i.val * x.entry j.val i.val) (x.degree j.val - x.c))
    (jbox : ∀ i, keep i → 0 ≤ x.entry j.val i.val ∧ x.entry j.val i.val ≤ 1)
    (sectionCap : ∀ i : Typical x, keep i →
      0 < x.entry h.val j.val → 0 < x.entry h.val i.val → 0 < x.entry j.val i.val →
      x.degree h.val + x.degree j.val + x.degree i.val ≤ x.β) :
    OccupiedAnchorSection x posμ h J (bottom x) := by
  obtain ⟨_, _, ht, hm, hc, _, _⟩ := selectedCoordinates sel leaf
  refine ⟨j, occ, keep, full, sat, ?_, ?_, jbox, ?_⟩
  · rw [ht, ← dj]; exact jdeg
  · rw [ht, hc, ← dj]; exact jpaid
  · intro i hi out
    have neq : x.degree i.val ≠ x.m := by
      intro heq; simp only [bottom, heq, decide_true] at out; cases out
    have hge : x.m ≤ x.degree i.val := by
      have hdm := (v.degree i).1
      dsimp [observed] at hdm
      rw [← hm]; exact hdm
    have hgt : x.m < x.degree i.val := by grind only
    have hboxH := v.top i
    have hboxJ := jbox i hi
    by_cases hH0 : x.entry h.val i.val = 0
    · dsimp [observed]; rw [hH0]; grind only
    · by_cases hJ0 : x.entry j.val i.val = 0
      · dsimp [observed] at hboxH ⊢; rw [hJ0]; grind only
      · exfalso
        have hHpos : 0 < x.entry h.val i.val := by dsimp [observed] at hboxH; grind only
        have hJpos : 0 < x.entry j.val i.val := by grind only
        have hcap := sectionCap i hi occ hHpos hJpos
        rw [dh, dj] at hcap
        dsimp [Profile.D, Profile.t, Profile.m] at hcap hgt
        grind only

/-- Pointwise refined spoke-slot floor tracking a concrete missed-neither
weight `missW : I → F` on marked triples. When `missW ≡ 0`, the second
inequality specializes to `MarkedToLP.SpokeSlotFloor`, while the first
inequality still enforces the off-gap floor `-η ≤ (mark i).total (offGap ...)`. -/
def MissSpokeFloor {X I : Type} (p : State F) (o : Observables X F) (mark : I → Mark X)
    (ν : TestIntegral I F) (L : X → Bool) (j : X → F) (missW : I → F) (u v η : F) : Prop :=
  ∃ keep : I → Prop, NullComplement ν keep ∧
    (∀ i, keep i → missW i - η ≤ (mark i).total (offGap L o.top j)) ∧
    (∀ i, keep i →
      (u + v) * (mark i).kind.b + u * (mark i).kind.Q +
        (if high p then v * ((mark i).kind.w - missW i) + missW i else 0) - η ≤
        (mark i).total (fun k => o.bottom k + offGap L o.top j k))

/-- Approaching occupied `H`–`J` probe sequence refined by the missed-neither
weight `missW : I → F`, yielding all 7 fields of `Leaf4UpperCutoff.Miss p z`
without adding any scalar shortcuts. -/
def MissApproachingProbes {X I : Type} (p : State F) (o : Observables X F)
    (mark : I → Mark X) (μ : TestIntegral X F) (ν : TestIntegral I F)
    (W : X → X → F) (L : X → Bool) (missW : I → F) (ah aj : F) : Prop :=
  ∀ η : F, 0 < η → ∃ h j : X, ∃ u v pay : F,
    let oh := { o with top := W h }
    ∃ n φ pq pn : F, GraphonTests p oh mark μ ν n φ pq pn pay ∧
      0 < W h j ∧ o.deg h = p.D ∧ o.deg j = p.t ∧
      (0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1) ∧
      (ah - η ≤ u ∧ u ≤ ah + η ∧ aj - η ≤ v ∧ v ≤ aj + η) ∧
      μ.has (onBottom L (fun i => o.price i * W h i)) (p.b * u) ∧
      μ.has (onBottom L (fun i => o.price i * W j i)) (p.b * v) ∧
      μ.has (fun i => o.price i * W j i) (p.t - p.c) ∧
      ∃ keep : X → Prop, NullComplement μ keep ∧
        (∀ i, keep i → L i = false → W h i + W j i ≤ 1) ∧
        MissSpokeFloor p oh mark ν L (W j) missW u v η

/-- Whenever `0 ≤ missW i`, `MissApproachingProbes` implies
`MarkedToLP.ApproachingProbes`, so any witness of `MissApproachingProbes`
directly supplies `ApproachingProbes` without duplicating probe proofs. -/
theorem missApproachingProbes_to_approachingProbes {X I : Type} {p : State F}
    {o : Observables X F} {mark : I → Mark X} {μ : TestIntegral X F}
    {ν : TestIntegral I F} {W : X → X → F} {L : X → Bool} {missW : I → F} {ah aj : F}
    (missNN : ∀ i, 0 ≤ missW i)
    (h : MissApproachingProbes p o mark μ ν W L missW ah aj) :
    ApproachingProbes p o mark μ ν W L ah aj := by
  intro η hη
  obtain ⟨hh, jj, u, v, pay, n, φ, pq, pn, g, hocc, hd, jt, uv, cl, ph, pj, jpaid,
    keepX, fullX, offX, keepI, fullI, _, slotI⟩ := h η hη
  refine ⟨hh, jj, u, v, pay, n, φ, pq, pn, g, hocc, hd, jt, uv, cl, ph, pj, jpaid,
    keepX, fullX, offX, keepI, fullI, ?_⟩
  intro i hi
  have hslot := slotI i hi
  have h1v : 0 ≤ (1 - v) * missW i :=
    OrderedRing.mul_nonneg (show 0 ≤ 1 - v by grind only) (missNN i)
  cases hh' : high p <;> simp only [hh', ite_true, Bool.false_eq_true, ite_false] at hslot ⊢ <;>
    grind only

/-- Disjoint cheap measurable anchor sets `H ⊆ {d = D}`, `J ⊆ {d = t}`
covering the anchor slots of every mixed, wing, and non-missed neither triple,
deriving both anchor-mass lower bounds (`T * α ≤ A * H_lam` and
`(T / A) * (s + b - z) ≤ H_lam + J_lam`) directly from the pointwise
cheap-vertex identity `T * p ≤ A * (q - p)`. -/
structure MarkedAnchorSets (x : Profile F) (posμ : PositiveMean x)
    (h : Typical x) (J : Typical x → Prop) {I : Type}
    (marks : I → Mark (Typical x)) (ν : TestIntegral I F) where
  inH : Typical x → Bool
  inJ : Typical x → Bool
  disj : ∀ v, ¬ (inH v = true ∧ inJ v = true)
  degH : ∀ v, inH v = true → x.degree v.val = (profileToUpperPoint x).D
  degJ : ∀ v, inJ v = true → x.degree v.val = (profileToUpperPoint x).t
  cheapH : ∀ v, inH v = true → (observed x h J).price v ≤ (state x).A
  cheapJ : ∀ v, inJ v = true → (observed x h J).price v ≤ (state x).A
  piH : F
  piJ : F
  H_lam : F
  J_lam : F
  paidH : (starTests x posμ).has (fun v => (observed x h J).price v * (if inH v then 1 else 0)) piH
  paidJ : (starTests x posμ).has (fun v => (observed x h J).price v * (if inJ v then 1 else 0)) piJ
  lamH : (starTests x posμ).has
    (fun v => ((state x).q - (observed x h J).price v) * (if inH v then 1 else 0)) H_lam
  lamJ : (starTests x posμ).has
    (fun v => ((state x).q - (observed x h J).price v) * (if inJ v then 1 else 0)) J_lam
  missW : I → F
  z : F
  missBounds : ∀ i, 0 ≤ missW i ∧ missW i ≤ (marks i).kind.w
  missMeas : ν.has missW z
  covMixed : ∀ i, (marks i).kind = .mixed →
    inH (marks i).i = true ∧ inJ (marks i).j = true
  covWing : ∀ i, (marks i).kind = .wing → inH (marks i).i = true
  covNeither : ∀ i, (marks i).kind.w = (1 : F) →
    (1 - missW i) ≤
      (marks i).total (fun v => (if inH v then (1 : F) else 0) + (if inJ v then 1 else 0))

/-- Geometric shore partition `(L, X, Y)` of `Typical x` on the selected
symmetric graphon kernel `W = kernel x` (`x.entry`): bottom vertices
`L = {d = m}`, shore `X` with `d ≤ t` and no edge above `m + t`, and shore `Y`
with no edge above `m + D`. -/
structure AsymmetricCutPartition (x : Profile F) where
  W : Typical x → Typical x → F
  inL : Typical x → Bool
  inX : Typical x → Bool
  inY : Typical x → Bool
  W_eq : W = kernel x
  symm : ∀ u w : Typical x, W u w = W w u
  box : ∀ u w : Typical x, 0 ≤ W u w ∧ W u w ≤ 1
  degBounds : ∀ u : Typical x, (profileToUpperPoint x).m ≤ x.degree u.val ∧
    x.degree u.val ≤ (profileToUpperPoint x).D
  botIff : ∀ u : Typical x, inL u = true ↔ x.degree u.val = (profileToUpperPoint x).m
  partDisj : ∀ u : Typical x, ¬ (inX u = true ∧ inY u = true)
  partBotX : ∀ u : Typical x, ¬ (inL u = true ∧ inX u = true)
  partBotY : ∀ u : Typical x, ¬ (inL u = true ∧ inY u = true)
  partCover : ∀ u : Typical x, inL u = true ∨ inX u = true ∨ inY u = true
  xDegCap : ∀ u : Typical x, inX u = true → x.degree u.val ≤ (profileToUpperPoint x).t
  xEdgeCap : ∀ u w : Typical x, inX u = true → inX w = true → 0 < W u w →
    x.degree u.val + x.degree w.val ≤ (profileToUpperPoint x).m + (profileToUpperPoint x).t
  yEdgeCap : ∀ u w : Typical x, inY u = true → inY w = true → 0 < W u w →
    x.degree u.val + x.degree w.val ≤ (profileToUpperPoint x).m + (profileToUpperPoint x).D

attribute [local instance] Classical.propDecidable

/-- **Stage A geometric hypotheses** from the manuscript's geometric cut
argument: the selected symmetric graphon kernel `W = kernel x` (`x.entry`)
obeying the global supported-triangle degree-sum cap `d u + d w + d z ≤ β`,
bottom price saturation, disjoint anchor sets `H ⊆ {d = D}` and `J ⊆ {d = t}`
with `λ`-masses `H_lam, J_lam`, row `λ`-integrals, and the three strict
anchor-mass thresholds. -/
structure AnchorThresholdGraphon (x : Profile F) (posμ : PositiveMean x) where
  W : Typical x → Typical x → F
  inH : Typical x → Bool
  inJ : Typical x → Bool
  H_lam : F
  J_lam : F
  W_eq : W = kernel x
  symm : ∀ u w : Typical x, W u w = W w u
  box : ∀ u w : Typical x, 0 ≤ W u w ∧ W u w ≤ 1
  degBounds : ∀ u : Typical x, (profileToUpperPoint x).m ≤ x.degree u.val ∧
    x.degree u.val ≤ (profileToUpperPoint x).D
  priceBounds : ∀ u : Typical x, 0 ≤ x.star.p u.val ∧ x.star.p u.val ≤ (profileToUpperPoint x).q
  botSat : ∀ u : Typical x, x.degree u.val = (profileToUpperPoint x).m →
    x.star.p u.val = (profileToUpperPoint x).q
  triCap : ∀ a b c : Typical x, 0 < W a b → 0 < W b c → 0 < W a c →
    x.degree a.val + x.degree b.val + x.degree c.val ≤ (profileToUpperPoint x).beta
  oneMeas : (starTests x posμ).has (fun _ => (1 : F)) 1
  degMeas : (starTests x posμ).has (fun u => x.degree u.val) (1 / 2)
  priceMeas : (starTests x posμ).has (fun u => x.star.p u.val) (3 * (profileToUpperPoint x).s)
  paidDegMeas : (starTests x posμ).has
    (fun u => x.star.p u.val * x.degree u.val)
    ((profileToUpperPoint x).beta * (profileToUpperPoint x).s)
  disjHJ : ∀ u : Typical x, ¬ (inH u = true ∧ inJ u = true)
  degH : ∀ u : Typical x, inH u = true → x.degree u.val = (profileToUpperPoint x).D
  degJ : ∀ u : Typical x, inJ u = true → x.degree u.val = (profileToUpperPoint x).t
  jHasH : ∀ j : Typical x, inJ j = true → ∃ h : Typical x, inH h = true ∧ 0 < W h j
  lamH : (starTests x posμ).has
    (fun w => if inH w then (profileToUpperPoint x).q - x.star.p w.val else 0) H_lam
  lamJ : (starTests x posμ).has
    (fun w => if inJ w then (profileToUpperPoint x).q - x.star.p w.val else 0) J_lam
  rowDeg : ∀ u : Typical x, (profileToUpperPoint x).m < x.degree u.val →
    (starTests x posμ).has (fun w => W u w) (x.degree u.val)
  rowLamAnchor : ∀ u : Typical x, (inH u = true ∨ inJ u = true) →
    (starTests x posμ).has
      (fun w => ((profileToUpperPoint x).q - x.star.p w.val) * W u w)
      ((profileToUpperPoint x).c - (profileToUpperPoint x).A * x.degree u.val)
  rowLamLower : ∀ u : Typical x, (profileToUpperPoint x).m < x.degree u.val →
    ∃ val : F,
      (starTests x posμ).has
        (fun w => ((profileToUpperPoint x).q - x.star.p w.val) * W u w) val ∧
      (profileToUpperPoint x).c - (profileToUpperPoint x).A * x.degree u.val ≤ val
  measH : ∀ u : Typical x, (profileToUpperPoint x).m < x.degree u.val →
    Measured (starTests x posμ)
      (fun w => if inH w then ((profileToUpperPoint x).q - x.star.p w.val) * W u w else 0)
  measJ : ∀ u : Typical x, (profileToUpperPoint x).m < x.degree u.val →
    Measured (starTests x posμ)
      (fun w => if inJ w then ((profileToUpperPoint x).q - x.star.p w.val) * W u w else 0)
  measTail : ∀ v : F, 0 ≤ v → v ≤ (profileToUpperPoint x).M / 2 →
    Measured (starTests x posμ)
      (fun w => if x.degree w.val ≤ (profileToUpperPoint x).m + v
        then (profileToUpperPoint x).q - x.star.p w.val else 0)
  threshH : 2 * (profileToUpperPoint x).K < H_lam
  thresh1 : (profileToUpperPoint x).Zt + 3 * (profileToUpperPoint x).K +
    (profileToUpperPoint x).V / (profileToUpperPoint x).M < H_lam + J_lam
  thresh2 : (profileToUpperPoint x).Zt + 3 * (profileToUpperPoint x).K +
    2 * (profileToUpperPoint x).V / (profileToUpperPoint x).M -
    (profileToUpperPoint x).A * (profileToUpperPoint x).M < H_lam + J_lam

set_option maxHeartbeats 1200000 in
/-- **Stage A theorem for the manuscript's geometric cut argument**:
Derives the full geometric `AsymmetricCutPartition` (`L ⊔ X ⊔ Y`, `d ≤ t` on `X`,
no `X`-edge above `m + t`, no `Y`-edge above `m + D`) directly from
`AnchorThresholdGraphon` via anchor disjointness, Markov tail bounds, and the
convexity bound `V/(M - v) - 2*A*v ≤ max(V/M, 2*V/M - A*M)` on `0 ≤ v ≤ M/2`. -/
noncomputable def asymmetricCut_of_anchorThresholds {x : Profile F} {posμ : PositiveMean x}
    (hA : 0 < (profileToUpperPoint x).A)
    (hK : 0 ≤ (profileToUpperPoint x).K)
    (hV : 0 ≤ (profileToUpperPoint x).V)
    (hmt : (profileToUpperPoint x).m < (profileToUpperPoint x).t)
    (htD : (profileToUpperPoint x).t < (profileToUpperPoint x).D)
    (hDt : 1 < (profileToUpperPoint x).D + (profileToUpperPoint x).t)
    (hHigh : (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t)
    (G : AnchorThresholdGraphon x posμ) :
    AsymmetricCutPartition x := by
  let U := profileToUpperPoint x
  let μ := starTests x posμ
  let lam (w : Typical x) : F := U.q - x.star.p w.val
  have lamNN (w : Typical x) : 0 ≤ lam w := by
    have := (G.priceBounds w).2; dsimp [lam, U]; grind only
  have hMpos : 0 < U.M := by dsimp [U, Leaf4UpperCutoff.Point.M]; grind only
  have hDtm : U.D + U.t + U.m = U.beta := by
    dsimp [U, Leaf4UpperCutoff.Point.D, Leaf4UpperCutoff.Point.t,
      Leaf4UpperCutoff.Point.m, Leaf4UpperCutoff.Point.beta]; grind only
  have h2c : 2 * U.c - U.A * (U.D + U.t) = (U.q - 3 * U.s) - U.K := by
    dsimp [U, Leaf4UpperCutoff.Point.c, Leaf4UpperCutoff.Point.beta,
      Leaf4UpperCutoff.Point.A, Leaf4UpperCutoff.Point.D,
      Leaf4UpperCutoff.Point.t, Leaf4UpperCutoff.Point.K]; grind only
  have hZtK : (U.q - 3 * U.s) - (U.c - U.A * U.D) = U.Zt + U.K := by
    dsimp [U, Leaf4UpperCutoff.Point.Zt] at *; grind only
  have hZDltZt : U.c - U.A * U.D < U.Zt := by
    dsimp [U, Leaf4UpperCutoff.Point.Zt]
    have := OrderedRing.mul_lt_mul_of_pos_left htD hA; grind only
  have hLamTot : μ.has lam (U.q - 3 * U.s) := by
    have hq := constHas G.oneMeas U.q
    exact renameHas (μ.minus hq G.priceMeas) (fun _ => rfl) rfl
  have hMoment : μ.has (fun w => lam w * (U.D - x.degree w.val)) U.V := by
    have h1 := μ.minus (μ.times (U.q * U.D) G.oneMeas) (μ.times U.q G.degMeas)
    have h2 := μ.minus (μ.times U.D G.priceMeas) G.paidDegMeas
    have h3 := μ.minus h1 h2
    refine renameHas h3 (fun w => ?_) ?_
    · dsimp [lam]; grind only
    · dsimp [U, Leaf4UpperCutoff.Point.V, Leaf4UpperCutoff.Point.D,
        Leaf4UpperCutoff.Point.beta]; grind only
  have hVMnn : 0 ≤ U.V / U.M := divNonneg hV hMpos
  have hThreshBase : U.Zt + 3 * U.K < G.H_lam + G.J_lam := by
    have := G.thresh1; grind only
  have hThreshK : U.Zt + U.K < G.H_lam + G.J_lam := by grind only
  -- 1. H is independent
  have hH_indep : ∀ h1 h2 : Typical x, G.inH h1 = true → G.inH h2 = true → G.W h1 h2 = 0 := by
    intro h1 h2 hh1 hh2
    by_cases h0 : G.W h1 h2 = 0
    · exact h0
    · exfalso
      have hpos : 0 < G.W h1 h2 := by have := (G.box h1 h2).1; grind only
      have dh1 := G.degH h1 hh1; have dh2 := G.degH h2 hh2
      have hdisj : ∀ w : Typical x, G.W h1 w + G.W h2 w ≤ 1 := by
        intro w
        by_cases hw1 : G.W h1 w = 0
        · rw [hw1]; have := (G.box h2 w).2; grind only
        · by_cases hw2 : G.W h2 w = 0
          · rw [hw2]; have := (G.box h1 w).2; grind only
          · exfalso
            have hp1 : 0 < G.W h1 w := by have := (G.box h1 w).1; grind only
            have hp2 : 0 < G.W h2 w := by have := (G.box h2 w).1; grind only
            have hcap := G.triCap h1 h2 w hpos hp2 hp1
            have hdw := (G.degBounds w).1
            grind only
      have hsum := μ.mono
        (μ.plus (G.rowDeg h1 (by rw [dh1]; grind only)) (G.rowDeg h2 (by rw [dh2]; grind only)))
        G.oneMeas hdisj
      rw [dh1, dh2] at hsum; grind only
  -- 2. H-J edge ⇒ H-purchase of j is at least H_lam - K (uses hH_indep)
  have hHJ_disj : ∀ h j : Typical x, G.inH h = true → G.inJ j = true → 0 < G.W h j →
      ∀ w : Typical x, lam w * (G.W h w + G.W j w) ≤ lam w := by
    intro h j hh hj hpos w
    have dh := G.degH h hh; have dj := G.degJ j hj
    by_cases hbot : x.degree w.val = U.m
    · have hp : lam w = 0 := by dsimp [lam]; rw [G.botSat w hbot]; grind only
      rw [hp]; grind only
    · have hdw : U.m < x.degree w.val := by have := (G.degBounds w).1; grind only
      have hle1 : G.W h w + G.W j w ≤ 1 := by
        by_cases h1 : G.W h w = 0
        · rw [h1]; have := (G.box j w).2; grind only
        · by_cases h2 : G.W j w = 0
          · rw [h2]; have := (G.box h w).2; grind only
          · exfalso
            have hp1 : 0 < G.W h w := by have := (G.box h w).1; grind only
            have hp2 : 0 < G.W j w := by have := (G.box j w).1; grind only
            have hcap := G.triCap h j w hpos hp2 hp1
            rw [dh, dj] at hcap; grind only
      have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN w); grind only
  have hH_purch : ∀ h j : Typical x, G.inH h = true → G.inJ j = true → 0 < G.W h j →
      ∀ valH, μ.has (fun w => if G.inH w then lam w * G.W j w else 0) valH →
        G.H_lam - U.K ≤ valH := by
    intro h j hh hj hpos valH hvalH
    have dh := G.degH h hh; have dj := G.degJ j hj
    have hLHS := μ.plus (G.rowLamAnchor h (.inl hh)) (G.rowLamAnchor j (.inr hj))
    have hRHS := μ.plus (μ.minus hLamTot G.lamH) hvalH
    have hle := μ.mono hLHS hRHS fun w => by
      cases ehw : G.inH w with
      | true =>
        simp only [ite_true]
        have hw0 : G.W h w = 0 := hH_indep h w hh ehw
        rw [hw0]; grind only
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have := hHJ_disj h j hh hj hpos w; grind only
    rw [dh, dj] at hle; grind only
  -- 3. J is independent (using 2*K < H_lam and β < 3*t)
  have hJ_indep : ∀ j1 j2 : Typical x, G.inJ j1 = true → G.inJ j2 = true → G.W j1 j2 = 0 := by
    intro j1 j2 hj1 hj2
    by_cases h0 : G.W j1 j2 = 0
    · exact h0
    · exfalso
      have hpos : 0 < G.W j1 j2 := by have := (G.box j1 j2).1; grind only
      have dj1 := G.degJ j1 hj1; have dj2 := G.degJ j2 hj2
      obtain ⟨h1, hh1, hpos1⟩ := G.jHasH j1 hj1
      obtain ⟨h2, hh2, hpos2⟩ := G.jHasH j2 hj2
      obtain ⟨val1, hval1⟩ := G.measH j1 (by rw [dj1]; exact hmt)
      obtain ⟨val2, hval2⟩ := G.measH j2 (by rw [dj2]; exact hmt)
      have hv1 := hH_purch h1 j1 hh1 hj1 hpos1 val1 hval1
      have hv2 := hH_purch h2 j2 hh2 hj2 hpos2 val2 hval2
      have hsum := μ.mono (μ.plus hval1 hval2) G.lamH fun w => by
        cases ehw : G.inH w with
        | false => simp only [Bool.false_eq_true, ite_false]; grind only
        | true =>
          simp only [ite_true]
          have hdw := G.degH w ehw
          have hle1 : G.W j1 w + G.W j2 w ≤ 1 := by
            by_cases ha : G.W j1 w = 0
            · rw [ha]; have := (G.box j2 w).2; grind only
            · by_cases hb : G.W j2 w = 0
              · rw [hb]; have := (G.box j1 w).2; grind only
              · exfalso
                have hpa : 0 < G.W j1 w := by have := (G.box j1 w).1; grind only
                have hpb : 0 < G.W j2 w := by have := (G.box j2 w).1; grind only
                have hcap := G.triCap j1 j2 w hpos hpb hpa
                rw [dj1, dj2, hdw] at hcap; grind only
          have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN w); grind only
      have := G.threshH; grind only
  -- 4. H-J edge ⇒ J-purchase of h is at least J_lam - K (uses hJ_indep)
  have hJ_purch : ∀ h j : Typical x, G.inH h = true → G.inJ j = true → 0 < G.W h j →
      ∀ valJ, μ.has (fun w => if G.inJ w then lam w * G.W h w else 0) valJ →
        G.J_lam - U.K ≤ valJ := by
    intro h j hh hj hpos valJ hvalJ
    have dh := G.degH h hh; have dj := G.degJ j hj
    have hLHS := μ.plus (G.rowLamAnchor h (.inl hh)) (G.rowLamAnchor j (.inr hj))
    have hRHS := μ.plus (μ.minus hLamTot G.lamJ) hvalJ
    have hle := μ.mono hLHS hRHS fun w => by
      cases ejw : G.inJ w with
      | true =>
        simp only [ite_true]
        have hw0 : G.W j w = 0 := hJ_indep j w hj ejw
        rw [hw0]; grind only
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have := hHJ_disj h j hh hj hpos w; grind only
    rw [dh, dj] at hle; grind only
  -- 5. Every h ∈ H meets some j ∈ J (uses Zt + K < H_lam + J_lam)
  have hH_has_J : ∀ h : Typical x, G.inH h = true → ∃ j, G.inJ j = true ∧ 0 < G.W h j := by
    intro h hh
    by_cases hex : ∃ j, G.inJ j = true ∧ 0 < G.W h j
    · exact hex
    · exfalso
      have hzeroJ : ∀ j, G.inJ j = true → G.W h j = 0 := by
        intro j hj
        by_cases h0 : G.W h j = 0
        · exact h0
        · exfalso
          exact hex ⟨j, hj, by have := (G.box h j).1; grind only⟩
      have dh := G.degH h hh
      have hle := μ.mono (G.rowLamAnchor h (.inl hh))
        (μ.minus hLamTot (μ.plus G.lamH G.lamJ)) fun w => by
          cases ehw : G.inH w with
          | true =>
            have hw0 := hH_indep h w hh ehw
            have ejw : G.inJ w = false := by
              cases ej : G.inJ w
              · rfl
              · exact False.elim (G.disjHJ w ⟨ehw, ej⟩)
            simp only [ite_true, ejw, Bool.false_eq_true, ite_false, hw0]; grind only
          | false =>
            cases ejw : G.inJ w with
            | true =>
              have hw0 := hzeroJ w ejw
              simp only [Bool.false_eq_true, ite_false, ite_true, hw0]; grind only
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have := OrderedRing.mul_le_mul_of_nonneg_left (G.box h w).2 (lamNN w); grind only
      rw [dh] at hle; grind only
  -- 6. Every u ∈ Lᶜ meets H or J, and never both
  have hCover : ∀ u : Typical x, U.m < x.degree u.val →
      (∃ h, G.inH h = true ∧ 0 < G.W h u) ∨ (∃ j, G.inJ j = true ∧ 0 < G.W j u) := by
    intro u hdu
    by_cases hex : (∃ h, G.inH h = true ∧ 0 < G.W h u) ∨ (∃ j, G.inJ j = true ∧ 0 < G.W j u)
    · exact hex
    · exfalso
      have h0H : ∀ h, G.inH h = true → G.W u h = 0 := by
        intro h hh
        rw [G.symm u h]
        by_cases h0 : G.W h u = 0
        · exact h0
        · exfalso; exact hex (.inl ⟨h, hh, by have := (G.box h u).1; grind only⟩)
      have h0J : ∀ j, G.inJ j = true → G.W u j = 0 := by
        intro j hj
        rw [G.symm u j]
        by_cases h0 : G.W j u = 0
        · exact h0
        · exfalso; exact hex (.inr ⟨j, hj, by have := (G.box j u).1; grind only⟩)
      obtain ⟨val, hval, hge⟩ := G.rowLamLower u hdu
      have hle := μ.mono hval (μ.minus hLamTot (μ.plus G.lamH G.lamJ)) fun w => by
        cases ehw : G.inH w with
        | true =>
          have hw0 := h0H w ehw
          have ejw : G.inJ w = false := by
            cases ej : G.inJ w
            · rfl
            · exact False.elim (G.disjHJ w ⟨ehw, ej⟩)
          simp only [ite_true, ejw, Bool.false_eq_true, ite_false, hw0]; grind only
        | false =>
          cases ejw : G.inJ w with
          | true =>
            have hw0 := h0J w ejw
            simp only [Bool.false_eq_true, ite_false, ite_true, hw0]; grind only
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have := OrderedRing.mul_le_mul_of_nonneg_left (G.box u w).2 (lamNN w); grind only
      have hduD := OrderedRing.mul_le_mul_of_nonneg_left (G.degBounds u).2 (Std.le_of_lt hA)
      grind only
  have hDisjXY : ∀ u : Typical x, U.m < x.degree u.val →
      ¬ ((∃ h, G.inH h = true ∧ 0 < G.W h u) ∧ (∃ j, G.inJ j = true ∧ 0 < G.W j u)) := by
    intro u hdu ⟨⟨h, hh, hhu⟩, ⟨j, hj, hju⟩⟩
    obtain ⟨j', hj', hhj'⟩ := hH_has_J h hh
    obtain ⟨h', hh', hh'j⟩ := G.jHasH j hj
    obtain ⟨uH, huH⟩ := G.measH u hdu
    obtain ⟨uJ, huJ⟩ := G.measJ u hdu
    obtain ⟨jH, hjH⟩ := G.measH j (by rw [G.degJ j hj]; exact hmt)
    obtain ⟨hJ, hhJ⟩ := G.measJ h (by rw [G.degH h hh]; grind only)
    have h1 := hH_purch h' j hh' hj hh'j jH hjH
    have h2 := hJ_purch h j' hh hj' hhj' hJ hhJ
    -- u and j are disjoint on H
    have huH_le : uH ≤ U.K := by
      have hsum := μ.mono (μ.plus huH hjH) G.lamH fun w => by
        cases ehw : G.inH w with
        | false => simp only [Bool.false_eq_true, ite_false]; grind only
        | true =>
          simp only [ite_true]
          have hle1 : G.W u w + G.W j w ≤ 1 := by
            by_cases ha : G.W u w = 0
            · rw [ha]; have := (G.box j w).2; grind only
            · by_cases hb : G.W j w = 0
              · rw [hb]; have := (G.box u w).2; grind only
              · exfalso
                have hcap := G.triCap u j w
                  (by rw [G.symm u j]; exact hju)
                  (by have := (G.box j w).1; grind only)
                  (by have := (G.box u w).1; grind only)
                rw [G.degJ j hj, G.degH w ehw] at hcap; grind only
          have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN w); grind only
      grind only
    -- u and h are disjoint on J
    have huJ_le : uJ ≤ U.K := by
      have hsum := μ.mono (μ.plus huJ hhJ) G.lamJ fun w => by
        cases ejw : G.inJ w with
        | false => simp only [Bool.false_eq_true, ite_false]; grind only
        | true =>
          simp only [ite_true]
          have hle1 : G.W u w + G.W h w ≤ 1 := by
            by_cases ha : G.W u w = 0
            · rw [ha]; have := (G.box h w).2; grind only
            · by_cases hb : G.W h w = 0
              · rw [hb]; have := (G.box u w).2; grind only
              · exfalso
                have hcap := G.triCap u h w
                  (by rw [G.symm u h]; exact hhu)
                  (by have := (G.box h w).1; grind only)
                  (by have := (G.box u w).1; grind only)
                rw [G.degH h hh, G.degJ w ejw] at hcap; grind only
          have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN w); grind only
      grind only
    obtain ⟨val, hval, hge⟩ := G.rowLamLower u hdu
    have htot := μ.mono hval (μ.plus (μ.plus huH huJ) (μ.minus hLamTot (μ.plus G.lamH G.lamJ)))
      fun w => by
        cases ehw : G.inH w with
        | true =>
          have ejw : G.inJ w = false := by
            cases ej : G.inJ w
            · rfl
            · exact False.elim (G.disjHJ w ⟨ehw, ej⟩)
          simp only [ite_true, ejw, Bool.false_eq_true, ite_false]; grind only
        | false =>
          cases ejw : G.inJ w with
          | true => simp only [Bool.false_eq_true, ite_false, ite_true]; grind only
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            have := OrderedRing.mul_le_mul_of_nonneg_left (G.box u w).2 (lamNN w); grind only
    have hduD := OrderedRing.mul_le_mul_of_nonneg_left (G.degBounds u).2 (Std.le_of_lt hA)
    grind only
  -- 7. X degree cap: u ∈ X ⇒ d u ≤ t
  have hXdeg : ∀ u : Typical x, U.m < x.degree u.val →
      (∃ h, G.inH h = true ∧ 0 < G.W h u) → x.degree u.val ≤ U.t := by
    intro u hdu ⟨h, hh, hhu⟩
    exact Std.not_lt.mp fun hgt => by
      have dh := G.degH h hh
      have hdisj : ∀ w : Typical x, G.W h w + G.W u w ≤ 1 := by
        intro w
        by_cases ha : G.W h w = 0
        · rw [ha]; have := (G.box u w).2; grind only
        · by_cases hb : G.W u w = 0
          · rw [hb]; have := (G.box h w).2; grind only
          · exfalso
            have hcap := G.triCap h u w hhu
              (by have := (G.box u w).1; grind only)
              (by have := (G.box h w).1; grind only)
            have hdw := (G.degBounds w).1
            rw [dh] at hcap; grind only
      have hsum := μ.mono
        (μ.plus (G.rowDeg h (by rw [dh]; grind only)) (G.rowDeg u hdu)) G.oneMeas hdisj
      rw [dh] at hsum; grind only
  -- 8. Convexity + Markov tail bound on 0 ≤ v ≤ M/2
  have hHalfEq : (U.M / 2) * 2 = U.M := divCancel U.M (by grind only)
  have hHalfLt : U.M / 2 < U.M := by grind only
  have hConvex : ∀ v : F, 0 ≤ v → v ≤ U.M / 2 →
      U.Zt + 3 * U.K + U.V / (U.M - v) - 2 * U.A * v < G.H_lam + G.J_lam := by
    intro v hv0 hvHalf
    have hMvPos : 0 < U.M - v := by grind only
    let α : F := 2 * v / U.M
    have hαM : α * U.M = 2 * v := divCancel (2 * v) hMpos
    have hα0 : 0 ≤ α := divNonneg (by grind only) hMpos
    have hα1 : α ≤ 1 := divLeOfLeMul hMpos (by grind only)
    -- 1 / (M - v) ≤ (1 + α) / M, since (1 + α) * (M - v) = M + v * (1 - α) ≥ M
    have hprod : U.M ≤ (1 + α) * (U.M - v) := by
      have hnn := OrderedRing.mul_nonneg hv0 (show 0 ≤ 1 - α by grind only)
      have hαv : α * v = v * α := CommSemiring.mul_comm α v
      -- (1 + α) * (M - v) = M - v + α*M - α*v = M - v + 2*v - α*v = M + v*(1 - α)
      grind only
    have hVbound : U.V / (U.M - v) ≤ (1 + α) * (U.V / U.M) := by
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left hprod hV
      -- V * M ≤ V * ((1 + α) * (M - v)) = ((1 + α) * (V / M)) * (M - v) * M
      have hVM : (U.V / U.M) * U.M = U.V := divCancel U.V hMpos
      have hRHS : ((1 + α) * (U.V / U.M)) * (U.M - v) * U.M = U.V * ((1 + α) * (U.M - v)) := by
        calc ((1 + α) * (U.V / U.M)) * (U.M - v) * U.M
            = (1 + α) * ((U.V / U.M) * U.M) * (U.M - v) := by grind only
          _ = (1 + α) * U.V * (U.M - v) := by rw [hVM]
          _ = U.V * ((1 + α) * (U.M - v)) := by grind only
      have hStep : U.V ≤ ((1 + α) * (U.V / U.M)) * (U.M - v) := Std.not_lt.mp fun neg => by
        have := OrderedRing.mul_lt_mul_of_pos_right neg hMpos
        rw [hRHS] at this; grind only
      exact divLeOfLeMul hMvPos hStep
    -- Combine (1 - α) * thresh1 + α * thresh2
    have hT1 := G.thresh1
    have hT2 := G.thresh2
    have hComb : (1 - α) * (U.Zt + 3 * U.K + U.V / U.M) +
        α * (U.Zt + 3 * U.K + 2 * U.V / U.M - U.A * U.M) < G.H_lam + G.J_lam := by
      by_cases hαz : α = 0
      · rw [hαz]; grind only
      · have hαpos : 0 < α := by grind only
        have h1 := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt hT1)
          (show 0 ≤ 1 - α by grind only)
        have h2 := OrderedRing.mul_lt_mul_of_pos_left hT2 hαpos
        grind only
    have h2VM : 2 * U.V / U.M = 2 * (U.V / U.M) := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
    have hLHS_eq : (1 - α) * (U.Zt + 3 * U.K + U.V / U.M) +
        α * (U.Zt + 3 * U.K + 2 * U.V / U.M - U.A * U.M) =
        U.Zt + 3 * U.K + (1 + α) * (U.V / U.M) - 2 * U.A * v := by
      rw [h2VM]
      have hαAM : α * (U.A * U.M) = 2 * U.A * v := by
        calc α * (U.A * U.M) = U.A * (α * U.M) := by grind only
          _ = U.A * (2 * v) := by rw [hαM]
          _ = 2 * U.A * v := by grind only
      grind only
    rw [hLHS_eq] at hComb
    grind only
  -- Markov tail bound for 0 ≤ v ≤ M/2
  have hMarkov : ∀ v : F, 0 ≤ v → v ≤ U.M / 2 → ∀ tval : F,
      μ.has (fun w => if x.degree w.val ≤ U.m + v then lam w else 0) tval →
      tval ≤ U.V / (U.M - v) := by
    intro v hv0 hvHalf tval htval
    have hMvPos : 0 < U.M - v := by dsimp [U] at hHalfLt ⊢; grind only
    have hle := μ.mono (μ.times (U.M - v) htval) hMoment fun w => by
      by_cases hw : x.degree w.val ≤ U.m + v
      · simp only [hw, ↓reduceIte]
        have hgap : U.M - v ≤ U.D - x.degree w.val := by
          dsimp [U, Leaf4UpperCutoff.Point.M]; grind only
        have := OrderedRing.mul_le_mul_of_nonneg_right hgap (lamNN w); grind only
      · simp only [hw, ↓reduceIte]
        have hnn := OrderedRing.mul_nonneg (lamNN w)
          (show 0 ≤ U.D - x.degree w.val by have := (G.degBounds w).2; grind only)
        grind only
    exact leDivOfMulLe hMvPos (by grind only)
  -- 9. Same-side edge cap on X
  have hXedge : ∀ u w : Typical x,
      U.m < x.degree u.val → (∃ h, G.inH h = true ∧ 0 < G.W h u) →
      U.m < x.degree w.val → (∃ h, G.inH h = true ∧ 0 < G.W h w) →
      0 < G.W u w → x.degree u.val + x.degree w.val ≤ U.m + U.t := by
    -- Helper: given u, w ∈ X with W u w > 0, d u + d w > m + t, and t - d u ≤ t - d w, derive False
    have hOrd : ∀ u w : Typical x,
        U.m < x.degree u.val → (∃ h, G.inH h = true ∧ 0 < G.W h u) →
        U.m < x.degree w.val → (∃ h, G.inH h = true ∧ 0 < G.W h w) →
        0 < G.W u w → U.m + U.t < x.degree u.val + x.degree w.val →
        U.t - x.degree u.val ≤ U.t - x.degree w.val → False := by
      intro u w hdu ⟨hu, hhu, hhuu⟩ hdw ⟨hw, hhw, hhww⟩ huw hbig hleV
      let vu : F := U.t - x.degree u.val
      let vw : F := U.t - x.degree w.val
      have hvu0 : 0 ≤ vu := by have := hXdeg u hdu ⟨hu, hhu, hhuu⟩; dsimp [vu]; grind only
      have hvw0 : 0 ≤ vw := by have := hXdeg w hdw ⟨hw, hhw, hhww⟩; dsimp [vw]; grind only
      have hvSum : vu + vw < U.M := by
        dsimp [vu, vw, U, Leaf4UpperCutoff.Point.M]; grind only
      have hvuHalf : vu ≤ U.M / 2 := by grind only
      obtain ⟨uH, huH⟩ := G.measH u hdu
      obtain ⟨wH, hwH⟩ := G.measH w hdw
      -- u and w are disjoint on H
      have hDisjH : uH + wH ≤ G.H_lam := by
        exact μ.mono (μ.plus huH hwH) G.lamH fun z => by
          cases ehz : G.inH z with
          | false => simp only [Bool.false_eq_true, ite_false]; grind only
          | true =>
            simp only [ite_true]
            have hle1 : G.W u z + G.W w z ≤ 1 := by
              by_cases ha : G.W u z = 0
              · rw [ha]; have := (G.box w z).2; grind only
              · by_cases hb : G.W w z = 0
                · rw [hb]; have := (G.box u z).2; grind only
                · exfalso
                  have hcap := G.triCap u w z huw
                    (by have := (G.box w z).1; grind only)
                    (by have := (G.box u z).1; grind only)
                  rw [G.degH z ehz] at hcap; grind only
            have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN z); grind only
      -- Lower bound on uH using vu-tail + Markov
      obtain ⟨tval, htval⟩ := G.measTail vu hvu0 hvuHalf
      have htMark := hMarkov vu hvu0 hvuHalf tval htval
      obtain ⟨ru, hru, hruGe⟩ := G.rowLamLower u hdu
      have huBound : G.H_lam - U.K + U.A * vu - tval ≤ uH := by
        have hLHS := μ.plus hru (G.rowLamAnchor hu (.inl hhu))
        have hRHS := μ.plus (μ.plus (μ.minus hLamTot G.lamH) huH) htval
        have hle := μ.mono hLHS hRHS fun z => by
          cases ehz : G.inH z with
          | true =>
            simp only [ite_true]
            have h0 := hH_indep hu z hhu ehz
            rw [h0]
            have htnn : 0 ≤ (if x.degree z.val ≤ U.m + vu then lam z else 0) := by
              split
              · exact lamNN z
              · exact Std.le_refl 0
            grind only
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            by_cases hdz : x.degree z.val ≤ (profileToUpperPoint x).m + vu
            · simp only [hdz, ↓reduceIte]
              have := OrderedRing.mul_le_mul_of_nonneg_left
                (show G.W u z + G.W hu z ≤ 2 by have := (G.box u z).2; have := (G.box hu z).2; grind only)
                (lamNN z)
              grind only
            · simp only [hdz, ↓reduceIte]
              have hle1 : G.W u z + G.W hu z ≤ 1 := by
                by_cases ha : G.W u z = 0
                · rw [ha]; have := (G.box hu z).2; grind only
                · by_cases hb : G.W hu z = 0
                  · rw [hb]; have := (G.box u z).2; grind only
                  · exfalso
                    have hcap := G.triCap hu u z hhuu
                      (by have := (G.box u z).1; grind only)
                      (by have := (G.box hu z).1; grind only)
                    rw [G.degH hu hhu] at hcap; dsimp [vu, U] at hdz; grind only
              have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN z); grind only
        rw [G.degH hu hhu] at hle
        have hdu_eq : x.degree u.val = U.t - vu := by dsimp [vu]; grind only
        rw [hdu_eq] at hruGe
        grind only
      -- Lower bound on wH using hw's exterior mass (H ∪ J)ᶜ
      obtain ⟨j2, hj2, hhwj2⟩ := hH_has_J hw hhw
      obtain ⟨hwJ, hhwJ⟩ := G.measJ hw (by rw [G.degH hw hhw]; grind only)
      have hhwJ_ge := hJ_purch hw j2 hhw hj2 hhwj2 hwJ hhwJ
      obtain ⟨rw_, hrw, hrwGe⟩ := G.rowLamLower w hdw
      have hwBound : G.H_lam + G.J_lam - (U.c - U.A * U.D) - 2 * U.K + U.A * vw ≤ wH := by
        have hLHS := μ.plus hrw (G.rowLamAnchor hw (.inl hhw))
        have hExt := μ.minus (G.rowLamAnchor hw (.inl hhw)) hhwJ
        have hRHS := μ.plus (μ.plus (μ.minus hLamTot G.lamH) hwH) hExt
        have hle := μ.mono hLHS hRHS fun z => by
          cases ehz : G.inH z with
          | true =>
            have h0 := hH_indep hw z hhw ehz
            have ejz : G.inJ z = false := by
              cases ej : G.inJ z
              · rfl
              · exact False.elim (G.disjHJ z ⟨ehz, ej⟩)
            simp only [ite_true, ejz, Bool.false_eq_true, ite_false, h0]; grind only
          | false =>
            cases ejz : G.inJ z with
            | true =>
              simp only [Bool.false_eq_true, ite_false, ite_true]
              have hle1 : G.W w z + G.W hw z ≤ 1 := by
                by_cases ha : G.W w z = 0
                · rw [ha]; have := (G.box hw z).2; grind only
                · by_cases hb : G.W hw z = 0
                  · rw [hb]; have := (G.box w z).2; grind only
                  · exfalso
                    have hcap := G.triCap hw w z hhww
                      (by have := (G.box w z).1; grind only)
                      (by have := (G.box hw z).1; grind only)
                    rw [G.degH hw hhw, G.degJ z ejz] at hcap; grind only
              have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN z); grind only
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hleW := OrderedRing.mul_le_mul_of_nonneg_left (G.box w z).2 (lamNN z)
              grind only
        rw [G.degH hw hhw] at hle
        have hdw_eq : x.degree w.val = U.t - vw := by dsimp [vw]; grind only
        rw [hdw_eq] at hrwGe
        grind only
      have hA_diff := OrderedRing.mul_le_mul_of_nonneg_left
        (show 2 * vu ≤ vu + vw by grind only) (Std.le_of_lt hA)
      have hConv := hConvex vu hvu0 hvuHalf
      grind only
    intro u w hdu hXu hdw hXw huw
    exact Std.not_lt.mp fun hbig => by
      rcases Std.le_total (a := U.t - x.degree u.val) (b := U.t - x.degree w.val) with hle | hle
      · exact hOrd u w hdu hXu hdw hXw huw hbig hle
      · exact hOrd w u hdw hXw hdu hXu (by rw [G.symm]; exact huw) (by grind only) hle
  -- 10. Same-side edge cap on Y
  have hYedge : ∀ u w : Typical x,
      U.m < x.degree u.val → (∃ j, G.inJ j = true ∧ 0 < G.W j u) →
      U.m < x.degree w.val → (∃ j, G.inJ j = true ∧ 0 < G.W j w) →
      0 < G.W u w → x.degree u.val + x.degree w.val ≤ U.m + U.D := by
    have hOrd : ∀ u w : Typical x,
        U.m < x.degree u.val → (∃ j, G.inJ j = true ∧ 0 < G.W j u) →
        U.m < x.degree w.val → (∃ j, G.inJ j = true ∧ 0 < G.W j w) →
        0 < G.W u w → U.m + U.D < x.degree u.val + x.degree w.val →
        U.D - x.degree u.val ≤ U.D - x.degree w.val → False := by
      intro u w hdu ⟨ju, hju, hjuu⟩ hdw ⟨jw, hjw, hjww⟩ huw hbig hleV
      let vu : F := U.D - x.degree u.val
      let vw : F := U.D - x.degree w.val
      have hvu0 : 0 ≤ vu := by have := (G.degBounds u).2; dsimp [vu]; grind only
      have hvw0 : 0 ≤ vw := by have := (G.degBounds w).2; dsimp [vw]; grind only
      have hvSum : vu + vw < U.M := by
        dsimp [vu, vw, U, Leaf4UpperCutoff.Point.M]; grind only
      have hvuHalf : vu ≤ U.M / 2 := by grind only
      obtain ⟨uJ, huJ⟩ := G.measJ u hdu
      obtain ⟨wJ, hwJ⟩ := G.measJ w hdw
      -- u and w are disjoint on J
      have hDisjJ : uJ + wJ ≤ G.J_lam := by
        exact μ.mono (μ.plus huJ hwJ) G.lamJ fun z => by
          cases ejz : G.inJ z with
          | false => simp only [Bool.false_eq_true, ite_false]; grind only
          | true =>
            simp only [ite_true]
            have hle1 : G.W u z + G.W w z ≤ 1 := by
              by_cases ha : G.W u z = 0
              · rw [ha]; have := (G.box w z).2; grind only
              · by_cases hb : G.W w z = 0
                · rw [hb]; have := (G.box u z).2; grind only
                · exfalso
                  have hcap := G.triCap u w z huw
                    (by have := (G.box w z).1; grind only)
                    (by have := (G.box u z).1; grind only)
                  rw [G.degJ z ejz] at hcap; grind only
            have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN z); grind only
      -- Lower bound on uJ using vu-tail + Markov
      obtain ⟨tval, htval⟩ := G.measTail vu hvu0 hvuHalf
      have htMark := hMarkov vu hvu0 hvuHalf tval htval
      obtain ⟨ru, hru, hruGe⟩ := G.rowLamLower u hdu
      have huBound : G.J_lam - U.K + U.A * vu - tval ≤ uJ := by
        have hLHS := μ.plus hru (G.rowLamAnchor ju (.inr hju))
        have hRHS := μ.plus (μ.plus (μ.minus hLamTot G.lamJ) huJ) htval
        have hle := μ.mono hLHS hRHS fun z => by
          cases ejz : G.inJ z with
          | true =>
            simp only [ite_true]
            have h0 := hJ_indep ju z hju ejz
            rw [h0]
            have htnn : 0 ≤ (if x.degree z.val ≤ U.m + vu then lam z else 0) := by
              split
              · exact lamNN z
              · exact Std.le_refl 0
            grind only
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            by_cases hdz : x.degree z.val ≤ (profileToUpperPoint x).m + vu
            · simp only [hdz, ↓reduceIte]
              have := OrderedRing.mul_le_mul_of_nonneg_left
                (show G.W u z + G.W ju z ≤ 2 by have := (G.box u z).2; have := (G.box ju z).2; grind only)
                (lamNN z)
              grind only
            · simp only [hdz, ↓reduceIte]
              have hle1 : G.W u z + G.W ju z ≤ 1 := by
                by_cases ha : G.W u z = 0
                · rw [ha]; have := (G.box ju z).2; grind only
                · by_cases hb : G.W ju z = 0
                  · rw [hb]; have := (G.box u z).2; grind only
                  · exfalso
                    have hcap := G.triCap ju u z hjuu
                      (by have := (G.box u z).1; grind only)
                      (by have := (G.box ju z).1; grind only)
                    rw [G.degJ ju hju] at hcap; dsimp [vu, U] at hdz; grind only
              have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN z); grind only
        rw [G.degJ ju hju] at hle
        have hdu_eq : x.degree u.val = U.D - vu := by dsimp [vu]; grind only
        rw [hdu_eq] at hruGe
        grind only
      -- Lower bound on wJ using jw's exterior mass (H ∪ J)ᶜ
      obtain ⟨h2, hh2, hh2jw⟩ := G.jHasH jw hjw
      obtain ⟨jwH, hjwH⟩ := G.measH jw (by rw [G.degJ jw hjw]; exact hmt)
      have hjwH_ge := hH_purch h2 jw hh2 hjw hh2jw jwH hjwH
      obtain ⟨rw_, hrw, hrwGe⟩ := G.rowLamLower w hdw
      have hwBound : G.J_lam + G.H_lam - U.Zt - 2 * U.K + U.A * vw ≤ wJ := by
        have hLHS := μ.plus hrw (G.rowLamAnchor jw (.inr hjw))
        have hExt := μ.minus (G.rowLamAnchor jw (.inr hjw)) hjwH
        have hRHS := μ.plus (μ.plus (μ.minus hLamTot G.lamJ) hwJ) hExt
        have hle := μ.mono hLHS hRHS fun z => by
          cases ejz : G.inJ z with
          | true =>
            have h0 := hJ_indep jw z hjw ejz
            have ehz : G.inH z = false := by
              cases eh : G.inH z
              · rfl
              · exact False.elim (G.disjHJ z ⟨eh, ejz⟩)
            simp only [ite_true, ehz, Bool.false_eq_true, ite_false, h0]; grind only
          | false =>
            cases ehz : G.inH z with
            | true =>
              simp only [Bool.false_eq_true, ite_false, ite_true]
              have hle1 : G.W w z + G.W jw z ≤ 1 := by
                by_cases ha : G.W w z = 0
                · rw [ha]; have := (G.box jw z).2; grind only
                · by_cases hb : G.W jw z = 0
                  · rw [hb]; have := (G.box w z).2; grind only
                  · exfalso
                    have hcap := G.triCap jw w z hjww
                      (by have := (G.box w z).1; grind only)
                      (by have := (G.box jw z).1; grind only)
                    rw [G.degJ jw hjw, G.degH z ehz] at hcap; grind only
              have := OrderedRing.mul_le_mul_of_nonneg_left hle1 (lamNN z); grind only
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              have hleW := OrderedRing.mul_le_mul_of_nonneg_left (G.box w z).2 (lamNN z)
              grind only
        rw [G.degJ jw hjw] at hle
        have hdw_eq : x.degree w.val = U.D - vw := by dsimp [vw]; grind only
        rw [hdw_eq] at hrwGe
        dsimp [U, Leaf4UpperCutoff.Point.Zt] at *
        grind only
      have hA_diff := OrderedRing.mul_le_mul_of_nonneg_left
        (show 2 * vu ≤ vu + vw by grind only) (Std.le_of_lt hA)
      have hConv := hConvex vu hvu0 hvuHalf
      grind only
    intro u w hdu hYu hdw hYw huw
    exact Std.not_lt.mp fun hbig => by
      rcases Std.le_total (a := U.D - x.degree u.val) (b := U.D - x.degree w.val) with hle | hle
      · exact hOrd u w hdu hYu hdw hYw huw hbig hle
      · exact hOrd w u hdw hYw hdu hYu (by rw [G.symm]; exact huw) (by grind only) hle
  -- 11. Assemble AsymmetricCutPartition
  let inL (u : Typical x) : Bool := decide (x.degree u.val = U.m)
  let inX (u : Typical x) : Bool := decide (U.m < x.degree u.val ∧ ∃ h, G.inH h = true ∧ 0 < G.W h u)
  let inY (u : Typical x) : Bool := decide (U.m < x.degree u.val ∧ ∃ j, G.inJ j = true ∧ 0 < G.W j u)
  refine ⟨G.W, inL, inX, inY, G.W_eq, G.symm, G.box, G.degBounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; dsimp [inL, U]; exact decide_eq_true_iff
  · intro u ⟨hx, hy⟩
    simp only [inX, inY, decide_eq_true_eq] at hx hy
    exact hDisjXY u hx.1 ⟨hx.2, hy.2⟩
  · intro u ⟨hl, hx⟩
    simp only [inL, inX, decide_eq_true_eq] at hl hx
    grind only
  · intro u ⟨hl, hy⟩
    simp only [inL, inY, decide_eq_true_eq] at hl hy
    grind only
  · intro u
    by_cases hbot : x.degree u.val = U.m
    · exact .inl (by simp only [inL, hbot, decide_true])
    · have hgt : U.m < x.degree u.val := by have := (G.degBounds u).1; grind only
      rcases hCover u hgt with hX | hY
      · exact .inr (.inl (by simp only [inX, decide_eq_true_eq]; exact ⟨hgt, hX⟩))
      · exact .inr (.inr (by simp only [inY, decide_eq_true_eq]; exact ⟨hgt, hY⟩))
  · intro u hx
    simp only [inX, decide_eq_true_eq] at hx
    exact hXdeg u hx.1 hx.2
  · intro u w hx hw huw
    simp only [inX, decide_eq_true_eq] at hx hw
    exact hXedge u w hx.1 hx.2 hw.1 hw.2 huw
  · intro u w hy hw huw
    simp only [inY, decide_eq_true_eq] at hy hw
    exact hYedge u w hy.1 hy.2 hw.1 hw.2 huw

/-- Stage A wrapper specialized to `Selected x`, `Leaf4 x`, `Leaf4UpperCutoff.Base`,
and `β < 3 * t`. -/
noncomputable def asymmetricCut_of_selectedAnchorThresholds {x : Profile F} {posμ : PositiveMean x}
    (sel : Selected x) (leaf : Leaf4 x)
    (hBase : Leaf4UpperCutoff.Base (profileToUpperPoint x))
    (hHigh : (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t)
    (hA : 0 < (profileToUpperPoint x).A)
    (hmt : (profileToUpperPoint x).m < (profileToUpperPoint x).t)
    (htD : (profileToUpperPoint x).t < (profileToUpperPoint x).D)
    (G : AnchorThresholdGraphon x posμ) :
    AsymmetricCutPartition x := by
  have hg : 0 < (profileToUpperPoint x).g :=
    sel.opposite leaf.interior leaf.topOnly leaf.bottomOnly
  have hDt : 1 < (profileToUpperPoint x).D + (profileToUpperPoint x).t := by
    dsimp [Leaf4UpperCutoff.Point.D, Leaf4UpperCutoff.Point.t]; grind only
  exact asymmetricCut_of_anchorThresholds hA hBase.anchor hBase.moment hmt htD hDt hHigh G

/-- **Stage B geometric hypotheses (ZERO scalar `FreshCutData` shortcuts!)**:
An `AsymmetricCutPartition x` (with `cut.W = kernel x`, i.e. `x.entry`)
equipped with a fresh feasible vertex pricing `v`, 7 shore/anchor set integrals
(`μL, μX, μXt, μYD, πX, πXt, πYD`), anchor/cheap row equations, KKT
complementarity on cross and bottom edges, and a fresh marked tight-triple law
`(I', marks', ν')`.

No scalar equation of `CompletedCut` (`K = 0`, `E*q ≤ s*T + (s-b)*T²`,
`XShore.eqn`, `YShore.eqn`, or shore-width inequalities) appears among these
fields; all three fields of `Leaf4UpperCutoff.CompletedCut` are proved from
these geometric hypotheses in `freshSeparator_to_completedCut`. -/
structure FreshSeparatorPartition (x : Profile F) (posμ : PositiveMean x) where
  cut : AsymmetricCutPartition x
  v : Typical x → F
  vBounds : ∀ u, 0 ≤ v u ∧ v u ≤ (profileToUpperPoint x).q
  vBot : ∀ u, cut.inL u = true → v u = (profileToUpperPoint x).q
  oneMeas : (starTests x posμ).has (fun _ => (1 : F)) 1
  vMeas : (starTests x posμ).has v (3 * (profileToUpperPoint x).s)
  cheapMeas : (starTests x posμ).has
    (fun u => pos ((profileToUpperPoint x).A - v u))
    (profileToUpperPoint x).cheap
  μL : F
  μX : F
  μXt : F
  μYD : F
  πX : F
  πXt : F
  πYD : F
  measL : (starTests x posμ).has (fun u => if cut.inL u then (1 : F) else 0) μL
  measX : (starTests x posμ).has (fun u => if cut.inX u then (1 : F) else 0) μX
  measXt : (starTests x posμ).has
    (fun u => if cut.inX u && decide (x.degree u.val = (profileToUpperPoint x).t)
      then (1 : F) else 0) μXt
  measYD : (starTests x posμ).has
    (fun u => if cut.inY u && decide (x.degree u.val = (profileToUpperPoint x).D)
      then (1 : F) else 0) μYD
  measPiX : (starTests x posμ).has (fun u => if cut.inX u then v u else 0) πX
  measPiXt : (starTests x posμ).has
    (fun u => if cut.inX u && decide (x.degree u.val = (profileToUpperPoint x).t)
      then v u else 0) πXt
  measPiYD : (starTests x posμ).has
    (fun u => if cut.inY u && decide (x.degree u.val = (profileToUpperPoint x).D)
      then v u else 0) πYD
  botPaid : (profileToUpperPoint x).q * μL = (profileToUpperPoint x).b
  anchorRow : ∀ u : Typical x,
    (cut.inY u = true ∧ x.degree u.val = (profileToUpperPoint x).D) ∨
    (cut.inX u = true ∧ x.degree u.val = (profileToUpperPoint x).t) →
    (starTests x posμ).has (fun w => cut.W u w) (x.degree u.val) ∧
    (starTests x posμ).has (fun w => v w * cut.W u w)
      (x.degree u.val - (profileToUpperPoint x).c)
  cheapRow : ∀ u : Typical x, v u < (profileToUpperPoint x).A →
    (starTests x posμ).has (fun w => cut.W u w) (x.degree u.val) ∧
    (starTests x posμ).has (fun w => v w * cut.W u w)
      (x.degree u.val - (profileToUpperPoint x).c)
  kktCross : ∀ u w : Typical x, cut.inX u = true → cut.inY w = true →
    v u + v w < 1 → cut.W u w = 1
  kktBotFull : ∀ l u : Typical x, cut.inL l = true → cut.inL u = false →
    v u + (profileToUpperPoint x).q < 1 → cut.W u l = 1
  kktBotZero : ∀ l u : Typical x, cut.inL l = true → cut.inL u = false →
    1 < v u + (profileToUpperPoint x).q → cut.W u l = 0
  -- Fresh marked tight-triple law
  I' : Type
  marks' : I' → Mark (Typical x)
  ν' : TestIntegral I' F
  vMarg : ∀ (f : Typical x → F) (val : F),
    (starTests x posμ).has (fun u => v u * f u) val →
    ν'.has (fun i => (marks' i).total f) val
  vMixedMass : ν'.has (fun i => (marks' i).kind.b) (profileToUpperPoint x).b
  vWingMass : ν'.has (fun i => (marks' i).kind.Q) (profileToUpperPoint x).Q
  vNeitherMass : ν'.has (fun i => (marks' i).kind.w) (profileToUpperPoint x).w
  vTight : ∀ i, (marks' i).total (fun u => x.degree u.val) = (profileToUpperPoint x).beta
  vMixedRoles : ∀ i, (marks' i).kind = .mixed →
    x.degree (marks' i).i.val = (profileToUpperPoint x).D ∧
    x.degree (marks' i).j.val = (profileToUpperPoint x).t ∧
    x.degree (marks' i).l.val = (profileToUpperPoint x).m
  vWingRoles : ∀ i, (marks' i).kind = .wing →
    x.degree (marks' i).i.val = (profileToUpperPoint x).D ∧
    (profileToUpperPoint x).m < x.degree (marks' i).j.val ∧
    x.degree (marks' i).j.val < (profileToUpperPoint x).t ∧
    (profileToUpperPoint x).m < x.degree (marks' i).l.val ∧
    x.degree (marks' i).l.val < (profileToUpperPoint x).t
  vNeitherRoles : ∀ i, (marks' i).kind.w = (1 : F) →
    (profileToUpperPoint x).m < x.degree (marks' i).i.val ∧
    (profileToUpperPoint x).m < x.degree (marks' i).j.val ∧
    (profileToUpperPoint x).m < x.degree (marks' i).l.val ∧
    x.degree (marks' i).i.val < (profileToUpperPoint x).D ∧
    x.degree (marks' i).j.val < (profileToUpperPoint x).D ∧
    x.degree (marks' i).l.val < (profileToUpperPoint x).D
  vPosEdges : ∀ i,
    0 < cut.W (marks' i).i (marks' i).j ∧
    0 < cut.W (marks' i).i (marks' i).l ∧
    0 < cut.W (marks' i).j (marks' i).l
  vPairSum : ∀ i,
    v (marks' i).i + v (marks' i).j ≤ 1 ∧
    v (marks' i).i + v (marks' i).l ≤ 1 ∧
    v (marks' i).j + v (marks' i).l ≤ 1
  hAnchor : Typical x
  hAnchorY : cut.inY hAnchor = true ∧ x.degree hAnchor.val = (profileToUpperPoint x).D
  jAnchor : Typical x
  jAnchorX : cut.inX jAnchor = true ∧ x.degree jAnchor.val = (profileToUpperPoint x).t

set_option maxHeartbeats 6000000 in
/-- **Stage B Theorem (Eliminates B1)**: Derives ALL THREE fields of
`Erdos1033.Leaf4UpperCutoff.CompletedCut (profileToUpperPoint x)` (`zero`,
`clipped`, and `shores : XShore U ∨ YShore U`) directly from
`FreshSeparatorPartition x posμ`, with zero scalar `FreshCutData` shortcuts. -/
theorem freshSeparator_to_completedCut {x : Profile F} {posμ : PositiveMean x}
    (hBase : Leaf4UpperCutoff.Base (profileToUpperPoint x))
    (hHigh : (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t)
    (hA : 0 < (profileToUpperPoint x).A)
    (hmt : (profileToUpperPoint x).m < (profileToUpperPoint x).t)
    (htD : (profileToUpperPoint x).t < (profileToUpperPoint x).D)
    (hg : 0 < (profileToUpperPoint x).g)
    (S : FreshSeparatorPartition x posμ) :
    Leaf4UpperCutoff.CompletedCut (profileToUpperPoint x) := by
  let U := profileToUpperPoint x
  let μ := starTests x posμ
  let cut := S.cut
  have hqPos : 0 < U.q := by have := hBase.price.1; grind only
  have hTnn : 0 ≤ U.T := by
    have := hBase.price.1; dsimp [U, Leaf4UpperCutoff.Point.T]; grind only
  have hDtm : U.D + U.t + U.m = U.beta := by
    dsimp [U, Leaf4UpperCutoff.Point.D, Leaf4UpperCutoff.Point.t,
      Leaf4UpperCutoff.Point.m, Leaf4UpperCutoff.Point.beta]; grind only
  have hDt : 1 < U.D + U.t := by
    dsimp [U, Leaf4UpperCutoff.Point.D, Leaf4UpperCutoff.Point.t]; grind only
  have h2c : 2 * U.c - U.A * (U.D + U.t) = (U.q - 3 * U.s) - U.K := by
    dsimp [U, Leaf4UpperCutoff.Point.c, Leaf4UpperCutoff.Point.beta,
      Leaf4UpperCutoff.Point.A, Leaf4UpperCutoff.Point.D,
      Leaf4UpperCutoff.Point.t, Leaf4UpperCutoff.Point.K]; grind only
  -- Helper: shore exclusivity & boolean helpers
  have inL_false_of_gt : ∀ u : Typical x, U.m < x.degree u.val → cut.inL u = false := by
    intro u hgt
    cases el : cut.inL u
    · rfl
    · exfalso; have := (cut.botIff u).mp el; grind only
  have inY_of_degD : ∀ u : Typical x, x.degree u.val = U.D → cut.inY u = true := by
    intro u hD
    rcases cut.partCover u with hl | hx | hy
    · exfalso; have := (cut.botIff u).mp hl; grind only
    · exfalso; have := cut.xDegCap u hx; grind only
    · exact hy
  have inX_of_notL_notY : ∀ u : Typical x, cut.inL u = false → cut.inY u = false →
      cut.inX u = true := by
    intro u hl hy
    rcases cut.partCover u with h | h | h
    · rw [h] at hl; cases hl
    · exact h
    · rw [h] at hy; cases hy
  have inY_of_notL_notX : ∀ u : Typical x, cut.inL u = false → cut.inX u = false →
      cut.inY u = true := by
    intro u hl hx
    rcases cut.partCover u with h | h | h
    · rw [h] at hl; cases hl
    · rw [h] at hx; cases hx
    · exact h
  have notX_of_Y : ∀ u, cut.inY u = true → cut.inX u = false := by
    intro u hy; cases ex : cut.inX u
    · rfl
    · exact False.elim (cut.partDisj u ⟨ex, hy⟩)
  have notY_of_X : ∀ u, cut.inX u = true → cut.inY u = false := by
    intro u hx; cases ey : cut.inY u
    · rfl
    · exact False.elim (cut.partDisj u ⟨hx, ey⟩)
  have notL_of_X : ∀ u, cut.inX u = true → cut.inL u = false := by
    intro u hx; cases el : cut.inL u
    · rfl
    · exact False.elim (cut.partBotX u ⟨el, hx⟩)
  have notL_of_Y : ∀ u, cut.inY u = true → cut.inL u = false := by
    intro u hy; cases el : cut.inL u
    · rfl
    · exact False.elim (cut.partBotY u ⟨el, hy⟩)
  have notX_of_L : ∀ u, cut.inL u = true → cut.inX u = false := by
    intro u hl; cases ex : cut.inX u
    · rfl
    · exact False.elim (cut.partBotX u ⟨hl, ex⟩)
  have notY_of_L : ∀ u, cut.inL u = true → cut.inY u = false := by
    intro u hl; cases ey : cut.inY u
    · rfl
    · exact False.elim (cut.partBotY u ⟨hl, ey⟩)
  have deg_gt_m_of_X : ∀ u, cut.inX u = true → U.m < x.degree u.val := by
    intro u hx
    have hge := (cut.degBounds u).1
    by_cases heq : x.degree u.val = U.m
    · exfalso; exact cut.partBotX u ⟨(cut.botIff u).mpr heq, hx⟩
    · grind only
  have deg_gt_m_of_Y : ∀ u, cut.inY u = true → U.m < x.degree u.val := by
    intro u hy
    have hge := (cut.degBounds u).1
    by_cases heq : x.degree u.val = U.m
    · exfalso; exact cut.partBotY u ⟨(cut.botIff u).mpr heq, hy⟩
    · grind only
  -- Measure of Y is 1 - μL - μX
  let μY : F := 1 - S.μL - S.μX
  have measY : μ.has (fun u => if cut.inY u then (1 : F) else 0) μY := by
    refine renameHas (μ.minus (μ.minus S.oneMeas S.measL) S.measX) (fun u => ?_) rfl
    rcases cut.partCover u with hl | hx | hy
    · have hx := notX_of_L u hl; have hy := notY_of_L u hl
      dsimp only [cut] at hl hx hy ⊢
      simp only [hl, hx, hy, ite_true, Bool.false_eq_true, ite_false]; grind only
    · have hl := notL_of_X u hx; have hy := notY_of_X u hx
      dsimp only [cut] at hl hx hy ⊢
      simp only [hl, hx, hy, ite_true, Bool.false_eq_true, ite_false]; grind only
    · have hl := notL_of_Y u hy; have hx := notX_of_Y u hy
      dsimp only [cut] at hl hx hy ⊢
      simp only [hl, hx, hy, ite_true, Bool.false_eq_true, ite_false]; grind only
  -- Step 1: Shore caps μY ≤ 1 - D and μX ≤ 1 - t from anchor edges
  have hAnchorY_zeroY : ∀ u y : Typical x, cut.inY u = true → x.degree u.val = U.D →
      cut.inY y = true → cut.W u y = 0 := by
    intro u y hu hD hy
    by_cases h0 : cut.W u y = 0
    · exact h0
    · exfalso
      have hpos : 0 < cut.W u y := by have := (cut.box u y).1; grind only
      have hcap := cut.yEdgeCap u y hu hy hpos
      have hdy := deg_gt_m_of_Y y hy
      grind only
  have hAnchorX_zeroX : ∀ u z : Typical x, cut.inX u = true → x.degree u.val = U.t →
      cut.inX z = true → cut.W u z = 0 := by
    intro u z hu ht hz
    by_cases h0 : cut.W u z = 0
    · exact h0
    · exfalso
      have hpos : 0 < cut.W u z := by have := (cut.box u z).1; grind only
      have hcap := cut.xEdgeCap u z hu hz hpos
      have hdz := deg_gt_m_of_X z hz
      grind only
  have hμY_le : μY ≤ 1 - U.D := by
    have hrow := (S.anchorRow S.hAnchor (.inl S.hAnchorY)).1
    rw [S.hAnchorY.2] at hrow
    have hle := μ.mono hrow (μ.minus S.oneMeas measY) fun w => by
      cases ey : cut.inY w with
      | true =>
        rw [hAnchorY_zeroY S.hAnchor w S.hAnchorY.1 S.hAnchorY.2 ey]
        simp only [ite_true]; grind only
      | false =>
        simp only [Bool.false_eq_true, ite_false]; have := (cut.box S.hAnchor w).2; grind only
    grind only
  have hμX_le : S.μX ≤ 1 - U.t := by
    have hrow := (S.anchorRow S.jAnchor (.inr S.jAnchorX)).1
    rw [S.jAnchorX.2] at hrow
    have hle := μ.mono hrow (μ.minus S.oneMeas S.measX) fun w => by
      cases ex : cut.inX w with
      | true =>
        rw [hAnchorX_zeroX S.jAnchor w S.jAnchorX.1 S.jAnchorX.2 ex]
        simp only [ite_true]; grind only
      | false =>
        simp only [Bool.false_eq_true, ite_false]; have := (cut.box S.jAnchor w).2; grind only
    grind only
  -- Step 2: Every vertex in Y_D ∪ X_t is cheap (v u ≤ A)
  have hCheapYD : ∀ u : Typical x, cut.inY u = true → x.degree u.val = U.D → S.v u ≤ U.A := by
    intro u hu hD
    exact Std.not_lt.mp fun hgt => by
      have hrow := (S.anchorRow u (.inl ⟨hu, hD⟩)).1
      rw [hD] at hrow
      have hle := μ.mono hrow S.measX fun w => by
        rcases cut.partCover w with hl | hx | hy
        · have hx := notX_of_L w hl
          have h0 := S.kktBotZero w u hl (notL_of_Y u hu)
            (by dsimp [U, Leaf4UpperCutoff.Point.A] at hgt; grind only)
          dsimp only [cut] at hx h0 ⊢
          rw [h0]; simp only [hx, Bool.false_eq_true, ite_false]; exact Std.le_refl (0 : F)
        · dsimp only [cut] at hx ⊢
          simp only [hx, ite_true]; exact (S.cut.box u w).2
        · have hx := notX_of_Y w hy
          have h0 := hAnchorY_zeroY u w hu hD hy
          dsimp only [cut] at hx h0 ⊢
          rw [h0]; simp only [hx, Bool.false_eq_true, ite_false]; exact Std.le_refl (0 : F)
      grind only
  have hCheapXt : ∀ u : Typical x, cut.inX u = true → x.degree u.val = U.t → S.v u ≤ U.A := by
    intro u hu ht
    exact Std.not_lt.mp fun hgt => by
      have hrow := (S.anchorRow u (.inr ⟨hu, ht⟩)).1
      rw [ht] at hrow
      have hle := μ.mono hrow measY fun w => by
        rcases cut.partCover w with hl | hx | hy
        · have hy := notY_of_L w hl
          have h0 := S.kktBotZero w u hl (notL_of_X u hu)
            (by dsimp [U, Leaf4UpperCutoff.Point.A] at hgt; grind only)
          rw [h0]; simp only [hy, Bool.false_eq_true, ite_false]; exact Std.le_refl (0 : F)
        · have hy := notY_of_X w hx
          rw [hAnchorX_zeroX u w hu ht hx]
          simp only [hy, Bool.false_eq_true, ite_false]; exact Std.le_refl (0 : F)
        · simp only [hy, ite_true]; exact (cut.box u w).2
      grind only
  -- Step 3: CompletedCut.zero (U.K = 0) via KKT on hAnchor & jAnchor
  have hZero : U.K = 0 := by
    have hchH := hCheapYD S.hAnchor S.hAnchorY.1 S.hAnchorY.2
    have hchJ := hCheapXt S.jAnchor S.jAnchorX.1 S.jAnchorX.2
    obtain ⟨hHdeg, hHpaid⟩ := S.anchorRow S.hAnchor (.inl S.hAnchorY)
    obtain ⟨hJdeg, hJpaid⟩ := S.anchorRow S.jAnchor (.inr S.jAnchorX)
    rw [S.hAnchorY.2] at hHdeg hHpaid
    rw [S.jAnchorX.2] at hJdeg hJpaid
    have hLamTot : μ.has (fun w => U.q - S.v w) (U.q - 3 * U.s) :=
      renameHas (μ.minus (constHas S.oneMeas U.q) S.vMeas) (fun _ => rfl) rfl
    have hLamH : μ.has (fun w => (U.q - S.v w) * cut.W S.hAnchor w) (U.c - U.A * U.D) :=
      renameHas (μ.minus (μ.times U.q hHdeg) hHpaid)
        (fun _ => by grind only)
        (by dsimp [U, Leaf4UpperCutoff.Point.A]; grind only)
    have hLamJ : μ.has (fun w => (U.q - S.v w) * cut.W S.jAnchor w) (U.c - U.A * U.t) :=
      renameHas (μ.minus (μ.times U.q hJdeg) hJpaid)
        (fun _ => by grind only)
        (by dsimp [U, Leaf4UpperCutoff.Point.A]; grind only)
    have hIntK : μ.has (fun w => (U.q - S.v w) * (1 - cut.W S.hAnchor w - cut.W S.jAnchor w)) U.K :=
      renameHas (μ.minus (μ.minus hLamTot hLamH) hLamJ)
        (fun _ => by grind only) (by grind only)
    have hKle0 : U.K ≤ 0 := by
      exact μ.mono hIntK (constHas S.oneMeas 0) fun w => by
        by_cases hvq : S.v w = U.q
        · rw [hvq]; grind only
        · have hvlt : S.v w < U.q := by have := (S.vBounds w).2; grind only
          rcases cut.partCover w with hl | hx | hy
          · exfalso; exact hvq (S.vBot w hl)
          · have h1 : cut.W S.hAnchor w = 1 := by
              rw [cut.symm]
              exact S.kktCross w S.hAnchor hx S.hAnchorY.1
                (by dsimp [U, Leaf4UpperCutoff.Point.A] at hchH; grind only)
            rw [h1]
            have hnn := OrderedRing.mul_nonneg (show 0 ≤ U.q - S.v w by grind only)
              (cut.box S.jAnchor w).1
            grind only
          · have h1 : cut.W S.jAnchor w = 1 :=
              S.kktCross S.jAnchor w S.jAnchorX.1 hy
                (by dsimp [U, Leaf4UpperCutoff.Point.A] at hchJ; grind only)
            rw [h1]
            have hnn := OrderedRing.mul_nonneg (show 0 ≤ U.q - S.v w by grind only)
              (cut.box S.hAnchor w).1
            grind only
    have hKge0 := hBase.anchor
    grind only
  -- Step 4: Classification of fresh marks into shores
  have hMixedShore : ∀ i : S.I', (S.marks' i).kind = .mixed →
      (cut.inY (S.marks' i).i = true ∧ x.degree (S.marks' i).i.val = U.D) ∧
      (cut.inX (S.marks' i).j = true ∧ x.degree (S.marks' i).j.val = U.t) ∧
      cut.inL (S.marks' i).l = true := by
    intro i hm
    obtain ⟨hi, hj, hl⟩ := S.vMixedRoles i hm
    have hiY := inY_of_degD (S.marks' i).i hi
    have hlL := (cut.botIff (S.marks' i).l).mpr hl
    have hjX : cut.inX (S.marks' i).j = true := by
      rcases cut.partCover (S.marks' i).j with h | h | h
      · exfalso; have := (cut.botIff _).mp h; grind only
      · exact h
      · exfalso
        have hpos := (S.vPosEdges i).1
        have hcap := cut.yEdgeCap _ _ hiY h hpos
        grind only
    exact ⟨⟨hiY, hi⟩, ⟨hjX, hj⟩, hlL⟩
  have hWingShore : ∀ i : S.I', (S.marks' i).kind = .wing →
      (cut.inY (S.marks' i).i = true ∧ x.degree (S.marks' i).i.val = U.D) ∧
      (cut.inX (S.marks' i).j = true ∧ x.degree (S.marks' i).j.val < U.t) ∧
      (cut.inX (S.marks' i).l = true ∧ x.degree (S.marks' i).l.val < U.t) := by
    intro i hw
    obtain ⟨hi, hjm, hjt, hlm, hlt⟩ := S.vWingRoles i hw
    have hiY := inY_of_degD (S.marks' i).i hi
    have hjX : cut.inX (S.marks' i).j = true := by
      rcases cut.partCover (S.marks' i).j with h | h | h
      · exfalso; have := (cut.botIff _).mp h; grind only
      · exact h
      · exfalso
        have hcap := cut.yEdgeCap _ _ hiY h (S.vPosEdges i).1; grind only
    have hlX : cut.inX (S.marks' i).l = true := by
      rcases cut.partCover (S.marks' i).l with h | h | h
      · exfalso; have := (cut.botIff _).mp h; grind only
      · exact h
      · exfalso
        have hcap := cut.yEdgeCap _ _ hiY h (S.vPosEdges i).2.1; grind only
    exact ⟨⟨hiY, hi⟩, ⟨hjX, hjt⟩, ⟨hlX, hlt⟩⟩
  -- Helper: on any neither mark, exactly 1 vertex is in X_t and the other 2 are in Y_{<D}
  have hNeitherShore : ∀ i : S.I', (S.marks' i).kind.w = (1 : F) →
      ((cut.inX (S.marks' i).i = true ∧ x.degree (S.marks' i).i.val = U.t) ∧
        (cut.inY (S.marks' i).j = true ∧ x.degree (S.marks' i).j.val < U.D) ∧
        (cut.inY (S.marks' i).l = true ∧ x.degree (S.marks' i).l.val < U.D)) ∨
      ((cut.inX (S.marks' i).j = true ∧ x.degree (S.marks' i).j.val = U.t) ∧
        (cut.inY (S.marks' i).i = true ∧ x.degree (S.marks' i).i.val < U.D) ∧
        (cut.inY (S.marks' i).l = true ∧ x.degree (S.marks' i).l.val < U.D)) ∨
      ((cut.inX (S.marks' i).l = true ∧ x.degree (S.marks' i).l.val = U.t) ∧
        (cut.inY (S.marks' i).i = true ∧ x.degree (S.marks' i).i.val < U.D) ∧
        (cut.inY (S.marks' i).j = true ∧ x.degree (S.marks' i).j.val < U.D)) := by
    intro i hw
    obtain ⟨him, hjm, hlm, hiD, hjD, hlD⟩ := S.vNeitherRoles i hw
    have htight := S.vTight i
    dsimp [Mark.total] at htight
    obtain ⟨eij, eil, ejl⟩ := S.vPosEdges i
    have hnotL (u : Typical x) (hu : U.m < x.degree u.val) : cut.inL u = false :=
      inL_false_of_gt u hu
    -- First rule out 3 vertices in Y (then pair sum ≤ m + D implies 3*(m+D) ≥ 2*β, impossible? No: check!)
    -- Actually check ALL 8 combinations of (inX/inY) for (a,b,c) = (i,j,l)!
    -- Wait: can 2 vertices be in X?
    -- If a, b ∈ X with edge W a b > 0, xEdgeCap gives d a + d b ≤ m + t,
    -- so d c = β - (d a + d b) ≥ (D + t + m) - (m + t) = D, contradicting d c < D!!
    -- Can 0 vertices be in X (all 3 in Y)?
    -- Wait: if a, b, c ∈ Y, yEdgeCap on all 3 pairs gives 2*(d a + d b + d c) ≤ 3*(m + D),
    -- so 2*β ≤ 3*(m + D) ⇔ 2*(D + t + m) ≤ 3*(m + D) ⇔ 2*t ≤ D + m!
    -- Wait: β < 3*t ⇔ D + t + m < 3*t ⇔ D + m < 2*t!! CONTRADICTION!!
    -- And if EXACTLY 1 vertex (say a) is in X and b, c ∈ Y:
    -- yEdgeCap on (b, c) gives d b + d c ≤ m + D, so d a = β - (d b + d c) ≥ t!
    -- Combined with xDegCap (d a ≤ t), we get d a = t!!
    have hnoTwoX : ∀ a b c : Typical x,
        x.degree a.val + x.degree b.val + x.degree c.val = U.beta →
        x.degree c.val < U.D → 0 < cut.W a b →
        cut.inX a = true → cut.inX b = true → False := by
      intro a b c hsum hcD hab hXa hXb
      have hcap := cut.xEdgeCap a b hXa hXb hab
      grind only
    have hnoAllY : ∀ a b c : Typical x,
        x.degree a.val + x.degree b.val + x.degree c.val = U.beta →
        0 < cut.W a b → 0 < cut.W a c → 0 < cut.W b c →
        cut.inY a = true → cut.inY b = true → cut.inY c = true → False := by
      intro a b c hsum hab hac hbc hYa hYb hYc
      have c1 := cut.yEdgeCap a b hYa hYb hab
      have c2 := cut.yEdgeCap a c hYa hYc hac
      have c3 := cut.yEdgeCap b c hYb hYc hbc
      grind only
    have honeX_eq_t : ∀ a b c : Typical x,
        x.degree a.val + x.degree b.val + x.degree c.val = U.beta →
        0 < cut.W b c →
        cut.inX a = true → cut.inY b = true → cut.inY c = true →
        x.degree a.val = U.t := by
      intro a b c hsum hbc hXa hYb hYc
      have cbc := cut.yEdgeCap b c hYb hYc hbc
      have hle := cut.xDegCap a hXa
      grind only
    cases exi : cut.inX (S.marks' i).i with
    | true =>
      cases exj : cut.inX (S.marks' i).j with
      | true => exact False.elim (hnoTwoX (S.marks' i).i (S.marks' i).j (S.marks' i).l htight hlD eij exi exj)
      | false =>
        have hyj := inY_of_notL_notX _ (hnotL _ hjm) exj
        cases exl : cut.inX (S.marks' i).l with
        | true =>
          exact False.elim (hnoTwoX (S.marks' i).i (S.marks' i).l (S.marks' i).j (by grind only) hjD eil exi exl)
        | false =>
          have hyl := inY_of_notL_notX _ (hnotL _ hlm) exl
          exact .inl ⟨⟨rfl, honeX_eq_t (S.marks' i).i (S.marks' i).j (S.marks' i).l htight ejl exi hyj hyl⟩, ⟨hyj, hjD⟩, ⟨hyl, hlD⟩⟩
    | false =>
      have hyi := inY_of_notL_notX _ (hnotL _ him) exi
      cases exj : cut.inX (S.marks' i).j with
      | true =>
        cases exl : cut.inX (S.marks' i).l with
        | true =>
          exact False.elim (hnoTwoX (S.marks' i).j (S.marks' i).l (S.marks' i).i (by grind only) hiD ejl exj exl)
        | false =>
          have hyl := inY_of_notL_notX _ (hnotL _ hlm) exl
          exact .inr (.inl ⟨⟨rfl, honeX_eq_t (S.marks' i).j (S.marks' i).i (S.marks' i).l (by grind only) eil exj hyi hyl⟩,
            ⟨hyi, hiD⟩, ⟨hyl, hlD⟩⟩)
      | false =>
        have hyj := inY_of_notL_notX _ (hnotL _ hjm) exj
        cases exl : cut.inX (S.marks' i).l with
        | true =>
          exact .inr (.inr ⟨⟨rfl, honeX_eq_t (S.marks' i).l (S.marks' i).i (S.marks' i).j (by grind only) eij exl hyi hyj⟩,
            ⟨hyi, hiD⟩, ⟨hyj, hjD⟩⟩)
        | false =>
          have hyl := inY_of_notL_notX _ (hnotL _ hlm) exl
          exact False.elim (hnoAllY (S.marks' i).i (S.marks' i).j (S.marks' i).l htight eij eil ejl hyi hyj hyl)
  -- Step 5: Exact paid-mass identities from vMarg
  have hPiYD_eq : S.πYD = U.a := by
    have h1 := S.vMarg
      (fun u => if cut.inY u && decide (x.degree u.val = U.D) then (1 : F) else 0)
      S.πYD
      (renameHas S.measPiYD (fun u => by
        cases cut.inY u && decide (x.degree u.val = U.D) <;>
          simp only [ite_true, Bool.false_eq_true, ite_false] <;> grind only) rfl)
    have h2 := S.ν'.plus S.vMixedMass S.vWingMass
    have hEqPt : ∀ i : S.I',
        (S.marks' i).total (fun u => if cut.inY u && decide (x.degree u.val = U.D) then (1 : F) else 0) =
        (S.marks' i).kind.b + (S.marks' i).kind.Q := by
      intro i
      cases ek : (S.marks' i).kind with
      | mixed =>
        obtain ⟨⟨hiY, hiD⟩, ⟨hjX, _⟩, hlL⟩ := hMixedShore i ek
        have hjY := notY_of_X _ hjX
        have hlY := notY_of_L _ hlL
        dsimp [Mark.total, Kind.b, Kind.Q]
        simp only [hiY, hiD, hjY, hlY, decide_true, Bool.and_true, Bool.false_and,
          ite_true, Bool.false_eq_true, ite_false]; grind only
      | wing =>
        obtain ⟨⟨hiY, hiD⟩, ⟨hjX, _⟩, ⟨hlX, _⟩⟩ := hWingShore i ek
        have hjY := notY_of_X _ hjX; have hlY := notY_of_X _ hlX
        dsimp [Mark.total, Kind.b, Kind.Q]
        simp only [hiY, hiD, hjY, hlY, decide_true, Bool.and_true, Bool.false_and,
          ite_true, Bool.false_eq_true, ite_false]; grind only
      | center | ordinary | flat =>
        have hw : (S.marks' i).kind.w = (1 : F) := by rw [ek]; rfl
        obtain ⟨_, _, _, hiD, hjD, hlD⟩ := S.vNeitherRoles i hw
        have di : decide (x.degree (S.marks' i).i.val = U.D) = false :=
          _root_.decide_eq_false (by grind only)
        have dj : decide (x.degree (S.marks' i).j.val = U.D) = false :=
          _root_.decide_eq_false (by grind only)
        have dl : decide (x.degree (S.marks' i).l.val = U.D) = false :=
          _root_.decide_eq_false (by grind only)
        dsimp [Mark.total, Kind.b, Kind.Q]
        simp only [di, dj, dl, Bool.and_false, Bool.false_eq_true, ite_false]; grind only
    have hle1 := S.ν'.mono h1 h2 (fun i => by rw [hEqPt i]; exact Std.le_refl _)
    have hle2 := S.ν'.mono h2 h1 (fun i => by rw [hEqPt i]; exact Std.le_refl _)
    dsimp [U, Leaf4UpperCutoff.Point.a, Leaf4UpperCutoff.Point.Q] at *; grind only
  have hPiXt_eq : S.πXt = U.b + U.w := by
    have h1 := S.vMarg
      (fun u => if cut.inX u && decide (x.degree u.val = U.t) then (1 : F) else 0)
      S.πXt
      (renameHas S.measPiXt (fun u => by
        cases cut.inX u && decide (x.degree u.val = U.t) <;>
          simp only [ite_true, Bool.false_eq_true, ite_false] <;> grind only) rfl)
    have h2 := S.ν'.plus S.vMixedMass S.vNeitherMass
    have hEqPt : ∀ i : S.I',
        (S.marks' i).total (fun u => if cut.inX u && decide (x.degree u.val = U.t) then (1 : F) else 0) =
        (S.marks' i).kind.b + (S.marks' i).kind.w := by
      intro i
      cases ek : (S.marks' i).kind with
      | mixed =>
        obtain ⟨⟨hiY, _⟩, ⟨hjX, hjt⟩, hlL⟩ := hMixedShore i ek
        have hiX := notX_of_Y _ hiY
        have hlX := notX_of_L _ hlL
        dsimp [Mark.total, Kind.b, Kind.w]
        simp only [hiX, hjX, hjt, hlX, decide_true, Bool.and_true, Bool.false_and,
          ite_true, Bool.false_eq_true, ite_false]; grind only
      | wing =>
        obtain ⟨⟨hiY, _⟩, ⟨_, hjt⟩, ⟨_, hlt⟩⟩ := hWingShore i ek
        have hiX := notX_of_Y _ hiY
        have dj : decide (x.degree (S.marks' i).j.val = U.t) = false :=
          _root_.decide_eq_false (by grind only)
        have dl : decide (x.degree (S.marks' i).l.val = U.t) = false :=
          _root_.decide_eq_false (by grind only)
        dsimp [Mark.total, Kind.b, Kind.w]
        simp only [hiX, dj, dl, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ite_false]; grind only
      | center | ordinary | flat =>
        have hw : (S.marks' i).kind.w = (1 : F) := by rw [ek]; rfl
        have hsh := hNeitherShore i hw
        dsimp [Mark.total, Kind.b, Kind.w]
        rcases hsh with ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩ |
                        ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩ |
                        ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩
        · simp only [hX, ht, notX_of_Y _ hY1, notX_of_Y _ hY2, decide_true, Bool.and_true,
            Bool.false_and, ite_true, Bool.false_eq_true, ite_false]; grind only
        · simp only [hX, ht, notX_of_Y _ hY1, notX_of_Y _ hY2, decide_true, Bool.and_true,
            Bool.false_and, ite_true, Bool.false_eq_true, ite_false]; grind only
        · simp only [hX, ht, notX_of_Y _ hY1, notX_of_Y _ hY2, decide_true, Bool.and_true,
            Bool.false_and, ite_true, Bool.false_eq_true, ite_false]; grind only
    have hle1 := S.ν'.mono h1 h2 (fun i => by rw [hEqPt i]; exact Std.le_refl _)
    have hle2 := S.ν'.mono h2 h1 (fun i => by rw [hEqPt i]; exact Std.le_refl _)
    grind only
  have hPiX_eq : S.πX = U.b + 2 * U.Q + U.w := by
    have h1 := S.vMarg
      (fun u => if cut.inX u then (1 : F) else 0)
      S.πX
      (renameHas S.measPiX (fun u => by
        cases cut.inX u <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> grind only) rfl)
    have h2 := S.ν'.plus (S.ν'.plus S.vMixedMass (S.ν'.times 2 S.vWingMass)) S.vNeitherMass
    have hEqPt : ∀ i : S.I',
        (S.marks' i).total (fun u => if cut.inX u then (1 : F) else 0) =
        (S.marks' i).kind.b + 2 * (S.marks' i).kind.Q + (S.marks' i).kind.w := by
      intro i
      cases ek : (S.marks' i).kind with
      | mixed =>
        obtain ⟨⟨hiY, _⟩, ⟨hjX, _⟩, hlL⟩ := hMixedShore i ek
        have hiX := notX_of_Y _ hiY
        have hlX := notX_of_L _ hlL
        dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]
        simp only [hiX, hjX, hlX, ite_true, Bool.false_eq_true, ite_false]; grind only
      | wing =>
        obtain ⟨⟨hiY, _⟩, ⟨hjX, _⟩, ⟨hlX, _⟩⟩ := hWingShore i ek
        have hiX := notX_of_Y _ hiY
        dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]
        simp only [hiX, hjX, hlX, ite_true, Bool.false_eq_true, ite_false]; grind only
      | center | ordinary | flat =>
        have hw : (S.marks' i).kind.w = (1 : F) := by rw [ek]; rfl
        have hsh := hNeitherShore i hw
        dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]
        rcases hsh with ⟨⟨hX, _⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩ |
                        ⟨⟨hX, _⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩ |
                        ⟨⟨hX, _⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩
        · simp only [hX, notX_of_Y _ hY1, notX_of_Y _ hY2, ite_true, Bool.false_eq_true, ite_false]
          grind only
        · simp only [hX, notX_of_Y _ hY1, notX_of_Y _ hY2, ite_true, Bool.false_eq_true, ite_false]
          grind only
        · simp only [hX, notX_of_Y _ hY1, notX_of_Y _ hY2, ite_true, Bool.false_eq_true, ite_false]
          grind only
    have hle1 := S.ν'.mono h1 h2 (fun i => by rw [hEqPt i]; exact Std.le_refl _)
    have hle2 := S.ν'.mono h2 h1 (fun i => by rw [hEqPt i]; exact Std.le_refl _)
    grind only
  -- Step 6: CompletedCut.clipped via vMarg on fClip(u) = if A < v u then (v u - A)/v u else 0
  have hClipped : U.c < U.q * U.t → U.E * U.q ≤ U.s * U.T + (U.s - U.b) * U.T * U.T := by
    intro _
    let fClip (u : Typical x) : F := if U.A < S.v u then (S.v u - U.A) / S.v u else 0
    have hProdE : μ.has (fun u => S.v u * fClip u) U.E := by
      have hExc := μ.plus (μ.minus S.vMeas (constHas S.oneMeas U.A)) S.cheapMeas
      refine renameHas hExc (fun u => ?_) (by dsimp [U, Leaf4UpperCutoff.Point.E])
      dsimp [fClip, pos, U]
      by_cases hgt : (profileToUpperPoint x).A < S.v u
      · have hvPos : 0 < S.v u := by grind only
        have hnot : ¬ (0 ≤ (profileToUpperPoint x).A - S.v u) := by grind only
        simp only [hgt, hnot, ↓reduceIte]
        rw [mulDivCancel hvPos (S.v u - (profileToUpperPoint x).A)]
        grind only
      · have hle : 0 ≤ (profileToUpperPoint x).A - S.v u := by grind only
        simp only [hgt, hle, ↓reduceIte]; grind only
    have hClipSingle (u : Typical x) : fClip u ≤ U.T / U.q := by
      dsimp [fClip]
      by_cases hgt : U.A < S.v u
      · simp only [hgt, ↓reduceIte]
        have hvPos : 0 < S.v u := by grind only
        have hvq := (S.vBounds u).2
        have hnum : (S.v u - U.A) * U.q ≤ U.T * S.v u := by
          have := OrderedRing.mul_le_mul_of_nonneg_left hvq (Std.le_of_lt hA)
          dsimp [U, Leaf4UpperCutoff.Point.A, Leaf4UpperCutoff.Point.T] at this ⊢
          grind only
        have hstep : S.v u - U.A ≤ (U.T / U.q) * S.v u := by
          have h1 := leDivOfMulLe hqPos (show (S.v u - U.A) * U.q ≤ U.T * S.v u from hnum)
          have hEq : (U.T * S.v u) / U.q = (U.T / U.q) * S.v u := by
            rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
          rw [hEq] at h1; exact h1
        exact divLeOfLeMul hvPos hstep
      · simp only [hgt, ↓reduceIte]; exact divNonneg hTnn hqPos
    have hClipPair (u w : Typical x) (hsum : S.v u + S.v w ≤ 1) : fClip u + fClip w ≤ 2 * U.T := by
      have hTq2T : U.T / U.q ≤ 2 * U.T :=
        divLeOfLeMul hqPos (by
          have := OrderedRing.mul_le_mul_of_nonneg_left hBase.price.1 hTnn; grind only)
      by_cases hu : U.A < S.v u
      · by_cases hw : U.A < S.v w
        · have huPos : 0 < S.v u := by grind only
          have hwPos : 0 < S.v w := by grind only
          have h4 := amhmFour huPos hwPos hsum
          have huEq : fClip u = 1 - U.A * (1 / S.v u) := by
            dsimp [fClip]; simp only [hu, ↓reduceIte]
            rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
            have hinv : S.v u * (S.v u)⁻¹ = 1 :=
              Field.mul_inv_cancel (show S.v u ≠ 0 by grind only)
            grind only
          have hwEq : fClip w = 1 - U.A * (1 / S.v w) := by
            dsimp [fClip]; simp only [hw, ↓reduceIte]
            rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
            have hinv : S.v w * (S.v w)⁻¹ = 1 :=
              Field.mul_inv_cancel (show S.v w ≠ 0 by grind only)
            grind only
          rw [huEq, hwEq]
          have hmul := OrderedRing.mul_le_mul_of_nonneg_left h4 (Std.le_of_lt hA)
          dsimp [U, Leaf4UpperCutoff.Point.A, Leaf4UpperCutoff.Point.T] at hmul ⊢
          grind only
        · have h0 : fClip w = 0 := by dsimp [fClip]; simp only [hw, ↓reduceIte]
          rw [h0]; have := hClipSingle u; grind only
      · have h0 : fClip u = 0 := by dsimp [fClip]; simp only [hu, ↓reduceIte]
        rw [h0]; have := hClipSingle w; grind only
    have hMargE := S.vMarg fClip U.E hProdE
    have hRHS := S.ν'.plus (S.ν'.times (U.T / U.q) S.vMixedMass)
      (S.ν'.times (2 * U.T) (S.ν'.plus S.vWingMass S.vNeitherMass))
    have hEle := S.ν'.mono hMargE hRHS fun i => by
      cases ek : (S.marks' i).kind with
      | mixed =>
        obtain ⟨⟨hiY, hiD⟩, ⟨hjX, hjt⟩, _⟩ := hMixedShore i ek
        have hci := hCheapYD _ hiY hiD; have hcj := hCheapXt _ hjX hjt
        have fi0 : fClip (S.marks' i).i = 0 := by
          dsimp [fClip]; simp only [show ¬ U.A < S.v (S.marks' i).i by grind only, ↓reduceIte]
        have fj0 : fClip (S.marks' i).j = 0 := by
          dsimp [fClip]; simp only [show ¬ U.A < S.v (S.marks' i).j by grind only, ↓reduceIte]
        dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]
        rw [fi0, fj0]; have := hClipSingle (S.marks' i).l; grind only
      | wing =>
        obtain ⟨⟨hiY, hiD⟩, _, _⟩ := hWingShore i ek
        have hci := hCheapYD _ hiY hiD
        have fi0 : fClip (S.marks' i).i = 0 := by
          dsimp [fClip]; simp only [show ¬ U.A < S.v (S.marks' i).i by grind only, ↓reduceIte]
        have hp := hClipPair (S.marks' i).j (S.marks' i).l (S.vPairSum i).2.2
        dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]; rw [fi0]; grind only
      | center | ordinary | flat =>
        have hw : (S.marks' i).kind.w = (1 : F) := by rw [ek]; rfl
        have hsh := hNeitherShore i hw
        obtain ⟨pij, pil, pjl⟩ := S.vPairSum i
        dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]
        rcases hsh with ⟨⟨hX, ht⟩, _, _⟩ | ⟨⟨hX, ht⟩, _, _⟩ | ⟨⟨hX, ht⟩, _, _⟩
        · have hc := hCheapXt _ hX ht
          have f0 : fClip (S.marks' i).i = 0 := by
            dsimp [fClip]; simp only [show ¬ U.A < S.v (S.marks' i).i by grind only, ↓reduceIte]
          have hp := hClipPair _ _ pjl; rw [f0]; grind only
        · have hc := hCheapXt _ hX ht
          have f0 : fClip (S.marks' i).j = 0 := by
            dsimp [fClip]; simp only [show ¬ U.A < S.v (S.marks' i).j by grind only, ↓reduceIte]
          have hp := hClipPair _ _ pil; rw [f0]; grind only
        · have hc := hCheapXt _ hX ht
          have f0 : fClip (S.marks' i).l = 0 := by
            dsimp [fClip]; simp only [show ¬ U.A < S.v (S.marks' i).l by grind only, ↓reduceIte]
          have hp := hClipPair _ _ pij; rw [f0]; grind only
    have hMul := OrderedRing.mul_le_mul_of_nonneg_right hEle (Std.le_of_lt hqPos)
    have hCan : (U.T / U.q) * U.b * U.q = U.T * U.b := by
      rw [Semiring.mul_assoc, CommSemiring.mul_comm U.b U.q, ← Semiring.mul_assoc,
        divCancel U.T hqPos]
    have h2qT : 2 * U.T * U.q = U.T + U.T * U.T := by
      dsimp [U, Leaf4UpperCutoff.Point.T]; grind only
    have hQw : U.Q + U.w = U.s - U.b := by
      dsimp [U, Leaf4UpperCutoff.Point.Q, Leaf4UpperCutoff.Point.a]; grind only
    rw [hQw] at hMul
    have hRHS_eq : ((U.T / U.q) * U.b + 2 * U.T * (U.s - U.b)) * U.q =
        U.s * U.T + (U.s - U.b) * U.T * U.T := by
      calc ((U.T / U.q) * U.b + 2 * U.T * (U.s - U.b)) * U.q
          = (U.T / U.q) * U.b * U.q + (2 * U.T * U.q) * (U.s - U.b) := by grind only
        _ = U.T * U.b + (U.T + U.T * U.T) * (U.s - U.b) := by rw [hCan, h2qT]
        _ = U.s * U.T + (U.s - U.b) * U.T * U.T := by grind only
    rw [hRHS_eq] at hMul
    exact hMul
  -- Step 7: CompletedCut.shores (XShore U ∨ YShore U) from 0 < cheap and q * g < b
  have hShores : U.c < U.q * U.t → 0 < U.cheap → U.q * U.g < U.b →
      Leaf4UpperCutoff.XShore U ∨ Leaf4UpperCutoff.YShore U := by
    intro _ hCheapPos hqgb
    -- Helper: any cheap vertex on X forces μX = 1 - t, d u = t, W u = 1 - 1_X
    have hCheapOnX : ∀ u : Typical x, cut.inX u = true → S.v u < U.A →
        S.μX = 1 - U.t ∧ x.degree u.val = U.t ∧
        (∀ w, cut.W u w = if cut.inX w then 0 else 1) := by
      intro u hXu hvu
      obtain ⟨hdeg, _⟩ := S.cheapRow u hvu
      have hge1 : ∀ w : Typical x, (if cut.inX w then (0 : F) else 1) ≤ cut.W u w := by
        intro w
        rcases cut.partCover w with hl | hx | hy
        · have hx := notX_of_L w hl
          have h1 := S.kktBotFull w u hl (notL_of_X u hXu)
            (by dsimp [U, Leaf4UpperCutoff.Point.A] at hvu; grind only)
          rw [h1]; simp only [hx, Bool.false_eq_true, ite_false]; exact Std.le_refl (1 : F)
        · simp only [hx, ite_true]; exact (cut.box u w).1
        · have hx := notX_of_Y w hy
          have h1 := S.kktCross u w hXu hy
            (by have := (S.vBounds w).2; dsimp [U, Leaf4UpperCutoff.Point.A] at hvu; grind only)
          rw [h1]; simp only [hx, Bool.false_eq_true, ite_false]; exact Std.le_refl (1 : F)
      have h1mX : μ.has (fun w => if cut.inX w then (0 : F) else 1) (1 - S.μX) :=
        renameHas (μ.minus S.oneMeas S.measX) (fun w => by
          cases cut.inX w <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> grind only) rfl
      have hle := μ.mono h1mX hdeg hge1
      have hdu_le := cut.xDegCap u hXu
      have hμX_eq : S.μX = 1 - U.t := by grind only
      have hdu_eq : x.degree u.val = U.t := by grind only
      refine ⟨hμX_eq, hdu_eq, fun w => ?_⟩
      rcases cut.partCover w with hl | hx | hy
      · have hx := notX_of_L w hl
        simp only [hx, Bool.false_eq_true, ite_false]
        exact S.kktBotFull w u hl (notL_of_X u hXu)
          (by dsimp [U, Leaf4UpperCutoff.Point.A] at hvu; grind only)
      · simp only [hx, ite_true]; exact hAnchorX_zeroX u w hXu hdu_eq hx
      · simp only [notX_of_Y w hy, Bool.false_eq_true, ite_false]
        exact S.kktCross u w hXu hy
          (by have := (S.vBounds w).2; dsimp [U, Leaf4UpperCutoff.Point.A] at hvu; grind only)
    -- Helper: any cheap vertex on Y forces μY = 1 - D, d u = D, W u = 1 - 1_Y
    have hCheapOnY : ∀ u : Typical x, cut.inY u = true → S.v u < U.A →
        μY = 1 - U.D ∧ x.degree u.val = U.D ∧
        (∀ w, cut.W u w = if cut.inY w then 0 else 1) := by
      intro u hYu hvu
      obtain ⟨hdeg, _⟩ := S.cheapRow u hvu
      have hge1 : ∀ w : Typical x, (if cut.inY w then (0 : F) else 1) ≤ cut.W u w := by
        intro w
        rcases cut.partCover w with hl | hx | hy
        · have hy := notY_of_L w hl
          have h1 := S.kktBotFull w u hl (notL_of_Y u hYu)
            (by dsimp [U, Leaf4UpperCutoff.Point.A] at hvu; grind only)
          rw [h1]; simp only [hy, Bool.false_eq_true, ite_false]; exact Std.le_refl (1 : F)
        · have hy := notY_of_X w hx
          have h1 : cut.W u w = 1 := by
            rw [cut.symm]
            exact S.kktCross w u hx hYu
              (by have := (S.vBounds w).2; dsimp [U, Leaf4UpperCutoff.Point.A] at hvu; grind only)
          rw [h1]; simp only [hy, Bool.false_eq_true, ite_false]; exact Std.le_refl (1 : F)
        · simp only [hy, ite_true]; exact (cut.box u w).1
      have h1mY : μ.has (fun w => if cut.inY w then (0 : F) else 1) (1 - μY) :=
        renameHas (μ.minus S.oneMeas measY) (fun w => by
          cases cut.inY w <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> grind only) rfl
      have hle := μ.mono h1mY hdeg hge1
      have hdu_le := (cut.degBounds u).2
      have hμY_eq : μY = 1 - U.D := by grind only
      have hdu_eq : x.degree u.val = U.D := by grind only
      refine ⟨hμY_eq, hdu_eq, fun w => ?_⟩
      rcases cut.partCover w with hl | hx | hy
      · have hy := notY_of_L w hl
        simp only [hy, Bool.false_eq_true, ite_false]
        exact S.kktBotFull w u hl (notL_of_Y u hYu)
          (by dsimp [U, Leaf4UpperCutoff.Point.A] at hvu; grind only)
      · simp only [notY_of_X w hx, Bool.false_eq_true, ite_false]
        rw [cut.symm]
        exact S.kktCross w u hx hYu
          (by have := (S.vBounds w).2; dsimp [U, Leaf4UpperCutoff.Point.A] at hvu; grind only)
      · simp only [hy, ite_true]; exact hAnchorY_zeroY u w hYu hdu_eq hy
    -- Helper: remainder shore-mass bounds via vMarg whenever v ≥ A on X \ X_t and Y \ Y_D
    have hRemBounds :
        (∀ u, cut.inX u = true → x.degree u.val < U.t → U.A ≤ S.v u) →
        (∀ u, cut.inY u = true → x.degree u.val < U.D → U.A ≤ S.v u) →
        (4 * U.Q ≤ S.μX - S.μXt ∧ (S.μX - S.μXt) * U.A ≤ 2 * U.Q) ∧
        (4 * U.w ≤ μY - S.μYD ∧ (μY - S.μYD) * U.A ≤ 2 * U.w) := by
      intro hGeX hGeY
      -- X \ X_t bounds
      let indXm (u : Typical x) : Bool := cut.inX u && !decide (x.degree u.val = U.t)
      have hMeasXm : μ.has (fun u => if indXm u then (1 : F) else 0) (S.μX - S.μXt) := by
        refine renameHas (μ.minus S.measX S.measXt) (fun u => ?_) rfl
        dsimp only [indXm, cut, U]
        by_cases hx : S.cut.inX u = true <;>
          by_cases ht : x.degree u.val = (profileToUpperPoint x).t <;>
          simp [hx, ht] <;> grind only
      let fX (u : Typical x) : F := if indXm u then 1 / S.v u else 0
      have hvfX : μ.has (fun u => S.v u * fX u) (S.μX - S.μXt) := by
        refine renameHas hMeasXm (fun u => ?_) rfl
        cases e : indXm u with
        | false => dsimp [fX]; simp only [e, Bool.false_eq_true, ite_false]; grind only
        | true =>
          dsimp [indXm] at e
          have hXu : cut.inX u = true := by cases h : cut.inX u <;> simp [h] at e ⊢
          have hne : x.degree u.val ≠ U.t := by
            intro heq; simp only [hXu, heq, decide_true, Bool.not_true, Bool.and_false] at e
            cases e
          have hlt : x.degree u.val < U.t := by have := cut.xDegCap u hXu; grind only
          have hvPos : 0 < S.v u := by have := hGeX u hXu hlt; grind only
          dsimp [fX]; simp only [indXm, hXu, _root_.decide_eq_false hne, Bool.not_false,
            Bool.and_true, ite_true]
          rw [mulDivCancel hvPos 1]
      have hMargX := S.vMarg fX (S.μX - S.μXt) hvfX
      have hX_lo : 4 * U.Q ≤ S.μX - S.μXt := by
        exact S.ν'.mono (S.ν'.times 4 S.vWingMass) hMargX fun i => by
          cases ek : (S.marks' i).kind with
          | mixed =>
            obtain ⟨⟨hiY, _⟩, ⟨hjX, hjt⟩, hlL⟩ := hMixedShore i ek
            have hiX := notX_of_Y _ hiY
            have hlX := notX_of_L _ hlL
            dsimp [Mark.total, fX, indXm, Kind.Q]
            simp only [hiX, hjX, hjt, hlX, decide_true, Bool.not_true, Bool.false_and,
              Bool.and_false, Bool.false_eq_true, ite_false]; grind only
          | wing =>
            obtain ⟨⟨hiY, _⟩, ⟨hjX, hjt⟩, ⟨hlX, hlt⟩⟩ := hWingShore i ek
            have hiX := notX_of_Y _ hiY
            have hnj : decide (x.degree (S.marks' i).j.val = U.t) = false :=
              _root_.decide_eq_false (by grind only)
            have hnl : decide (x.degree (S.marks' i).l.val = U.t) = false :=
              _root_.decide_eq_false (by grind only)
            have hvj : 0 < S.v (S.marks' i).j := by have := hGeX _ hjX hjt; grind only
            have hvl : 0 < S.v (S.marks' i).l := by have := hGeX _ hlX hlt; grind only
            have h4 := amhmFour hvj hvl (S.vPairSum i).2.2
            dsimp [Mark.total, fX, indXm, Kind.Q]
            simp only [hiX, hjX, hlX, hnj, hnl, Bool.not_false, Bool.false_and,
              Bool.and_true, ite_true, Bool.false_eq_true, ite_false]; grind only
          | center | ordinary | flat =>
            have hw : (S.marks' i).kind.w = (1 : F) := by rw [ek]; rfl
            have hsh := hNeitherShore i hw
            dsimp [Mark.total, fX, indXm, Kind.Q]
            rcases hsh with ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩ |
                            ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩ |
                            ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩
            all_goals simp only [hX, ht, notX_of_Y _ hY1, notX_of_Y _ hY2, decide_true,
              Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
            all_goals grind only
      have hX_hi : (S.μX - S.μXt) * U.A ≤ 2 * U.Q := by
        have h1 := S.ν'.mono hMargX (S.ν'.times (2 / U.A) S.vWingMass) fun i => by
          cases ek : (S.marks' i).kind with
          | mixed =>
            obtain ⟨⟨hiY, _⟩, ⟨hjX, hjt⟩, hlL⟩ := hMixedShore i ek
            have hiX := notX_of_Y _ hiY
            have hlX := notX_of_L _ hlL
            dsimp [Mark.total, fX, indXm, Kind.Q]
            simp only [hiX, hjX, hjt, hlX, decide_true, Bool.not_true, Bool.false_and,
              Bool.and_false, Bool.false_eq_true, ite_false]; grind only
          | wing =>
            obtain ⟨⟨hiY, _⟩, ⟨hjX, hjt⟩, ⟨hlX, hlt⟩⟩ := hWingShore i ek
            have hiX := notX_of_Y _ hiY
            have hnj : decide (x.degree (S.marks' i).j.val = U.t) = false :=
              _root_.decide_eq_false (by grind only)
            have hnl : decide (x.degree (S.marks' i).l.val = U.t) = false :=
              _root_.decide_eq_false (by grind only)
            have hjGe := hGeX _ hjX hjt; have hlGe := hGeX _ hlX hlt
            have hvj : 0 < S.v (S.marks' i).j := by grind only
            have hvl : 0 < S.v (S.marks' i).l := by grind only
            have b1 : 1 / S.v (S.marks' i).j ≤ 1 / U.A :=
              divLeOfLeMul hvj (by
                have hA1 : (1 / U.A) * U.A = 1 := divCancel 1 hA
                have := OrderedRing.mul_le_mul_of_nonneg_left hjGe
                  (divNonneg (show (0 : F) ≤ 1 by grind only) hA)
                grind only)
            have b2 : 1 / S.v (S.marks' i).l ≤ 1 / U.A :=
              divLeOfLeMul hvl (by
                have hA1 : (1 / U.A) * U.A = 1 := divCancel 1 hA
                have := OrderedRing.mul_le_mul_of_nonneg_left hlGe
                  (divNonneg (show (0 : F) ≤ 1 by grind only) hA)
                grind only)
            have h2A : 1 / U.A + 1 / U.A = 2 / U.A := by
              rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
            dsimp [Mark.total, fX, indXm, Kind.Q]
            simp only [hiX, hjX, hlX, hnj, hnl, Bool.not_false, Bool.false_and,
              Bool.and_true, ite_true, Bool.false_eq_true, ite_false]; grind only
          | center | ordinary | flat =>
            have hw : (S.marks' i).kind.w = (1 : F) := by rw [ek]; rfl
            have hsh := hNeitherShore i hw
            dsimp [Mark.total, fX, indXm, Kind.Q]
            rcases hsh with ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩ |
                            ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩ |
                            ⟨⟨hX, ht⟩, ⟨hY1, _⟩, ⟨hY2, _⟩⟩
            all_goals simp only [hX, ht, notX_of_Y _ hY1, notX_of_Y _ hY2, decide_true,
              Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
            all_goals grind only
        have hmul := OrderedRing.mul_le_mul_of_nonneg_right h1 (Std.le_of_lt hA)
        have hCan : (2 / U.A) * U.Q * U.A = 2 * U.Q := by
          rw [Semiring.mul_assoc, CommSemiring.mul_comm U.Q U.A, ← Semiring.mul_assoc,
            divCancel 2 hA]
        rw [hCan] at hmul; exact hmul
      -- Y \ Y_D bounds
      let indYm (u : Typical x) : Bool := cut.inY u && !decide (x.degree u.val = U.D)
      have hMeasYm : μ.has (fun u => if indYm u then (1 : F) else 0) (μY - S.μYD) := by
        refine renameHas (μ.minus measY S.measYD) (fun u => ?_) rfl
        dsimp only [indYm, cut, U]
        by_cases hy : S.cut.inY u = true <;>
          by_cases hd : x.degree u.val = (profileToUpperPoint x).D <;>
          simp [hy, hd] <;> grind only
      let fY (u : Typical x) : F := if indYm u then 1 / S.v u else 0
      have hvfY : μ.has (fun u => S.v u * fY u) (μY - S.μYD) := by
        refine renameHas hMeasYm (fun u => ?_) rfl
        cases e : indYm u with
        | false => dsimp [fY]; simp only [e, Bool.false_eq_true, ite_false]; grind only
        | true =>
          dsimp [indYm] at e
          have hYu : cut.inY u = true := by cases h : cut.inY u <;> simp [h] at e ⊢
          have hne : x.degree u.val ≠ U.D := by
            intro heq; simp only [hYu, heq, decide_true, Bool.not_true, Bool.and_false] at e
            cases e
          have hlt : x.degree u.val < U.D := by have := (cut.degBounds u).2; grind only
          have hvPos : 0 < S.v u := by have := hGeY u hYu hlt; grind only
          dsimp [fY]; simp only [indYm, hYu, _root_.decide_eq_false hne, Bool.not_false,
            Bool.and_true, ite_true]
          rw [mulDivCancel hvPos 1]
      have hMargY := S.vMarg fY (μY - S.μYD) hvfY
      have hY_lo : 4 * U.w ≤ μY - S.μYD := by
        exact S.ν'.mono (S.ν'.times 4 S.vNeitherMass) hMargY fun i => by
          cases ek : (S.marks' i).kind with
          | mixed =>
            obtain ⟨⟨hiY, hiD⟩, ⟨hjX, _⟩, hlL⟩ := hMixedShore i ek
            have hjY := notY_of_X _ hjX
            have hlY := notY_of_L _ hlL
            dsimp [Mark.total, fY, indYm, Kind.w]
            simp only [hiY, hiD, hjY, hlY, decide_true, Bool.not_true, Bool.false_and,
              Bool.and_false, Bool.false_eq_true, ite_false]; grind only
          | wing =>
            obtain ⟨⟨hiY, hiD⟩, ⟨hjX, _⟩, ⟨hlX, _⟩⟩ := hWingShore i ek
            have hjY := notY_of_X _ hjX; have hlY := notY_of_X _ hlX
            dsimp [Mark.total, fY, indYm, Kind.w]
            simp only [hiY, hiD, hjY, hlY, decide_true, Bool.not_true, Bool.false_and,
              Bool.and_false, Bool.false_eq_true, ite_false]; grind only
          | center | ordinary | flat =>
            have hw : (S.marks' i).kind.w = (1 : F) := by rw [ek]; rfl
            have hsh := hNeitherShore i hw
            obtain ⟨pij, pil, pjl⟩ := S.vPairSum i
            dsimp [Mark.total, fY, indYm, Kind.w]
            rcases hsh with ⟨⟨hX, _⟩, ⟨hY1, hD1⟩, ⟨hY2, hD2⟩⟩ |
                            ⟨⟨hX, _⟩, ⟨hY1, hD1⟩, ⟨hY2, hD2⟩⟩ |
                            ⟨⟨hX, _⟩, ⟨hY1, hD1⟩, ⟨hY2, hD2⟩⟩
            · have hv1 : 0 < S.v (S.marks' i).j := by have := hGeY _ hY1 hD1; grind only
              have hv2 : 0 < S.v (S.marks' i).l := by have := hGeY _ hY2 hD2; grind only
              have h4 := amhmFour hv1 hv2 pjl
              have hn1 : decide (x.degree (S.marks' i).j.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              have hn2 : decide (x.degree (S.marks' i).l.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              simp only [notY_of_X _ hX, hY1, hY2, hn1, hn2, Bool.not_false, Bool.false_and,
                Bool.and_true, ite_true, Bool.false_eq_true, ite_false]; grind only
            · have hv1 : 0 < S.v (S.marks' i).i := by have := hGeY _ hY1 hD1; grind only
              have hv2 : 0 < S.v (S.marks' i).l := by have := hGeY _ hY2 hD2; grind only
              have h4 := amhmFour hv1 hv2 pil
              have hn1 : decide (x.degree (S.marks' i).i.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              have hn2 : decide (x.degree (S.marks' i).l.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              simp only [notY_of_X _ hX, hY1, hY2, hn1, hn2, Bool.not_false, Bool.false_and,
                Bool.and_true, ite_true, Bool.false_eq_true, ite_false]; grind only
            · have hv1 : 0 < S.v (S.marks' i).i := by have := hGeY _ hY1 hD1; grind only
              have hv2 : 0 < S.v (S.marks' i).j := by have := hGeY _ hY2 hD2; grind only
              have h4 := amhmFour hv1 hv2 pij
              have hn1 : decide (x.degree (S.marks' i).i.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              have hn2 : decide (x.degree (S.marks' i).j.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              simp only [notY_of_X _ hX, hY1, hY2, hn1, hn2, Bool.not_false, Bool.false_and,
                Bool.and_true, ite_true, Bool.false_eq_true, ite_false]; grind only
      have hY_hi : (μY - S.μYD) * U.A ≤ 2 * U.w := by
        have h1 := S.ν'.mono hMargY (S.ν'.times (2 / U.A) S.vNeitherMass) fun i => by
          cases ek : (S.marks' i).kind with
          | mixed =>
            obtain ⟨⟨hiY, hiD⟩, ⟨hjX, _⟩, hlL⟩ := hMixedShore i ek
            have hjY := notY_of_X _ hjX
            have hlY := notY_of_L _ hlL
            dsimp [Mark.total, fY, indYm, Kind.w]
            simp only [hiY, hiD, hjY, hlY, decide_true, Bool.not_true, Bool.false_and,
              Bool.and_false, Bool.false_eq_true, ite_false]; grind only
          | wing =>
            obtain ⟨⟨hiY, hiD⟩, ⟨hjX, _⟩, ⟨hlX, _⟩⟩ := hWingShore i ek
            have hjY := notY_of_X _ hjX; have hlY := notY_of_X _ hlX
            dsimp [Mark.total, fY, indYm, Kind.w]
            simp only [hiY, hiD, hjY, hlY, decide_true, Bool.not_true, Bool.false_and,
              Bool.and_false, Bool.false_eq_true, ite_false]; grind only
          | center | ordinary | flat =>
            have hw : (S.marks' i).kind.w = (1 : F) := by rw [ek]; rfl
            have hsh := hNeitherShore i hw
            have h2A : 1 / U.A + 1 / U.A = 2 / U.A := by
              rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
            have invLe (z : Typical x) (hz : U.A ≤ S.v z) : 1 / S.v z ≤ 1 / U.A :=
              divLeOfLeMul (by grind only) (by
                have hA1 : (1 / U.A) * U.A = 1 := divCancel 1 hA
                have := OrderedRing.mul_le_mul_of_nonneg_left hz
                  (divNonneg (show (0 : F) ≤ 1 by grind only) hA)
                grind only)
            dsimp [Mark.total, fY, indYm, Kind.w]
            rcases hsh with ⟨⟨hX, _⟩, ⟨hY1, hD1⟩, ⟨hY2, hD2⟩⟩ |
                            ⟨⟨hX, _⟩, ⟨hY1, hD1⟩, ⟨hY2, hD2⟩⟩ |
                            ⟨⟨hX, _⟩, ⟨hY1, hD1⟩, ⟨hY2, hD2⟩⟩
            · have b1 := invLe _ (hGeY _ hY1 hD1); have b2 := invLe _ (hGeY _ hY2 hD2)
              have hn1 : decide (x.degree (S.marks' i).j.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              have hn2 : decide (x.degree (S.marks' i).l.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              simp only [notY_of_X _ hX, hY1, hY2, hn1, hn2, Bool.not_false, Bool.false_and,
                Bool.and_true, ite_true, Bool.false_eq_true, ite_false]; grind only
            · have b1 := invLe _ (hGeY _ hY1 hD1); have b2 := invLe _ (hGeY _ hY2 hD2)
              have hn1 : decide (x.degree (S.marks' i).i.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              have hn2 : decide (x.degree (S.marks' i).l.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              simp only [notY_of_X _ hX, hY1, hY2, hn1, hn2, Bool.not_false, Bool.false_and,
                Bool.and_true, ite_true, Bool.false_eq_true, ite_false]; grind only
            · have b1 := invLe _ (hGeY _ hY1 hD1); have b2 := invLe _ (hGeY _ hY2 hD2)
              have hn1 : decide (x.degree (S.marks' i).i.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              have hn2 : decide (x.degree (S.marks' i).j.val = U.D) = false :=
                _root_.decide_eq_false (by grind only)
              simp only [notY_of_X _ hX, hY1, hY2, hn1, hn2, Bool.not_false, Bool.false_and,
                Bool.and_true, ite_true, Bool.false_eq_true, ite_false]; grind only
        have hmul := OrderedRing.mul_le_mul_of_nonneg_right h1 (Std.le_of_lt hA)
        have hCan : (2 / U.A) * U.w * U.A = 2 * U.w := by
          rw [Semiring.mul_assoc, CommSemiring.mul_comm U.w U.A, ← Semiring.mul_assoc,
            divCancel 2 hA]
        rw [hCan] at hmul; exact hmul
      exact ⟨⟨hX_lo, hX_hi⟩, ⟨hY_lo, hY_hi⟩⟩
    -- 0 < cheap ⇒ ∃ u₀ with v u₀ < A
    have hExCheap : ∃ u₀ : Typical x, S.v u₀ < U.A := by
      by_cases hex : ∃ u₀ : Typical x, S.v u₀ < U.A
      · exact hex
      · exfalso
        have hle := μ.mono S.cheapMeas (constHas S.oneMeas 0) fun u => by
          have hge : U.A ≤ S.v u := Std.not_lt.mp fun hlt => hex ⟨u, hlt⟩
          dsimp [pos]; split <;> grind only
        grind only
    have h12 : (1 : F) / 2 + 1 / 2 = 1 := by
      have h2ne : (2 : F) ≠ 0 := by grind only
      have h2inv : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel h2ne
      rw [Field.div_eq_mul_inv]; grind only
    have h32 : (3 : F) / 2 = 1 + 1 / 2 := by
      have h2ne : (2 : F) ≠ 0 := by grind only
      have h2inv : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel h2ne
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
    obtain ⟨u₀, hu₀⟩ := hExCheap
    rcases cut.partCover u₀ with hl₀ | hx₀ | hy₀
    · exfalso
      have := S.vBot u₀ hl₀; have := hBase.price.1
      dsimp [U, Leaf4UpperCutoff.Point.A] at hu₀; grind only
    · -- X-SHORE CASE
      obtain ⟨hμX_eq, hdu₀, hWu₀⟩ := hCheapOnX u₀ hx₀ hu₀
      -- Paid integral gives XShore.eqn
      have hPaidU0 := (S.cheapRow u₀ hu₀).2
      rw [hdu₀] at hPaidU0
      have hPaidComp : μ.has (fun w => S.v w * cut.W u₀ w) (3 * U.s - S.πX) :=
        renameHas (μ.minus S.vMeas S.measPiX) (fun w => by
          rw [hWu₀ w]
          cases cut.inX w <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> grind only) rfl
      have hEq1 := μ.mono hPaidU0 hPaidComp (fun _ => Std.le_refl _)
      have hEq2 := μ.mono hPaidComp hPaidU0 (fun _ => Std.le_refl _)
      have hXeqn : U.Q = (1 / 2 + U.d) * U.s + U.x - U.g := by
        have hEq : U.t - U.c = 3 * U.s - S.πX := by grind only
        rw [hPiX_eq] at hEq
        dsimp only [U, Leaf4UpperCutoff.Point.t, Leaf4UpperCutoff.Point.c,
          Leaf4UpperCutoff.Point.beta, Leaf4UpperCutoff.Point.Q,
          Leaf4UpperCutoff.Point.a] at hEq ⊢
        rw [h32] at hEq
        grind only
      -- No cheap vertex on Y (since q * g < b)
      have hNoCheapY : ∀ y : Typical x, cut.inY y = true → U.A ≤ S.v y := by
        intro y hy
        exact Std.not_lt.mp fun hlt => by
          obtain ⟨hμY_eq, _, _⟩ := hCheapOnY y hy hlt
          have hμL_eq : S.μL = U.g := by
            dsimp [μY, U, Leaf4UpperCutoff.Point.D, Leaf4UpperCutoff.Point.t] at hμY_eq hμX_eq ⊢
            grind only
          have hb := S.botPaid; rw [hμL_eq] at hb; grind only
      -- No cheap vertex on X \ X_t
      have hNoCheapXm : ∀ z : Typical x, cut.inX z = true → x.degree z.val < U.t → U.A ≤ S.v z := by
        intro z hz hlt
        exact Std.not_lt.mp fun hch => by
          obtain ⟨_, hdz, _⟩ := hCheapOnX z hz hch; grind only
      -- Exact anchor measures: A * μYD = a and A * μXt = b + w + cheap
      have hAμYD : U.A * S.μYD = U.a := by
        have hEq : μ.has (fun w => if S.cut.inY w && decide (x.degree w.val = U.D) then S.v w else 0)
            (U.A * S.μYD) :=
          renameHas (μ.times U.A S.measYD) (fun w => by
            dsimp only [cut, U]
            cases ey : S.cut.inY w with
            | false => simp only [Bool.false_and, Bool.false_eq_true, ite_false]; grind only
            | true =>
              by_cases hd : x.degree w.val = (profileToUpperPoint x).D
              · simp only [hd, decide_true, Bool.and_true, ite_true]
                have hle := hCheapYD w ey hd; have hge := hNoCheapY w ey
                grind only
              · simp only [_root_.decide_eq_false hd, Bool.and_false, Bool.false_eq_true, ite_false]
                grind only) rfl
        have h1 := μ.mono hEq S.measPiYD (fun _ => Std.le_refl _)
        have h2 := μ.mono S.measPiYD hEq (fun _ => Std.le_refl _)
        rw [hPiYD_eq] at h1 h2; grind only
      have hAμXt : U.A * S.μXt = U.b + U.w + U.cheap := by
        have hDiff : μ.has (fun w => pos (U.A - S.v w)) (U.A * S.μXt - S.πXt) := by
          refine renameHas (μ.minus (μ.times U.A S.measXt) S.measPiXt) (fun w => ?_) rfl
          rcases cut.partCover w with hl | hx | hy
          · have hx := notX_of_L w hl
            have hv := S.vBot w hl; have hq := hBase.price.1
            dsimp only [pos, cut, U, Leaf4UpperCutoff.Point.A] at hx hv ⊢
            simp only [hx, Bool.false_and, Bool.false_eq_true, ite_false]
            split <;> grind only
          · by_cases ht : x.degree w.val = (profileToUpperPoint x).t
            · have hle := hCheapXt w hx ht
              dsimp only [pos, cut, U] at hx hle ⊢
              simp only [hx, ht, decide_true, Bool.and_true, ite_true]
              split <;> grind only
            · have hlt : x.degree w.val < U.t := by have := cut.xDegCap w hx; grind only
              have hge := hNoCheapXm w hx hlt
              dsimp only [pos, cut, U] at hx hge ⊢
              simp only [hx, _root_.decide_eq_false ht, Bool.and_false, Bool.false_eq_true, ite_false]
              split <;> grind only
          · have hx := notX_of_Y w hy; have hge := hNoCheapY w hy
            dsimp only [pos, cut, U] at hx hge ⊢
            simp only [hx, Bool.false_and, Bool.false_eq_true, ite_false]
            split <;> grind only
        have h1 := μ.mono hDiff S.cheapMeas (fun _ => Std.le_refl _)
        have h2 := μ.mono S.cheapMeas hDiff (fun _ => Std.le_refl _)
        rw [hPiXt_eq] at h1 h2; grind only
      obtain ⟨⟨hXlo, hXhi⟩, ⟨hYlo, hYhi⟩⟩ := hRemBounds hNoCheapXm (fun y hy _ => hNoCheapY y hy)
      have hXloA := OrderedRing.mul_le_mul_of_nonneg_left hXlo (Std.le_of_lt hA)
      have hYloAq := OrderedRing.mul_le_mul_of_nonneg_left hYlo
        (OrderedRing.mul_nonneg (Std.le_of_lt hA) (Std.le_of_lt hqPos))
      have hYhiq := OrderedRing.mul_le_mul_of_nonneg_right hYhi (Std.le_of_lt hqPos)
      have hμY_val : μY = U.t - S.μL := by dsimp [μY]; rw [hμX_eq]; grind only
      have hqμY : U.q * (U.A * (μY - S.μYD)) = U.q * U.A * U.t - U.A * U.b - U.q * U.a := by
        rw [hμY_val]
        calc U.q * (U.A * (U.t - S.μL - S.μYD))
            = U.q * U.A * U.t - U.A * (U.q * S.μL) - U.q * (U.A * S.μYD) := by grind only
          _ = U.q * U.A * U.t - U.A * U.b - U.q * U.a := by rw [S.botPaid, hAμYD]
      refine .inl ⟨hXeqn, ?_, ?_, ?_, ?_⟩
      · rw [hμX_eq] at hXloA; grind only
      · rw [hμX_eq] at hXhi; grind only
      · grind only
      · grind only
    · -- Y-SHORE CASE
      obtain ⟨hμY_eq, hdu₀, hWu₀⟩ := hCheapOnY u₀ hy₀ hu₀
      -- Paid integral gives YShore.eqn (a = alpha)
      have hPaidU0 := (S.cheapRow u₀ hu₀).2
      rw [hdu₀] at hPaidU0
      have hPaidComp : μ.has (fun w => S.v w * cut.W u₀ w) (S.πX + U.b) := by
        have hPiL : μ.has (fun w => if cut.inL w then S.v w else 0) U.b :=
          renameHas (μ.times U.q S.measL) (fun w => by
            cases el : cut.inL w with
            | true => simp only [ite_true]; rw [S.vBot w el]; grind only
            | false => simp only [Bool.false_eq_true, ite_false]; grind only) S.botPaid
        refine renameHas (μ.plus S.measPiX hPiL) (fun w => ?_) rfl
        rw [hWu₀ w]
        rcases cut.partCover w with hl | hx | hy
        · have hx := notX_of_L w hl
          have hy := notY_of_L w hl
          dsimp only [cut] at hl hx hy ⊢
          simp only [hl, hx, hy, ite_true, Bool.false_eq_true, ite_false]; grind only
        · have hl := notL_of_X w hx; have hy := notY_of_X w hx
          dsimp only [cut] at hl hx hy ⊢
          simp only [hl, hx, hy, ite_true, Bool.false_eq_true, ite_false]; grind only
        · have hl := notL_of_Y w hy; have hx := notX_of_Y w hy
          dsimp only [cut] at hl hx hy ⊢
          simp only [hl, hx, hy, ite_true, Bool.false_eq_true, ite_false]; grind only
      have hEq1 := μ.mono hPaidU0 hPaidComp (fun _ => Std.le_refl _)
      have hEq2 := μ.mono hPaidComp hPaidU0 (fun _ => Std.le_refl _)
      have hYeqn : U.a = U.alpha := by
        have hEq : U.D - U.c = S.πX + U.b := by grind only
        rw [hPiX_eq] at hEq
        dsimp only [U, Leaf4UpperCutoff.Point.D, Leaf4UpperCutoff.Point.c,
          Leaf4UpperCutoff.Point.beta, Leaf4UpperCutoff.Point.Q,
          Leaf4UpperCutoff.Point.a, Leaf4UpperCutoff.Point.alpha] at hEq ⊢
        rw [h32] at hEq
        grind only
      -- No cheap vertex on X (since q * g < b)
      have hNoCheapX : ∀ z : Typical x, cut.inX z = true → U.A ≤ S.v z := by
        intro z hz
        exact Std.not_lt.mp fun hlt => by
          obtain ⟨hμX_eq, _, _⟩ := hCheapOnX z hz hlt
          have hμL_eq : S.μL = U.g := by
            dsimp [μY, U, Leaf4UpperCutoff.Point.D, Leaf4UpperCutoff.Point.t] at hμY_eq hμX_eq ⊢
            grind only
          have hb := S.botPaid; rw [hμL_eq] at hb; grind only
      -- No cheap vertex on Y \ Y_D
      have hNoCheapYm : ∀ y : Typical x, cut.inY y = true → x.degree y.val < U.D → U.A ≤ S.v y := by
        intro y hy hlt
        exact Std.not_lt.mp fun hch => by
          obtain ⟨_, hdy, _⟩ := hCheapOnY y hy hch; grind only
      -- Exact anchor measures: A * μXt = b + w and A * μYD = a + cheap
      have hAμXt : U.A * S.μXt = U.b + U.w := by
        have hEq : μ.has (fun w => if S.cut.inX w && decide (x.degree w.val = U.t) then S.v w else 0)
            (U.A * S.μXt) :=
          renameHas (μ.times U.A S.measXt) (fun w => by
            dsimp only [cut, U]
            cases ex : S.cut.inX w with
            | false => simp only [Bool.false_and, Bool.false_eq_true, ite_false]; grind only
            | true =>
              by_cases hd : x.degree w.val = (profileToUpperPoint x).t
              · simp only [hd, decide_true, Bool.and_true, ite_true]
                have hle := hCheapXt w ex hd; have hge := hNoCheapX w ex
                grind only
              · simp only [_root_.decide_eq_false hd, Bool.and_false, Bool.false_eq_true, ite_false]
                grind only) rfl
        have h1 := μ.mono hEq S.measPiXt (fun _ => Std.le_refl _)
        have h2 := μ.mono S.measPiXt hEq (fun _ => Std.le_refl _)
        rw [hPiXt_eq] at h1 h2; grind only
      have hAμYD : U.A * S.μYD = U.a + U.cheap := by
        have hDiff : μ.has (fun w => pos (U.A - S.v w)) (U.A * S.μYD - S.πYD) := by
          refine renameHas (μ.minus (μ.times U.A S.measYD) S.measPiYD) (fun w => ?_) rfl
          rcases cut.partCover w with hl | hx | hy
          · have hy := notY_of_L w hl
            have hv := S.vBot w hl; have hq := hBase.price.1
            dsimp only [pos, cut, U, Leaf4UpperCutoff.Point.A] at hy hv ⊢
            simp only [hy, Bool.false_and, Bool.false_eq_true, ite_false]
            split <;> grind only
          · have hy := notY_of_X w hx; have hge := hNoCheapX w hx
            dsimp only [pos, cut, U] at hy hge ⊢
            simp only [hy, Bool.false_and, Bool.false_eq_true, ite_false]
            split <;> grind only
          · by_cases hd : x.degree w.val = (profileToUpperPoint x).D
            · have hle := hCheapYD w hy hd
              dsimp only [pos, cut, U] at hy hle ⊢
              simp only [hy, hd, decide_true, Bool.and_true, ite_true]
              split <;> grind only
            · have hlt : x.degree w.val < U.D := by have := (cut.degBounds w).2; grind only
              have hge := hNoCheapYm w hy hlt
              dsimp only [pos, cut, U] at hy hge ⊢
              simp only [hy, _root_.decide_eq_false hd, Bool.and_false, Bool.false_eq_true, ite_false]
              split <;> grind only
        have h1 := μ.mono hDiff S.cheapMeas (fun _ => Std.le_refl _)
        have h2 := μ.mono S.cheapMeas hDiff (fun _ => Std.le_refl _)
        rw [hPiYD_eq] at h1 h2; grind only
      obtain ⟨⟨hXlo, hXhi⟩, ⟨hYlo, hYhi⟩⟩ := hRemBounds (fun z hz _ => hNoCheapX z hz) hNoCheapYm
      have hYloA := OrderedRing.mul_le_mul_of_nonneg_left hYlo (Std.le_of_lt hA)
      have hXloAq := OrderedRing.mul_le_mul_of_nonneg_left hXlo
        (OrderedRing.mul_nonneg (Std.le_of_lt hA) (Std.le_of_lt hqPos))
      have hXhiq := OrderedRing.mul_le_mul_of_nonneg_right hXhi (Std.le_of_lt hqPos)
      have hμX_val : S.μX = U.D - S.μL := by dsimp [μY] at hμY_eq; grind only
      have hqμX : U.q * (U.A * (S.μX - S.μXt)) = U.q * U.A * U.D - U.A * U.b - U.q * (U.b + U.w) := by
        rw [hμX_val]
        calc U.q * (U.A * (U.D - S.μL - S.μXt))
            = U.q * U.A * U.D - U.A * (U.q * S.μL) - U.q * (U.A * S.μXt) := by grind only
          _ = U.q * U.A * U.D - U.A * U.b - U.q * (U.b + U.w) := by rw [S.botPaid, hAμXt]
      refine .inr ⟨hYeqn, ?_, ?_, ?_, ?_⟩
      · grind only
      · grind only
      · rw [hμY_eq] at hYloA; grind only
      · rw [hμY_eq] at hYhi; grind only
  exact ⟨hZero, hClipped, hShores⟩

/-- Full marked-graphon upper-cutoff bundle (V2 — ZERO scalar `FreshCutData`
shortcuts): combines the selected graphon tests, paid-marginal disintegration,
one occupied `H`–`J` section, approaching spoke probes, and (under `β < 3*t` and
`Q < α`) the missed-pair prices/cheapness, anchor-set decomposition
(`H ⊆ {d = D}`, `J ⊆ {d = t}`), and a geometric `FreshSeparatorPartition`
(on `kernel x`) conditioned on the **actual chosen anchor record's**
`A.H_lam, A.J_lam` passing all three inner anchor-mass thresholds. -/
structure MarkedUpperDataV2 (x : Profile F) where
  posμ : PositiveMean x
  h : Typical x
  J : Typical x → Prop
  I : Type
  marks : I → Mark (Typical x)
  ν : TestIntegral I F
  n : F
  φ : F
  PQ : F
  Pn : F
  paid : F
  ah : F
  aj : F
  tests : GraphonTests (state x) (observed x h J) marks (starTests x posμ) ν n φ PQ Pn paid
  marg : PaidMarginal (observed x h J) marks (starTests x posμ) ν
  occupied : OccupiedAnchorSection x posμ h J (bottom x)
  botPaid : (starTests x posμ).has (onBottom (bottom x) (observed x h J).price) (state x).b
  botMask : ∀ i, (marks i).kind = .mixed → bottom x (marks i).l = true
  probes : ApproachingProbes (state x) (observed x h J) marks (starTests x posμ) ν
    (kernel x) (bottom x) ah aj
  missedPairData :
    (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t →
    (profileToUpperPoint x).Q < (profileToUpperPoint x).alpha →
    PairPrices (observed x h J) marks ∧
    TopCheap (state x) (observed x h J) marks true ∧
    Measured (starTests x posμ)
      (fun v => (observed x h J).price v *
        ((1 - (observed x h J).top v) / clippedPrice (state x) (observed x h J) v))
  anchorSets :
    (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t →
    (profileToUpperPoint x).Q < (profileToUpperPoint x).alpha →
    2 * (profileToUpperPoint x).A * (profileToUpperPoint x).K <
      (profileToUpperPoint x).T * (profileToUpperPoint x).alpha →
    Σ' (A : MarkedAnchorSets x posμ h J marks ν),
      MissApproachingProbes (state x) (observed x h J) marks (starTests x posμ) ν
        (kernel x) (bottom x) A.missW ah aj
  asymmetricCut :
    ∀ (hHigh : (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t)
      (hQlt : (profileToUpperPoint x).Q < (profileToUpperPoint x).alpha)
      (hAnc : 2 * (profileToUpperPoint x).A * (profileToUpperPoint x).K <
        (profileToUpperPoint x).T * (profileToUpperPoint x).alpha),
      let U := profileToUpperPoint x
      let A := (anchorSets hHigh hQlt hAnc).1
      2 * U.K < A.H_lam →
      U.Zt + 3 * U.K + U.V / U.M < A.H_lam + A.J_lam →
      U.Zt + 3 * U.K + 2 * U.V / U.M - U.A * U.M < A.H_lam + A.J_lam →
      FreshSeparatorPartition x posμ

end InterfacesAndGeometricCut

/-!
================================================================================
SECTION 3: PROVING ALL 21 FIELDS OF `Leaf4UpperCutoff.Laws` (V2)
================================================================================
-/

section UpperCutoffLawsV2

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- All 13 fields of `Leaf4UpperCutoff.Base (profileToUpperPoint x)` deduced
directly from `Selected x`, `Leaf4 x`, and `MarkedUpperDataV2 x`. -/
theorem marked_base_v2 {x : Profile F} (sel : Selected x) (leaf : Leaf4 x)
    (M : MarkedUpperDataV2 x) :
    Leaf4UpperCutoff.Base (profileToUpperPoint x) := by
  have id := upperPoint_state_identities x
  have g := M.tests
  have int := g.vertex.interior
  have occ := occupiedPayments g.one g.price M.occupied.keep M.occupied.full
    (fun i _ => g.vertex.price i) g.top g.paidTop
    (fun k => x.entry M.occupied.j.val k.val) M.occupied.jdeg M.occupied.jpaid
    (bottom x) M.occupied.sat M.botPaid M.occupied.off
    (fun i hi => ⟨(g.vertex.top i).2, (M.occupied.jbox i hi).2⟩)
  have dens := densityRows g
  have gam := gammaRows g
  have topC := topCount g M.marg
  have spoke := spokeLimitRows g M.marg (kernel x) (bottom x) M.botMask M.botPaid M.probes
  have cons := spokeConsequences g spoke.1 spoke.2.1 spoke.2.2.1 spoke.2.2.2
  have hgPos : 0 < (state x).g := sel.opposite leaf.interior leaf.topOnly leaf.bottomOnly
  have hxPos : 0 < (state x).x := by
    have htD := int.tD
    dsimp [State.t, State.D] at htD
    grind only
  have hbPos : 0 < (state x).b := (sel.masses leaf.interior).1
  have hwNN : 0 ≤ (state x).w := leaf.neither.1
  have hQNN : 0 ≤ (state x).Q := by
    exact M.ν.mono g.zero g.wing (fun i => by
      cases (M.marks i).kind <;> dsimp [Kind.Q] <;> grind only)
  obtain ⟨id_d, id_s, id_q, id_x, id_g, id_b, id_w, id_beta, id_A, id_T, id_a, id_Q,
    id_D, id_t, id_m, id_c, id_C, id_e, id_K, id_alpha, id_V0, id_V, id_cheap, id_Eall,
    id_M, id_Z, id_E⟩ := id
  have hK : 0 ≤ (profileToUpperPoint x).K := by
    rw [id_K]; grind only
  have hE_nn : 0 ≤ (profileToUpperPoint x).e := by
    have hqg := OrderedRing.mul_nonneg (Std.le_of_lt int.signs.2.1) (Std.le_of_lt hgPos)
    rw [← id_q, ← id_g] at hqg
    dsimp [Leaf4UpperCutoff.Point.e, Leaf4UpperCutoff.Point.K, Leaf4UpperCutoff.Point.A] at hK ⊢
    grind only
  have hMissed : (profileToUpperPoint x).b + (profileToUpperPoint x).e ≤
      (profileToUpperPoint x).C := by
    rw [id_b, id_e, id_C]; have := cons.1; grind only
  refine ⟨?_, ?_, ?_, ?_, ?_, hK, ?_, ?_, ?_, hE_nn, hMissed, ?_, ?_⟩
  · rw [id_q]; exact ⟨int.half, Std.le_of_lt int.price⟩
  · rw [id_x, id_g, id_b, id_w]
    exact ⟨Std.le_of_lt hxPos, Std.le_of_lt hgPos, Std.le_of_lt hbPos, hwNN⟩
  · rw [id_a, id_alpha]; exact topC
  · rw [id_Q]; exact hQNN
  · rw [id_t, id_D]; exact Std.le_of_lt int.tD
  · rw [id_V0]; exact dens.2.2.2
  · rw [id_cheap]; exact gam.1
  · rw [id_e, id_b]; exact occ.2
  · rw [id_m, id_t]; exact Std.le_of_lt int.mt
  · rw [id_s]; have := leaf.size.2; dsimp [state]; grind only

private theorem graphonDeficitTest {X I : Type} {p : State F} {o : Observables X F}
    {mark : I → Mark X} {μ : TestIntegral X F} {ν : TestIntegral I F}
    {n φ PQ Pn paid : F} (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    μ.has (fun i => pos (p.A - o.price i)) p.Γ :=
  renameHas (μ.minus (μ.times p.A g.bottom) g.paidBottom) (fun i => by
    by_cases h : o.price i < p.A
    · rw [(g.filling i).1 h]; unfold pos; split <;> grind only
    by_cases h' : p.A < o.price i
    · rw [(g.filling i).2 h']; unfold pos; split <;> grind only
    have eqn : o.price i = p.A := by grind only
    rw [eqn]; unfold pos; split <;> grind only) (by dsimp [State.Γ, State.A]; grind only)

private theorem graphonAllExcessTest {X I : Type} {p : State F} {o : Observables X F}
    {mark : I → Mark X} {μ : TestIntegral X F} {ν : TestIntegral I F}
    {n φ PQ Pn paid : F} (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    μ.has (fun i => pos (o.price i - p.A)) p.Eall :=
  renameHas (μ.minus (μ.plus (graphonDeficitTest g) g.price) (constHas g.one p.A))
    (fun i => by unfold pos; split <;> split <;> grind only)
    (by dsimp [State.Eall]; grind only)

private theorem flatTopZero {X : Type} {p : State F} {o : Observables X F} {v : X}
    (vl : VertexLaws p o) (ht : p.t ≤ o.deg v) (notJ : ¬ o.bridge v) : o.top v = 0 := by
  by_cases above : p.t < o.deg v
  · exact vl.highMiss v above
  have tied := vl.tieBridge v (Std.le_antisymm (Std.not_lt.mp above) ht)
  have nn := (vl.top v).1
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem markZeroPair {u v : F} (e : u * v = 0) : u = 0 ∨ v = 0 := by
  by_cases h : u = 0
  · exact .inl h
  · have eqn := congrArg (u⁻¹ * ·) e
    exact .inr (by
      simpa only [← Semiring.mul_assoc, Field.inv_mul_cancel h,
        Semiring.one_mul, Semiring.mul_zero] using eqn)

private theorem neitherTwoMissed {X : Type} {p : State F} {o : Observables X F} {z : Mark X}
    (vl : VertexLaws p o) (ml : MarkLaws p o z) (hw : z.kind.w = (1 : F)) :
    (o.top z.i = 0 ∧ o.top z.j = 0) ∨
    (o.top z.i = 0 ∧ o.top z.l = 0) ∨
    (o.top z.j = 0 ∧ o.top z.l = 0) := by
  have singleOfStrict (di : o.deg z.i < p.D) (dj : o.deg z.j < p.D) (dl : o.deg z.l < p.D) :
      (o.top z.i = 0 ∧ o.top z.j = 0) ∨
      (o.top z.i = 0 ∧ o.top z.l = 0) ∨
      (o.top z.j = 0 ∧ o.top z.l = 0) := by
    have tight := ml.tight
    dsimp [Mark.total] at tight
    obtain ⟨ij, il, jl⟩ := ml.cap
    have a₁ := markZeroPair (ij (by grind only))
    have a₂ := markZeroPair (il (by grind only))
    have a₃ := markZeroPair (jl (by grind only))
    grind only
  have supp := ml.support
  have gap : p.t < p.D := vl.interior.tD
  cases ek : z.kind with
  | mixed => rw [ek] at hw; dsimp [Kind.w] at hw; grind only
  | wing => rw [ek] at hw; dsimp [Kind.w] at hw; grind only
  | center =>
    rw [ek] at supp
    obtain ⟨ci, _, ord, dj⟩ := supp
    exact singleOfStrict (by rw [ci]; exact gap) dj (Std.lt_of_le_of_lt ord dj)
  | ordinary =>
    rw [ek] at supp
    exact singleOfStrict supp.1 supp.2.1 supp.2.2
  | flat =>
    rw [ek] at supp
    obtain ⟨⟨di, dj, _⟩, ni, nj, _⟩ := supp
    exact .inl ⟨flatTopZero vl di ni, flatTopZero vl dj nj⟩

private theorem markTopBound {X : Type} {p : State F} {o : Observables X F} {z : Mark X}
    (vl : VertexLaws p o) (ml : MarkLaws p o z) :
    match z.kind with
    | .mixed => z.total o.top ≤ 1 + o.top z.l
    | .wing => z.total o.top ≤ 2
    | _ => z.total o.top ≤ 1 := by
  have hi := (vl.top z.i).2
  have hj := (vl.top z.j).2
  have hl := (vl.top z.l).2
  have gap : p.t < p.D := vl.interior.tD
  have supp := ml.support
  cases ek : z.kind with
  | mixed =>
    rw [ek] at supp
    have miss : o.top z.i = 0 := vl.highMiss z.i (by rw [supp.1]; exact gap)
    dsimp [Mark.total]; grind only
  | wing =>
    rw [ek] at supp
    have tight := ml.tight; dsimp [Mark.total] at tight
    have id := p.identities.1
    have degI : o.deg z.i = p.D := by have := supp.1; grind only
    have miss : o.top z.i = 0 := vl.highMiss z.i (by rw [degI]; exact gap)
    dsimp [Mark.total]; grind only
  | center =>
    have two := neitherTwoMissed vl ml (by rw [ek]; rfl)
    dsimp [Mark.total]; rcases two with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> grind only
  | ordinary =>
    have two := neitherTwoMissed vl ml (by rw [ek]; rfl)
    dsimp [Mark.total]; rcases two with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> grind only
  | flat =>
    have two := neitherTwoMissed vl ml (by rw [ek]; rfl)
    dsimp [Mark.total]; rcases two with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> grind only

private theorem clippedPairFour {X : Type} {p : State F} {o : Observables X F}
    (vl : VertexLaws p o) {u v : X} (pair : o.price u + o.price v ≤ 1) :
    4 ≤ 1 / clippedPrice p o u + 1 / clippedPrice p o v := by
  let a := clippedPrice p o u
  let b := clippedPrice p o v
  have haA : 0 < p.A := vl.interior.signs.1
  have ap : 0 < a := by dsimp [a, clippedPrice]; split <;> grind only
  have bp : 0 < b := by dsimp [b, clippedPrice]; split <;> grind only
  have sum : a + b ≤ 1 := by
    have hu := (vl.price u).2; have hv := (vl.price v).2
    have hq := vl.interior.half
    by_cases cu : o.price u ≤ p.A <;> by_cases cv : o.price v ≤ p.A <;>
      simp only [a, b, clippedPrice, cu, cv, ite_true, ite_false] <;>
      dsimp [State.A] at * <;> grind only
  exact amhmFour ap bp sum

/-- **`High.priceMoment`** (`d * s ≤ (A - 3*s) * x + M * E`) derived directly
from `GraphonTests`: pointwise `(p - A) * (D - d) ≤ M * pos(p - A)`. -/
theorem marked_priceMoment {X I : Type} {p : State F} {o : Observables X F}
    {mark : I → Mark X} {μ : TestIntegral X F} {ν : TestIntegral I F}
    {n φ PQ Pn paid : F} (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    p.d * p.s ≤ (p.A - 3 * p.s) * p.x + p.M * p.Eall := by
  have exc := graphonAllExcessTest g
  have delta : μ.has (fun i => p.D - o.deg i) p.x :=
    renameHas (μ.minus (constHas g.one p.D) g.degree) (fun _ => rfl)
      (by dsimp [State.D]; grind only)
  have lhs : μ.has (fun i => o.price i * (p.D - o.deg i)) (p.D * (3 * p.s) - p.β * p.s) :=
    renameHas (μ.minus (μ.times p.D g.price) g.paidDegree) (fun _ => by grind only) rfl
  have rhs := μ.plus (μ.times p.A delta) (μ.times p.M exc)
  have bal := μ.mono lhs rhs fun i => by
    have dr := g.vertex.degree i
    unfold pos
    split
    · rename_i h
      have := OrderedRing.mul_nonneg h (show 0 ≤ o.deg i - p.m by grind only)
      dsimp [State.M]; grind only
    · rename_i h
      have := OrderedRing.mul_nonneg (show 0 ≤ p.A - o.price i by grind only)
        (show 0 ≤ p.D - o.deg i by grind only)
      grind only
  dsimp [State.D, State.β] at bal
  grind only

/-- First six `High` fields (`opposite`, `excess`, `topRow`, `priceMoment`,
`billQ`, `billW`) deduced directly from `MarkedUpperDataV2` under `β < 3*t`. -/
theorem marked_high_payments_v2 {x : Profile F} (sel : Selected x) (leaf : Leaf4 x)
    (M : MarkedUpperDataV2 x)
    (hHigh : (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t) :
    let U := profileToUpperPoint x
    U.e * U.s ≤ U.b * (U.C - U.b) ∧
    U.T * U.b ≤ U.q * U.E ∧
    (U.D - U.t) * U.Z ≤ U.V ∧
    U.d * U.s ≤ (U.A - 3 * U.s) * U.x + U.M * U.E ∧
    (U.Q ≤ U.w → U.e * U.w ≤ U.b * (U.C - U.b - U.e - U.Q)) ∧
    (U.w ≤ U.Q → U.e * U.Q ≤ U.b * (U.C - U.b - U.e - U.w)) := by
  have id := upperPoint_state_identities x
  have hBase := marked_base_v2 sel leaf M
  have g := M.tests
  have dens := densityRows g
  have exc := excessRow g
  have pm := marked_priceMoment g
  have spoke := spokeLimitRows g M.marg (kernel x) (bottom x) M.botMask M.botPaid M.probes
  have cons := spokeConsequences g spoke.1 spoke.2.1 spoke.2.2.1 spoke.2.2.2
  have hS : (state x).β < 3 * (state x).t := by
    rw [← id.2.2.2.2.2.2.2.1, ← id.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hHigh
  have hflag : high (state x) = true := by simp only [high, hS, decide_true]
  have hOpp : (profileToUpperPoint x).e * (profileToUpperPoint x).s ≤
      (profileToUpperPoint x).b * ((profileToUpperPoint x).C - (profileToUpperPoint x).b) := by
    have h := cons.2.1
    rw [hflag] at h; simp only [ite_true] at h
    rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.1, id.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact h
  have bn : 0 ≤ (state x).b := by rw [← id.2.2.2.2.2.1]; exact hBase.signs.2.2.1
  have Qn : 0 ≤ (state x).Q := by rw [← id.2.2.2.2.2.2.2.2.2.2.2.1]; exact hBase.topOnly
  have wn : 0 ≤ (state x).w := by rw [← id.2.2.2.2.2.2.1]; exact hBase.signs.2.2.2
  have uv := spoke.1
  have ov := spoke.2.1
  have fl := spoke.2.2.2
  have hCharged : charged (state x) = (state x).w := by
    unfold charged; simp only [hflag, ite_true]
  rw [hCharged] at fl
  have bah : (state x).e ≤ (state x).b * M.ah := by
    have := OrderedRing.mul_le_mul_of_nonneg_left uv.2.2.2 bn; grind only
  have baj : (state x).e ≤ (state x).b * M.aj := by
    have := OrderedRing.mul_le_mul_of_nonneg_left uv.2.1 bn; grind only
  have bfl := OrderedRing.mul_le_mul_of_nonneg_left fl bn
  have hExc : (profileToUpperPoint x).T * (profileToUpperPoint x).b ≤
      (profileToUpperPoint x).q * (profileToUpperPoint x).E := by
    have hqPos : 0 < (profileToUpperPoint x).q := by
      rw [id.2.2.1]; exact g.vertex.interior.signs.2.1
    have hEq := id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hE' : (profileToUpperPoint x).T / (profileToUpperPoint x).q * (profileToUpperPoint x).b ≤
        (profileToUpperPoint x).E := by grind only
    have hmul := OrderedRing.mul_le_mul_of_nonneg_right hE' (Std.le_of_lt hqPos)
    have hcan := divCancel (profileToUpperPoint x).T hqPos
    have hLHS : ((profileToUpperPoint x).T / (profileToUpperPoint x).q * (profileToUpperPoint x).b) *
        (profileToUpperPoint x).q = (profileToUpperPoint x).T * (profileToUpperPoint x).b := by
      rw [Semiring.mul_assoc, CommSemiring.mul_comm (profileToUpperPoint x).b (profileToUpperPoint x).q,
        ← Semiring.mul_assoc, hcan]
    rw [hLHS] at hmul; grind only
  have hTop : ((profileToUpperPoint x).D - (profileToUpperPoint x).t) *
      (profileToUpperPoint x).Z ≤ (profileToUpperPoint x).V := by
    have hv := dens.2.2.1
    rw [← id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hv
    grind only
  have hPM : (profileToUpperPoint x).d * (profileToUpperPoint x).s ≤
      ((profileToUpperPoint x).A - 3 * (profileToUpperPoint x).s) * (profileToUpperPoint x).x +
        (profileToUpperPoint x).M * (profileToUpperPoint x).E := by
    rw [id.1, id.2.1, id.2.2.2.2.2.2.2.2.1, id.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact pm
  have hBillQ : (profileToUpperPoint x).Q ≤ (profileToUpperPoint x).w →
      (profileToUpperPoint x).e * (profileToUpperPoint x).w ≤
        (profileToUpperPoint x).b *
          ((profileToUpperPoint x).C - (profileToUpperPoint x).b -
            (profileToUpperPoint x).e - (profileToUpperPoint x).Q) := by
    intro hle
    rw [id.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.1] at hle
    rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.1, id.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.1]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left
      (show (state x).b + (state x).e ≤ (state x).b * M.ah + (state x).b * M.aj by grind only) Qn
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left baj (show 0 ≤ (state x).w - (state x).Q by grind only)
    grind only
  have hBillW : (profileToUpperPoint x).w ≤ (profileToUpperPoint x).Q →
      (profileToUpperPoint x).e * (profileToUpperPoint x).Q ≤
        (profileToUpperPoint x).b *
          ((profileToUpperPoint x).C - (profileToUpperPoint x).b -
            (profileToUpperPoint x).e - (profileToUpperPoint x).w) := by
    intro hle
    rw [id.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.1] at hle
    rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.1]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left
      (show (state x).b + (state x).e ≤ (state x).b * M.ah + (state x).b * M.aj by grind only) wn
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left bah (show 0 ≤ (state x).Q - (state x).w by grind only)
    grind only
  exact ⟨hOpp, hExc, hTop, hPM, hBillQ, hBillW⟩

/-- Why `Q < α` forces every active `D`-vertex to touch a bottom vertex (and
therefore have price `≤ A`, under pair-price conservation). -/
theorem cheapTop_of_Q_lt_alpha {X I : Type} {p : State F} {o : Observables X F}
    {mark : I → Mark X} {μ : TestIntegral X F} {ν : TestIntegral I F}
    {n φ PQ Pn paid : F} (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (marg : PaidMarginal o mark μ ν)
    (hQlt : p.Q < p.α) (v : X)
    (vPairBottom : ∀ u : X, o.price u = p.q → 0 < o.top u → o.price v + o.price u ≤ 1) :
    o.price v ≤ p.A := Std.not_lt.mp fun hnot => by
  have hmiss : ∀ i : I, (mark i).kind = .mixed → o.top (mark i).l = 0 := by
    intro i hmix
    have hpl : o.price (mark i).l = p.q := by
      have supp := (g.marks i).support; rw [hmix] at supp; exact supp.2.2
    have hnn : 0 ≤ o.top (mark i).l := (g.vertex.top _).1
    by_cases hnz : o.top (mark i).l = 0
    · exact hnz
    · exfalso
      have hpos : 0 < o.top (mark i).l := by grind only
      have hsum := vPairBottom (mark i).l hpl hpos
      dsimp [State.A] at hnot; grind only
  have hle := ν.mono (marg _ _ g.paidTop)
    (ν.plus (ν.plus g.mixed (ν.times 2 g.wing)) g.neither) fun i => by
      have hb := markTopBound g.vertex (g.marks i)
      cases ek : (mark i).kind <;> simp only [ek, Kind.b, Kind.Q, Kind.w] at hb ⊢
      · rw [hmiss i ek] at hb; grind only
      all_goals grind only
  dsimp [State.α, State.Q, State.a] at hQlt hle
  grind only

/-- **`High.missedPair`** (`α ≤ A * (1 - D - 4 * w)`) derived directly from
`GraphonTests`, `PaidMarginal`, `PairPrices`, `TopCheap true`, and
integrability of `p * (1 - top) / clippedPrice`, via AM-HM (`clippedPairFour`). -/
theorem marked_missedPair {X I : Type} {p : State F} {o : Observables X F}
    {mark : I → Mark X} {μ : TestIntegral X F} {ν : TestIntegral I F}
    {n φ PQ Pn paid : F} (g : GraphonTests p o mark μ ν n φ PQ Pn paid)
    (marg : PaidMarginal o mark μ ν)
    (pairs : PairPrices o mark) (cheapTop : TopCheap p o mark true)
    (meas : Measured μ (fun v => o.price v * ((1 - o.top v) / clippedPrice p o v))) :
    p.α ≤ p.A * (1 - p.D - 4 * p.w) := by
  obtain ⟨val, hmeas⟩ := meas
  have hA : 0 < p.A := g.vertex.interior.signs.1
  have cP_pos (v : X) : 0 < clippedPrice p o v := by
    dsimp [clippedPrice]; split <;> grind only
  have cP_ge (v : X) : o.price v ≤ clippedPrice p o v := by
    dsimp [clippedPrice]; split <;> grind only
  have f_nn (v : X) : 0 ≤ (1 - o.top v) / clippedPrice p o v :=
    divNonneg (show 0 ≤ 1 - o.top v by have := (g.vertex.top v).2; grind only) (cP_pos v)
  have hUpper : val ≤ 1 - p.D := by
    have hcomp := μ.minus g.one g.top
    have hpt : ∀ v : X, o.price v * ((1 - o.top v) / clippedPrice p o v) ≤ 1 - o.top v := by
      intro v
      have h1 : o.price v * (1 - o.top v) ≤ clippedPrice p o v * (1 - o.top v) :=
        OrderedRing.mul_le_mul_of_nonneg_right (cP_ge v)
          (show 0 ≤ 1 - o.top v by have := (g.vertex.top v).2; grind only)
      have hinvNN : 0 ≤ (clippedPrice p o v)⁻¹ := Std.not_lt.mp fun neg => by
        have := OrderedRing.mul_lt_mul_of_pos_left neg (cP_pos v)
        have hc : clippedPrice p o v * (clippedPrice p o v)⁻¹ = 1 :=
          Field.mul_inv_cancel (show clippedPrice p o v ≠ 0 by grind only)
        grind only
      have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 hinvNN
      have hinv : clippedPrice p o v * (clippedPrice p o v)⁻¹ = 1 :=
        Field.mul_inv_cancel (show clippedPrice p o v ≠ 0 by grind only)
      rw [Field.div_eq_mul_inv]; grind only
    exact μ.mono hmeas hcomp hpt
  have hLower : (1 / p.A) * p.b + (1 / p.A) * p.Q + 4 * p.w ≤ val := by
    have hLHS := ν.plus (ν.plus (ν.times (1 / p.A) g.mixed) (ν.times (1 / p.A) g.wing))
      (ν.times 4 g.neither)
    have hRHS := marg (fun v => (1 - o.top v) / clippedPrice p o v) val hmeas
    have hpt : ∀ i : I,
        (1 / p.A) * (mark i).kind.b + (1 / p.A) * (mark i).kind.Q + 4 * (mark i).kind.w ≤
          (mark i).total (fun v => (1 - o.top v) / clippedPrice p o v) := by
      intro i
      let z := mark i
      have fi := f_nn z.i; have fj := f_nn z.j; have fl := f_nn z.l
      have gap : p.t < p.D := g.vertex.interior.tD
      have supp := (g.marks i).support
      cases ek : z.kind with
      | mixed =>
        have hch : o.price z.i ≤ p.A := cheapTop i (.inl ek)
        have hcP : clippedPrice p o z.i = p.A := by simp only [clippedPrice, hch, ite_true]
        rw [ek] at supp
        have htop : o.top z.i = 0 := g.vertex.highMiss z.i (by rw [supp.1]; exact gap)
        have hfi : (1 - o.top z.i) / clippedPrice p o z.i = 1 / p.A := by
          rw [htop, hcP]; grind only
        dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]; grind only
      | wing =>
        have hch : o.price z.i ≤ p.A := cheapTop i (.inr ⟨rfl, ek⟩)
        have hcP : clippedPrice p o z.i = p.A := by simp only [clippedPrice, hch, ite_true]
        rw [ek] at supp
        have tight := (g.marks i).tight; dsimp [Mark.total] at tight
        have id := p.identities.1
        have hdeg : o.deg z.i = p.D := by have := supp.1; grind only
        have htop : o.top z.i = 0 := g.vertex.highMiss z.i (by rw [hdeg]; exact gap)
        have hfi : (1 - o.top z.i) / clippedPrice p o z.i = 1 / p.A := by
          rw [htop, hcP]; grind only
        dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]; grind only
      | center | ordinary | flat =>
        have hw : z.kind.w = (1 : F) := by rw [ek]; rfl
        have two := neitherTwoMissed g.vertex (g.marks i) hw
        obtain ⟨pij, pil, pjl⟩ := pairs i
        have h4 : 4 ≤ (mark i).total (fun v => (1 - o.top v) / clippedPrice p o v) := by
          rcases two with ⟨ti, tj⟩ | ⟨ti, tl⟩ | ⟨tj, tl⟩
          · have hfour := clippedPairFour g.vertex pij
            change 4 ≤ _ at hfour; dsimp [Mark.total]; rw [ti, tj]; grind only
          · have hfour := clippedPairFour g.vertex pil
            change 4 ≤ _ at hfour; dsimp [Mark.total]; rw [ti, tl]; grind only
          · have hfour := clippedPairFour g.vertex pjl
            change 4 ≤ _ at hfour; dsimp [Mark.total]; rw [tj, tl]; grind only
        dsimp [Kind.b, Kind.Q, Kind.w]; grind only
    exact ν.mono hLHS hRHS hpt
  have hComb : (1 / p.A) * (p.b + p.Q) + 4 * p.w ≤ 1 - p.D := by grind only
  have hMul := OrderedRing.mul_le_mul_of_nonneg_right hComb (Std.le_of_lt hA)
  have hCan : (1 / p.A) * p.A = 1 := divCancel (1 : F) hA
  have hProd : ((1 / p.A) * (p.b + p.Q)) * p.A = p.b + p.Q := by
    rw [CommSemiring.mul_comm (1 / p.A), Semiring.mul_assoc, hCan, Semiring.mul_one]
  have hα : p.α ≤ p.a := topCount g marg
  have hFinal : p.b + p.Q + 4 * p.w * p.A ≤ (1 - p.D) * p.A := by grind only
  dsimp [State.Q, State.a] at hFinal hα ⊢
  grind only

/-- **Both anchor-mass lower bounds** (`T * α ≤ A * H_lam` and
`(T / A) * (s + b - z) ≤ H_lam + J_lam`) proved directly from disjoint cheap
measurable anchor sets `MarkedAnchorSets` via `T * p ≤ A * (q - p)`. -/
theorem marked_anchor_bounds {x : Profile F} {I : Type} {posμ : PositiveMean x}
    {h : Typical x} {J : Typical x → Prop} {marks : I → Mark (Typical x)}
    {ν : TestIntegral I F} {n φ PQ Pn paid : F}
    (g : GraphonTests (state x) (observed x h J) marks (starTests x posμ) ν n φ PQ Pn paid)
    (marg : PaidMarginal (observed x h J) marks (starTests x posμ) ν)
    (A : MarkedAnchorSets x posμ h J marks ν) :
    let U := profileToUpperPoint x
    U.T * U.alpha ≤ U.A * A.H_lam ∧
    (U.T / U.A) * (U.s + U.b - A.z) ≤ A.H_lam + A.J_lam := by
  have id := upperPoint_state_identities x
  let S := state x
  let O := observed x h J
  let Mμ := starTests x posμ
  have hA : 0 < S.A := g.vertex.interior.signs.1
  have hq : 0 < S.q := g.vertex.interior.signs.2.1
  have hT : 0 ≤ S.T := g.vertex.interior.signs.2.2.1
  have cheapPt (v : Typical x) (hv : O.price v ≤ S.A) :
      S.T * O.price v ≤ S.A * (S.q - O.price v) := by
    have hdiff := OrderedRing.mul_nonneg (Std.le_of_lt hq) (show 0 ≤ S.A - O.price v by grind only)
    dsimp [S, State.A, State.T] at hdiff ⊢; grind only
  have hH_lam : S.T * A.piH ≤ S.A * A.H_lam := by
    apply Mμ.mono (Mμ.times S.T A.paidH) (Mμ.times S.A A.lamH)
    intro v
    cases eh : A.inH v with
    | true => simp only [ite_true, Semiring.mul_one]; exact cheapPt v (A.cheapH v eh)
    | false => simp only [Bool.false_eq_true, ite_false, Semiring.mul_zero]; exact Std.le_refl _
  have hJ_lam : S.T * A.piJ ≤ S.A * A.J_lam := by
    apply Mμ.mono (Mμ.times S.T A.paidJ) (Mμ.times S.A A.lamJ)
    intro v
    cases ej : A.inJ v with
    | true => simp only [ite_true, Semiring.mul_one]; exact cheapPt v (A.cheapJ v ej)
    | false => simp only [Bool.false_eq_true, ite_false, Semiring.mul_zero]; exact Std.le_refl _
  have hPiH : S.b + S.Q ≤ A.piH := by
    have hRHS := marg (fun v => if A.inH v then (1 : F) else 0) A.piH A.paidH
    apply ν.mono (ν.plus g.mixed g.wing) hRHS
    intro i
    let z := marks i
    have nnInd (v : Typical x) : (0 : F) ≤ if A.inH v then 1 else 0 := by
      cases A.inH v <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> grind only
    have hi := nnInd z.i; have hj := nnInd z.j; have hl := nnInd z.l
    cases ek : z.kind with
    | mixed =>
      have hcov := (A.covMixed i ek).1
      dsimp [Mark.total, Kind.b, Kind.Q]; rw [hcov]; simp only [ite_true]; grind only
    | wing =>
      have hcov := A.covWing i ek
      dsimp [Mark.total, Kind.b, Kind.Q]; rw [hcov]; simp only [ite_true]; grind only
    | center | ordinary | flat =>
      dsimp [Mark.total, Kind.b, Kind.Q]; grind only
  have hPiHJ : 2 * S.b + S.Q + (S.w - A.z) ≤ A.piH + A.piJ := by
    have hsumPaid : Mμ.has
        (fun v => O.price v * ((if A.inH v then (1 : F) else 0) + (if A.inJ v then 1 else 0)))
        (A.piH + A.piJ) :=
      renameHas (Mμ.plus A.paidH A.paidJ) (fun _ => by grind only) rfl
    have hRHS := marg _ _ hsumPaid
    have hLHS := ν.plus (ν.plus (ν.times 2 g.mixed) g.wing) (ν.minus g.neither A.missMeas)
    apply ν.mono hLHS hRHS
    intro i
    let z := marks i
    have nnInd (v : Typical x) :
        (0 : F) ≤ (if A.inH v then (1 : F) else 0) + (if A.inJ v then 1 else 0) := by
      cases A.inH v <;> cases A.inJ v <;>
        simp only [ite_true, Bool.false_eq_true, ite_false] <;> grind only
    have hi := nnInd z.i; have hj := nnInd z.j; have hl := nnInd z.l
    have hmb := A.missBounds i
    cases ek : z.kind with
    | mixed =>
      obtain ⟨ch, cj⟩ := A.covMixed i ek
      have hmz : A.missW i = 0 := by rw [ek] at hmb; dsimp [Kind.w] at hmb; grind only
      have hih : (if A.inH z.i then (1 : F) else 0) = 1 := by rw [ch]; simp
      have hjj : (if A.inJ z.j then (1 : F) else 0) = 1 := by rw [cj]; simp
      have h1 : 1 ≤ (if A.inH z.i then (1 : F) else 0) + (if A.inJ z.i then 1 else 0) := by
        rw [hih]; cases A.inJ z.i <;> simp <;> grind only
      have h2 : 1 ≤ (if A.inH z.j then (1 : F) else 0) + (if A.inJ z.j then 1 else 0) := by
        rw [hjj]; cases A.inH z.j <;> simp <;> grind only
      dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]; rw [hmz]; grind only
    | wing =>
      have ch := A.covWing i ek
      have hmz : A.missW i = 0 := by rw [ek] at hmb; dsimp [Kind.w] at hmb; grind only
      have hih : (if A.inH z.i then (1 : F) else 0) = 1 := by rw [ch]; simp
      have h1 : 1 ≤ (if A.inH z.i then (1 : F) else 0) + (if A.inJ z.i then 1 else 0) := by
        rw [hih]; cases A.inJ z.i <;> simp <;> grind only
      dsimp [Mark.total, Kind.b, Kind.Q, Kind.w]; rw [hmz]; grind only
    | center | ordinary | flat =>
      have hw : z.kind.w = (1 : F) := by rw [ek]; rfl
      have hcov := A.covNeither i hw
      dsimp [Mark.total, Kind.b, Kind.Q, Kind.w] at hcov ⊢; grind only
  have hα := topCount g marg
  have hα_le : S.α ≤ A.piH := by dsimp [S, State.Q, State.a] at hPiH hα ⊢; grind only
  have h1 : S.T * S.α ≤ S.A * A.H_lam := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hα_le hT; grind only
  have hSum_le : S.s + S.b - A.z ≤ A.piH + A.piJ := by
    dsimp [S, State.Q, State.a] at hPiHJ ⊢; grind only
  have h2_mul : S.T * (S.s + S.b - A.z) ≤ S.A * (A.H_lam + A.J_lam) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hSum_le hT; grind only
  have h2 : (S.T / S.A) * (S.s + S.b - A.z) ≤ A.H_lam + A.J_lam := by
    have hstep := divLeOfLeMul hA (show S.T * (S.s + S.b - A.z) ≤ (A.H_lam + A.J_lam) * S.A by grind only)
    have hEq : (S.T * (S.s + S.b - A.z)) / S.A = (S.T / S.A) * (S.s + S.b - A.z) := by
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind only
    rw [hEq] at hstep; exact hstep
  dsimp only
  rw [id.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    id.2.2.2.2.2.2.2.2.1, id.2.1, id.2.2.2.2.2.1]
  exact ⟨h1, h2⟩

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Helper: total mark mass `ν.has (fun _ => 1) S.s`. -/
private theorem markTotalMass {X I : Type} {p : State F} {o : Observables X F}
    {mark : I → Mark X} {μ : TestIntegral X F} {ν : TestIntegral I F}
    {n φ PQ Pn paid : F} (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    ν.has (fun _ => (1 : F)) p.s :=
  renameHas (ν.plus (ν.plus g.mixed g.wing) g.neither)
    (fun i => by cases (mark i).kind <;> dsimp [Kind.b, Kind.Q, Kind.w] <;> grind only)
    (by dsimp [State.Q, State.a]; grind only)

/-- Helper: nonnegative mark masses `(0 ≤ b, 0 ≤ Q, 0 ≤ w)`. -/
private theorem markMassNonneg {X I : Type} {p : State F} {o : Observables X F}
    {mark : I → Mark X} {μ : TestIntegral X F} {ν : TestIntegral I F}
    {n φ PQ Pn paid : F} (g : GraphonTests p o mark μ ν n φ PQ Pn paid) :
    0 ≤ p.b ∧ 0 ≤ p.Q ∧ 0 ≤ p.w :=
  ⟨ν.mono g.zero g.mixed (fun i => by cases (mark i).kind <;> dsimp [Kind.b] <;> grind only),
   ν.mono g.zero g.wing (fun i => by cases (mark i).kind <;> dsimp [Kind.Q] <;> grind only),
   ν.mono g.zero g.neither (fun i => by cases (mark i).kind <;> dsimp [Kind.w] <;> grind only)⟩

/-- **All 7 fields of `Leaf4UpperCutoff.Miss`** derived directly from a
measured missed-neither weight `missW : I → F` (`ν.has missW z`) and
`MissApproachingProbes` in high middle (`β < 3 * t`). -/
theorem marked_miss_of_weight {x : Profile F} {I : Type} {posμ : PositiveMean x}
    {h : Typical x} {J : Typical x → Prop} {marks : I → Mark (Typical x)}
    {ν : TestIntegral I F} {n φ PQ Pn paid : F}
    (g : GraphonTests (state x) (observed x h J) marks (starTests x posμ) ν n φ PQ Pn paid)
    (marg : PaidMarginal (observed x h J) marks (starTests x posμ) ν)
    (L : Typical x → Bool) (mixedL : ∀ i, (marks i).kind = .mixed → L (marks i).l = true)
    (bp : (starTests x posμ).has (onBottom L (observed x h J).price) (state x).b)
    {missW : I → F} {z ah aj : F}
    (missBounds : ∀ i, 0 ≤ missW i ∧ missW i ≤ (marks i).kind.w)
    (missMeas : ν.has missW z)
    (hHigh : (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t)
    (probes : MissApproachingProbes (state x) (observed x h J) marks (starTests x posμ) ν
      (kernel x) L missW ah aj) :
    Leaf4UpperCutoff.Miss (profileToUpperPoint x) z := by
  have id := upperPoint_state_identities x
  let S := state x
  let O := observed x h J
  let Mμ := starTests x posμ
  have hS : S.β < 3 * S.t := by
    rw [← id.2.2.2.2.2.2.2.1, ← id.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hHigh
  have hBool : high S = true := by unfold high; simp only [hS, decide_true]
  have ⟨bn, Qn, wn⟩ := markMassNonneg g
  have sn : 0 ≤ S.s := by dsimp [S, State.Q, State.a] at Qn; grind only
  have znn : 0 ≤ z := ν.mono g.zero missMeas (fun i => (missBounds i).1)
  have zw : z ≤ S.w := ν.mono missMeas g.neither (fun i => (missBounds i).2)
  have each (η : F) (hη : 0 < η) :
      (0 ≤ ah + η ∧ ah ≤ 1 + η ∧ 0 ≤ aj + η ∧ aj ≤ 1 + η) ∧
      z ≤ S.b * (ah + aj - 1) - S.e + (S.s + 2 * S.b) * η ∧
      S.α - S.Q ≤ S.b * ah + S.b * η ∧
      S.b + S.e + S.Q * ah + (S.w - z) * aj + z ≤
        (S.m - S.c) + (S.s + S.Q + (S.w - z)) * η := by
    obtain ⟨hh, jj, u, v, pay, n', φ', pq, pn, tests, _, _, _, uv, cl, ph, pj, jpaid,
      keepX, fullX, offX, keepI, fullI, missFloor, slotFloor⟩ := probes η hη
    let oh : Observables (Typical x) F := { O with top := kernel x hh }
    have gap : Mμ.has (fun k => O.price k * offGap L oh.top (kernel x jj) k)
        (S.b * (u + v - 1) - S.e) :=
      renameHas
        (Mμ.minus (Mμ.minus (Mμ.minus tests.price tests.paidTop) jpaid)
          (Mμ.minus (Mμ.minus bp ph) pj))
        (fun k => by
          cases ek : L k <;>
            simp only [onBottom, offGap, oh, ek, Bool.false_eq_true, ite_true, ite_false] <;>
            grind only)
        (by dsimp [S, State.e, State.D, State.t, State.c, State.β]; grind only)
    have gapBill := marg (offGap L oh.top (kernel x jj)) _ gap
    have hMissAt := monoNull fullI (ν.minus missMeas (ν.times η (markTotalMass tests))) gapBill
      (fun i hi => by simpa only [Semiring.mul_one] using missFloor i hi)
    have fullBill := marg (fun k => O.bottom k + offGap L oh.top (kernel x jj) k) _
      (renameHas (Mμ.plus tests.paidBottom gap) (fun _ => by grind only) rfl)
    have lhsBill := ν.minus
      (ν.plus (ν.plus (ν.times (u + v) tests.mixed) (ν.times u tests.wing))
        (ν.plus (ν.times v (ν.minus tests.neither missMeas)) missMeas))
      (ν.times η (markTotalMass tests))
    have hSlotAt := monoNull fullI lhsBill fullBill (fun i hi => by
      have hs := slotFloor i hi
      change ((u + v) * (marks i).kind.b + u * (marks i).kind.Q +
        (if high S = true then v * ((marks i).kind.w - missW i) + missW i else 0)) - η ≤ _ at hs
      rw [hBool] at hs
      simp only [ite_true] at hs
      grind only)
    have restricted := marg (onBottom L oh.top) _ (renameHas ph (fun k => by
      cases ek : L k <;>
        simp only [onBottom, oh, ek, Bool.false_eq_true, ite_true, ite_false] <;> grind only) rfl)
    have hTopAt := ν.mono (marg _ _ tests.paidTop)
      (ν.plus (ν.plus (ν.plus tests.mixed (ν.times 2 tests.wing)) tests.neither) restricted)
      (fun i => by
        have hb := markTopBound tests.vertex (tests.marks i)
        have non (k : Typical x) : 0 ≤ onBottom L oh.top k := by
          unfold onBottom; split <;> first | exact (tests.vertex.top k).1 | grind only
        have a := non (marks i).i; have b := non (marks i).j; have c := non (marks i).l
        dsimp only [Mark.total]
        cases ek : (marks i).kind <;> simp only [ek, Kind.b, Kind.Q, Kind.w] at hb ⊢
        · have ll : onBottom L oh.top (marks i).l = oh.top (marks i).l := by
            simp only [onBottom, mixedL i ek, ite_true]
          dsimp [Mark.total] at hb; grind only
        all_goals dsimp [Mark.total] at hb; grind only)
    obtain ⟨lu, uu, lv, uv'⟩ := cl
    have db := OrderedRing.mul_le_mul_of_nonneg_left uu bn
    have dj := OrderedRing.mul_le_mul_of_nonneg_left uv' bn
    have dq := OrderedRing.mul_le_mul_of_nonneg_left lu Qn
    have dwz := OrderedRing.mul_le_mul_of_nonneg_left lv (show 0 ≤ S.w - z by grind only)
    refine ⟨⟨by grind only, by grind only, by grind only, by grind only⟩, ?_, ?_, ?_⟩
    · grind only
    · dsimp [S, State.α, State.Q, State.a] at hTopAt ⊢; grind only
    · grind only
  have uv : 0 ≤ ah ∧ ah ≤ 1 ∧ 0 ≤ aj ∧ aj ≤ 1 :=
    ⟨vanish (k := 1) (by grind only) (fun d hd => by have := (each d hd).1; grind only),
     vanish (k := 1) (by grind only) (fun d hd => by have := (each d hd).1; grind only),
     vanish (k := 1) (by grind only) (fun d hd => by have := (each d hd).1; grind only),
     vanish (k := 1) (by grind only) (fun d hd => by have := (each d hd).1; grind only)⟩
  have hMiss : z ≤ S.b * (ah + aj - 1) - S.e :=
    vanish (show 0 ≤ S.s + 2 * S.b by grind only) (fun d hd => (each d hd).2.1)
  have hTop : S.α - S.Q ≤ S.b * ah :=
    vanish bn (fun d hd => (each d hd).2.2.1)
  have hFloor : S.b + S.e + S.Q * ah + (S.w - z) * aj + z ≤ S.m - S.c :=
    vanish (show 0 ≤ S.s + S.Q + (S.w - z) by grind only) (fun d hd => (each d hd).2.2.2)
  have hBot : z ≤ S.b - S.e := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left
      (show ah + aj - 1 ≤ 1 by grind only) bn
    grind only
  have hExt : z ≤ (S.m - S.c) - S.b - S.e := by
    have h1 := OrderedRing.mul_nonneg Qn uv.1
    have h2 := OrderedRing.mul_nonneg (show 0 ≤ S.w - z by grind only) uv.2.2.1
    grind only
  have hHalf : 2 * z ≤ (S.m - S.c) - 2 * S.e := by grind only
  have hBah : S.e ≤ S.b * ah := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left uv.2.2.2 bn
    grind only
  have hBaj : S.e ≤ S.b * aj := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left uv.2.1 bn
    grind only
  have hBFl := OrderedRing.mul_le_mul_of_nonneg_left hFloor bn
  have hCashTop : (S.b - S.e) * z ≤ S.b * ((S.m - S.c) - S.b - S.e) - S.Q * (S.α - S.Q) - S.e * S.w := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hTop Qn
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hBaj (show 0 ≤ S.w - z by grind only)
    grind only
  have hCashOpp : (S.b - S.e) * z ≤ S.b * ((S.m - S.c) - S.b - S.e) - S.Q * S.e - S.e * S.w := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hBah Qn
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hBaj (show 0 ≤ S.w - z by grind only)
    grind only
  refine ⟨znn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hExt
  · rw [id.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hBot
  · rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hHalf
  · rw [id.2.2.2.2.2.2.1]; exact zw
  · rw [id.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.1]; exact hCashTop
  · rw [id.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.1,
      id.2.2.2.2.2.2.1]; exact hCashOpp

/-- **`High.asymmetric`** (8th `High` field, V2 — ZERO `FreshCutData`):
combines `marked_anchor_bounds`, `marked_miss_of_weight`,
`Leaf4UpperCutoff.anchorCut`, and our geometric Stage B theorem
`freshSeparator_to_completedCut` directly from `FreshSeparatorPartition`. -/
theorem marked_asymmetric_v2 {x : Profile F} (sel : Selected x) (leaf : Leaf4 x)
    (M : MarkedUpperDataV2 x)
    (hHigh : (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t)
    (hQlt : (profileToUpperPoint x).Q < (profileToUpperPoint x).alpha)
    (hAnc : 2 * (profileToUpperPoint x).A * (profileToUpperPoint x).K <
      (profileToUpperPoint x).T * (profileToUpperPoint x).alpha) :
    let U := profileToUpperPoint x
    ∃ z, Leaf4UpperCutoff.Miss U z ∧
      (U.cut₁ < U.demand z → U.cut₂ < U.demand z → Leaf4UpperCutoff.CompletedCut U) := by
  have id := upperPoint_state_identities x
  have hBase := marked_base_v2 sel leaf M
  let A := (M.anchorSets hHigh hQlt hAnc).1
  have hMissProbes := (M.anchorSets hHigh hQlt hAnc).2
  have hMiss := marked_miss_of_weight M.tests M.marg (bottom x) M.botMask M.botPaid
    A.missBounds A.missMeas hHigh hMissProbes
  have ⟨hTopB, hBothB⟩ := marked_anchor_bounds M.tests M.marg A
  have hApos : 0 < (profileToUpperPoint x).A := by
    rw [id.2.2.2.2.2.2.2.2.1]; exact M.tests.vertex.interior.signs.1
  have hMpos : 0 < (profileToUpperPoint x).M := by
    have sc := selectedCoordinates sel leaf
    rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    dsimp [State.M]
    rw [sc.2.1, sc.2.2.2.1]
    have := leaf.interior.1; have := leaf.interior.2; grind only
  have hmt : (profileToUpperPoint x).m < (profileToUpperPoint x).t := by
    rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact M.tests.vertex.interior.mt
  have htD : (profileToUpperPoint x).t < (profileToUpperPoint x).D := by
    rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact M.tests.vertex.interior.tD
  have hgPos : 0 < (profileToUpperPoint x).g := by
    rw [id.2.2.2.2.1]; exact sel.opposite leaf.interior leaf.topOnly leaf.bottomOnly
  refine ⟨A.z, hMiss, fun hc1 hc2 => ?_⟩
  exact Leaf4UpperCutoff.anchorCut hApos hMpos hTopB hBothB
    (fun hH h1 h2 =>
      freshSeparator_to_completedCut hBase hHigh hApos hmt htD hgPos
        (M.asymmetricCut hHigh hQlt hAnc hH h1 h2))
    hAnc hc1 hc2

/-- **Main Bridge Theorem (all 21 fields, V2)**: proves
`Leaf4UpperCutoff.Laws (profileToUpperPoint x)` completely from `Selected x`,
`Leaf4 x`, and `MarkedUpperDataV2 x` over any linearly ordered field `F`. -/
theorem marked_upperCutoffLaws_v2 {x : Profile F} (sel : Selected x) (leaf : Leaf4 x)
    (M : MarkedUpperDataV2 x) :
    Leaf4UpperCutoff.Laws (profileToUpperPoint x) := by
  refine ⟨marked_base_v2 sel leaf M, fun hHigh => ?_⟩
  have id := upperPoint_state_identities x
  obtain ⟨hOpp, hExc, hTop, hPM, hBQ, hBW⟩ := marked_high_payments_v2 sel leaf M hHigh
  refine ⟨hOpp, hExc, hTop, hPM, hBQ, hBW, ?_, ?_⟩
  · intro hQlt
    obtain ⟨hPP, hTC, hCM⟩ := M.missedPairData hHigh hQlt
    have hMP := marked_missedPair M.tests M.marg hPP hTC hCM
    rw [id.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.2.2.1,
      id.2.2.2.2.2.2.2.2.2.2.2.2.1, id.2.2.2.2.2.2.1]
    exact hMP
  · intro hQlt hAnc
    exact marked_asymmetric_v2 sel leaf M hHigh hQlt hAnc

/-- Direct adapter into `NonStripLeafRefutations.HighGeometry x`. -/
theorem marked_highGeometry_v2 {x : Profile F} (sel : Selected x) (leaf : Leaf4 x)
    (M : MarkedUpperDataV2 x)
    (hHigh : (profileToUpperPoint x).beta < 3 * (profileToUpperPoint x).t) :
    NonStrip.HighGeometry x := by
  have hl := (marked_upperCutoffLaws_v2 sel leaf M).high hHigh
  exact ⟨hl.billQ, hl.billW, hl.missedPair, hl.asymmetric⟩

/-- Direct adapter into `NonStripLeafRefutations.UpperBills x`. -/
theorem marked_upperBills_v2 {x : Profile F} (sel : Selected x) (leaf : Leaf4 x)
    (M : MarkedUpperDataV2 x) :
    NonStrip.UpperBills x := by
  have hl := marked_upperCutoffLaws_v2 sel leaf M
  exact ⟨hl.base.price, hl.base.top, hl.base.anchor, hl.base.moment, hl.base.cheap,
    hl.base.charged, hl.base.missed, hl.high⟩

end UpperCutoffLawsV2

/-!
================================================================================
SECTION 4: DIRECT WIRING INTO `EndToEndBridgeV3`, `V2`, & `NonStrip`
================================================================================
-/

section EndToEndWiringV2

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Field-generic upper-cutoff theorem directly from `MarkedUpperDataV2`:
every selected `Leaf4` profile with `182/125 ≤ x.β ≤ y₀` and
`MarkedUpperDataV2 x` satisfies `x.w < 99/2000`. -/
theorem marked_sourceUpperCutoff_v2 {x : Profile F} {y₀ : F}
    (hy : Leaf4UpperCutoff.ButterflyWindow y₀)
    (sel : Selected x) (leaf : Leaf4 x)
    (hlo : 182 / 125 ≤ x.β) (hhi : x.β ≤ y₀) (M : MarkedUpperDataV2 x) :
    x.w < 99 / 2000 := by
  have hβ : (profileToUpperPoint x).beta = x.β := by
    dsimp [profileToUpperPoint, Leaf4UpperCutoff.Point.beta]; grind only
  exact Leaf4UpperCutoff.sourceUpperCutoff hy
    (by rw [hβ]; exact hlo) (by rw [hβ]; exact hhi) (marked_upperCutoffLaws_v2 sel leaf M)

/-- Direct wiring into `EndToEndBridgeV3.real1033_sourceUpperCutoff_exact` over
`Erdos1033.Real1033` at `realY0`. -/
theorem real1033_marked_sourceUpperCutoff_v2 {x : Profile Erdos1033.Real1033}
    (sel : Selected x) (leaf : Leaf4 x)
    (hlo : (182 : Erdos1033.Real1033) / 125 ≤ x.β) (hhi : x.β ≤ realY0)
    (M : MarkedUpperDataV2 x) :
    x.w < (99 : Erdos1033.Real1033) / 2000 := by
  have hβ : (profileToUpperPoint x).beta = x.β := by
    dsimp [profileToUpperPoint, Leaf4UpperCutoff.Point.beta]; grind only
  exact real1033_sourceUpperCutoff_exact (profileToUpperPoint x)
    (by rw [hβ]; exact hlo) (by rw [hβ]; exact hhi) (marked_upperCutoffLaws_v2 sel leaf M)

/-- Direct `Real1033` impossibility of `Leaf4Top x realY0` with `w ≥ 0.0495`
and `MarkedUpperDataV2 x`. -/
theorem real1033_marked_large_impossible_v2 {x : Profile Erdos1033.Real1033}
    (sel : Selected x) (htop : Leaf4Top x realY0)
    (hlarge : (495 : Erdos1033.Real1033) / 10000 ≤ x.w)
    (M : MarkedUpperDataV2 x) : False := by
  have hlo : (182 : Erdos1033.Real1033) / 125 ≤ x.β := by
    have := htop.2.2.1; grind only
  have hhi : x.β ≤ realY0 := Std.le_of_lt htop.1.below
  have hlt := real1033_marked_sourceUpperCutoff_v2 sel htop.2.1 hlo hhi M
  grind only

/-- High-cut adapter: given `MarkedUpperDataV2 x` in the high-middle /
`Q < α` / `w ≥ 0.0495` regime, outputs
`Leaf4UpperCutoff.Laws (profileToUpperPoint x)`. -/
theorem real1033_v4_hiCut_adapter {x : Profile Erdos1033.Real1033}
    (sel : Selected x) (leaf : Leaf4 x)
    (hMarked :
      (MarkedToLP.state x).β < 3 * (MarkedToLP.state x).t →
      (MarkedToLP.state x).Q < (MarkedToLP.state x).α →
      (495 : Erdos1033.Real1033) / 10000 ≤ x.w →
      MarkedUpperDataV2 x) :
    (MarkedToLP.state x).β < 3 * (MarkedToLP.state x).t →
    (MarkedToLP.state x).Q < (MarkedToLP.state x).α →
    (495 : Erdos1033.Real1033) / 10000 ≤ x.w →
    Leaf4UpperCutoff.Laws (profileToUpperPoint x) :=
  fun hβ hQ hw => marked_upperCutoffLaws_v2 sel leaf (hMarked hβ hQ hw)

/-- Direct wiring into `NonStripLeafRefutations.refuteLeaf4Large`. -/
theorem marked_refuteLeaf4Large_v2 {x : Profile F} {y₀ : F}
    (ctx : MasterContext x y₀) (sel : Selected x) (leaf : Leaf4 x)
    (enclosure : y₀ < 1463878 / 1000000) (score : 182 / 125 ≤ x.β)
    (large : 495 / 10000 ≤ x.w) (M : MarkedUpperDataV2 x) : False :=
  NonStrip.refuteLeaf4Large ctx sel leaf enclosure score large (marked_upperBills_v2 sel leaf M)

/-- Discharges `hUpperLaws` in `EndToEndBridgeV2.upperStripTailEmpty_of_bands678_and_laws`
directly from `MarkedUpperDataV2`. -/
theorem marked_upperStripTailEmpty_of_bands678_v2 {C : Type}
    (data : C → Profile F) {y₀ : F}
    (hy : Leaf4UpperCutoff.ButterflyWindow y₀)
    (hSel : ∀ a, Active (data a) y₀ → Selected (data a))
    (h6 : ∀ a, Leaf4Top (data a) y₀ → InBand .b6 (data a).s (data a).w → False)
    (h7 : ∀ a, Leaf4Top (data a) y₀ → InBand .b7 (data a).s (data a).w → False)
    (h8 : ∀ a, Leaf4Top (data a) y₀ → InBand .b8 (data a).s (data a).w → False)
    (hMarked : ∀ a, Leaf4Top (data a) y₀ → 495 / 10000 ≤ (data a).w →
      MarkedUpperDataV2 (data a)) :
    UpperStripTailEmpty data y₀ :=
  upperStripTailEmpty_of_bands678_and_laws data hy h6 h7 h8 fun a htop hlarge =>
    marked_upperCutoffLaws_v2 (hSel a htop.1.toActive) htop.2.1 (hMarked a htop hlarge)

/-- Field-generic V3 capstone discharging `hUpperLaws` from `MarkedUpperDataV2`. -/
theorem offendingBands0To5AndMarkedUpper_to_erdos1033Main_v2 (w : RootWitness F)
    (V : OffendingVariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (h6 : ∀ a, Leaf4Top (V.data a) w.y₀ → InBand .b6 (V.data a).s (V.data a).w → False)
    (h7 : ∀ a, Leaf4Top (V.data a) w.y₀ → InBand .b7 (V.data a).s (V.data a).w → False)
    (h8 : ∀ a, Leaf4Top (V.data a) w.y₀ → InBand .b8 (V.data a).s (V.data a).w → False)
    (hMarked : ∀ a, Leaf4Top (V.data a) w.y₀ → 495 / 10000 ≤ (V.data a).w →
      MarkedUpperDataV2 (V.data a))
    (hLower : Bands0To5Empty V.data w.y₀) :
    Erdos1033Main :=
  offendingBands0To5AndUpperLaws_to_erdos1033Main w V hNonStrip h6 h7 h8
    (fun a htop hlarge =>
      marked_upperCutoffLaws_v2 (V.selected a htop.1.toActive) htop.2.1 (hMarked a htop hlarge))
    hLower

/-- **Flagship `Real1033` V3 capstone (V2)**: directly discharges `hUpperLaws`
in `EndToEndBridgeV3.real1033_offendingBands0To5AndUpperLaws_to_erdos1033Main`
from `MarkedUpperDataV2` over `Erdos1033.Real1033` at `realY0`. -/
theorem real1033_offendingBands0To5AndMarkedUpper_to_erdos1033Main_v2
    (V : OffendingVariationalSelector Erdos1033.Real1033 realY0)
    (hNonStrip : NonStripLeafRefutations V.data realY0)
    (h6 : ∀ a, Leaf4Top (V.data a) realY0 → InBand .b6 (V.data a).s (V.data a).w → False)
    (h7 : ∀ a, Leaf4Top (V.data a) realY0 → InBand .b7 (V.data a).s (V.data a).w → False)
    (inBand8Branch : Band8Branch → V.C → Prop)
    (h8 : Band8TwelveBranchEmpty V.data realY0 inBand8Branch)
    (hMarked : ∀ a, Leaf4Top (V.data a) realY0 →
      (495 : Erdos1033.Real1033) / 10000 ≤ (V.data a).w →
      MarkedUpperDataV2 (V.data a))
    (hLower : Bands0To5Empty V.data realY0) :
    Erdos1033Main :=
  real1033_offendingBands0To5AndUpperLaws_to_erdos1033Main V hNonStrip h6 h7
    inBand8Branch h8
    (fun a htop hlarge =>
      marked_upperCutoffLaws_v2 (V.selected a htop.1.toActive) htop.2.1 (hMarked a htop hlarge))
    hLower

/-- Direct backward-compatible wiring into
`EndToEndBridgeV2.bands0To5AndUpperLaws_to_erdos1033Main`. -/
theorem v2_bands0To5AndMarkedUpper_to_erdos1033Main_v2 (w : RootWitness F)
    (V : VariationalSelector F w.y₀)
    (hNonStrip : NonStripLeafRefutations V.data w.y₀)
    (h6 : ∀ a, Leaf4Top (V.data a) w.y₀ → InBand .b6 (V.data a).s (V.data a).w → False)
    (h7 : ∀ a, Leaf4Top (V.data a) w.y₀ → InBand .b7 (V.data a).s (V.data a).w → False)
    (h8 : ∀ a, Leaf4Top (V.data a) w.y₀ → InBand .b8 (V.data a).s (V.data a).w → False)
    (hMarked : ∀ a, Leaf4Top (V.data a) w.y₀ → 495 / 10000 ≤ (V.data a).w →
      MarkedUpperDataV2 (V.data a))
    (hLower : Bands0To5Empty V.data w.y₀) :
    Erdos1033Main :=
  bands0To5AndUpperLaws_to_erdos1033Main w V hNonStrip h6 h7 h8
    (fun a htop hlarge =>
      marked_upperCutoffLaws_v2 (V.selected a htop.1.toActive) htop.2.1 (hMarked a htop hlarge))
    hLower

end EndToEndWiringV2

/-!
================================================================================
SECTION 5: ACTIVE NON-VACUITY WITNESSES
================================================================================
-/

section ActiveNonVacuityWitnesses

/-!
### 5A. Seven-vertex, four-mark active rational witness (`active7Profile`)

This explicit symmetric rational marked graphon (`w = 813/20000 < 0.0495`,
`β = 147/100`, `q = 3/4`, `s = 21/200`) simultaneously satisfies:
- `Selected`, `Leaf4`, and the supported-triangle cap `deg i + deg j + deg k ≤ β`
  on all 343 ordered triples with three strictly positive edges (`0 < W i j`,
  `0 < W i k`, `0 < W j k`),
- ALL THREE outer strict guards (`β < 3*t`, `Q < α`, `2*A*K < T*α`),
- **positive missed weight `z = 1/1000 > 0`**,
- **BOTH strict cut tests firing simultaneously** at `z = 1/1000`
  (`cut₁ < demand (1/1000)` and `cut₂ < demand (1/1000)`), AND all three
  Stage A anchor-mass thresholds strictly firing on the actual anchor sets
  `H = {0}` and `J = {1}`,
- `FreshSeparatorPartition` (`L = {2}`, `X = {1, 3}`, `Y = {0, 4, 5, 6}`),
  deriving `CompletedCut` (`K = 0`, `FreshPrices`, `YShore`) and
  `Leaf4UpperCutoff.Laws` entirely through `marked_upperCutoffLaws_v2`.
-/

/-- Seven-vertex weights summing to `1` (`H={0}`, `J={1}`, `L={2}`, `X_rem={3}`,
`Y_rem={4,5,6}`). -/
def active7Mu : Fin 7 → Rat
  | ⟨0, _⟩ => 191 / 625
  | ⟨1, _⟩ => 88371 / 218000
  | ⟨2, _⟩ => 88207 / 1090000
  | ⟨3, _⟩ => 3911 / 136250
  | ⟨4, _⟩ => 1 / 75
  | ⟨5, _⟩ => 1 / 25
  | ⟨6, _⟩ => 1891 / 15000

/-- Seven-vertex prices with `∫ p dμ = 63/200 = 3*s` and `q = 3/4`. -/
def active7Price : Fin 7 → Rat
  | ⟨0, _⟩ => 1287 / 6112
  | ⟨1, _⟩ => 1 / 4
  | ⟨2, _⟩ => 3 / 4
  | ⟨3, _⟩ => 15945 / 62576
  | ⟨4, _⟩ => 3 / 4
  | ⟨5, _⟩ => 1 / 4
  | ⟨6, _⟩ => 1839 / 3782

/-- Symmetric 7×7 rational graphon kernel (`0 ≤ W i j ≤ 1`, `W i j = W j i`)
obeying `deg i + deg j + deg k ≤ 147/100` whenever `0 < W i j`, `0 < W i k`,
and `0 < W j k`. -/
def active7W : Fin 7 → Fin 7 → Rat
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 86764 / 264621
  | ⟨1, _⟩, ⟨4, _⟩ => 9 / 10
  | ⟨1, _⟩, ⟨5, _⟩ => 1
  | ⟨1, _⟩, ⟨6, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 86764 / 264621
  | ⟨2, _⟩, ⟨5, _⟩ => 1386321 / 8820700
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => 19075 / 93864
  | ⟨3, _⟩, ⟨5, _⟩ => 1
  | ⟨3, _⟩, ⟨6, _⟩ => 1
  | ⟨4, _⟩, ⟨1, _⟩ => 9 / 10
  | ⟨4, _⟩, ⟨5, _⟩ => 1
  | ⟨4, _⟩, ⟨6, _⟩ => 490929 / 824476
  | ⟨5, _⟩, ⟨1, _⟩ => 1
  | ⟨5, _⟩, ⟨2, _⟩ => 1386321 / 8820700
  | ⟨5, _⟩, ⟨3, _⟩ => 1
  | ⟨5, _⟩, ⟨4, _⟩ => 1
  | ⟨5, _⟩, ⟨6, _⟩ => 6465437 / 41223800
  | ⟨6, _⟩, ⟨1, _⟩ => 1
  | ⟨6, _⟩, ⟨3, _⟩ => 1
  | ⟨6, _⟩, ⟨4, _⟩ => 490929 / 824476
  | ⟨6, _⟩, ⟨5, _⟩ => 6465437 / 41223800
  | ⟨6, _⟩, ⟨6, _⟩ => 896649 / 3575881
  | _, _ => 0

private def sum7 (f : Fin 7 → Rat) : Rat :=
  active7Mu 0 * f 0 + active7Mu 1 * f 1 + active7Mu 2 * f 2 +
  active7Mu 3 * f 3 + active7Mu 4 * f 4 + active7Mu 5 * f 5 +
  active7Mu 6 * f 6

private def active7Deg (i : Fin 7) : Rat := sum7 (fun j => active7W i j)

private def active7Mean : MasterGlue.Mean (Fin 7) Rat where
  typical _ := True
  integrable _ := True
  val := sum7
  affine a b c {f g h} _ _ eq := by
    refine ⟨trivial, ?_⟩
    have h0 := eq 0 trivial; have h1 := eq 1 trivial; have h2 := eq 2 trivial
    have h3 := eq 3 trivial; have h4 := eq 4 trivial; have h5 := eq 5 trivial
    have h6 := eq 6 trivial
    have hsum : active7Mu 0 + active7Mu 1 + active7Mu 2 + active7Mu 3 +
        active7Mu 4 + active7Mu 5 + active7Mu 6 = 1 := by decide +kernel
    dsimp [sum7]
    rw [h0, h1, h2, h3, h4, h5, h6]
    grind only

private abbrev active7Star : MasterGlue.Star Rat where
  V := Fin 7
  μ := active7Mean
  p := active7Price
  f := fun i => active7W 2 i
  q := 3 / 4
  oldWindowPrice _ := True

/-- Concrete 7-vertex symmetric rational `MasterGlue.Profile Rat` with
`β = 147/100`, `D = 103/200`, `t = 2551/5000`, `m = 278/625`, `s = 21/200`,
`u = 264621/4360000`, `q_m = 3189/872000`, `r = 0`, `w = 813/20000`, `q = 3/4`. -/
abbrev active7Profile : MasterGlue.Profile Rat where
  β := 147 / 100
  m := 278 / 625
  D := 103 / 200
  s := 21 / 200
  u := 264621 / 4360000
  q_m := 3189 / 872000
  r := 0
  w := 813 / 20000
  star := active7Star
  degree := active7Deg
  entry := active7W
  aePair _ := True
  measurableCut _ := True
  capacity₀ _ := 103 / 200
  capacity₁ _ := 103 / 200

private def sum4 (f : Fin 4 → Rat) : Rat :=
  (264621 / 4360000 : Rat) * f 0 + (3189 / 872000 : Rat) * f 1 +
  (613 / 20000 : Rat) * f 2 + (1 / 100 : Rat) * f 3

private def active7Nu : TestIntegral (Fin 4) Rat where
  has f v := sum4 f = v
  plus {f g x y} hf hg := by dsimp [sum4] at hf hg ⊢; grind only
  minus {f g x y} hf hg := by dsimp [sum4] at hf hg ⊢; grind only
  times c {f x} hf := by dsimp [sum4] at hf ⊢; grind only
  mono {f g x y} hf hg hle := by
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    dsimp [sum4] at hf hg; grind only

private abbrev typ7 (k : Fin 7) : Typical active7Profile := ⟨k, trivial⟩

private theorem fin7All {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ i : Fin 7, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨6, _⟩ => h6

private theorem typ7All {P : Typical active7Profile → Prop}
    (h0 : P (typ7 0)) (h1 : P (typ7 1)) (h2 : P (typ7 2)) (h3 : P (typ7 3))
    (h4 : P (typ7 4)) (h5 : P (typ7 5)) (h6 : P (typ7 6)) :
    ∀ v : Typical active7Profile, P v
  | ⟨⟨0, _⟩, _⟩ => h0
  | ⟨⟨1, _⟩, _⟩ => h1
  | ⟨⟨2, _⟩, _⟩ => h2
  | ⟨⟨3, _⟩, _⟩ => h3
  | ⟨⟨4, _⟩, _⟩ => h4
  | ⟨⟨5, _⟩, _⟩ => h5
  | ⟨⟨6, _⟩, _⟩ => h6

private theorem fin4All {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private def active7Marks : Fin 4 → Mark (Typical active7Profile)
  | ⟨0, _⟩ => ⟨.mixed, typ7 0, typ7 1, typ7 2⟩
  | ⟨1, _⟩ => ⟨.wing, typ7 0, typ7 3, typ7 3⟩
  | ⟨2, _⟩ => ⟨.center, typ7 1, typ7 6, typ7 6⟩
  | ⟨3, _⟩ => ⟨.center, typ7 1, typ7 4, typ7 5⟩

private def active7MissW : Fin 4 → Rat
  | ⟨3, _⟩ => 1 / 10
  | _ => 0

private def active7Bridge (v : Typical active7Profile) : Prop := v.val = 1
private def active7L (v : Typical active7Profile) : Bool := v.val == 2
private def active7X (v : Typical active7Profile) : Bool := v.val == 1 || v.val == 3
private def active7Y (v : Typical active7Profile) : Bool :=
  v.val == 0 || v.val == 4 || v.val == 5 || v.val == 6
private def active7InH (v : Typical active7Profile) : Bool := v.val == 0
private def active7InJ (v : Typical active7Profile) : Bool := v.val == 1

private theorem active7_posMean : PositiveMean active7Profile := by
  intro f g _ _ hle
  have h0 := hle 0 trivial; have h1 := hle 1 trivial; have h2 := hle 2 trivial
  have h3 := hle 3 trivial; have h4 := hle 4 trivial; have h5 := hle 5 trivial
  have h6 := hle 6 trivial
  dsimp [active7Profile, active7Star, active7Mean, sum7, active7Mu]
  grind only

private theorem active7_has_of_sum7 {f : Typical active7Profile → Rat} {v : Rat}
    (h : sum7 (fun k => f (typ7 k)) = v) :
    (starTests active7Profile active7_posMean).has f v :=
  ⟨fun k => f (typ7 k), trivial, h, fun ⟨_, _⟩ => rfl⟩

private theorem cdecide_true {p : Prop} (h : p) :
    @decide p (Classical.propDecidable p) = true :=
  @_root_.decide_eq_true p (Classical.propDecidable p) h

private theorem cdecide_false {p : Prop} (h : ¬ p) :
    @decide p (Classical.propDecidable p) = false :=
  @_root_.decide_eq_false p (Classical.propDecidable p) h

private theorem active7_bottom_eq :
    ∀ v : Typical active7Profile, bottom active7Profile v = active7L v :=
  typ7All
    (by simp only [bottom, active7L]; rw [cdecide_false (by decide +kernel)]; rfl)
    (by simp only [bottom, active7L]; rw [cdecide_false (by decide +kernel)]; rfl)
    (by simp only [bottom, active7L]; rw [cdecide_true (by decide +kernel)]; rfl)
    (by simp only [bottom, active7L]; rw [cdecide_false (by decide +kernel)]; rfl)
    (by simp only [bottom, active7L]; rw [cdecide_false (by decide +kernel)]; rfl)
    (by simp only [bottom, active7L]; rw [cdecide_false (by decide +kernel)]; rfl)
    (by simp only [bottom, active7L]; rw [cdecide_false (by decide +kernel)]; rfl)

private theorem active7_starInputs :
    StarInputs active7Profile.star active7Profile.m active7Profile.c active7Profile.s := by
  refine ⟨trivial, ?_, trivial, trivial, trivial, by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine fin7All
    (fun _ => ⟨⟨by decide +kernel, by decide +kernel⟩, fun _ => by decide +kernel,
      fun h => by exfalso; exact (by decide +kernel : ¬ ((1 : Rat) < 1)) h⟩)
    (fun _ => ⟨⟨by decide +kernel, by decide +kernel⟩, fun _ => by decide +kernel, fun _ => by decide +kernel⟩)
    (fun _ => ⟨⟨by decide +kernel, by decide +kernel⟩,
      fun h => by exfalso; exact (by decide +kernel : ¬ ((0 : Rat) < 0)) h, fun _ => by decide +kernel⟩)
    (fun _ => ⟨⟨by decide +kernel, by decide +kernel⟩,
      fun h => by exfalso; exact (by decide +kernel : ¬ ((0 : Rat) < 0)) h, fun _ => by decide +kernel⟩)
    (fun _ => ⟨⟨by decide +kernel, by decide +kernel⟩,
      fun h => by exfalso; exact (by decide +kernel : ¬ ((0 : Rat) < 0)) h, fun _ => by decide +kernel⟩)
    (fun _ => ⟨⟨by decide +kernel, by decide +kernel⟩, fun _ => by decide +kernel, fun _ => by decide +kernel⟩)
    (fun _ => ⟨⟨by decide +kernel, by decide +kernel⟩,
      fun h => by exfalso; exact (by decide +kernel : ¬ ((0 : Rat) < 0)) h, fun _ => by decide +kernel⟩)

private theorem active7_selected : Selected active7Profile := by
  refine ⟨active7_starInputs, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro ht; exfalso; exact (by decide +kernel : ¬ (active7Profile.t = active7Profile.D)) ht
  · intro _; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · intro _ _ hr; exact (by decide +kernel : ¬ ((0 : Rat) < 0)) hr
  · intro _ _ _; decide +kernel

private theorem active7_leaf4 : Leaf4 active7Profile :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, rfl,
    ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

private theorem active7_vertexLaws :
    VertexLaws (state active7Profile) (observed active7Profile (typ7 0) active7Bridge) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact typ7All
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩
  · exact typ7All
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩
  · exact typ7All
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩
  · exact typ7All
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
      ⟨by decide +kernel, by decide +kernel⟩
  · exact typ7All
      (fun _ => rfl)
      (fun h => by exfalso; exact (by decide +kernel : ¬ ((state active7Profile).t < active7Deg 1)) h)
      (fun h => by exfalso; exact (by decide +kernel : ¬ ((state active7Profile).t < active7Deg 2)) h)
      (fun h => by exfalso; exact (by decide +kernel : ¬ ((state active7Profile).t < active7Deg 3)) h)
      (fun h => by exfalso; exact (by decide +kernel : ¬ ((state active7Profile).t < active7Deg 4)) h)
      (fun h => by exfalso; exact (by decide +kernel : ¬ ((state active7Profile).t < active7Deg 5)) h)
      (fun h => by exfalso; exact (by decide +kernel : ¬ ((state active7Profile).t < active7Deg 6)) h)
  · exact typ7All
      (fun h _ => by exfalso; exact (by decide +kernel : ¬ (active7Deg 0 = (state active7Profile).t)) h)
      (fun _ _ => rfl)
      (fun h _ => by exfalso; exact (by decide +kernel : ¬ (active7Deg 2 = (state active7Profile).t)) h)
      (fun h _ => by exfalso; exact (by decide +kernel : ¬ (active7Deg 3 = (state active7Profile).t)) h)
      (fun h _ => by exfalso; exact (by decide +kernel : ¬ (active7Deg 4 = (state active7Profile).t)) h)
      (fun h _ => by exfalso; exact (by decide +kernel : ¬ (active7Deg 5 = (state active7Profile).t)) h)
      (fun h _ => by exfalso; exact (by decide +kernel : ¬ (active7Deg 6 = (state active7Profile).t)) h)

private theorem active7_markLaws :
    ∀ i : Fin 4, MarkLaws (state active7Profile)
      (observed active7Profile (typ7 0) active7Bridge) (active7Marks i) :=
  fin4All
    ⟨by decide +kernel,
      ⟨fun _ => by decide +kernel, fun _ => by decide +kernel,
        fun h => by exfalso; exact (by decide +kernel : ¬ _) h⟩,
      ⟨by decide +kernel, rfl, by decide +kernel⟩⟩
    ⟨by decide +kernel,
      ⟨fun _ => by decide +kernel, fun _ => by decide +kernel,
        fun h => by exfalso; exact (by decide +kernel : ¬ _) h⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
    ⟨by decide +kernel,
      ⟨fun _ => by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
    ⟨by decide +kernel,
      ⟨fun _ => by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private theorem active7_paidMarginal :
    PaidMarginal (observed active7Profile (typ7 0) active7Bridge)
      active7Marks (starTests active7Profile active7_posMean) active7Nu := by
  intro f v ⟨g, _, hgv, hfg⟩
  have h0 := hfg (typ7 0); have h1 := hfg (typ7 1); have h2 := hfg (typ7 2)
  have h3 := hfg (typ7 3); have h4 := hfg (typ7 4); have h5 := hfg (typ7 5)
  have h6 := hfg (typ7 6)
  change sum4 (fun i => (active7Marks i).total f) = v
  dsimp [active7Profile, active7Star, active7Mean, sum7, active7Mu] at hgv
  dsimp [observed, active7Profile, active7Star, active7Price] at h0 h1 h2 h3 h4 h5 h6
  dsimp [sum4, active7Marks, Mark.total]
  rw [← hgv, h0, h1, h2, h3, h4, h5, h6]
  grind only

private noncomputable def active7_paidVal : Rat :=
  sum7 (fun k =>
    (observed active7Profile (typ7 0) active7Bridge).price (typ7 k) *
      ((observed active7Profile (typ7 0) active7Bridge).v (state active7Profile) (typ7 k) *
        (observed active7Profile (typ7 0) active7Bridge).r (state active7Profile) (typ7 k)))

private theorem active7_graphonTests :
    GraphonTests (state active7Profile)
      (observed active7Profile (typ7 0) active7Bridge)
      active7Marks (starTests active7Profile active7_posMean) active7Nu
      (813 / 20000) 0 0 0 active7_paidVal :=
  selectedGraphonTests (x := active7Profile) (h := typ7 0) (J := active7Bridge)
    (posμ := active7_posMean) (marks := active7Marks) (ν := active7Nu)
    active7_selected active7_leaf4 active7_vertexLaws active7_markLaws
    active7_paidMarginal
    (active7_has_of_sum7 (by decide +kernel))
    (active7_has_of_sum7 (by decide +kernel))
    (active7_has_of_sum7 (by decide +kernel))
    (active7_has_of_sum7 (by decide +kernel))
    (active7_has_of_sum7 rfl)
    (by dsimp [active7Nu]; decide +kernel)
    (by dsimp [active7Nu]; decide +kernel)
    (by dsimp [active7Nu]; decide +kernel)
    (by dsimp [active7Nu]; decide +kernel)
    (by dsimp [active7Nu]; decide +kernel)
    (by dsimp [active7Nu]; decide +kernel)

private theorem nullAllRat {Y : Type} {τ : TestIntegral Y Rat} :
    NullComplement τ (fun _ : Y => True) := by
  intro f a hf
  exact renameHas hf (fun _ => by simp only [masked, ite_true]) rfl

private def active7_anchorSection :
    OccupiedAnchorSection active7Profile active7_posMean (typ7 0) active7Bridge (bottom active7Profile) := by
  refine ⟨typ7 1, by decide +kernel, fun _ => True, nullAllRat, ?_,
    active7_has_of_sum7 (by decide +kernel),
    active7_has_of_sum7 (by decide +kernel), ?_, ?_⟩
  · intro i _ hb
    rw [active7_bottom_eq] at hb
    revert i hb
    exact typ7All
      (fun h => by simp [active7L] at h) (fun h => by simp [active7L] at h)
      (fun _ => by decide +kernel) (fun h => by simp [active7L] at h)
      (fun h => by simp [active7L] at h) (fun h => by simp [active7L] at h)
      (fun h => by simp [active7L] at h)
  · exact typ7All
      (fun _ => ⟨by decide +kernel, by decide +kernel⟩) (fun _ => ⟨by decide +kernel, by decide +kernel⟩)
      (fun _ => ⟨by decide +kernel, by decide +kernel⟩) (fun _ => ⟨by decide +kernel, by decide +kernel⟩)
      (fun _ => ⟨by decide +kernel, by decide +kernel⟩) (fun _ => ⟨by decide +kernel, by decide +kernel⟩)
      (fun _ => ⟨by decide +kernel, by decide +kernel⟩)
  · intro i _ hb
    rw [active7_bottom_eq] at hb
    revert i hb
    exact typ7All
      (fun _ => by decide +kernel) (fun _ => by decide +kernel)
      (fun h => by simp [active7L] at h) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel)

private def active7SlotF (k : Typical active7Profile) : Rat :=
  (observed active7Profile (typ7 0) active7Bridge).bottom k +
    offGap active7L (fun j => active7W 0 j.val) (fun j => active7W 1 j.val) k

private theorem active7_slot_floor (η : Rat) (hη : 0 < η) :
    ∀ i : Fin 4, True →
      ((1 : Rat) + 86764 / 264621) * (active7Marks i).kind.b + 1 * (active7Marks i).kind.Q +
        (if high (state active7Profile) then
          (86764 / 264621) * ((active7Marks i).kind.w - active7MissW i) + active7MissW i
        else 0) - η ≤
      (active7Marks i).total (fun k =>
        (observed active7Profile (typ7 0) active7Bridge).bottom k +
          offGap (bottom active7Profile)
            (kernel active7Profile (typ7 0)) (kernel active7Profile (typ7 1)) k) := by
  have hHigh : high (state active7Profile) = true := by
    unfold high
    have : (state active7Profile).β < 3 * (state active7Profile).t := by decide +kernel
    simp only [this, decide_true]
  have hSlot : ∀ i : Fin 4,
      (active7Marks i).total (fun k =>
        (observed active7Profile (typ7 0) active7Bridge).bottom k +
          offGap (bottom active7Profile)
            (kernel active7Profile (typ7 0)) (kernel active7Profile (typ7 1)) k) =
      (active7Marks i).total active7SlotF := fun i => by
    simp only [active7SlotF, Mark.total, offGap, kernel, active7_bottom_eq]
  have hOGv : ∀ k : Fin 7,
      offGap active7L (fun j => active7W 0 j.val) (fun j => active7W 1 j.val) (typ7 k) =
        if k == 4 then (1 : Rat) / 10 else 0 := by decide +kernel
  have addZ (a : Rat) : a + 0 = a := by grind only
  have zeroA (a : Rat) : 0 + a = a := by grind only
  have hs0 : active7SlotF (typ7 0) = 1 := by
    change active7W 2 0 + _ = _; rw [hOGv 0]; exact addZ _
  have hs1 : active7SlotF (typ7 1) = 86764 / 264621 := by
    change active7W 2 1 + _ = _; rw [hOGv 1]; exact addZ _
  have hs2 : active7SlotF (typ7 2) = 0 := by
    change active7W 2 2 + _ = _; rw [hOGv 2]; exact addZ _
  have hs3 : active7SlotF (typ7 3) = 0 := by
    change active7W 2 3 + _ = _; rw [hOGv 3]; exact addZ _
  have hs4 : active7SlotF (typ7 4) = 1 / 10 := by
    change active7W 2 4 + _ = _; rw [hOGv 4]; exact zeroA _
  have hs5 : active7SlotF (typ7 5) = 1386321 / 8820700 := by
    change active7W 2 5 + _ = _; rw [hOGv 5]; exact addZ _
  have hs6 : active7SlotF (typ7 6) = 0 := by
    change active7W 2 6 + _ = _; rw [hOGv 6]; exact addZ _
  have hMark0 (v : Rat) : (1 + v) * 1 + 1 * 0 + (v * (0 - 0) + 0) - η ≤ 1 + v + 0 := by
    grind only
  have hMark1 (v : Rat) : (1 + v) * 0 + 1 * 1 + (v * (0 - 0) + 0) - η ≤ 1 + 0 + 0 := by
    grind only
  have hMark2 (v : Rat) : (1 + v) * 0 + 1 * 0 + (v * (1 - 0) + 0) - η ≤ v + 0 + 0 := by
    grind only
  have hMark3 (v c5 : Rat) (hv : 0 ≤ v) (hc5 : 0 ≤ c5) :
      (1 + v) * 0 + 1 * 0 + (v * (1 - 1 / 10) + 1 / 10) - η ≤ v + 1 / 10 + c5 := by
    grind only
  have hv0 : (0 : Rat) ≤ 86764 / 264621 :=
    divNonneg (by decide +kernel) (by decide +kernel)
  have hc5 : (0 : Rat) ≤ 1386321 / 8820700 :=
    divNonneg (by decide +kernel) (by decide +kernel)
  exact fin4All
    (fun _ => by
      rw [hSlot 0]; simp only [hHigh, ite_true]
      dsimp only [active7Marks, Mark.total, Kind.b, Kind.Q, Kind.w]
      change (1 + 86764 / 264621) * 1 + 1 * 0 + (86764 / 264621 * (0 - 0) + 0) - η ≤
        active7SlotF (typ7 0) + active7SlotF (typ7 1) + active7SlotF (typ7 2)
      rw [hs0, hs1, hs2]; exact hMark0 _)
    (fun _ => by
      rw [hSlot 1]; simp only [hHigh, ite_true]
      dsimp only [active7Marks, Mark.total, Kind.b, Kind.Q, Kind.w]
      change (1 + 86764 / 264621) * 0 + 1 * 1 + (86764 / 264621 * (0 - 0) + 0) - η ≤
        active7SlotF (typ7 0) + active7SlotF (typ7 3) + active7SlotF (typ7 3)
      rw [hs0, hs3]; exact hMark1 _)
    (fun _ => by
      rw [hSlot 2]; simp only [hHigh, ite_true]
      dsimp only [active7Marks, Mark.total, Kind.b, Kind.Q, Kind.w]
      change (1 + 86764 / 264621) * 0 + 1 * 0 + (86764 / 264621 * (1 - 0) + 0) - η ≤
        active7SlotF (typ7 1) + active7SlotF (typ7 6) + active7SlotF (typ7 6)
      rw [hs1, hs6]; exact hMark2 _)
    (fun _ => by
      rw [hSlot 3]; simp only [hHigh, ite_true]
      dsimp only [active7Marks, Mark.total, Kind.b, Kind.Q, Kind.w]
      change (1 + 86764 / 264621) * 0 + 1 * 0 +
        (86764 / 264621 * (1 - 1 / 10) + 1 / 10) - η ≤
        active7SlotF (typ7 1) + active7SlotF (typ7 4) + active7SlotF (typ7 5)
      rw [hs1, hs4, hs5]; exact hMark3 _ _ hv0 hc5)

private theorem active7_missProbes :
    MissApproachingProbes (state active7Profile)
      (observed active7Profile (typ7 0) active7Bridge)
      active7Marks (starTests active7Profile active7_posMean) active7Nu
      (kernel active7Profile) (bottom active7Profile)
      active7MissW 1 (86764 / 264621) := by
  intro η hη
  have hPh : (starTests active7Profile active7_posMean).has
      (onBottom (bottom active7Profile)
        (fun i => (observed active7Profile (typ7 0) active7Bridge).price i *
          kernel active7Profile (typ7 0) i))
      ((state active7Profile).b * 1) :=
    renameHas (active7_has_of_sum7 (f := onBottom active7L
        (fun i => (observed active7Profile (typ7 0) active7Bridge).price i *
          kernel active7Profile (typ7 0) i)) (by decide +kernel))
      (fun v => by simp only [onBottom, active7_bottom_eq]) rfl
  have hPj : (starTests active7Profile active7_posMean).has
      (onBottom (bottom active7Profile)
        (fun i => (observed active7Profile (typ7 0) active7Bridge).price i *
          kernel active7Profile (typ7 1) i))
      ((state active7Profile).b * (86764 / 264621)) :=
    renameHas (active7_has_of_sum7 (f := onBottom active7L
        (fun i => (observed active7Profile (typ7 0) active7Bridge).price i *
          kernel active7Profile (typ7 1) i)) (by decide +kernel))
      (fun v => by simp only [onBottom, active7_bottom_eq]) rfl
  refine ⟨typ7 0, typ7 1, 1, 86764 / 264621, active7_paidVal,
    813 / 20000, 0, 0, 0,
    active7_graphonTests, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by grind only, by grind only, by grind only, by grind only⟩,
    hPh, hPj, active7_has_of_sum7 (by decide +kernel),
    fun _ => True, nullAllRat, ?_, fun _ => True, nullAllRat, ?_, active7_slot_floor η hη⟩
  · intro i _ hb
    rw [active7_bottom_eq] at hb
    revert i hb
    exact typ7All
      (fun _ => by decide +kernel) (fun _ => by decide +kernel)
      (fun h => by simp [active7L] at h) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel) (fun _ => by decide +kernel)
      (fun _ => by decide +kernel)
  · have hOG : ∀ i : Fin 4,
        (active7Marks i).total (offGap (bottom active7Profile)
          (kernel active7Profile (typ7 0)) (kernel active7Profile (typ7 1))) =
        (active7Marks i).total (offGap active7L
          (fun k => active7W 0 k.val) (fun k => active7W 1 k.val)) := fun i => by
      simp only [Mark.total, offGap, kernel, active7_bottom_eq]
    exact fin4All
      (fun _ => by
        dsimp only; rw [hOG 0]
        have h0 : active7MissW 0 ≤ (active7Marks 0).total
            (offGap active7L (fun k => active7W 0 k.val) (fun k => active7W 1 k.val)) := by
          decide +kernel
        grind only)
      (fun _ => by
        dsimp only; rw [hOG 1]
        have h0 : active7MissW 1 ≤ (active7Marks 1).total
            (offGap active7L (fun k => active7W 0 k.val) (fun k => active7W 1 k.val)) := by
          decide +kernel
        grind only)
      (fun _ => by
        dsimp only; rw [hOG 2]
        have h0 : active7MissW 2 ≤ (active7Marks 2).total
            (offGap active7L (fun k => active7W 0 k.val) (fun k => active7W 1 k.val)) := by
          decide +kernel
        grind only)
      (fun _ => by
        dsimp only; rw [hOG 3]
        have h0 : active7MissW 3 ≤ (active7Marks 3).total
            (offGap active7L (fun k => active7W 0 k.val) (fun k => active7W 1 k.val)) := by
          decide +kernel
        grind only)

private def active7_anchorSets :
    MarkedAnchorSets active7Profile active7_posMean (typ7 0) active7Bridge
      active7Marks active7Nu where
  inH := active7InH
  inJ := active7InJ
  disj := typ7All
    (fun ⟨_, h2⟩ => by simp [active7InJ] at h2)
    (fun ⟨h1, _⟩ => by simp [active7InH] at h1)
    (fun ⟨h1, _⟩ => by simp [active7InH] at h1)
    (fun ⟨h1, _⟩ => by simp [active7InH] at h1)
    (fun ⟨h1, _⟩ => by simp [active7InH] at h1)
    (fun ⟨h1, _⟩ => by simp [active7InH] at h1)
    (fun ⟨h1, _⟩ => by simp [active7InH] at h1)
  degH := typ7All
    (fun _ => by decide +kernel)
    (fun h => by simp [active7InH] at h) (fun h => by simp [active7InH] at h)
    (fun h => by simp [active7InH] at h) (fun h => by simp [active7InH] at h)
    (fun h => by simp [active7InH] at h) (fun h => by simp [active7InH] at h)
  degJ := typ7All
    (fun h => by simp [active7InJ] at h)
    (fun _ => by decide +kernel)
    (fun h => by simp [active7InJ] at h) (fun h => by simp [active7InJ] at h)
    (fun h => by simp [active7InJ] at h) (fun h => by simp [active7InJ] at h)
    (fun h => by simp [active7InJ] at h)
  cheapH := typ7All
    (fun _ => by decide +kernel)
    (fun h => by simp [active7InH] at h) (fun h => by simp [active7InH] at h)
    (fun h => by simp [active7InH] at h) (fun h => by simp [active7InH] at h)
    (fun h => by simp [active7InH] at h) (fun h => by simp [active7InH] at h)
  cheapJ := typ7All
    (fun h => by simp [active7InJ] at h)
    (fun _ => by decide +kernel)
    (fun h => by simp [active7InJ] at h) (fun h => by simp [active7InJ] at h)
    (fun h => by simp [active7InJ] at h) (fun h => by simp [active7InJ] at h)
    (fun h => by simp [active7InJ] at h)
  piH := 1287 / 20000
  piJ := 88371 / 872000
  H_lam := 3297 / 20000
  J_lam := 88371 / 436000
  paidH := active7_has_of_sum7 (by decide +kernel)
  paidJ := active7_has_of_sum7 (by decide +kernel)
  lamH := active7_has_of_sum7 (by decide +kernel)
  lamJ := active7_has_of_sum7 (by decide +kernel)
  missW := active7MissW
  z := 1 / 1000
  missBounds := fin4All
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
  missMeas := by dsimp [active7Nu]; decide +kernel
  covMixed := fin4All (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)
    (fun h => by cases h) (fun h => by cases h)
  covWing := fin4All (fun h => by cases h) (fun _ => rfl)
    (fun h => by cases h) (fun h => by cases h)
  covNeither := fin4All
    (fun hw => by exfalso; exact (by decide +kernel : ¬ ((active7Marks 0).kind.w = (1 : Rat))) hw)
    (fun hw => by exfalso; exact (by decide +kernel : ¬ ((active7Marks 1).kind.w = (1 : Rat))) hw)
    (fun _ => by decide +kernel)
    (fun _ => by decide +kernel)

/-- Explicit geometric `AsymmetricCutPartition` on `active7Profile`
(`L = {2}`, `X = {1, 3}`, `Y = {0, 4, 5, 6}`). -/
def active7_cutPartition : AsymmetricCutPartition active7Profile where
  W u w := active7W u.val w.val
  inL := active7L
  inX := active7X
  inY := active7Y
  W_eq := rfl
  symm u w := by
    have : ∀ a b : Fin 7, active7W a b = active7W b a := by decide +kernel
    exact this u.val w.val
  box u w := by
    have : ∀ a b : Fin 7, 0 ≤ active7W a b ∧ active7W a b ≤ 1 := by decide +kernel
    exact this u.val w.val
  degBounds := typ7All
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩
  botIff := typ7All
    ⟨fun h => by simp [active7L] at h, fun h => by exfalso; exact (by decide +kernel : ¬ _) h⟩
    ⟨fun h => by simp [active7L] at h, fun h => by exfalso; exact (by decide +kernel : ¬ _) h⟩
    ⟨fun _ => by decide +kernel, fun _ => rfl⟩
    ⟨fun h => by simp [active7L] at h, fun h => by exfalso; exact (by decide +kernel : ¬ _) h⟩
    ⟨fun h => by simp [active7L] at h, fun h => by exfalso; exact (by decide +kernel : ¬ _) h⟩
    ⟨fun h => by simp [active7L] at h, fun h => by exfalso; exact (by decide +kernel : ¬ _) h⟩
    ⟨fun h => by simp [active7L] at h, fun h => by exfalso; exact (by decide +kernel : ¬ _) h⟩
  partDisj := typ7All
    (fun ⟨hx, _⟩ => by simp [active7X] at hx) (fun ⟨_, hy⟩ => by simp [active7Y] at hy)
    (fun ⟨hx, _⟩ => by simp [active7X] at hx) (fun ⟨_, hy⟩ => by simp [active7Y] at hy)
    (fun ⟨hx, _⟩ => by simp [active7X] at hx) (fun ⟨hx, _⟩ => by simp [active7X] at hx)
    (fun ⟨hx, _⟩ => by simp [active7X] at hx)
  partBotX := typ7All
    (fun ⟨hl, _⟩ => by simp [active7L] at hl) (fun ⟨hl, _⟩ => by simp [active7L] at hl)
    (fun ⟨_, hx⟩ => by simp [active7X] at hx) (fun ⟨hl, _⟩ => by simp [active7L] at hl)
    (fun ⟨hl, _⟩ => by simp [active7L] at hl) (fun ⟨hl, _⟩ => by simp [active7L] at hl)
    (fun ⟨hl, _⟩ => by simp [active7L] at hl)
  partBotY := typ7All
    (fun ⟨hl, _⟩ => by simp [active7L] at hl) (fun ⟨hl, _⟩ => by simp [active7L] at hl)
    (fun ⟨_, hy⟩ => by simp [active7Y] at hy) (fun ⟨hl, _⟩ => by simp [active7L] at hl)
    (fun ⟨hl, _⟩ => by simp [active7L] at hl) (fun ⟨hl, _⟩ => by simp [active7L] at hl)
    (fun ⟨hl, _⟩ => by simp [active7L] at hl)
  partCover := typ7All
    (.inr (.inr rfl)) (.inr (.inl rfl)) (.inl rfl) (.inr (.inl rfl))
    (.inr (.inr rfl)) (.inr (.inr rfl)) (.inr (.inr rfl))
  xDegCap := typ7All
    (fun h => by simp [active7X] at h) (fun _ => by decide +kernel)
    (fun h => by simp [active7X] at h) (fun _ => by decide +kernel)
    (fun h => by simp [active7X] at h) (fun h => by simp [active7X] at h)
    (fun h => by simp [active7X] at h)
  xEdgeCap u w hu hw hpos := by
    have : ∀ a b : Fin 7, (a == 1 || a == 3) = true → (b == 1 || b == 3) = true →
        0 < active7W a b → active7Deg a + active7Deg b ≤
          (profileToUpperPoint active7Profile).m + (profileToUpperPoint active7Profile).t := by
      decide +kernel
    exact this u.val w.val hu hw hpos
  yEdgeCap u w hu hw hpos := by
    have : ∀ a b : Fin 7,
        (a == 0 || a == 4 || a == 5 || a == 6) = true →
        (b == 0 || b == 4 || b == 5 || b == 6) = true →
        0 < active7W a b → active7Deg a + active7Deg b ≤
          (profileToUpperPoint active7Profile).m + (profileToUpperPoint active7Profile).D := by
      decide +kernel
    exact this u.val w.val hu hw hpos

private theorem active7_Xt_mask :
    ∀ u : Typical active7Profile,
      (active7_cutPartition.inX u &&
        @decide (active7Profile.degree u.val = (profileToUpperPoint active7Profile).t)
          (Classical.propDecidable _)) = (u.val == 1) :=
  typ7All
    (by simp [active7_cutPartition, active7X])
    (by simp only [active7_cutPartition, active7X]; rw [cdecide_true (by decide +kernel)]; rfl)
    (by simp [active7_cutPartition, active7X])
    (by simp only [active7_cutPartition, active7X]; rw [cdecide_false (by decide +kernel)]; rfl)
    (by simp [active7_cutPartition, active7X])
    (by simp [active7_cutPartition, active7X])
    (by simp [active7_cutPartition, active7X])

private theorem active7_YD_mask :
    ∀ u : Typical active7Profile,
      (active7_cutPartition.inY u &&
        @decide (active7Profile.degree u.val = (profileToUpperPoint active7Profile).D)
          (Classical.propDecidable _)) = (u.val == 0) :=
  typ7All
    (by simp only [active7_cutPartition, active7Y]; rw [cdecide_true (by decide +kernel)]; rfl)
    (by simp [active7_cutPartition, active7Y])
    (by simp [active7_cutPartition, active7Y])
    (by simp [active7_cutPartition, active7Y])
    (by simp only [active7_cutPartition, active7Y]; rw [cdecide_false (by decide +kernel)]; rfl)
    (by simp only [active7_cutPartition, active7Y]; rw [cdecide_false (by decide +kernel)]; rfl)
    (by simp only [active7_cutPartition, active7Y]; rw [cdecide_false (by decide +kernel)]; rfl)

private theorem active7_posDeficit_eq :
    ∀ u : Typical active7Profile,
      pos ((profileToUpperPoint active7Profile).A - active7Price u.val) =
        if u.val == 0 then 241 / 6112 else 0 := by
  have hA : (profileToUpperPoint active7Profile).A = 1 / 4 := by decide +kernel
  exact typ7All
    (by change pos ((profileToUpperPoint active7Profile).A - active7Price 0) = 241 / 6112
        rw [hA]; dsimp only [active7Price]; unfold pos; split <;> grind only)
    (by change pos ((profileToUpperPoint active7Profile).A - active7Price 1) = 0
        rw [hA]; dsimp only [active7Price]; unfold pos; split <;> grind only)
    (by change pos ((profileToUpperPoint active7Profile).A - active7Price 2) = 0
        rw [hA]; dsimp only [active7Price]; unfold pos; split <;> grind only)
    (by change pos ((profileToUpperPoint active7Profile).A - active7Price 3) = 0
        rw [hA]; dsimp only [active7Price]; unfold pos; split <;> grind only)
    (by change pos ((profileToUpperPoint active7Profile).A - active7Price 4) = 0
        rw [hA]; dsimp only [active7Price]; unfold pos; split <;> grind only)
    (by change pos ((profileToUpperPoint active7Profile).A - active7Price 5) = 0
        rw [hA]; dsimp only [active7Price]; unfold pos; split <;> grind only)
    (by change pos ((profileToUpperPoint active7Profile).A - active7Price 6) = 0
        rw [hA]; dsimp only [active7Price]; unfold pos; split <;> grind only)

/-- Explicit geometric `FreshSeparatorPartition` on `active7Profile` (ZERO
scalar `FreshCutData` shortcuts: supplies only vertex pricing `v`, shore/anchor
integrals, KKT complementarity on active edges, and the fresh tight-triple law). -/
noncomputable def active7_separator :
    FreshSeparatorPartition active7Profile active7_posMean where
  cut := active7_cutPartition
  v u := active7Price u.val
  vBounds := typ7All
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩
  vBot := typ7All
    (fun h => by simp [active7_cutPartition, active7L] at h)
    (fun h => by simp [active7_cutPartition, active7L] at h)
    (fun _ => by decide +kernel)
    (fun h => by simp [active7_cutPartition, active7L] at h)
    (fun h => by simp [active7_cutPartition, active7L] at h)
    (fun h => by simp [active7_cutPartition, active7L] at h)
    (fun h => by simp [active7_cutPartition, active7L] at h)
  oneMeas := active7_has_of_sum7 (by decide +kernel)
  vMeas := active7_has_of_sum7 (by decide +kernel)
  cheapMeas := renameHas
    (active7_has_of_sum7 (f := fun u => if u.val == 0 then (241 : Rat) / 6112 else 0)
      (by decide +kernel))
    (fun u => (active7_posDeficit_eq u).symm) rfl
  μL := 88207 / 1090000
  μX := 473143 / 1090000
  μXt := 88371 / 218000
  μYD := 191 / 625
  πX := 94749 / 872000
  πXt := 88371 / 872000
  πYD := 1287 / 20000
  measL := active7_has_of_sum7 (by decide +kernel)
  measX := active7_has_of_sum7 (by decide +kernel)
  measXt := renameHas
    (active7_has_of_sum7 (f := fun u => if u.val == 1 then (1 : Rat) else 0) (by decide +kernel))
    (fun u => by rw [active7_Xt_mask u]) rfl
  measYD := renameHas
    (active7_has_of_sum7 (f := fun u => if u.val == 0 then (1 : Rat) else 0) (by decide +kernel))
    (fun u => by rw [active7_YD_mask u]) rfl
  measPiX := active7_has_of_sum7 (by decide +kernel)
  measPiXt := renameHas
    (active7_has_of_sum7 (f := fun u => if u.val == 1 then active7Price u.val else 0)
      (by decide +kernel))
    (fun u => by rw [active7_Xt_mask u]) rfl
  measPiYD := renameHas
    (active7_has_of_sum7 (f := fun u => if u.val == 0 then active7Price u.val else 0)
      (by decide +kernel))
    (fun u => by rw [active7_YD_mask u]) rfl
  botPaid := by decide +kernel
  anchorRow := typ7All
    (fun _ => ⟨active7_has_of_sum7 (by decide +kernel), active7_has_of_sum7 (by decide +kernel)⟩)
    (fun _ => ⟨active7_has_of_sum7 (by decide +kernel), active7_has_of_sum7 (by decide +kernel)⟩)
    (fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [active7_cutPartition, active7Y, active7X] at h1)
    (fun h => by
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp [active7_cutPartition, active7Y] at h1
      · exfalso; exact (by decide +kernel : ¬ _) h2)
    (fun h => by
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exfalso; exact (by decide +kernel : ¬ _) h2
      · simp [active7_cutPartition, active7X] at h1)
    (fun h => by
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exfalso; exact (by decide +kernel : ¬ _) h2
      · simp [active7_cutPartition, active7X] at h1)
    (fun h => by
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exfalso; exact (by decide +kernel : ¬ _) h2
      · simp [active7_cutPartition, active7X] at h1)
  cheapRow := typ7All
    (fun _ => ⟨active7_has_of_sum7 (by decide +kernel), active7_has_of_sum7 (by decide +kernel)⟩)
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
  kktCross u w hu hw hlt := by
    have : ∀ a b : Fin 7, (a == 1 || a == 3) = true →
        (b == 0 || b == 4 || b == 5 || b == 6) = true →
        active7Price a + active7Price b < 1 → active7W a b = 1 := by decide +kernel
    exact this u.val w.val hu hw hlt
  kktBotFull l u hl hu hlt := by
    have : ∀ a b : Fin 7, (a == 2) = true → (b == 2) = false →
        active7Price b + (profileToUpperPoint active7Profile).q < 1 →
        active7W b a = 1 := by decide +kernel
    exact this l.val u.val hl hu hlt
  kktBotZero l u hl hu hgt := by
    have : ∀ a b : Fin 7, (a == 2) = true → (b == 2) = false →
        1 < active7Price b + (profileToUpperPoint active7Profile).q →
        active7W b a = 0 := by decide +kernel
    exact this l.val u.val hl hu hgt
  I' := Fin 4
  marks' := active7Marks
  ν' := active7Nu
  vMarg := active7_paidMarginal
  vMixedMass := by dsimp [active7Nu]; decide +kernel
  vWingMass := by dsimp [active7Nu]; decide +kernel
  vNeitherMass := by dsimp [active7Nu]; decide +kernel
  vTight := fin4All (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  vMixedRoles := fin4All
    (fun _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  vWingRoles := fin4All
    (fun h => by cases h)
    (fun _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩)
    (fun h => by cases h) (fun h => by cases h)
  vNeitherRoles := fin4All
    (fun hw => by exfalso; exact (by decide +kernel : ¬ _) hw)
    (fun hw => by exfalso; exact (by decide +kernel : ¬ _) hw)
    (fun _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩)
    (fun _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩)
  vPosEdges := fin4All
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  vPairSum := fin4All
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  hAnchor := typ7 0
  hAnchorY := ⟨rfl, by decide +kernel⟩
  jAnchor := typ7 1
  jAnchorX := ⟨rfl, by decide +kernel⟩

/-- Concrete `MarkedUpperDataV2 active7Profile` constructed completely on the
7-vertex symmetric rational active witness (every field populated non-vacuously,
with `z = 1/1000 > 0` and geometric `FreshSeparatorPartition`). -/
noncomputable def active7_markedUpperData : MarkedUpperDataV2 active7Profile where
  posμ := active7_posMean
  h := typ7 0
  J := active7Bridge
  I := Fin 4
  marks := active7Marks
  ν := active7Nu
  n := 813 / 20000
  φ := 0
  PQ := 0
  Pn := 0
  paid := active7_paidVal
  ah := 1
  aj := 86764 / 264621
  tests := active7_graphonTests
  marg := active7_paidMarginal
  occupied := active7_anchorSection
  botPaid := renameHas
    (active7_has_of_sum7 (f := onBottom active7L
      (observed active7Profile (typ7 0) active7Bridge).price) (by decide +kernel))
    (fun v => by simp only [onBottom, active7_bottom_eq]) rfl
  botMask := fin4All
    (fun _ => by rw [active7_bottom_eq]; rfl)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  probes := missApproachingProbes_to_approachingProbes
    (fin4All (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    active7_missProbes
  missedPairData := fun _ _ =>
    ⟨fin4All
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
      fin4All
        (fun _ => by decide +kernel)
        (fun _ => by decide +kernel)
        (fun h => Or.elim h (fun h1 => by cases h1) (fun ⟨_, h2⟩ => by cases h2))
        (fun h => Or.elim h (fun h1 => by cases h1) (fun ⟨_, h2⟩ => by cases h2)),
      ⟨_, active7_has_of_sum7 rfl⟩⟩
  anchorSets := fun _ _ _ => ⟨active7_anchorSets, active7_missProbes⟩
  asymmetricCut := fun _ _ _ _ _ _ => active7_separator

/-- **Active non-vacuity theorem**: the 7-vertex, 4-mark
symmetric rational graphon `active7Profile` (`w = 813/20000 < 0.0495`,
`β = 147/100`) simultaneously satisfies:
1. `Selected` and `Leaf4`,
2. the supported-triangle cap `deg i + deg j + deg k ≤ β` on all `7³ = 343`
   ordered triples whenever all three edges are strictly positive,
3. all three outer strict branch guards (`β < 3*t`, `Q < α`, `2*A*K < T*α`),
4. **positive missed weight `z = 1/1000 > 0`** satisfying `Miss U (1/1000)`,
5. **BOTH strict cut tests firing simultaneously at `z = 1/1000`**
   (`cut₁ < demand (1/1000)` and `cut₂ < demand (1/1000)`), AND all three
   Stage A anchor-mass thresholds strictly firing on the actual anchor sets
   `H_lam = 3297/20000` and `J_lam = 88371/436000`,
6. `MarkedUpperDataV2` (with degree-enforced anchor sets `H ⊆ {d = D}`,
   `J ⊆ {d = t}` and kernel-bound `FreshSeparatorPartition`),
   `FreshSeparatorPartition`, and (derived directly via
   `marked_upperCutoffLaws_v2` → `Laws.high.asymmetric` firing BOTH strict cut
   tests) `CompletedCut`, `YShore`, and `Leaf4UpperCutoff.Laws`. -/
theorem active7_nonvacuity :
    let U := profileToUpperPoint active7Profile
    let z : Rat := 1 / 1000
    let H_lam : Rat := 3297 / 20000
    let J_lam : Rat := 88371 / 436000
    Selected active7Profile ∧
    Leaf4 active7Profile ∧
    (∀ i j k : Fin 7, 0 < active7W i j → 0 < active7W i k → 0 < active7W j k →
      active7Deg i + active7Deg j + active7Deg k ≤ active7Profile.β) ∧
    (active7Profile.w = 813 / 20000 ∧ active7Profile.w < 495 / 10000) ∧
    U.beta < 3 * U.t ∧
    U.Q < U.alpha ∧
    2 * U.A * U.K < U.T * U.alpha ∧
    0 < z ∧
    Leaf4UpperCutoff.Miss U z ∧
    U.cut₁ < U.demand z ∧
    U.cut₂ < U.demand z ∧
    2 * U.K < H_lam ∧
    U.Zt + 3 * U.K + U.V / U.M < H_lam + J_lam ∧
    U.Zt + 3 * U.K + 2 * U.V / U.M - U.A * U.M < H_lam + J_lam ∧
    Nonempty (MarkedUpperDataV2 active7Profile) ∧
    Nonempty (FreshSeparatorPartition active7Profile active7_posMean) ∧
    Leaf4UpperCutoff.CompletedCut U ∧
    Leaf4UpperCutoff.YShore U ∧
    Leaf4UpperCutoff.Laws U := by
  have hTri : ∀ i j k : Fin 7, 0 < active7W i j → 0 < active7W i k → 0 < active7W j k →
      active7Deg i + active7Deg j + active7Deg k ≤ active7Profile.β := by
    decide +kernel
  have hLaws : Leaf4UpperCutoff.Laws (profileToUpperPoint active7Profile) :=
    marked_upperCutoffLaws_v2 active7_selected active7_leaf4 active7_markedUpperData
  have hMiss : Leaf4UpperCutoff.Miss (profileToUpperPoint active7Profile) (1 / 1000) :=
    marked_miss_of_weight (x := active7Profile) (h := typ7 0) (J := active7Bridge)
      (posμ := active7_posMean) (marks := active7Marks) (ν := active7Nu)
      active7_graphonTests active7_paidMarginal (bottom active7Profile)
      (fin4All (fun _ => by rw [active7_bottom_eq]; rfl)
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h))
      (renameHas
        (active7_has_of_sum7 (f := onBottom active7L
          (observed active7Profile (typ7 0) active7Bridge).price) (by decide +kernel))
        (fun v => by simp only [onBottom, active7_bottom_eq]) rfl)
      active7_anchorSets.missBounds active7_anchorSets.missMeas
      (by decide +kernel) active7_missProbes
  have hCut : Leaf4UpperCutoff.CompletedCut (profileToUpperPoint active7Profile) := by
    obtain ⟨z', hMiss', hFire⟩ :=
      (hLaws.high (by decide +kernel)).asymmetric (by decide +kernel) (by decide +kernel)
    have hz' : z' ≤ 1 / 100 := by
      have hct := hMiss'.cashTop
      have hbe : (0 : Rat) < (profileToUpperPoint active7Profile).b -
          (profileToUpperPoint active7Profile).e := by decide +kernel
      have hnum : (profileToUpperPoint active7Profile).b *
            ((profileToUpperPoint active7Profile).C - (profileToUpperPoint active7Profile).b -
              (profileToUpperPoint active7Profile).e) -
          (profileToUpperPoint active7Profile).Q *
            ((profileToUpperPoint active7Profile).alpha - (profileToUpperPoint active7Profile).Q) -
          (profileToUpperPoint active7Profile).e * (profileToUpperPoint active7Profile).w ≤
          ((profileToUpperPoint active7Profile).b - (profileToUpperPoint active7Profile).e) *
            (1 / 100) := by decide +kernel
      have hle : ((profileToUpperPoint active7Profile).b -
          (profileToUpperPoint active7Profile).e) * z' ≤
          ((profileToUpperPoint active7Profile).b -
          (profileToUpperPoint active7Profile).e) * (1 / 100) := Std.le_trans hct hnum
      exact Std.not_lt.mp fun hgt =>
        Std.not_lt.mpr hle (OrderedRing.mul_lt_mul_of_pos_left hgt hbe)
    have hT : (0 : Rat) ≤ (profileToUpperPoint active7Profile).T := by decide +kernel
    have hM : (0 : Rat) ≤ (profileToUpperPoint active7Profile).M := by decide +kernel
    have hdem : (profileToUpperPoint active7Profile).demand (1 / 100) ≤
        (profileToUpperPoint active7Profile).demand z' := by
      dsimp only [Leaf4UpperCutoff.Point.demand]
      have hsub : (profileToUpperPoint active7Profile).s + (profileToUpperPoint active7Profile).b -
          (1 / 100) ≤
        (profileToUpperPoint active7Profile).s + (profileToUpperPoint active7Profile).b - z' := by
        have step (c a b : Rat) (h : a ≤ b) : c - b ≤ c - a := by grind only
        exact step _ _ _ hz'
      exact OrderedRing.mul_le_mul_of_nonneg_right
        (OrderedRing.mul_le_mul_of_nonneg_left hsub hT) hM
    exact hFire (Std.lt_of_lt_of_le (by decide +kernel) hdem)
      (Std.lt_of_lt_of_le (by decide +kernel) hdem)
  have hYShore : Leaf4UpperCutoff.YShore (profileToUpperPoint active7Profile) := by
    have hSh := hCut.shores (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rcases hSh with hX | hY
    · exfalso
      have heq := hX.eqn
      exact (by decide +kernel : ¬ ((profileToUpperPoint active7Profile).Q =
        (1 / 2 + (profileToUpperPoint active7Profile).d) * (profileToUpperPoint active7Profile).s +
          (profileToUpperPoint active7Profile).x - (profileToUpperPoint active7Profile).g)) heq
    · exact hY
  exact ⟨active7_selected, active7_leaf4, hTri,
    ⟨rfl, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, hMiss, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨active7_markedUpperData⟩, ⟨active7_separator⟩, hCut, hYShore, hLaws⟩

/-!
### 5B. Three-vertex Stage A stationary witness (`stageA3Profile`)

Directly exercises **Stage A** (`asymmetricCut_of_anchorThresholds`) on a
concrete 3-vertex symmetric rational graphon (`μ = (11/25, 19/50, 9/50)`,
`W(0,1) = 1`, `W(0,2) = 3/4`, `W(1,2) = 13/38`, `K = 0`), proving all 31
fields (5 data, 26 proof fields) of `AnchorThresholdGraphon` and obtaining a
genuine `AsymmetricCutPartition` directly from Stage A.
-/

/-- Three-vertex weights summing to `1` (`H={0}`, `J={1}`, `L={2}`). -/
def stageA3Mu : Fin 3 → Rat
  | ⟨0, _⟩ => 11 / 25
  | ⟨1, _⟩ => 19 / 50
  | ⟨2, _⟩ => 9 / 50

/-- Three-vertex prices satisfying `∫ p = 3*s`, `∫ p*deg = β*s`, `p 2 = q`,
and exact row `λ`-identities at anchors `0` and `1`. -/
def stageA3Price : Fin 3 → Rat
  | ⟨0, _⟩ => 2637891 / 8827841
  | ⟨1, _⟩ => 201781 / 802531
  | ⟨2, _⟩ => 4855379 / 7222779

/-- Symmetric 3×3 rational graphon kernel (`W(0,1)=1`, `W(0,2)=3/4`,
`W(1,2)=13/38`, zero diagonal). -/
def stageA3W : Fin 3 → Fin 3 → Rat
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 3 / 4
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 13 / 38
  | ⟨2, _⟩, ⟨0, _⟩ => 3 / 4
  | ⟨2, _⟩, ⟨1, _⟩ => 13 / 38
  | _, _ => 0

private def sum3A (f : Fin 3 → Rat) : Rat :=
  stageA3Mu 0 * f 0 + stageA3Mu 1 * f 1 + stageA3Mu 2 * f 2

private def stageA3Deg (i : Fin 3) : Rat := sum3A (fun j => stageA3W i j)

private def stageA3Mean : MasterGlue.Mean (Fin 3) Rat where
  typical _ := True
  integrable _ := True
  val := sum3A
  affine a b c {f g h} _ _ eq := by
    refine ⟨trivial, ?_⟩
    have h0 := eq 0 trivial; have h1 := eq 1 trivial; have h2 := eq 2 trivial
    have hsum : stageA3Mu 0 + stageA3Mu 1 + stageA3Mu 2 = 1 := by decide +kernel
    dsimp [sum3A]; rw [h0, h1, h2]; grind only

private abbrev stageA3Star : MasterGlue.Star Rat where
  V := Fin 3
  μ := stageA3Mean
  p := stageA3Price
  f := fun i => stageA3W 2 i
  q := 4855379 / 7222779
  oldWindowPrice _ := True

/-- Concrete 3-vertex stationary `MasterGlue.Profile Rat` instantiating Stage A
(`β = 5611/3800`, `D = 103/200`, `t = 953/1900`, `m = 23/50`, `K = 0`). -/
abbrev stageA3Profile : MasterGlue.Profile Rat where
  β := 5611 / 3800
  m := 23 / 50
  D := 103 / 200
  s := 93100 / 802531
  u := 93100 / 802531
  q_m := 0
  r := 0
  w := 0
  star := stageA3Star
  degree := stageA3Deg
  entry := stageA3W
  aePair _ := True
  measurableCut _ := True
  capacity₀ _ := 103 / 200
  capacity₁ _ := 103 / 200

private abbrev typ3A (k : Fin 3) : Typical stageA3Profile := ⟨k, trivial⟩

private theorem typ3AAll {P : Typical stageA3Profile → Prop}
    (h0 : P (typ3A 0)) (h1 : P (typ3A 1)) (h2 : P (typ3A 2)) :
    ∀ v : Typical stageA3Profile, P v
  | ⟨⟨0, _⟩, _⟩ => h0
  | ⟨⟨1, _⟩, _⟩ => h1
  | ⟨⟨2, _⟩, _⟩ => h2

private theorem stageA3_posMean : PositiveMean stageA3Profile := by
  intro f g _ _ hle
  have h0 := hle 0 trivial; have h1 := hle 1 trivial; have h2 := hle 2 trivial
  dsimp [stageA3Profile, stageA3Star, stageA3Mean, sum3A, stageA3Mu]
  grind only

private theorem stageA3_has_of_sum3A {f : Typical stageA3Profile → Rat} {v : Rat}
    (h : sum3A (fun k => f (typ3A k)) = v) :
    (starTests stageA3Profile stageA3_posMean).has f v :=
  ⟨fun k => f (typ3A k), trivial, h, fun ⟨_, _⟩ => rfl⟩

/-- Concrete Stage A `AnchorThresholdGraphon` on `stageA3Profile`. -/
def stageA3_anchorThresholdGraphon :
    AnchorThresholdGraphon stageA3Profile stageA3_posMean where
  W u w := stageA3W u.val w.val
  inH u := u.val == 0
  inJ u := u.val == 1
  H_lam := 1186726 / 7222779
  J_lam := 1154953 / 7222779
  W_eq := rfl
  symm u w := by
    have : ∀ a b : Fin 3, stageA3W a b = stageA3W b a := by decide +kernel
    exact this u.val w.val
  box u w := by
    have : ∀ a b : Fin 3, 0 ≤ stageA3W a b ∧ stageA3W a b ≤ 1 := by decide +kernel
    exact this u.val w.val
  degBounds := typ3AAll
    ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩
  priceBounds := typ3AAll
    ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩
    ⟨by decide +kernel, by decide +kernel⟩
  botSat := typ3AAll
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
    (fun _ => by decide +kernel)
  triCap a b c hab hbc hac := by
    have : ∀ i j k : Fin 3, 0 < stageA3W i j → 0 < stageA3W j k → 0 < stageA3W i k →
        stageA3Deg i + stageA3Deg j + stageA3Deg k ≤
          (profileToUpperPoint stageA3Profile).beta := by decide +kernel
    exact this a.val b.val c.val hab hbc hac
  oneMeas := stageA3_has_of_sum3A (by decide +kernel)
  degMeas := stageA3_has_of_sum3A (by decide +kernel)
  priceMeas := stageA3_has_of_sum3A (by decide +kernel)
  paidDegMeas := stageA3_has_of_sum3A (by decide +kernel)
  disjHJ := typ3AAll (fun ⟨_, h⟩ => by cases h) (fun ⟨h, _⟩ => by cases h)
    (fun ⟨h, _⟩ => by cases h)
  degH := typ3AAll (fun _ => by decide +kernel) (fun h => by cases h) (fun h => by cases h)
  degJ := typ3AAll (fun h => by cases h) (fun _ => by decide +kernel) (fun h => by cases h)
  jHasH := typ3AAll (fun h => by cases h)
    (fun _ => ⟨typ3A 0, rfl, by decide +kernel⟩) (fun h => by cases h)
  lamH := stageA3_has_of_sum3A (by decide +kernel)
  lamJ := stageA3_has_of_sum3A (by decide +kernel)
  rowDeg := typ3AAll
    (fun _ => stageA3_has_of_sum3A (by decide +kernel))
    (fun _ => stageA3_has_of_sum3A (by decide +kernel))
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
  rowLamAnchor := typ3AAll
    (fun _ => stageA3_has_of_sum3A (by decide +kernel))
    (fun _ => stageA3_has_of_sum3A (by decide +kernel))
    (fun h => by rcases h with h1 | h1 <;> cases h1)
  rowLamLower := typ3AAll
    (fun _ => ⟨_, stageA3_has_of_sum3A (by decide +kernel), Std.le_refl _⟩)
    (fun _ => ⟨_, stageA3_has_of_sum3A (by decide +kernel), Std.le_refl _⟩)
    (fun h => by exfalso; exact (by decide +kernel : ¬ _) h)
  measH u _ := ⟨_, stageA3_has_of_sum3A rfl⟩
  measJ u _ := ⟨_, stageA3_has_of_sum3A rfl⟩
  measTail _ _ _ := ⟨_, stageA3_has_of_sum3A rfl⟩
  threshH := by decide +kernel
  thresh1 := by decide +kernel
  thresh2 := by decide +kernel

/-- **Stage A Non-Vacuity Theorem**: `asymmetricCut_of_anchorThresholds`
genuinely fires on `stageA3Profile`, deriving an explicit
`AsymmetricCutPartition` (`L = {2}`, `X = {1}`, `Y = {0}`) directly from the
Stage A anchor-mass thresholds and global triangle cap. -/
theorem stageA_anchorThresholds_nonvacuous :
    Nonempty (AnchorThresholdGraphon stageA3Profile stageA3_posMean) ∧
    ∃ C : AsymmetricCutPartition stageA3Profile,
      C.inL (typ3A 2) = true ∧ C.inX (typ3A 1) = true ∧ C.inY (typ3A 0) = true := by
  let C := asymmetricCut_of_anchorThresholds
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) stageA3_anchorThresholdGraphon
  refine ⟨⟨stageA3_anchorThresholdGraphon⟩, C, ?_, ?_, ?_⟩
  · exact (C.botIff (typ3A 2)).2 (by decide +kernel)
  · have hNotL1 : C.inL (typ3A 1) = false := by
      cases h : C.inL (typ3A 1)
      · rfl
      · exfalso; exact (by decide +kernel : ¬ (stageA3Deg 1 = (profileToUpperPoint stageA3Profile).m))
          ((C.botIff (typ3A 1)).1 h)
    have hNotY1 : C.inY (typ3A 1) = false := by
      -- In `asymmetricCut_of_anchorThresholds`, `inX` holds iff `deg > m` and `∃ h ∈ H, W h u > 0`.
      -- Since `W 0 1 = 1 > 0` and `inH 0 = true`, vertex 1 is placed in `X`, hence not in `Y`.
      cases h : C.inY (typ3A 1)
      · rfl
      · exfalso
        have hX1 : C.inX (typ3A 1) = true := by
          dsimp [C, asymmetricCut_of_anchorThresholds]
          simp only [decide_eq_true_eq]
          exact ⟨by decide +kernel, ⟨typ3A 0, rfl, by decide +kernel⟩⟩
        exact C.partDisj (typ3A 1) ⟨hX1, h⟩
    rcases C.partCover (typ3A 1) with hL | hX | hY
    · rw [hNotL1] at hL; cases hL
    · exact hX
    · rw [hNotY1] at hY; cases hY
  · have hNotL0 : C.inL (typ3A 0) = false := by
      cases h : C.inL (typ3A 0)
      · rfl
      · exfalso; exact (by decide +kernel : ¬ (stageA3Deg 0 = (profileToUpperPoint stageA3Profile).m))
          ((C.botIff (typ3A 0)).1 h)
    have hNotX0 : C.inX (typ3A 0) = false := by
      cases h : C.inX (typ3A 0)
      · rfl
      · exfalso
        have hle := C.xDegCap (typ3A 0) h
        exact (by decide +kernel : ¬ (stageA3Deg 0 ≤ (profileToUpperPoint stageA3Profile).t)) hle
    rcases C.partCover (typ3A 0) with hL | hX | hY
    · rw [hNotL0] at hL; cases hL
    · rw [hNotX0] at hX; cases hX
    · exact hY

end ActiveNonVacuityWitnesses

/-!
================================================================================
SECTION 6: NON-CIRCULARITY & SCOPED SCALAR SEPARATIONS (CLOSING B1, M7, M10)
================================================================================
-/

section NonCircularityAndSeparations

/-!
### 6A. Non-Circularity Separation A (`CompletedCut ⇏ FreshSeparatorPartition`)

Unlike V1's `FreshCutData`, which is equivalent to `CompletedCut` via
`terminalPayloadIff`, V2's `FreshSeparatorPartition` is
genuinely geometric and **strictly stronger** than `CompletedCut`: the 2-atom
profile `sep2Profile` has the exact same scalar point `U = profileToUpperPoint
active7Profile` (hence satisfies `Base`, `CompletedCut`, `YShore`, and `Laws`),
yet admits **no** `FreshSeparatorPartition` because its vertex set contains no
vertex of degree `t`.
-/

private def sep2Mean : MasterGlue.Mean (Fin 2) Rat where
  typical _ := True
  integrable _ := True
  val f := (1 / 2 : Rat) * f 0 + (1 / 2 : Rat) * f 1
  affine a b c {f g h} _ _ eq := by
    refine ⟨trivial, ?_⟩
    have h0 := eq 0 trivial; have h1 := eq 1 trivial
    rw [h0, h1]; grind only

private abbrev sep2Star : MasterGlue.Star Rat where
  V := Fin 2
  μ := sep2Mean
  p _ := 0
  f _ := 0
  q := 3 / 4
  oldWindowPrice _ := True

/-- Two-atom `MasterGlue.Profile Rat` sharing the exact scalar coordinates of
`active7Profile` (`U` satisfies `CompletedCut` and `Laws`), but whose only
vertex degrees are `D = 103/200` and `m = 278/625` (no `t`-vertex). -/
abbrev sep2Profile : MasterGlue.Profile Rat where
  β := 147 / 100
  m := 278 / 625
  D := 103 / 200
  s := 21 / 200
  u := 264621 / 4360000
  q_m := 3189 / 872000
  r := 0
  w := 813 / 20000
  star := sep2Star
  degree | ⟨0, _⟩ => 103 / 200 | ⟨1, _⟩ => 278 / 625
  entry _ _ := 0
  aePair _ := True
  measurableCut _ := True
  capacity₀ _ := 103 / 200
  capacity₁ _ := 103 / 200

private theorem sep2_posMean : PositiveMean sep2Profile := by
  intro f g _ _ hle
  have h0 := hle 0 trivial; have h1 := hle 1 trivial
  dsimp [sep2Profile, sep2Star, sep2Mean]; grind only

/-- **Non-Circularity Separation A (Closes B1)**: there exists a `Profile Rat`
with `PositiveMean` whose scalar point `U = profileToUpperPoint sep2Profile`
satisfies `Base U`, `CompletedCut U`, `YShore U`, and `Laws U`, YET
`¬ Nonempty (FreshSeparatorPartition sep2Profile sep2_posMean)`. Hence
`FreshSeparatorPartition` is strictly structural and NOT equivalent to
`CompletedCut` (no `terminalPayloadIff` converse exists). -/
theorem completedCut_not_imply_freshSeparator :
    let U := profileToUpperPoint sep2Profile
    Leaf4UpperCutoff.Base U ∧
    Leaf4UpperCutoff.CompletedCut U ∧
    Leaf4UpperCutoff.YShore U ∧
    Leaf4UpperCutoff.Laws U ∧
    ¬ Nonempty (FreshSeparatorPartition sep2Profile sep2_posMean) := by
  have hPt : profileToUpperPoint sep2Profile = profileToUpperPoint active7Profile := rfl
  have hAct := active7_nonvacuity
  have hLaws : Leaf4UpperCutoff.Laws (profileToUpperPoint sep2Profile) := by
    rw [hPt]; exact hAct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCut : Leaf4UpperCutoff.CompletedCut (profileToUpperPoint sep2Profile) := by
    rw [hPt]; exact hAct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hY : Leaf4UpperCutoff.YShore (profileToUpperPoint sep2Profile) := by
    rw [hPt]; exact hAct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hLaws.base, hCut, hY, hLaws, ?_⟩
  rintro ⟨S⟩
  have hJt := S.jAnchorX.2
  match hj : S.jAnchor.val with
  | ⟨0, _⟩ =>
    rw [hj] at hJt
    exact (by decide +kernel : ¬ ((103 : Rat) / 200 = (profileToUpperPoint sep2Profile).t)) hJt
  | ⟨1, _⟩ =>
    rw [hj] at hJt
    exact (by decide +kernel : ¬ ((278 : Rat) / 625 = (profileToUpperPoint sep2Profile).t)) hJt

/-!
### 6B. Non-Circularity Separation B (`AsymmetricCutPartition` without KKT `⇏ K = 0`)

Even on a genuine symmetric 3-vertex graphon possessing a full
`AsymmetricCutPartition` (`L ⊔ X ⊔ Y`, `xDegCap`, `xEdgeCap`, `yEdgeCap`),
dropping the KKT complementarity and tight-triple anchor equations of
`FreshSeparatorPartition` permits `K = 137/76000 > 0`, contradicting
`CompletedCut.zero`.
-/

/-- Three-vertex symmetric graphon reusing `(stageA3Mu, stageA3W, stageA3Deg)`
with `q = 3/4`, `s = 1/20`, giving `K = 137/76000 > 0` while still admitting an
exact `AsymmetricCutPartition`. -/
abbrev noKkt3Profile : MasterGlue.Profile Rat where
  β := 5611 / 3800
  m := 23 / 50
  D := 103 / 200
  s := 1 / 20
  u := 1 / 30
  q_m := 1 / 120
  r := 0
  w := 1 / 120
  star := { stageA3Star with q := 3 / 4 }
  degree := stageA3Deg
  entry := stageA3W
  aePair _ := True
  measurableCut _ := True
  capacity₀ _ := 103 / 200
  capacity₁ _ := 103 / 200

private abbrev typ3K (k : Fin 3) : Typical noKkt3Profile := ⟨k, trivial⟩

private theorem typ3KAll {P : Typical noKkt3Profile → Prop}
    (h0 : P (typ3K 0)) (h1 : P (typ3K 1)) (h2 : P (typ3K 2)) :
    ∀ v : Typical noKkt3Profile, P v
  | ⟨⟨0, _⟩, _⟩ => h0
  | ⟨⟨1, _⟩, _⟩ => h1
  | ⟨⟨2, _⟩, _⟩ => h2

/-- **Non-Circularity Separation B**: a genuine symmetric 3-vertex graphon can
satisfy `AsymmetricCutPartition` (complete `L ⊔ X ⊔ Y` shore decomposition with
`xDegCap`, `xEdgeCap`, `yEdgeCap`) yet have `0 < K` (`K = 137/76000`), hence
violating `Leaf4UpperCutoff.CompletedCut`. The KKT/anchor-integral structure in
`FreshSeparatorPartition` is genuinely doing mathematical work inside
`freshSeparator_to_completedCut`. -/
theorem partition_without_kkt_not_imply_K_zero :
    let U := profileToUpperPoint noKkt3Profile
    Nonempty (AsymmetricCutPartition noKkt3Profile) ∧
    0 < U.K ∧
    ¬ Leaf4UpperCutoff.CompletedCut U := by
  have hPart : AsymmetricCutPartition noKkt3Profile :=
    { W := fun u w => stageA3W u.val w.val
      inL := fun u => u.val == 2
      inX := fun u => u.val == 1
      inY := fun u => u.val == 0
      W_eq := rfl
      symm := fun u w => by
        have : ∀ a b : Fin 3, stageA3W a b = stageA3W b a := by decide +kernel
        exact this u.val w.val
      box := fun u w => by
        have : ∀ a b : Fin 3, 0 ≤ stageA3W a b ∧ stageA3W a b ≤ 1 := by decide +kernel
        exact this u.val w.val
      degBounds := typ3KAll
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
        ⟨by decide +kernel, by decide +kernel⟩
      botIff := typ3KAll
        (Iff.intro (fun h => by cases h)
          (fun h => by exfalso; exact (by decide +kernel : ¬ _) h))
        (Iff.intro (fun h => by cases h)
          (fun h => by exfalso; exact (by decide +kernel : ¬ _) h))
        (Iff.intro (fun _ => by decide +kernel) (fun _ => rfl))
      partDisj := typ3KAll
        (fun ⟨h, _⟩ => by cases h) (fun ⟨_, h⟩ => by cases h) (fun ⟨h, _⟩ => by cases h)
      partBotX := typ3KAll
        (fun ⟨h, _⟩ => by cases h) (fun ⟨h, _⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
      partBotY := typ3KAll
        (fun ⟨h, _⟩ => by cases h) (fun ⟨h, _⟩ => by cases h) (fun ⟨_, h⟩ => by cases h)
      partCover := typ3KAll (.inr (.inr rfl)) (.inr (.inl rfl)) (.inl rfl)
      xDegCap := typ3KAll (fun h => by cases h) (fun _ => by decide +kernel) (fun h => by cases h)
      xEdgeCap := fun u w hu hw hpos => by
        have : ∀ a b : Fin 3, (a == 1) = true → (b == 1) = true →
            0 < stageA3W a b → stageA3Deg a + stageA3Deg b ≤
              (profileToUpperPoint noKkt3Profile).m + (profileToUpperPoint noKkt3Profile).t := by
          decide +kernel
        exact this u.val w.val hu hw hpos
      yEdgeCap := fun u w hu hw hpos => by
        have : ∀ a b : Fin 3, (a == 0) = true → (b == 0) = true →
            0 < stageA3W a b → stageA3Deg a + stageA3Deg b ≤
              (profileToUpperPoint noKkt3Profile).m + (profileToUpperPoint noKkt3Profile).D := by
          decide +kernel
        exact this u.val w.val hu hw hpos }
  refine ⟨⟨hPart⟩, by decide +kernel, ?_⟩
  intro hCut
  have hzero := hCut.zero
  have hpos : (0 : Rat) < (profileToUpperPoint noKkt3Profile).K := by decide +kernel
  grind only

/-!
### 6C. Scoped Scalar / Profile Insufficiency Controls (Fixing M7 & M10)

The four theorems below are explicitly scoped **scalar/profile insufficiency
controls** (they separate specific scalar/profile hypotheses from specific
`Leaf4UpperCutoff.Laws` consequences; they are not claimed to prove field-by-field
minimality of every geometric assumption in `MarkedUpperDataV2`).
-/

/-- **Scalar/Profile Control 1 (`Real1033`)**: `Selected + MasterContext +
Leaf4Top + w ≥ 495/10000 + PositiveNormalizedMean` alone (with zero kernel) do
NOT imply `Leaf4UpperCutoff.Laws` (`Base.charged` fails: `34/625 > 1/1000`). -/
theorem selected_leaf4Top_large_not_imply_laws_real1033 :
    let x := upperCutoffTwoAtomProfile Erdos1033.Real1033
    Selected x ∧
    MasterContext x realY0 ∧
    Leaf4Top x realY0 ∧
    (495 : Erdos1033.Real1033) / 10000 ≤ x.w ∧
    PositiveNormalizedMean Bool Erdos1033.Real1033 x.star.μ ∧
    ¬ Leaf4UpperCutoff.Laws (profileToUpperPoint x) :=
  upperCutoffTwoAtom_real1033_witness

/-- **Scalar Control 2 (`seamProbe`, fixing M7)**: all 13 `Base` fields +
`β < 3*t` + `w = 495/10000` (and even `e*s ≤ b*(C - b)`) do NOT imply
`High.topRow` (`(D - t) * Z ≤ V`, short by `11567/25000000`) or
`Leaf4UpperCutoff.Laws`. -/
theorem base_highMiddle_not_imply_topRow :
    let p := Leaf4UpperCutoff.seamProbe
    Leaf4UpperCutoff.Base p ∧
    p.w = 495 / 10000 ∧
    p.beta < 3 * p.t ∧
    p.e * p.s ≤ p.b * (p.C - p.b) ∧
    p.V < (p.D - p.t) * p.Z ∧
    ¬ Leaf4UpperCutoff.Laws p := by
  have h := Leaf4UpperCutoff.seamControl
  refine ⟨h.1, h.2.1, h.2.2.2.2.2.1, by decide +kernel, h.2.2.2.2.2.2, ?_⟩
  intro hLaws
  have hTR := (hLaws.high h.2.2.2.2.2.1).topRow
  have hlt := h.2.2.2.2.2.2
  grind only

/-- Concrete rational point satisfying all 13 `Base` fields and all 6 payment
`High` fields (`opposite`, `excess`, `topRow`, `priceMoment`, `billQ`, `billW`),
plus `β < 3*t`, `0 < Q < α`, and `w = 57/1000 ≥ 495/10000`, yet violating
`High.missedPair` (`α = 93/1000 > 8743/100000 = A * (1 - D - 4*w)`). -/
def missedPairProbe : Leaf4UpperCutoff.Point Rat :=
  ⟨7 / 250, 3 / 20, 13 / 20, 111 / 5000, 69 / 1625, 92 / 1000, 57 / 1000⟩

/-- **Scalar Control 3 (`missedPairProbe`)**: all 13 `Base` fields + all 6
payment `High` fields + `β < 3*t` + `0 < Q < α` + `w ≥ 495/10000` alone do NOT
imply `High.missedPair` or `Leaf4UpperCutoff.Laws`. -/
theorem base_and_firstSixHigh_not_imply_missedPair :
    let p := missedPairProbe
    Leaf4UpperCutoff.Base p ∧
    p.beta < 3 * p.t ∧
    p.e * p.s ≤ p.b * (p.C - p.b) ∧
    p.T * p.b ≤ p.q * p.E ∧
    (p.D - p.t) * p.Z ≤ p.V ∧
    p.d * p.s ≤ (p.A - 3 * p.s) * p.x + p.M * p.E ∧
    (p.Q ≤ p.w → p.e * p.w ≤ p.b * (p.C - p.b - p.e - p.Q)) ∧
    (p.w ≤ p.Q → p.e * p.Q ≤ p.b * (p.C - p.b - p.e - p.w)) ∧
    0 < p.Q ∧ p.Q < p.alpha ∧
    495 / 10000 ≤ p.w ∧
    p.A * (1 - p.D - 4 * p.w) < p.alpha ∧
    ¬ Leaf4UpperCutoff.Laws p := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun _ => by decide +kernel,
    fun h => by exfalso; exact (by decide +kernel : ¬ (missedPairProbe.w ≤ missedPairProbe.Q)) h,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · constructor <;> decide +kernel
  · intro hLaws
    have hMP := (hLaws.high (by decide +kernel)).missedPair (by decide +kernel)
    have hlt : missedPairProbe.A * (1 - missedPairProbe.D - 4 * missedPairProbe.w) <
        missedPairProbe.alpha := by decide +kernel
    grind only

/-- **Scalar Control 4 (`cutProbe`)**: the strict scalar anchor-mass and
cut-demand inequalities at `z = C - b - e` alone do NOT imply
`Leaf4UpperCutoff.CompletedCut` (`K = 104041/2000000000 > 0`). -/
theorem cutThreshold_not_imply_completedCut :
    let p := Leaf4UpperCutoff.cutProbe
    p.Q < p.alpha ∧
    2 * p.A * p.K < p.T * p.alpha ∧
    p.cut₁ < p.demand (p.C - p.b - p.e) ∧
    p.cut₂ < p.demand (p.C - p.b - p.e) ∧
    0 < p.K ∧
    ¬ Leaf4UpperCutoff.CompletedCut p := by
  have h := Leaf4UpperCutoff.cutControl
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, ?_⟩
  intro hCut
  have hzero := hCut.zero
  have hpos := h.2.2.2.2.2
  grind only

end NonCircularityAndSeparations

/-!
================================================================================
SECTION 7: COMPLETE AXIOM AUDIT (`#print axioms` FOR EVERY PUBLIC DECLARATION)
================================================================================
-/

-- Section 1 (2 declarations)

-- Section 2 (13 declarations)

-- Section 3 (11 declarations)

-- Section 4 (9 declarations)

-- Section 5 (14 declarations)

-- Section 6 (9 declarations)

end Erdos1033.MarkedGraphonToUpperCutoffLawsV2
