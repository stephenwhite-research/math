import Std

set_option Elab.async false
set_option autoImplicit false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band2Replay.Leaf4Cert

abbrev Interval := Int × Int
abbrev Box (ι : Type) := ι → Option Interval
abbrev Terms (ι : Type) := List (ι × Int)

structure Row (ι : Type) where
  terms : Terms ι
  rhs : Int

abbrev Matrix (ι κ : Type) := κ → Option (Row ι)
abbrev Dual (κ : Type) := List (κ × Nat)

variable {ι κ R : Type}

def dot [CommRing R] (x : ι → R) : Terms ι → R
  | [] => 0
  | (j,a) :: ts => Int.cast a * x j + dot x ts

def Within [CommRing R] [LE R] (v : R) (I : Interval) : Prop :=
  Int.cast I.1 ≤ v ∧ v ≤ Int.cast I.2

/-- Unlisted coordinates are unrestricted, not set equal to zero. -/
def InBox [CommRing R] [LE R] (B : Box ι) (x : ι → R) : Prop :=
  ∀ j I, B j = some I → Within (x j) I

def Satisfies [CommRing R] [LE R] (S : Int) (x : ι → R) (r : Row ι) : Prop :=
  dot x r.terms ≤ Int.cast (r.rhs * S)

def Feasible [CommRing R] [LE R] (S : Int) (A : Matrix ι κ) (x : ι → R) : Prop :=
  ∀ i r, A i = some r → Satisfies S x r

private def insertCoeff [DecidableEq ι] (j : ι) (a : Int) : Terms ι → Terms ι
  | [] => [(j,a)]
  | (k,b) :: ts =>
    if j = k then (k,a+b) :: ts else (k,b) :: insertCoeff j a ts

private def addScaled [DecidableEq ι] (w : Int) (u : Terms ι) (v : Terms ι) : Terms ι :=
  match u with
  | [] => v
  | (j,a) :: ts => insertCoeff j (w*a) (addScaled w ts v)

private theorem dot_insert [DecidableEq ι] [CommRing R] (x : ι → R) (j : ι) (a : Int)
    (ts : Terms ι) : dot x (insertCoeff j a ts) = Int.cast a * x j + dot x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨k,b⟩ := t
    by_cases h : j = k
    · subst k
      rw [insertCoeff, ite_eq_left (show j = j from rfl)]
      simp only [dot, Ring.intCast_add]; grind only
    · simp only [insertCoeff, ite_eq_right h, dot, ih]; grind only

private theorem dot_addScaled [DecidableEq ι] [CommRing R] (x : ι → R) (w : Int)
    (u v : Terms ι) : dot x (addScaled w u v) = Int.cast w * dot x u + dot x v := by
  induction u with
  | nil => simp only [addScaled, dot]; grind only
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    simp only [addScaled, dot_insert, dot, ih, Ring.intCast_mul]; grind only

/-- Combine column coefficients before choosing endpoints; repeated columns
and repeated row IDs are added. Absent and explicitly zero weights contribute nothing. -/
def combine [DecidableEq ι] (A : Matrix ι κ) : Dual κ → Option (Row ι)
  | [] => some ⟨[],0⟩
  | (_,0) :: ys => combine A ys
  | (i,n+1) :: ys => do
    let r ← A i
    let t ← combine A ys
    let w : Int := (n+1 : Nat)
    return ⟨addScaled w r.terms t.terms, w*r.rhs + t.rhs⟩

/-- The row-by-row sum `∑ yᵢ (aᵢ · x − S bᵢ)`, without grouping coefficients. -/
def weightedResidual [CommRing R] (S : Int) (A : Matrix ι κ) (x : ι → R) : Dual κ → Option R
  | [] => some 0
  | (_,0) :: ys => weightedResidual S A x ys
  | (i,n+1) :: ys => do
    let r ← A i
    let t ← weightedResidual S A x ys
    return Int.cast ((n+1 : Nat) : Int) * (dot x r.terms - Int.cast (r.rhs*S)) + t

theorem combine_exact [DecidableEq ι] [CommRing R] (S : Int) (A : Matrix ι κ)
    (x : ι → R) (y : Dual κ) {r : Row ι} (h : combine A y = some r) :
    weightedResidual S A x y = some (dot x r.terms - Int.cast (r.rhs*S)) := by
  induction y generalizing r with
  | nil =>
    simp only [combine, Option.some.injEq] at h; subst r
    simp only [weightedResidual, dot, Int.zero_mul, Ring.intCast_zero, Option.some.injEq]; grind only
  | cons p ys ih =>
    obtain ⟨i,w⟩ := p
    cases w with
    | zero => exact ih h
    | succ n =>
      cases hi : A i with
      | none => simp [combine, hi] at h
      | some a =>
        cases ht : combine A ys with
        | none => simp [combine, hi, ht] at h
        | some b =>
          simp [combine, hi, ht] at h; subst r
          simp [weightedResidual, hi, ih ht, dot_addScaled, Ring.intCast_add, Ring.intCast_mul]
          grind only

def boxMin (B : Box ι) : Terms ι → Option Int
  | [] => some 0
  | (j,a) :: ts => do
    let z ← boxMin B ts
    if a = 0 then return z
    let I ← B j
    return a * (if 0 ≤ a then I.1 else I.2) + z

/-- `cost = []` is the feasibility check. A singleton cost also gives
3051's signed-coordinate `_dual_diff` used to propose tighter bounds. -/
def dualDiff [DecidableEq ι] (S : Int) (B : Box ι) (A : Matrix ι κ) (y : Dual κ)
    (cost : Terms ι := []) : Option Int := do
  let r ← combine A y
  let m ← boxMin B (addScaled 1 cost r.terms)
  return m - r.rhs * S

def checkFarkasCert [DecidableEq ι] (S : Int) (B : Box ι) (A : Matrix ι κ) (y : Dual κ) : Bool :=
  match dualDiff S B A y with
  | some m => decide (0 < m)
  | none => false

section Soundness

variable [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

private theorem cast_mono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at h'; grind only

private theorem endpoint_lower (a : Int) {v : R} {I : Interval} (h : Within v I) :
    Int.cast (a * (if 0 ≤ a then I.1 else I.2)) ≤ Int.cast a * v := by
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left ha, Ring.intCast_mul]
    exact OrderedRing.mul_le_mul_of_nonneg_left h.1 (OrderedRing.nonneg_intCast_of_nonneg a ha)
  · rw [ite_eq_right ha, Ring.intCast_mul]
    have hn := cast_mono (R := R) (show a ≤ 0 by omega)
    rw [Ring.intCast_zero] at hn
    exact OrderedRing.mul_le_mul_of_nonpos_left h.2 hn

theorem boxMin_sound {x : ι → R} {B : Box ι} (hb : InBox B x) (t : Terms ι)
    {m : Int} (hm : boxMin B t = some m) : Int.cast m ≤ dot x t := by
  induction t generalizing m with
  | nil =>
    simp only [boxMin, Option.some.injEq] at hm
    subst m; simp only [dot, Ring.intCast_zero, Std.le_refl]
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    cases ht : boxMin B ts with
    | none => simp [boxMin, ht] at hm
    | some z =>
      have tail := ih ht
      by_cases ha : a = 0
      · subst a
        simp [boxMin, ht] at hm
        subst m; simp only [dot, Ring.intCast_zero]; grind only
      · cases hj : B j with
        | none => simp [boxMin, ht, ha, hj] at hm
        | some I =>
          simp [boxMin, ht, ha, hj] at hm
          subst m
          have head := endpoint_lower a (hb j I hj)
          simp only [dot, Ring.intCast_add]; grind only

theorem dualDiff_box_lower [DecidableEq ι] {S : Int} {B : Box ι} {A : Matrix ι κ}
    {x : ι → R} (hb : InBox B x) (y : Dual κ) (cost : Terms ι) {r : Row ι}
    (hr : combine A y = some r) {m : Int} (hm : dualDiff S B A y cost = some m) :
    Int.cast m ≤ dot x cost + dot x r.terms - Int.cast (r.rhs*S) := by
  cases hz : boxMin B (addScaled 1 cost r.terms) with
  | none => simp [dualDiff, hr, hz] at hm
  | some z =>
    simp [dualDiff, hr, hz] at hm; subst m
    have hl := boxMin_sound hb _ hz
    rw [dot_addScaled, Ring.intCast_one] at hl
    rw [Ring.intCast_sub]; grind only

theorem combine_sound [DecidableEq ι] {S : Int} {A : Matrix ι κ} {x : ι → R}
    (hf : Feasible S A x) (y : Dual κ) {r : Row ι} (hr : combine A y = some r) :
    Satisfies S x r := by
  induction y generalizing r with
  | nil =>
    simp only [combine, Option.some.injEq] at hr; subst r
    simp only [Satisfies, dot, Int.zero_mul, Ring.intCast_zero, Std.le_refl]
  | cons t ys ih =>
    obtain ⟨i,w⟩ := t
    cases w with
    | zero => exact ih hr
    | succ n =>
      cases hi : A i with
      | none => simp [combine, hi] at hr
      | some a =>
        cases ht : combine A ys with
        | none => simp [combine, hi, ht] at hr
        | some b =>
          simp [combine, hi, ht] at hr
          subst r
          let w : Int := (n+1 : Nat)
          have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (hf i a hi)
            (OrderedRing.nonneg_intCast_of_nonneg (R := R) w (Int.natCast_nonneg _))
          have h₂ := ih ht
          change Int.cast w * dot x a.terms ≤ Int.cast w * Int.cast (a.rhs*S) at h₁
          change dot x b.terms ≤ Int.cast (b.rhs*S) at h₂
          change dot x (addScaled w a.terms b.terms) ≤ Int.cast ((w*a.rhs+b.rhs)*S)
          simp only [dot_addScaled, Ring.intCast_add, Ring.intCast_mul] at *
          grind only

theorem dualDiff_sound [DecidableEq ι] {S : Int} {B : Box ι} {A : Matrix ι κ}
    {x : ι → R} (hb : InBox B x) (hf : Feasible S A x) (y : Dual κ) (cost : Terms ι)
    {m : Int} (hm : dualDiff S B A y cost = some m) : Int.cast m ≤ dot x cost := by
  cases hr : combine A y with
  | none => simp [dualDiff, hr] at hm
  | some r =>
    have hl := dualDiff_box_lower hb y cost hr hm
    have hu := combine_sound hf y hr
    change dot x r.terms ≤ Int.cast (r.rhs*S) at hu
    grind only

theorem checkFarkasCert_sound [DecidableEq ι] {S : Int} {B : Box ι} {A : Matrix ι κ}
    {y : Dual κ} (h : checkFarkasCert S B A y = true) :
    ¬ ∃ x : ι → R, InBox B x ∧ Feasible S A x := by
  rintro ⟨x,hb,hf⟩
  cases hm : dualDiff S B A y with
  | none => simp [checkFarkasCert, hm] at h
  | some m =>
    have pos : 0 < m := of_decide_eq_true (by simpa only [checkFarkasCert, hm] using h)
    have hu := dualDiff_sound hb hf y [] hm
    have hz : (Int.cast m : R) ≤ Int.cast (0 : Int) := by
      simpa only [dot, Ring.intCast_zero] using hu
    have := OrderedRing.le_of_intCast_le_intCast (R := R) m 0 hz
    omega

end Soundness

/-! Box-dependent rows for a bilinear node in grid units: `x i * x j = S * x k`.
The upper bounds are rounded outward exactly as in the four Python facets. -/

inductive Facet where | ll | uu | lu | ul

def ceilDiv (n S : Int) : Int := -((-n) / S)

theorem ceilDiv_upper (n : Int) {S : Int} (hS : 0 < S) : n ≤ ceilDiv n S * S := by
  have := Int.ediv_mul_le (-n) (show S ≠ 0 by omega)
  rw [ceilDiv, Int.neg_mul]; omega

def facetRow (f : Facet) (S : Int) (i j k : ι) (I J : Interval) : Row ι :=
  match f with
  | .ll => ⟨[(i,J.1),(j,I.1),(k,-S)], ceilDiv (I.1*J.1) S⟩
  | .uu => ⟨[(i,J.2),(j,I.2),(k,-S)], ceilDiv (I.2*J.2) S⟩
  | .lu => ⟨[(i,-J.2),(j,-I.1),(k,S)], ceilDiv (-(I.1*J.2)) S⟩
  | .ul => ⟨[(i,-J.1),(j,-I.2),(k,S)], ceilDiv (-(I.2*J.1)) S⟩

section Facets

variable [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem facetRow_sound (f : Facet) {S : Int} (hS : 0 < S) {i j k : ι} {x : ι → R}
    {I J : Interval} (hi : Within (x i) I) (hj : Within (x j) J)
    (hp : x i * x j = Int.cast S * x k) : Satisfies S x (facetRow f S i j k I J) := by
  obtain ⟨hil,hiu⟩ := hi
  obtain ⟨hjl,hju⟩ := hj
  have il : 0 ≤ x i - Int.cast I.1 := by grind only
  have iu : 0 ≤ Int.cast I.2 - x i := by grind only
  have jl : 0 ≤ x j - Int.cast J.1 := by grind only
  have ju : 0 ≤ Int.cast J.2 - x j := by grind only
  cases f with
  | ll =>
    have hp' := OrderedRing.mul_nonneg il jl
    have hr := cast_mono (R := R) (ceilDiv_upper (I.1*J.1) hS)
    simp only [Satisfies, facetRow, dot, Ring.intCast_mul, Ring.intCast_neg] at hr ⊢
    grind only
  | uu =>
    have hp' := OrderedRing.mul_nonneg iu ju
    have hr := cast_mono (R := R) (ceilDiv_upper (I.2*J.2) hS)
    simp only [Satisfies, facetRow, dot, Ring.intCast_mul, Ring.intCast_neg] at hr ⊢
    grind only
  | lu =>
    have hp' := OrderedRing.mul_nonneg il ju
    have hr := cast_mono (R := R) (ceilDiv_upper (-(I.1*J.2)) hS)
    simp only [Satisfies, facetRow, dot, Ring.intCast_neg, Ring.intCast_mul] at hr ⊢
    grind only
  | ul =>
    have hp' := OrderedRing.mul_nonneg iu jl
    have hr := cast_mono (R := R) (ceilDiv_upper (-(I.2*J.1)) hS)
    simp only [Satisfies, facetRow, dot, Ring.intCast_neg, Ring.intCast_mul] at hr ⊢
    grind only

end Facets

inductive SourceRow (ι : Type) where
  | stated (row : Row ι)
  | facet (f : Facet) (i j k : ι)

def materialize (S : Int) (B : Box ι) : SourceRow ι → Option (Row ι)
  | .stated r => some r
  | .facet f i j k => do return facetRow f S i j k (← B i) (← B j)

def matrix (S : Int) (B : Box ι) (M : κ → Option (SourceRow ι)) : Matrix ι κ :=
  fun i => (M i).bind (materialize S B)

def SourceSatisfied [CommRing R] [LE R] (S : Int) (x : ι → R) : SourceRow ι → Prop
  | .stated r => Satisfies S x r
  | .facet _ i j k => x i * x j = Int.cast S * x k

def SourceFeasible [CommRing R] [LE R] (S : Int) (M : κ → Option (SourceRow ι)) (x : ι → R) : Prop :=
  ∀ i r, M i = some r → SourceSatisfied S x r

theorem sourceFeasible_relaxes [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {S : Int} (hS : 0 < S) {B : Box ι}
    {M : κ → Option (SourceRow ι)} {x : ι → R} (hb : InBox B x) (hf : SourceFeasible S M x) :
    Feasible S (matrix S B M) x := by
  intro idx r hr
  cases hs : M idx with
  | none => simp [matrix, hs] at hr
  | some src =>
    have h := hf idx src hs
    cases src with
    | stated a =>
      simp [matrix, hs, materialize] at hr; subst r; exact h
    | facet f i j k =>
      cases hi : B i with
      | none => simp [matrix, hs, materialize, hi] at hr
      | some I =>
        cases hj : B j with
        | none => simp [matrix, hs, materialize, hi, hj] at hr
        | some J =>
          simp [matrix, hs, materialize, hi, hj] at hr; subst r
          exact facetRow_sound f hS (hb i I hi) (hb j J hj) h

theorem checkFarkasCert_source_sound [DecidableEq ι] [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] {S : Int} (hS : 0 < S)
    {B : Box ι} {M : κ → Option (SourceRow ι)} {y : Dual κ}
    (h : checkFarkasCert S B (matrix S B M) y = true) :
    ¬ ∃ x : ι → R, InBox B x ∧ SourceFeasible S M x := by
  rintro ⟨x,hb,hf⟩
  exact checkFarkasCert_sound h ⟨x,hb,sourceFeasible_relaxes hS hb hf⟩

end Erdos1033.Band2Replay.Leaf4Cert

namespace Erdos1033.Band2Replay

abbrev I := Int × Int
def S : Int := 100000000
def point (n : Int) : I := (n,n)
def addI (i j : I) : I := (i.1+j.1,i.2+j.2)
def negI (i : I) : I := (-i.2,-i.1)
def scaleI (a : Int) (i : I) : I :=
  if 0 ≤ a then (a*i.1,a*i.2) else (a*i.2,a*i.1)
def hull (i j : I) : I := (min i.1 j.1,max i.2 j.2)
def meet (i j : I) : I := (max i.1 j.1,min i.2 j.2)
def mulI (i j : I) : I := hull (scaleI i.1 j) (scaleI i.2 j)
def ceilDiv (a d : Int) : Int := -((-a)/d)
def outDiv (i : I) (d : Int) : I := (i.1/d,ceilDiv i.2 d)
def fixedMul (i j : I) : I := outDiv (mulI i j) S
def posDiv (i j : I) : I :=
  (i.1 / (if 0 ≤ i.1 then j.2 else j.1), ceilDiv i.2 (if 0 ≤ i.2 then j.1 else j.2))

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def Within (v : R) (i : I) : Prop := Int.cast i.1 ≤ v ∧ v ≤ Int.cast i.2

private theorem cast_mono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at h'; grind only

private theorem cast_pos {a : Int} (h : 0 < a) : 0 < (Int.cast a : R) := by
  have h' := cast_mono (R := R) (show 1 ≤ a by omega)
  rw [Ring.intCast_ofNat] at h'; grind only

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem point_sound (a : Int) : Within (Int.cast a : R) (point a) :=
  ⟨Std.le_refl _, Std.le_refl _⟩

theorem add_sound {u v : R} {i j : I} (hu : Within u i) (hv : Within v j) :
    Within (u+v) (addI i j) := by
  obtain ⟨a,b⟩ := hu; obtain ⟨c,d⟩ := hv
  simp only [Within,addI,Ring.intCast_add]; constructor <;> grind only

theorem neg_sound {v : R} {i : I} (h : Within v i) : Within (-v) (negI i) := by
  obtain ⟨a,b⟩ := h
  simp only [Within,negI,Ring.intCast_neg]; constructor <;> grind only

theorem scale_sound (k : Int) {v : R} {i : I} (h : Within v i) :
    Within (Int.cast k*v) (scaleI k i) := by
  obtain ⟨l,u⟩ := h
  by_cases hk : 0 ≤ k
  · have hh := OrderedRing.nonneg_intCast_of_nonneg (R := R) k hk
    simpa only [Within,scaleI,ite_eq_left hk,Ring.intCast_mul] using
      And.intro (OrderedRing.mul_le_mul_of_nonneg_left l hh)
        (OrderedRing.mul_le_mul_of_nonneg_left u hh)
  · have hh := cast_mono (R := R) (show k ≤ 0 by omega)
    rw [Ring.intCast_zero] at hh
    simpa only [Within,scaleI,ite_eq_right hk,Ring.intCast_mul] using
      And.intro (OrderedRing.mul_le_mul_of_nonpos_left u hh)
        (OrderedRing.mul_le_mul_of_nonpos_left l hh)

private theorem hull_left {i j : I} {v : R} (h : Within v i) : Within v (hull i j) :=
  ⟨Std.le_trans (cast_mono (Int.min_le_left ..)) h.1,
   Std.le_trans h.2 (cast_mono (Int.le_max_left ..))⟩

private theorem hull_right {i j : I} {v : R} (h : Within v j) : Within v (hull i j) :=
  ⟨Std.le_trans (cast_mono (Int.min_le_right ..)) h.1,
   Std.le_trans h.2 (cast_mono (Int.le_max_right ..))⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem meet_sound {i j : I} {v : R} (a : Within v i) (b : Within v j) :
    Within v (meet i j) := by
  change Int.cast (max i.1 j.1) ≤ v ∧ v ≤ Int.cast (min i.2 j.2)
  constructor
  · rw [Int.max_def]; split <;> first | exact a.1 | exact b.1
  · rw [Int.min_def]; split <;> first | exact a.2 | exact b.2

theorem mul_sound {u v : R} {i j : I} (hu : Within u i) (hv : Within v j) :
    Within (u*v) (mulI i j) := by
  have l : Within (Int.cast i.1*v) (mulI i j) := hull_left (scale_sound _ hv)
  have h : Within (Int.cast i.2*v) (mulI i j) := hull_right (scale_sound _ hv)
  rcases Std.le_total (a := 0) (b := v) with hp|hn
  · exact ⟨Std.le_trans l.1 (OrderedRing.mul_le_mul_of_nonneg_right hu.1 hp),
           Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right hu.2 hp) h.2⟩
  · exact ⟨Std.le_trans h.1 (OrderedRing.mul_le_mul_of_nonpos_right hu.2 hn),
           Std.le_trans (OrderedRing.mul_le_mul_of_nonpos_right hu.1 hn) l.2⟩

theorem floor_lower {v : R} {a d : Int} (hd : 0 < d)
    (ha : Int.cast a ≤ v*Int.cast d) : Int.cast (a/d) ≤ v := by
  have hh := cast_mono (R := R) (Int.ediv_mul_le a (show d ≠ 0 by omega))
  rw [Ring.intCast_mul] at hh
  by_cases h : Int.cast (a/d) ≤ v
  · exact h
  · have := OrderedRing.mul_lt_mul_of_pos_right (show v < Int.cast (a/d) by grind only)
      (cast_pos (R := R) hd)
    grind only

theorem ceil_upper {v : R} {a d : Int} (hd : 0 < d)
    (ha : v*Int.cast d ≤ Int.cast a) : v ≤ Int.cast (ceilDiv a d) := by
  have h := floor_lower (v := -v) (a := -a) hd (by rw [Ring.intCast_neg]; grind only)
  unfold ceilDiv; rw [Ring.intCast_neg]; grind only

theorem outDiv_sound {v : R} {i : I} {d : Int} (hd : 0 < d)
    (h : Within (v*Int.cast d) i) : Within v (outDiv i d) :=
  ⟨floor_lower hd h.1,ceil_upper hd h.2⟩

theorem fixedMul_sound {x y z : R} {i j : I} (hx : Within x i) (hy : Within y j)
    (hp : z*Int.cast S = x*y) : Within z (fixedMul i j) :=
  outDiv_sound (by decide : 0 < S) (hp ▸ mul_sound hx hy)

private theorem denom_anti {n l u : Int} (hn : 0 ≤ n) (hl : 0 < l) (hu : l ≤ u) :
    n/u ≤ n/l := by
  apply (Int.le_ediv_iff_mul_le hl).mpr
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hu (Int.ediv_nonneg hn (by omega)))
    (Int.ediv_mul_le _ (by omega))

private theorem denom_mono {n l u : Int} (hn : n ≤ 0) (hl : 0 < l) (hu : l ≤ u) :
    n/l ≤ n/u := by
  have h : n/l ≤ 0 := (Int.ediv_le_iff_le_mul hl).mpr (by omega)
  apply (Int.le_ediv_iff_mul_le (by omega : 0 < u)).mpr
  exact Int.le_trans (Int.mul_le_mul_of_nonpos_left h hu) (Int.ediv_mul_le _ (by omega))

/-- The sign-selected integer quotient is exactly the outward hull, not a heuristic. -/
theorem posDiv_eq_hull (i j : I) (hl : 0 < j.1) (hu : j.1 ≤ j.2) :
    posDiv i j = hull (outDiv i j.1) (outDiv i j.2) := by
  apply Prod.ext
  · change i.1/(if 0 ≤ i.1 then j.2 else j.1) = min (i.1/j.1) (i.1/j.2)
    split
    next h => exact (Int.min_eq_right (denom_anti h hl hu)).symm
    next h => exact (Int.min_eq_left (denom_mono (by omega) hl hu)).symm
  · change ceilDiv i.2 (if 0 ≤ i.2 then j.1 else j.2) = max (ceilDiv i.2 j.1) (ceilDiv i.2 j.2)
    split
    next h =>
      have hh := denom_mono (n := -i.2) (by omega) hl hu
      exact (Int.max_eq_left (by unfold ceilDiv; omega)).symm
    next h =>
      have hh := denom_anti (n := -i.2) (by omega) hl hu
      exact (Int.max_eq_right (by unfold ceilDiv; omega)).symm

theorem posDiv_sound {x y : R} {i j : I} (hd : 0 < j.1)
    (hy : Within y j) (hp : Within (x*y) i) : Within x (posDiv i j) := by
  have hj := OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (Std.le_trans hy.1 hy.2)
  have he : 0 < j.2 := by omega
  rw [posDiv_eq_hull i j hd hj]
  rcases Std.le_total (a := 0) (b := x) with h|h
  · have l := floor_lower he (Std.le_trans hp.1 (OrderedRing.mul_le_mul_of_nonneg_left hy.2 h))
    have u := ceil_upper hd (Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hy.1 h) hp.2)
    exact ⟨Std.le_trans (cast_mono (Int.min_le_right ..)) l,
           Std.le_trans u (cast_mono (Int.le_max_left ..))⟩
  · have l := floor_lower hd (Std.le_trans hp.1 (OrderedRing.mul_le_mul_of_nonpos_left hy.1 h))
    have u := ceil_upper he (Std.le_trans (OrderedRing.mul_le_mul_of_nonpos_left hy.2 h) hp.2)
    exact ⟨Std.le_trans (cast_mono (Int.min_le_left ..)) l,
           Std.le_trans u (cast_mono (Int.le_max_right ..))⟩

namespace C
export Erdos1033.Band2Replay.Leaf4Cert (Terms Box InBox Row Feasible dot SourceRow SourceFeasible
  Facet SourceSatisfied dualDiff dualDiff_sound sourceFeasible_relaxes Dual matrix
  checkFarkasCert checkFarkasCert_source_sound)
end C

/- Zero is absent; each stored endpoint is a biased 48-bit integer. -/
structure Packed where
  size : Nat
  data : Nat

def Packed.read (p : Packed) (j : Nat) : Option I :=
  if j < p.size then
    let v := (p.data >>> (96*j)) &&& 0xffffffffffffffffffffffff
    if v = 0 then none else
      some ((Int.ofNat (v &&& 0xffffffffffff)) - 140737488355328,
            (Int.ofNat (v >>> 48)) - 140737488355328)
  else none

inductive Table (α : Type) where
  | nil
  | bin (a : α) (left right : Table α)

def Table.at? {α : Type} : Table α → Nat → Option α
  | .nil, _ => none
  | .bin a _ _, 0 => some a
  | .bin _ l r, n+1 => if n%2 = 0 then l.at? (n/2) else r.at? (n/2)

inductive Op where
  | prim
  | lin (c den : Int) (ts : C.Terms Nat)
  | mul (i j : Nat)
  | div (i j : Nat)
  | pos (i : Nat)

structure Model where
  ops : Table Op
  rows : Table (C.Row Nat)
  root : Packed

def Op.Holds (z : Nat → R) (k : Nat) : Op → Prop
  | .prim => True
  | .lin c d ts => z k * Int.cast d = Int.cast c + C.dot z ts
  | .mul i j => z k * Int.cast S = z i * z j
  | .div i j => z k * z j = z i * Int.cast S
  | .pos i => (z k = 0 ∧ z i ≤ 0) ∨ (z k = z i ∧ 0 ≤ z i)

structure Algebra (m : Model) (z : Nat → R) : Prop where
  op : ∀ k o, m.ops.at? k = some o → o.Holds z k
  row : C.Feasible S m.rows.at? z

def weightedBox (B : C.Box Nat) : C.Terms Nat → Option I
  | [] => some (point 0)
  | (j,k)::ts => do return addI (scaleI k (← B j)) (← weightedBox B ts)

theorem weightedBox_sound {B : C.Box Nat} {z : Nat → R} (hb : C.InBox B z)
    (ts : C.Terms Nat) {i : I} (hh : weightedBox B ts = some i) : Within (C.dot z ts) i := by
  induction ts generalizing i with
  | nil =>
    simp only [weightedBox, Option.some.injEq] at hh
    subst i; simpa only [C.dot,Ring.intCast_zero] using (point_sound (R := R) 0)
  | cons t ts ih =>
    obtain ⟨j,k⟩ := t
    cases hj : B j with
    | none => simp [weightedBox,hj] at hh
    | some a =>
      cases ht : weightedBox B ts with
      | none => simp [weightedBox,hj,ht] at hh
      | some b =>
        simp [weightedBox,hj,ht] at hh; subst i
        exact add_sound (scale_sound k (hb j a hj)) (ih ht)

def posI (i : I) : I := (max 0 i.1,max 0 i.2)

theorem posI_sound {u v : R} {i : I} (h : Within v i)
    (ho : (u = 0 ∧ v ≤ 0) ∨ (u = v ∧ 0 ≤ v)) : Within u (posI i) := by
  obtain ⟨hl,hu⟩ := h
  have hr := cast_mono (R := R) (Int.le_max_right 0 i.2)
  have hz := cast_mono (R := R) (Int.le_max_left 0 i.2)
  rw [Ring.intCast_zero] at hz
  rcases ho with ⟨rfl,hv⟩|⟨rfl,hv⟩
  · refine ⟨?_,hz⟩
    change Int.cast (max 0 i.1) ≤ 0
    rw [Int.max_def]; split <;> first | exact Std.le_trans hl hv | simp [Ring.intCast_zero]
  · refine ⟨?_,Std.le_trans hu hr⟩
    change Int.cast (max 0 i.1) ≤ u
    rw [Int.max_def]; split <;> first | exact hl | simpa only [Ring.intCast_zero] using hv

def encloseOp (b : Packed) (B : C.Box Nat) (k : Nat) (o : Op) : Option I := do
  match o with
  | .prim => b.read k
  | .lin c d ts =>
    if 0 < d then return outDiv (addI (point c) (← weightedBox B ts)) d else none
  | .mul i j => return fixedMul (← B i) (← B j)
  | .div i j =>
    let a ← B i
    let h ← B j
    if 0 < h.1 then return posDiv (scaleI S a) h else none
  | .pos i => return posI (← B i)

theorem calc_sound {z : Nat → R} {b : Packed} (hb : C.InBox b.read z)
    {B : C.Box Nat} (hB : C.InBox B z) {k : Nat} {o : Op} (ho : o.Holds z k)
    {v : I} (h : encloseOp b B k o = some v) : Within (z k) v := by
  cases o with
  | prim => exact hb k v h
  | lin c d ts =>
    by_cases hd : 0 < d
    · cases hw : weightedBox B ts with
      | none => simp [encloseOp,hd,hw] at h
      | some w =>
        simp [encloseOp,hd,hw] at h; subst v
        apply outDiv_sound hd
        rw [show z k * Int.cast d = Int.cast c + C.dot z ts from ho]
        exact add_sound (point_sound c) (weightedBox_sound hB ts hw)
    · simp [encloseOp,hd] at h
  | mul i j =>
    cases ha : B i with
    | none => simp [encloseOp,ha] at h
    | some a =>
      cases hh : B j with
      | none => simp [encloseOp,ha,hh] at h
      | some h' =>
        simp [encloseOp,ha,hh] at h; subst v
        exact fixedMul_sound (hB i a ha) (hB j h' hh) ho
  | div i j =>
    cases ha : B i with
    | none => simp [encloseOp,ha] at h
    | some a =>
      cases hh : B j with
      | none => simp [encloseOp,ha,hh] at h
      | some h' =>
        by_cases hp : 0 < h'.1
        · simp [encloseOp,ha,hh,hp] at h; subst v
          apply posDiv_sound hp (hB j h' hh)
          have eqn : z k * z j = Int.cast S * z i := by
            change z k * z j = z i * Int.cast S at ho; grind only
          rw [eqn]; exact scale_sound S (hB i a ha)
        · simp [encloseOp,ha,hh,hp] at h
  | pos i =>
    cases ha : B i with
    | none => simp [encloseOp,ha] at h
    | some a =>
      simp [encloseOp,ha] at h; subst v
      exact posI_sound (hB i a ha) ho

def earlier (e : Packed) (k i : Nat) : Option I := if i < k then e.read i else none

def envelopeOK (m : Model) (b e : Packed) : Bool :=
  (List.range e.size).all fun k =>
    match e.read k with
    | none => true
    | some i => (m.ops.at? k).bind (encloseOp b (earlier e k) k) == some i

theorem envelope_sound {m : Model} {z : Nat → R} (hr : Algebra m z) {b e : Packed}
    (hb : C.InBox b.read z) (hc : envelopeOK m b e = true) : C.InBox e.read z := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    have hk : k < e.size := by
      by_cases hh : k < e.size
      · exact hh
      · simp [Packed.read,hh] at hi
    have hh := List.all_eq_true.mp hc k (List.mem_range.mpr hk)
    simp only [hi,beq_iff_eq] at hh
    obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hh
    apply calc_sound hb (B := earlier e k) ?_ (hr.op k o ho) h
    intro l v hv
    by_cases hl : l < k
    · exact ih l hl v (by simpa only [earlier,ite_eq_left hl] using hv)
    · simp [earlier,hl] at hv

def which (n : Nat) : C.Facet :=
  match n with | 1 => .ll | 2 => .uu | 3 => .lu | _ => .ul

def source (m : Model) (idx : Nat) : Option (C.SourceRow Nat) :=
  let k := idx/5
  let a := idx%5
  if a = 0 then (m.rows.at? k).map .stated else do
    match ← m.ops.at? k with
    | .mul i j => return .facet (which a) i j k
    | .div i j => return .facet (which a) k j i
    | _ => none

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem source_sound {m : Model} {z : Nat → R} (hr : Algebra m z) :
    C.SourceFeasible S (source m) z := by
  intro idx r h
  unfold source at h
  dsimp only at h
  split at h
  · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    exact hr.row _ v hv
  · cases h₁ : m.ops.at? (idx/5) with
    | none => simp [h₁] at h
    | some o =>
      have h₂ := hr.op _ o h₁
      cases o <;> simp [h₁] at h
      all_goals subst r; simp only [C.SourceSatisfied, Op.Holds] at *; grind only

def D : Int := 16777216*S
abbrev Weights := C.Dual Nat
abbrev Jobs := List (Nat × Weights)

def objective (m : Model) (e : Packed) (j : Nat) (upper : Bool) (y : Weights) : Option Int := do
  let n ← C.dualDiff S e.read (C.matrix S e.read (source m)) y [(j,if upper then -D else D)]
  return if upper then -(n/D) else n/D

theorem objective_sound {m : Model} {e : Packed} {z : Nat → R} (hb : C.InBox e.read z)
    (hr : Algebra m z) {j : Nat} {upper : Bool} {y : Weights} {v : Int}
    (h : objective m e j upper y = some v) :
    if upper then z j ≤ Int.cast v else Int.cast v ≤ z j := by
  have hf := C.sourceFeasible_relaxes (by decide : 0 < S) hb (source_sound hr)
  cases hn : C.dualDiff S e.read (C.matrix S e.read (source m)) y [(j,if upper then -D else D)] with
  | none => simp [objective,hn] at h
  | some n =>
    have h₁ := C.dualDiff_sound hb hf _ _ hn
    simp [objective,hn] at h
    subst v
    cases upper
    · apply floor_lower (by decide : 0 < D)
      simp only [Bool.false_eq_true,ite_false,C.dot] at h₁
      grind only
    · simp only [ite_true,C.dot,Ring.intCast_neg] at h₁
      have h₂ := floor_lower (v := -z j) (a := n) (d := D) (by decide) (by grind only)
      simp only [ite_true,Ring.intCast_neg]; grind only

def checkedSide (m : Model) (e : Packed) (jobs : Jobs) (j : Nat) (up : Bool)
    (old new : Int) : Bool :=
  (if up then decide (old ≤ new) else decide (new ≤ old)) ||
    match (jobs.lookup (2*j + if up then 1 else 0)).bind (objective m e j up) with
    | none => false
    | some v => if up then decide (v ≤ new) else decide (new ≤ v)

theorem side_sound {m : Model} {e : Packed} {z : Nat → R} (he : C.InBox e.read z)
    (hr : Algebra m z) {j : Nat} {up : Bool} {jobs : Jobs} {a b : Int}
    (ha : if up then z j ≤ Int.cast a else Int.cast a ≤ z j)
    (hc : checkedSide m e jobs j up a b = true) :
    if up then z j ≤ Int.cast b else Int.cast b ≤ z j := by
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · cases up <;> simp at h ha ⊢
    · exact Std.le_trans (cast_mono h) ha
    · exact Std.le_trans ha (cast_mono h)
  · cases hw : jobs.lookup (2*j + if up then 1 else 0) with
    | none => simp [hw] at h
    | some w =>
      cases hv : objective m e j up w with
      | none => simp [hw,hv] at h
      | some v =>
        have hh := objective_sound he hr hv
        simp only [hw,Option.bind_some,hv] at h
        cases up <;> simp at h hh ⊢
        · exact Std.le_trans (cast_mono h) hh
        · exact Std.le_trans hh (cast_mono h)

def reaches (m : Model) (b e out : Packed) (jobs : Jobs) : Bool :=
  (List.range out.size).all fun j =>
    match out.read j with
    | none => true
    | some (l,u) =>
      match b.read j with
      | none => false
      | some (a,c) => checkedSide m e jobs j false a l && checkedSide m e jobs j true c u

theorem reaches_sound {m : Model} {z : Nat → R} (hr : Algebra m z) {b e out : Packed}
    (hb : C.InBox b.read z) (he : C.InBox e.read z) {jobs : Jobs}
    (hc : reaches m b e out jobs = true) : C.InBox out.read z := by
  intro j I hj
  have hj' : j < out.size := by
    by_cases h : j < out.size
    · exact h
    · simp [Packed.read,h] at hj
  have hh := List.all_eq_true.mp hc j (List.mem_range.mpr hj')
  obtain ⟨l,u⟩ := I
  cases ho : b.read j with
  | none => simp [hj,ho] at hh
  | some a =>
    obtain ⟨v,w⟩ := a
    simp only [hj,ho,Bool.and_eq_true] at hh
    have h := hb _ _ ho
    exact ⟨side_sound (up := false) he hr h.1 hh.1, side_sound (up := true) he hr h.2 hh.2⟩

def close (m : Model) (e : Packed) (y : Weights) : Bool :=
  C.checkFarkasCert S e.read (C.matrix S e.read (source m)) y

theorem close_sound {m : Model} {z : Nat → R} (hr : Algebra m z) {e : Packed}
    (he : C.InBox e.read z) {y : Weights} (hc : close m e y = true) : False :=
  C.checkFarkasCert_source_sound (by decide : 0 < S) hc ⟨z,he,source_sound hr⟩

def splitBox (b : Packed) (k : Nat) (v : Int) (right : Bool) (j : Nat) : Option I := do
  let (l,u) ← b.read j
  return if j ≠ k then (l,u) else if right then (max l v,u) else (l,min u v)

def covers (B : C.Box Nat) (p : Packed) : Bool :=
  (List.range p.size).all fun j =>
    match p.read j with
    | none => true
    | some i => B j == some i

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem covers_sound {z : Nat → R} {B : C.Box Nat} (h : C.InBox B z) {p : Packed}
    (hc : covers B p = true) : C.InBox p.read z := by
  intro j i hi
  have hj : j < p.size := by
    by_cases hn : j < p.size
    · exact hn
    · simp [Packed.read,hn] at hi
  have hh := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
  exact h _ _ (by simpa only [hi,beq_iff_eq] using hh)

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem split_sound {z : Nat → R} {b : Packed} (hb : C.InBox b.read z) (k : Nat) (v : Int) :
    C.InBox (splitBox b k v false) z ∨ C.InBox (splitBox b k v true) z := by
  rcases Std.le_total (a := z k) (b := Int.cast v) with h|h
  · left; intro j i hi
    cases ho : b.read j with
    | none => simp [splitBox,ho] at hi
    | some a =>
      have hh := hb j a ho
      by_cases hj : j = k
      · subst j; simp [splitBox,ho] at hi; subst i
        exact ⟨hh.1, by change z k ≤ Int.cast (min a.2 v); rw [Int.min_def]; split <;> first | exact hh.2 | exact h⟩
      · simp [splitBox,ho,hj] at hi; subst i; exact hh
  · right; intro j i hi
    cases ho : b.read j with
    | none => simp [splitBox,ho] at hi
    | some a =>
      have hh := hb j a ho
      by_cases hj : j = k
      · subst j; simp [splitBox,ho] at hi; subst i
        exact ⟨by change Int.cast (max a.1 v) ≤ z k; rw [Int.max_def]; split <;> first | exact hh.1 | exact h,hh.2⟩
      · simp [splitBox,ho,hj] at hi; subst i; exact hh

theorem empty_sound {z : Nat → R} {b : Packed} (hb : C.InBox b.read z) {i : I} {j : Nat}
    (h : b.read j = some i) (he : i.2 < i.1) : False := by
  have hh := hb j i h
  have := OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (Std.le_trans hh.1 hh.2)
  omega

inductive Shape where
  | leaf (originalNode : Nat)
  | fork (k : Nat) (cut : Int) (left right : Shape)

def Shape.count : Shape → Nat × Nat
  | .leaf _ => (1,1)
  | .fork _ _ l r => (1+l.count.1+r.count.1,l.count.2+r.count.2)

/-- Every constructor other than a split preserves the original tree shape. Only
a terminal Farkas proof or an empty primitive interval may discharge a leaf. -/
inductive Checked (m : Model) : Shape → Packed → Prop where
  | dual {b e y id} : envelopeOK m b e = true → close m e y = true → Checked m (.leaf id) b
  | empty {b j i id} : b.read j = some i → i.2 < i.1 → Checked m (.leaf id) b
  | tighten {t b e out w} : envelopeOK m b e = true → reaches m b e out w = true →
      Checked m t out → Checked m t b
  | split {k cut l r b bl br} : covers (splitBox b k cut false) bl = true →
      covers (splitBox b k cut true) br = true →
      Checked m l bl → Checked m r br → Checked m (.fork k cut l r) b

theorem Checked.excludes {m : Model} {t : Shape} {b : Packed} (hc : Checked m t b)
    {z : Nat → R} (hr : Algebra m z) (hb : C.InBox b.read z) : False := by
  induction hc with
  | dual he hf => exact close_sound hr (envelope_sound hr hb he) hf
  | empty ha hh => exact empty_sound hb ha hh
  | tighten he hh _ ih => exact ih (reaches_sound hr hb (envelope_sound hr hb he) hh)
  | split hl hu _ _ li ri =>
    rcases split_sound hb _ _ with h|h
    · exact li (covers_sound h hl)
    · exact ri (covers_sound h hu)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def weights : Nat → Nat → Weights
  | 0, _ => []
  | n+1, x => ((x &&& 65535),(x >>> 16) &&& 0xffffffffffff) :: weights n (x >>> 64)

def originalMargin (m : Model) (e : Packed) (y : Weights) : Option Int :=
  C.dualDiff S e.read (C.matrix S e.read (source m)) y

/- The primitive-only interface. All affine, product, quotient and positive-part
coordinates are functions of the input, not additional premises. -/
def Table.cap {α : Type} : Table α → Nat
  | .nil => 0
  | .bin _ l r => 2 * max l.cap r.cap + 1

theorem Table.index_lt {α : Type} (t : Table α) {j : Nat} {x : α}
    (hh : t.at? j = some x) : j < t.cap := by
  induction t generalizing j with
  | nil => simp [Table.at?] at hh
  | bin a l r hl hr =>
    cases j with
    | zero => simp [Table.cap]
    | succ k =>
      simp only [Table.at?] at hh
      split at hh
      · have := hl hh; simp only [Table.cap]; omega
      · have := hr hh; simp only [Table.cap]; omega

def Op.parents : Op → List Nat
  | .prim => [] | .lin _ _ ts => ts.map Prod.fst
  | .mul i j | .div i j => [i,j] | .pos i => [i]

def layout (m : Model) (e : Packed) : Bool :=
  ((List.range m.ops.cap).all fun k =>
    match m.ops.at? k with
    | none => true
    | some o => (e.read k).isSome && o.parents.all (fun i => decide (i < k))) &&
  ((List.range m.root.size).all fun k =>
    match m.root.read k with
    | none => true
    | some _ => match m.ops.at? k with | some .prim => true | _ => false)

section Physical
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]
open Classical in
noncomputable def Op.eval (u z : Nat → F) (k : Nat) : Op → F
  | .prim => u k
  | .lin c d ts => (Int.cast c + C.dot z ts)/Int.cast d
  | .mul i j => z i*z j/Int.cast S
  | .div i j => z i*Int.cast S/z j
  | .pos i => if z i ≤ 0 then 0 else z i

noncomputable def lift (m : Model) (u : Nat → F) (k : Nat) : F :=
  let prev := fun i => if _h : i < k then lift m u i else 0
  match m.ops.at? k with | none => 0 | some o => o.eval u prev k
termination_by k

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dot_agree (u v : Nat → F) (ts : C.Terms Nat)
    (h : ∀ j ∈ ts.map Prod.fst, u j = v j) : C.dot u ts = C.dot v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    simp only [C.dot,h j (by simp),ih (fun i hi => h i (by simp [hi]))]

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem eval_agree (u z z' : Nat → F) (k : Nat) (o : Op)
    (h : ∀ i ∈ o.parents, z i = z' i) : o.eval u z k = o.eval u z' k := by
  cases o with
  | prim => rfl
  | lin c d ts => simp only [Op.eval,dot_agree z z' ts h]
  | mul i j => simp only [Op.eval,h i (by simp [Op.parents]),h j (by simp [Op.parents])]
  | div i j => simp only [Op.eval,h i (by simp [Op.parents]),h j (by simp [Op.parents])]
  | pos i =>
    classical
    exact congrArg (fun v : F => if v ≤ 0 then 0 else v) (h i (by simp [Op.parents]))

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem lift_eq {m : Model} (u : Nat → F) {k : Nat} {o : Op}
    (h : m.ops.at? k = some o) (hp : ∀ i ∈ o.parents, i < k) :
    lift m u k = o.eval u (lift m u) k := by
  rw [lift, h]
  exact eval_agree u _ _ k o (fun i hi => dite_eq_left (hp i hi))

private theorem eval_holds {m : Model} {u : Nat → F} {B : C.Box Nat} {k : Nat}
    {o : Op} {v : I} (hB : C.InBox B (lift m u)) (h : encloseOp m.root B k o = some v)
    (eqn : lift m u k = o.eval u (lift m u) k) : o.Holds (lift m u) k := by
  cases o with
  | prim => trivial
  | lin c d ts =>
    have hd : 0 < d := by
      by_cases hh : 0 < d
      · exact hh
      · simp [encloseOp,hh] at h
    change lift m u k * Int.cast d = _
    rw [eqn]; exact Field.div_mul_cancel (by have := cast_pos (R := F) hd; grind only)
  | mul i j =>
    change lift m u k * Int.cast S = _
    rw [eqn]; exact Field.div_mul_cancel (by have := cast_pos (R := F) (by decide : 0 < S); grind only)
  | div i j =>
    cases ha : B i with
    | none => simp [encloseOp,ha] at h
    | some a =>
      cases hb : B j with
      | none => simp [encloseOp,ha,hb] at h
      | some b =>
        have hp : 0 < b.1 := by
          by_cases hh : 0 < b.1
          · exact hh
          · simp [encloseOp,ha,hb,hh] at h
        have pos := Std.lt_of_lt_of_le (cast_pos (R := F) hp) (hB _ _ hb).1
        change lift m u k * lift m u j = _
        rw [eqn]; exact Field.div_mul_cancel (by grind only)
  | pos i =>
    by_cases h : lift m u i ≤ 0
    · exact .inl ⟨by simpa only [Op.eval,ite_eq_left h] using eqn,h⟩
    · exact .inr ⟨by simpa only [Op.eval,ite_eq_right h] using eqn,by grind only⟩

/-- On the original box every division is defined; the lifted point obeys
all defining equations and all its primitive coordinates retain their bounds. -/
theorem lift_sound {m : Model} {e : Packed} (hc : envelopeOK m m.root e = true)
    (hl : layout m e = true) {u : Nat → F} (hu : C.InBox m.root.read u) :
    (∀ k o, m.ops.at? k = some o → o.Holds (lift m u) k) ∧ C.InBox m.root.read (lift m u) := by
  obtain ⟨hcols,hprim⟩ := Bool.and_eq_true_iff.mp hl
  have root : C.InBox m.root.read (lift m u) := by
    intro k i hi
    have hk : k < m.root.size := by
      by_cases h : k < m.root.size
      · exact h
      · simp [Packed.read,h] at hi
    have hh := List.all_eq_true.mp hprim k (List.mem_range.mpr hk)
    have h : m.ops.at? k = some .prim := by
      cases ho : m.ops.at? k with
      | none => simp [hi,ho] at hh
      | some o => cases o <;> simp_all
    rw [lift_eq u h (by simp [Op.parents])]
    exact hu _ _ hi
  have stored (k : Nat) : ∀ i, e.read k = some i →
      ∃ o, m.ops.at? k = some o ∧ o.Holds (lift m u) k ∧ Within (lift m u k) i := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi
      have hk : k < e.size := by
        by_cases h : k < e.size
        · exact h
        · simp [Packed.read,h] at hi
      have he := List.all_eq_true.mp hc k (List.mem_range.mpr hk)
      simp only [hi,beq_iff_eq] at he
      obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp he
      have hw := List.all_eq_true.mp hcols k (List.mem_range.mpr (m.ops.index_lt ho))
      simp only [ho,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hw
      have pre : C.InBox (earlier e k) (lift m u) := by
        intro j v hv
        by_cases hj : j < k
        · obtain ⟨_,_,_,ha⟩ := ih j hj v (by simpa only [earlier,ite_eq_left hj] using hv)
          exact ha
        · simp [earlier,hj] at hv
      have exactOp := eval_holds pre h (lift_eq u ho hw.2)
      exact ⟨o,ho,exactOp,calc_sound root pre exactOp h⟩
  refine ⟨?_,root⟩
  intro k o ho
  have hw := List.all_eq_true.mp hcols k (List.mem_range.mpr (m.ops.index_lt ho))
  simp only [ho,Bool.and_eq_true] at hw
  cases hi : e.read k with
  | none => simp [hi] at hw
  | some i =>
    obtain ⟨o',ho',hh,_⟩ := stored k i hi
    rw [ho] at ho'; cases ho'; exact hh

end Physical



end Erdos1033.Band2Replay
