import Std

/-! exact dual test. A coordinate `x j` is in grid units: a row
with exported right-hand side `b` means `a · x ≤ b * S`. Coordinates need not
be integers. Missing bounds or active rows fail closed. -/

set_option autoImplicit false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Leaf4Cert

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

private def UniqueCols (ts : Terms ι) : Prop := (ts.map Prod.fst).Nodup

private theorem insert_keys [DecidableEq ι] (j : ι) (a : Int) (ts : Terms ι) (k : ι) :
    k ∈ (insertCoeff j a ts).map Prod.fst ↔ k = j ∨ k ∈ ts.map Prod.fst := by
  induction ts with
  | nil => simp [insertCoeff]
  | cons t ts ih =>
    obtain ⟨l,b⟩ := t
    by_cases h : j = l
    · subst l; rw [insertCoeff, ite_eq_left (show j = j from rfl)]
      simp only [List.map_cons, List.mem_cons]; grind only
    · rw [insertCoeff, ite_eq_right h]
      simp only [List.map_cons, List.mem_cons, ih]; grind only

private theorem insert_unique [DecidableEq ι] (j : ι) (a : Int) (ts : Terms ι)
    (h : UniqueCols ts) : UniqueCols (insertCoeff j a ts) := by
  induction ts with
  | nil => simp [UniqueCols, insertCoeff]
  | cons t ts ih =>
    obtain ⟨k,b⟩ := t
    obtain ⟨hk,ht⟩ := List.nodup_cons.mp h
    by_cases he : j = k
    · rw [insertCoeff, ite_eq_left he]; exact h
    · rw [insertCoeff, ite_eq_right he]; apply List.nodup_cons.mpr
      exact ⟨fun hm => ((insert_keys j a ts k).mp hm).elim (fun e => he e.symm) hk, ih ht⟩

private theorem addScaled_unique [DecidableEq ι] (w : Int) (u v : Terms ι) (h : UniqueCols v) :
    UniqueCols (addScaled w u v) := by
  induction u with
  | nil => exact h
  | cons t ts ih => exact insert_unique _ _ _ ih

private theorem combine_unique [DecidableEq ι] (A : Matrix ι κ) (y : Dual κ) {r : Row ι}
    (h : combine A y = some r) : UniqueCols r.terms := by
  induction y generalizing r with
  | nil => simp only [combine, Option.some.injEq] at h; subst r; exact List.nodup_nil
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
          exact addScaled_unique _ _ _ (ih ht)

private theorem dot_congr [CommRing R] {x z : ι → R} (ts : Terms ι)
    (h : ∀ j, j ∈ ts.map Prod.fst → x j = z j) : dot x ts = dot z ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    simp only [dot, h j List.mem_cons_self, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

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

private theorem boxMin_attained [DecidableEq ι] {B : Box ι}
    (valid : ∀ j I, B j = some I → I.1 ≤ I.2) (ts : Terms ι) (hu : UniqueCols ts)
    {m : Int} (hm : boxMin B ts = some m) :
    ∃ x : ι → R, InBox B x ∧ dot x ts = Int.cast m := by
  induction ts generalizing m with
  | nil =>
    simp only [boxMin, Option.some.injEq] at hm; subst m
    refine ⟨fun j => Int.cast (((B j).map Prod.fst).getD 0), ?_, Ring.intCast_zero.symm⟩
    intro j I hj
    simpa [Within, hj] using
      And.intro (Std.le_refl (Int.cast I.1 : R)) (cast_mono (R := R) (valid j I hj))
  | cons t ts ih =>
    obtain ⟨j,a⟩ := t
    obtain ⟨fresh,hu'⟩ := List.nodup_cons.mp hu
    cases ht : boxMin B ts with
    | none => simp [boxMin, ht] at hm
    | some z =>
      obtain ⟨x,hb,hx⟩ := ih hu' ht
      by_cases ha : a = 0
      · subst a; simp [boxMin, ht] at hm; subst m
        refine ⟨x,hb,?_⟩; simp only [dot, Ring.intCast_zero, hx]; grind only
      · cases hj : B j with
        | none => simp [boxMin, ht, ha, hj] at hm
        | some I =>
          simp [boxMin, ht, ha, hj] at hm; subst m
          let v : R := Int.cast (if 0 ≤ a then I.1 else I.2)
          let x' (k : ι) := if k = j then v else x k
          have hv : Within v I := by
            have le := cast_mono (R := R) (valid j I hj)
            by_cases h : 0 ≤ a
            · simpa only [Within, v, ite_eq_left h] using And.intro (Std.le_refl _) le
            · simpa only [Within, v, ite_eq_right h] using And.intro le (Std.le_refl _)
          have he : dot x' ts = dot x ts := by
            apply dot_congr
            intro k hk
            exact ite_eq_right (show k ≠ j by rintro rfl; exact fresh hk)
          have hself : x' j = v := ite_eq_left rfl
          refine ⟨x', ?_, ?_⟩
          · intro k J hJ
            by_cases hk : k = j
            · subst k; rw [hj] at hJ; cases hJ; rw [hself]; exact hv
            · simpa only [x', ite_eq_right hk] using hb k J hJ
          · simp only [dot, hself, he, hx, v, Ring.intCast_add, Ring.intCast_mul]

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

/-- On a nonempty independent-coordinate box the computed margin is attained.
The extremizing point need not satisfy the rows. -/
theorem dualDiff_corner [DecidableEq ι] {S : Int} {B : Box ι} {A : Matrix ι κ}
    (valid : ∀ j I, B j = some I → I.1 ≤ I.2) (y : Dual κ) (cost : Terms ι)
    {r : Row ι} (hr : combine A y = some r) {m : Int} (hm : dualDiff S B A y cost = some m) :
    ∃ x : ι → R, InBox B x ∧ dot x cost + dot x r.terms - Int.cast (r.rhs*S) = Int.cast m := by
  cases hz : boxMin B (addScaled 1 cost r.terms) with
  | none => simp [dualDiff, hr, hz] at hm
  | some z =>
    simp [dualDiff, hr, hz] at hm; subst m
    obtain ⟨x,hb,hx⟩ := boxMin_attained (R := R) valid _
      (addScaled_unique _ _ _ (combine_unique A y hr)) hz
    rw [dot_addScaled, Ring.intCast_one] at hx
    exact ⟨x,hb,by rw [Ring.intCast_sub]; grind only⟩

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

theorem checkFarkasCert_sound_rat {d : Nat} {S : Int} {B : Box (Fin d)} {A : Matrix (Fin d) κ}
    {y : Dual κ} (h : checkFarkasCert S B A y = true) :
    ¬ ∃ x : Fin d → Rat, InBox B x ∧ Feasible S A x := checkFarkasCert_sound h

theorem checkFarkasCert_sound_int {d : Nat} {S : Int} {B : Box (Fin d)} {A : Matrix (Fin d) κ}
    {y : Dual κ} (h : checkFarkasCert S B A y = true) :
    ¬ ∃ x : Fin d → Int, InBox B x ∧ Feasible S A x := checkFarkasCert_sound h

private theorem dot_scale_right [CommRing R] (z : ι → R) (c : R) (ts : Terms ι) :
    dot (fun j => z j * c) ts = dot z ts * c := by
  induction ts with
  | nil => simp only [dot]; grind only
  | cons t ts ih => obtain ⟨j,a⟩ := t; simp only [dot, ih]; grind only

def InPhysicalBox (S : Int) (B : Box ι) (z : ι → Rat) : Prop :=
  ∀ j I, B j = some I → (I.1 : Rat)/S ≤ z j ∧ z j ≤ (I.2 : Rat)/S

def PhysicalFeasible (A : Matrix ι κ) (z : ι → Rat) : Prop :=
  ∀ i r, A i = some r → dot z r.terms ≤ (r.rhs : Rat)

/-- In the original LP coordinates the rows are exactly `a · z ≤ b`, with
box endpoints `lo/S, hi/S`. Multiplication by `S` imposes no integrality. -/
theorem checkFarkasCert_physical_sound [DecidableEq ι] {S : Int} (hS : 0 < S)
    {B : Box ι} {A : Matrix ι κ} {y : Dual κ} (h : checkFarkasCert S B A y = true) :
    ¬ ∃ z : ι → Rat, InPhysicalBox S B z ∧ PhysicalFeasible A z := by
  rintro ⟨z,hb,hf⟩
  have pos : 0 < (S : Rat) := Rat.intCast_pos.mpr hS
  have sn := Rat.le_of_lt pos
  have sne := (Rat.ne_of_lt pos).symm
  apply checkFarkasCert_sound (R := Rat) h
  refine ⟨fun j => z j * (S : Rat), ?_, ?_⟩
  · intro j I hI
    obtain ⟨hl,hu⟩ := hb j I hI
    have a := Rat.mul_le_mul_of_nonneg_right hl sn
    have b := Rat.mul_le_mul_of_nonneg_right hu sn
    rw [Rat.div_mul_cancel sne] at a b
    exact ⟨a,b⟩
  · intro i r hr
    unfold Satisfies
    rw [dot_scale_right, Ring.intCast_mul]
    exact Rat.mul_le_mul_of_nonneg_right (hf i r hr) sn

private theorem floor_grid {m D : Int} (hD : 0 < D) {z : Rat}
    (h : (m : Rat) ≤ z * (D : Rat)) : ((m/D : Int) : Rat) ≤ z := by
  have l := Rat.intCast_le_intCast.mpr (Int.ediv_mul_le m (show D ≠ 0 by omega))
  rw [Rat.intCast_mul] at l
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans l h) (Rat.intCast_pos.mpr hD)

/-- In 3051 `D = 2^24 * S`. Floor division gives a conservative lower
endpoint even for negative margins and off-grid points. -/
theorem tighten_lower_sound [DecidableEq ι] {S D : Int} (hD : 0 < D) {B : Box ι}
    {A : Matrix ι κ} {x : ι → Rat} (hb : InBox B x) (hf : Feasible S A x) (y : Dual κ)
    (j : ι) {m : Int} (hm : dualDiff S B A y [(j,D)] = some m) :
    ((m/D : Int) : Rat) ≤ x j := by
  apply floor_grid hD
  have h := dualDiff_sound hb hf y [(j,D)] hm
  simpa only [dot, Rat.add_zero, Rat.mul_comm (D : Rat)] using h

theorem tighten_upper_sound [DecidableEq ι] {S D : Int} (hD : 0 < D) {B : Box ι}
    {A : Matrix ι κ} {x : ι → Rat} (hb : InBox B x) (hf : Feasible S A x) (y : Dual κ)
    (j : ι) {m : Int} (hm : dualDiff S B A y [(j,-D)] = some m) :
    x j ≤ ((-(m/D) : Int) : Rat) := by
  have h := dualDiff_sound hb hf y [(j,-D)] hm
  have h' : (m : Rat) ≤ (-x j) * (D : Rat) := by
    simpa only [dot, Rat.add_zero, Rat.intCast_neg, Rat.neg_mul, Rat.mul_comm (D : Rat)] using h
  have hu := Rat.neg_le_neg (floor_grid hD h')
  simpa only [Rat.neg_neg, Rat.intCast_neg] using hu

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

namespace Strip

def lowerEdge (s : Rat) : Rat := (6/1000)*s
def pivot (s : Rat) : Rat := (1/100)*s
def upperEdge : Rat := 495/10000
def rootLo : Rat := 23/1000
def rootHi : Rat := 1666667/10000000

inductive Band where | b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8

/-- Both the absolute window and the slope constraints are present in `DEFAULT_BANDS`. -/
def window : Band → Rat × Rat
  | .b0 => (13/100000, 167/100000)
  | .b1 => (23/100000, 3/1000)
  | .b2 => (3/1000, 6/1000)
  | .b3 => (6/1000, 10/1000)
  | .b4 => (10/1000, 18/1000)
  | .b5 => (18/1000, 27/1000)
  | .b6 => (27/1000, 34/1000)
  | .b7 => (34/1000, 40/1000)
  | .b8 => (40/1000, upperEdge)

def slopeTest : Band → Rat → Rat → Prop
  | .b0, s, w => lowerEdge s ≤ w ∧ w ≤ pivot s
  | _, s, w => pivot s ≤ w

def InBand (b : Band) (s w : Rat) : Prop :=
  (window b).1 ≤ w ∧ w ≤ (window b).2 ∧ slopeTest b s w

instance (b : Band) (s w : Rat) : Decidable (InBand b s w) := by
  cases b <;> unfold InBand slopeTest <;> infer_instance

theorem first_product : lowerEdge rootLo = 138/1000000 := by decide +kernel

theorem seam_one_overlap {s : Rat} (hs : rootLo ≤ s) : 13/100000 < lowerEdge s :=
  Std.lt_of_lt_of_le (by decide +kernel : (13/100000 : Rat) < lowerEdge rootLo)
    (Rat.mul_le_mul_of_nonneg_left hs (by decide +kernel : (0 : Rat) ≤ 6/1000))

theorem seam_one {s w : Rat} (hs : rootLo ≤ s) :
    w ≤ lowerEdge s ∨ 13/100000 ≤ w := by
  rcases Rat.le_total (a := w) (b := lowerEdge s) with h | h
  · exact .inl h
  · exact .inr (Rat.le_trans (Rat.le_of_lt (seam_one_overlap hs)) h)

private theorem lower_le_pivot {s : Rat} (hs : rootLo ≤ s) : lowerEdge s ≤ pivot s :=
  Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (6/1000 : Rat) ≤ 1/100)
    (Rat.le_trans (by decide +kernel : (0 : Rat) ≤ rootLo) hs)

private theorem pivot_low {s : Rat} (hs : rootLo ≤ s) : 23/100000 ≤ pivot s :=
  Rat.le_trans (by decide +kernel : (23/100000 : Rat) ≤ pivot rootLo)
    (Rat.mul_le_mul_of_nonneg_left hs (by decide +kernel : (0 : Rat) ≤ 1/100))

private theorem pivot_high {s : Rat} (hs : s ≤ rootHi) : pivot s ≤ 167/100000 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hs (by decide +kernel : (0 : Rat) ≤ 1/100))
    (by decide +kernel : pivot rootHi ≤ 167/100000)

theorem band_zero_covers {s w : Rat} (hl : rootLo ≤ s) (hu : s ≤ rootHi)
    (hw : lowerEdge s ≤ w) (hp : w ≤ pivot s) : InBand .b0 s w :=
  ⟨Rat.le_trans (Rat.le_of_lt (seam_one_overlap hl)) hw, Rat.le_trans hp (pivot_high hu), hw, hp⟩

theorem lower_seam_shared {s : Rat} (hl : rootLo ≤ s) (hu : s ≤ rootHi) :
    InBand .b0 s (lowerEdge s) := band_zero_covers hl hu Rat.le_refl (lower_le_pivot hl)

theorem ratio_seam_shared {s : Rat} (hl : rootLo ≤ s) (hu : s ≤ rootHi) :
    InBand .b0 s (pivot s) ∧ InBand .b1 s (pivot s) :=
  ⟨band_zero_covers hl hu (lower_le_pivot hl) Rat.le_refl,
   pivot_low hl, Rat.le_trans (pivot_high hu) (by decide +kernel), Rat.le_refl⟩

/-- After the ratio seam no upper bound on `s` is needed. Each failed upper
test is the lower endpoint of the next closed window. -/
theorem bands_one_to_eight {s w : Rat} (hs : rootLo ≤ s) (hp : pivot s ≤ w)
    (hu : w ≤ upperEdge) : ∃ b : Band, InBand b s w := by
  rcases Rat.le_total (a := w) (b := 3/1000) with h | h₁
  · exact ⟨.b1, Rat.le_trans (pivot_low hs) hp, h, hp⟩
  rcases Rat.le_total (a := w) (b := 6/1000) with h | h₂
  · exact ⟨.b2, h₁, h, hp⟩
  rcases Rat.le_total (a := w) (b := 10/1000) with h | h₃
  · exact ⟨.b3, h₂, h, hp⟩
  rcases Rat.le_total (a := w) (b := 18/1000) with h | h₄
  · exact ⟨.b4, h₃, h, hp⟩
  rcases Rat.le_total (a := w) (b := 27/1000) with h | h₅
  · exact ⟨.b5, h₄, h, hp⟩
  rcases Rat.le_total (a := w) (b := 34/1000) with h | h₆
  · exact ⟨.b6, h₅, h, hp⟩
  rcases Rat.le_total (a := w) (b := 40/1000) with h | h₇
  · exact ⟨.b7, h₆, h, hp⟩
  exact ⟨.b8, h₇, hu, hp⟩

theorem seam_two {s w : Rat} (hl : rootLo ≤ s) (hu : s ≤ rootHi)
    (hw : lowerEdge s ≤ w) (ht : w ≤ upperEdge) : ∃ b : Band, InBand b s w := by
  rcases Rat.le_total (a := w) (b := pivot s) with hp | hp
  · exact ⟨.b0, band_zero_covers hl hu hw hp⟩
  · exact bands_one_to_eight hl hp ht

theorem band_union_iff {s w : Rat} (hl : rootLo ≤ s) (hu : s ≤ rootHi) :
    (∃ b : Band, InBand b s w) ↔ lowerEdge s ≤ w ∧ w ≤ upperEdge := by
  constructor
  · rintro ⟨b,_,hhi,hr⟩
    constructor
    · cases b <;> first | exact hr.1 | exact Rat.le_trans (lower_le_pivot hl) hr
    · exact Rat.le_trans hhi (by cases b <;> decide +kernel)
  · rintro ⟨hw,ht⟩; exact seam_two hl hu hw ht

theorem seam_three (w : Rat) : w ≤ upperEdge ∨ upperEdge ≤ w := Rat.le_total

theorem upper_seam_shared {s : Rat} (hu : s ≤ rootHi) : InBand .b8 s upperEdge :=
  ⟨by decide +kernel, Rat.le_refl, Rat.le_trans (pivot_high hu) (by decide +kernel)⟩

/-- The outer three-way split itself needs neither root bound on `s`. -/
theorem three_way_partition (s w : Rat) :
    w ≤ lowerEdge s ∨ (lowerEdge s ≤ w ∧ w ≤ upperEdge) ∨ upperEdge ≤ w := by
  rcases Rat.le_total (a := w) (b := lowerEdge s) with h | h
  · exact .inl h
  rcases seam_three w with h' | h'
  · exact .inr (.inl ⟨h,h'⟩)
  · exact .inr (.inr h')

theorem strip_exhaustion {s w : Rat} (hl : rootLo ≤ s) (hu : s ≤ rootHi) :
    w ≤ lowerEdge s ∨ (∃ b : Band, InBand b s w) ∨ upperEdge ≤ w :=
  (three_way_partition s w).imp_right (Or.imp_left (band_union_iff hl hu).mpr)

/-- The script's absolute Band 0 cap precludes the lower-bound-only claim. -/
theorem missing_upper_bound_counterexample :
    rootLo ≤ 1 ∧ lowerEdge 1 < 1/125 ∧ (1/125 : Rat) < upperEdge ∧
      ¬ ∃ b : Band, InBand b 1 (1/125) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨b,h⟩
  cases b <;> revert h <;> decide +kernel

end Strip

namespace Band8

def scale : Int := 100000000

structure Sample where
  bounds : List (Nat × Interval)
  records : List (Nat × Nat × SourceRow Nat)

def Sample.box (t : Sample) : Box Nat := fun j => t.bounds.lookup j
def Sample.source (t : Sample) (i : Nat) : Option (SourceRow Nat) :=
  (t.records.lookup i).map Prod.snd
def Sample.weights (t : Sample) : Dual Nat := t.records.map fun (i,y,_) => (i,y)
def Sample.relaxation (t : Sample) : Matrix Nat Nat := matrix scale t.box t.source
def Sample.margin (t : Sample) : Option Int := dualDiff scale t.box t.relaxation t.weights

/-- Even the relaxation using just the active rows has no point; the underlying
bilinear equalities therefore have no point satisfying the selected static rows either. -/
def Sample.Refuted (t : Sample) : Prop :=
  (¬ ∃ x : Nat → Rat, InBox t.box x ∧ Feasible scale t.relaxation x) ∧
  (¬ ∃ z : Nat → Rat, InPhysicalBox scale t.box z ∧ PhysicalFeasible t.relaxation z) ∧
  (¬ ∃ x : Nat → Rat, InBox t.box x ∧ SourceFeasible scale t.source x)

private theorem refute (t : Sample) {m : Int} (h : t.margin = some m) (hp : 0 < m) :
    t.Refuted := by
  change dualDiff scale t.box t.relaxation t.weights = some m at h
  have hc : checkFarkasCert scale t.box t.relaxation t.weights = true := by
    simp [checkFarkasCert, h, hp]
  have hS : 0 < scale := by decide +kernel
  exact ⟨checkFarkasCert_sound hc, checkFarkasCert_physical_sound hS hc, checkFarkasCert_source_sound hS hc⟩

private def stated (b : Int) (a : Terms Nat) : SourceRow Nat := .stated ⟨a,b⟩

/- Zero-based IDs from the original three independent Band 8 root models.
Each record is (row ID, integer multiplier, static row or symbolic facet);
each box entry is (column ID, lower, upper) *after* propagation. -/

def highNoncheap : Sample where
  bounds := [
    (0,3612270,3940000), (1,12877478,16666670), (2,52484820,71374200),
    (3,1918025,3160830), (4,1385897,3221208), (5,895299,1831695), (6,4000000,4950000),
    (11,465169,656667), (12,29233334,48175382), (13,924016,1522742), (15,14342693,33336368),
    (16,462008,1073834), (20,42871387,44512168), (21,22500970,31471685)]
  records := [
    (1,85028,stated 100000000 [(2,100000000),(12,100000000)]),
    (3,128951,stated 0 [(1,300000000),(2,-100000000),(15,100000000)]),
    (8,70431,stated (-50000000) [(0,-100000000),(3,-100000000),(20,-100000000)]),
    (86,3018233,stated 0 [(11,200000000),(13,-100000000)]),
    (97,2206082,stated 0 [(3,100000000),(5,-100000000),(11,-200000000)]),
    (98,98678,stated 50000000 [(1,150000000),(11,-100000000),(21,100000000)]),
    (132,1103041,stated 0 [(1,-50000000),(4,100000000),(5,200000000),(6,100000000),(11,-100000000)]),
    (228,422584,.facet .uu 0 1 11),
    (233,98678,.facet .uu 2 20 21),
    (306,4433076,.facet .lu 3 12 13),
    (308,1946860,.facet .lu 4 15 16),
    (385,3165575,.facet .ul 4 15 16)]

def lowEmpty : Sample where
  bounds := [
    (0,3612270,3940000), (1,12785182,16666670), (2,50000000,74466274),
    (3,1847240,3785912), (4,3050914,4990002), (5,894914,12666670), (6,4000000,4950000),
    (11,461835,656667), (12,25523592,50000000), (14,778702,2495001), (16,461810,1802536),
    (18,-2033196,17941104), (19,-165364,1343187), (30,7834486,12666670),
    (34,15668972,30950742), (51,0,11771956), (65,0,15287482), (111,6098516,9980004),
    (112,120371,2033191), (113,7340,202913), (114,-76976,679235), (153,0,4950000),
    (208,0,100000000), (210,0,12666670), (227,0,11771956)]
  records := [
    (1,32463,stated 100000000 [(2,100000000),(12,100000000)]),
    (7,64927,stated 0 [(1,150000000),(2,-50000000),(11,-100000000),(14,100000000),(18,100000000)]),
    (18,85318,stated 0 [(1,100000000),(6,-100000000),(30,-100000000)]),
    (37,39197,stated 0 [(1,100000000),(5,-100000000),(6,-100000000),(51,-100000000)]),
    (93,3054966,stated 0 [(11,100000000),(16,-100000000),(19,100000000)]),
    (95,127394,stated 0 [(0,100000000),(3,300000000),(4,-300000000)]),
    (112,21776,stated 50000000 [(4,100000000),(6,400000000),(34,100000000),(65,100000000)]),
    (125,62113,stated 0 [(4,-200000000),(111,100000000)]),
    (127,186308,stated 0 [(11,100000000),(14,-100000000),(112,100000000)]),
    (129,3054966,stated 0 [(16,100000000),(19,-100000000),(113,-100000000),(114,-100000000)]),
    (234,515613,stated 0 [(1,-50000000),(4,100000000),(5,100000000),(6,100000000),(11,-100000000),
      (153,100000000),(210,-100000000)]),
    (253,39197,stated 0 [(0,100000000),(1,-150000000),(3,200000000),(5,100000000),(6,100000000),
      (11,-100000000),(153,-100000000),(227,100000000)]),
    (422,2621536,.facet .ll 0 1 11),
    (800,39197,.facet .uu 51 208 227),
    (973,3054966,.facet .lu 111 112 113),
    (974,2616814,.facet .lu 3 18 114),
    (1033,515613,.facet .lu 5 208 210),
    (1159,121381,.facet .ul 4 12 14),
    (1170,85318,.facet .ul 34 12 30),
    (1219,438152,.facet .ul 3 18 114)]

def lowOnce : Sample where
  bounds := [
    (0,3612270,3940000), (1,12785182,16666670), (2,50000000,74466274),
    (3,1847240,3785912), (4,3050914,4990002), (5,4533490,12666670), (6,4000000,4950000),
    (11,461835,656667), (12,25523592,50000000), (14,778702,2495001), (16,461810,1802536),
    (18,-2033196,17941104), (19,-165364,1343187), (30,7834486,12666670),
    (34,15668972,30950742), (51,0,8134836), (65,0,15287482), (111,6098516,9980004),
    (112,120371,2033191), (113,7340,202913), (114,-76976,679235), (153,0,4950000),
    (209,20455968,100000000), (211,2591090,12666670), (229,0,8134836)]
  records := [
    (1,28494,stated 100000000 [(2,100000000),(12,100000000)]),
    (7,56989,stated 0 [(1,150000000),(2,-50000000),(11,-100000000),(14,100000000),(18,100000000)]),
    (18,79355,stated 0 [(1,100000000),(6,-100000000),(30,-100000000)]),
    (37,186646,stated 0 [(1,100000000),(5,-100000000),(6,-100000000),(51,-100000000)]),
    (93,3048643,stated 0 [(11,100000000),(16,-100000000),(19,100000000)]),
    (95,55578,stated 0 [(0,100000000),(3,300000000),(4,-300000000)]),
    (112,20254,stated 50000000 [(4,100000000),(6,400000000),(34,100000000),(65,100000000)]),
    (125,61985,stated 0 [(4,-200000000),(111,100000000)]),
    (127,185922,stated 0 [(11,100000000),(14,-100000000),(112,100000000)]),
    (129,3048643,stated 0 [(16,100000000),(19,-100000000),(113,-100000000),(114,-100000000)]),
    (234,334915,stated 0 [(1,-50000000),(4,100000000),(5,100000000),(6,100000000),(11,-100000000),
      (153,100000000),(211,-100000000)]),
    (253,186646,stated 0 [(0,100000000),(1,-150000000),(3,200000000),(5,100000000),(6,100000000),
      (11,-100000000),(229,100000000)]),
    (422,2656015,.facet .ll 0 1 11),
    (804,186646,.facet .uu 51 209 229),
    (918,128933,.facet .lu 4 12 14),
    (977,3048643,.facet .lu 111 112 113),
    (978,3013920,.facet .lu 3 18 114),
    (1039,334915,.facet .lu 5 209 211),
    (1176,79355,.facet .ul 34 12 30),
    (1225,34723,.facet .ul 3 18 114)]

theorem highNoncheap_margin : highNoncheap.margin = some 121204311628477999920 := by
  decide +kernel

theorem lowEmpty_margin : lowEmpty.margin = some 37710500417905575296 := by decide +kernel
theorem lowOnce_margin : lowOnce.margin = some 55687210819121111248 := by decide +kernel

theorem highNoncheap_refuted : highNoncheap.Refuted := refute _ highNoncheap_margin (by decide)
theorem lowEmpty_refuted : lowEmpty.Refuted := refute _ lowEmpty_margin (by decide)
theorem lowOnce_refuted : lowOnce.Refuted := refute _ lowOnce_margin (by decide)

end Band8


end Erdos1033.Leaf4Cert
