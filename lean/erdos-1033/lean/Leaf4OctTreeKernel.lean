import Std

/-!
# Height-3 Radix-8 `OctTree` Kernel-Reflection Verifier for Erdős Problem 1033 (Leaf 4)

Pure core Lean 4.36.0 (`import Std`, zero Mathlib, zero `native_decide`, zero custom axioms).

This standalone module implements and proves sound:
1. A height-3 radix-8 lookup tree (`OctTree`, capacity `8^3 = 512`) with O(1) depth-3 kernel
   lookup, functional update, additive coefficient accumulation, and sparse simultaneous
   box-minimum evaluation (skipping `.empty` subtrees in one match).
2. A sparse trace-driven reflection verifier (`verifyLeafCert` and `verifySplitTree`) checking
   compressed split-and-Farkas certificates directly in Lean's kernel (`rfl` / `decide +kernel`).
3. Full soundness theorems over any linearly ordered commutative ring `R` (covering `Rat` and `ℝ`)
   and in unscaled physical coordinates over any linearly ordered field `F`.
4. Two real-data benchmarks from Band 8 of the certificate generator:
   - **Benchmark A (`Band8Noncheap`)**: direct apples-to-apples refutation of the exact 7-coordinate,
     9-raw-inequality Band 8 `high/noncheap` problem from `NarrowingSoundnessEndToEnd.lean` using a
     70-step pruned sparse trace on `OctTree` instead of 18 dense narrowing rounds.
   - **Benchmark B (`Band8SmallH`)**: real multi-leaf Band 8 `high/smallH` branch (9 tree nodes,
     4 splits, 5 Farkas leaves) over the full 188-column, 196-static-row, 112-nonlinear-op model
     with verbatim 0-based `3051` indices stored in height-3 `OctTree` tables.
-/

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
set_option autoImplicit false

namespace Leaf4OctTreeKernel

/-! ## Section 1: Height-3 Radix-8 Lookup Tree (`OctTree`, capacity `8^3 = 512`) -/

/-- One 8-way branching node of a radix-8 lookup tree, with `.empty` for sparse default subtrees. -/
inductive OctNode (α : Type) where
  | empty
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : α)
  deriving Repr, DecidableEq

namespace OctNode

variable {α β : Type}

/-- O(1) 3-comparison binary dispatch into an 8-way node, returning default `d` on `.empty`. -/
def get8 (d : α) (t : OctNode α) (k : Nat) : α :=
  match t with
  | .empty => d
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    if k < 4 then
      if k < 2 then if k == 0 then c0 else c1
      else if k == 2 then c2 else c3
    else
      if k < 6 then if k == 4 then c4 else c5
      else if k == 6 then c6 else c7

/-- O(1) functional slot modification with default `d` when expanding `.empty`. -/
def modify8 (d : α) (t : OctNode α) (k : Nat) (f : α → α) : OctNode α :=
  match t with
  | .empty =>
    let v := f d
    if k < 4 then
      if k < 2 then
        if k == 0 then .node v d d d d d d d else .node d v d d d d d d
      else
        if k == 2 then .node d d v d d d d d else .node d d d v d d d d
    else
      if k < 6 then
        if k == 4 then .node d d d d v d d d else .node d d d d d v d d
      else
        if k == 6 then .node d d d d d d v d else .node d d d d d d d v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    if k < 4 then
      if k < 2 then
        if k == 0 then .node (f c0) c1 c2 c3 c4 c5 c6 c7 else .node c0 (f c1) c2 c3 c4 c5 c6 c7
      else
        if k == 2 then .node c0 c1 (f c2) c3 c4 c5 c6 c7 else .node c0 c1 c2 (f c3) c4 c5 c6 c7
    else
      if k < 6 then
        if k == 4 then .node c0 c1 c2 c3 (f c4) c5 c6 c7 else .node c0 c1 c2 c3 c4 (f c5) c6 c7
      else
        if k == 6 then .node c0 c1 c2 c3 c4 c5 (f c6) c7 else .node c0 c1 c2 c3 c4 c5 c6 (f c7)

private theorem nat_lt_eight {k : Nat} (hk : k < 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  omega

theorem get8_empty (d : α) (k : Nat) : get8 d .empty k = d := rfl

theorem get8_modify8 (d : α) (t : OctNode α) {k j : Nat} (hk : k < 8) (hj : j < 8) (f : α → α) :
    get8 d (modify8 d t k f) j = if j = k then f (get8 d t j) else get8 d t j := by
  cases t with
  | empty =>
    rcases nat_lt_eight hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases nat_lt_eight hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    rcases nat_lt_eight hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases nat_lt_eight hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl

/-- Structural 8-way sum over an `OctNode`, evaluating `.empty` to `0` in one match. -/
def sum8 {R : Type} [CommRing R] (f : Nat → α → R) (base step : Nat) : OctNode α → R
  | .empty => 0
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    f base c0 + f (base + step) c1 + f (base + 2 * step) c2 + f (base + 3 * step) c3 +
    f (base + 4 * step) c4 + f (base + 5 * step) c5 + f (base + 6 * step) c6 + f (base + 7 * step) c7

theorem sum8_empty {R : Type} [CommRing R] (f : Nat → α → R) (base step : Nat) :
    sum8 f base step .empty = 0 := rfl

theorem sum8_modify8 {R : Type} [CommRing R]
    (d : α) (f : Nat → α → R) (hd : ∀ idx, f idx d = 0)
    (t : OctNode α) (base step : Nat) {k : Nat} (hk : k < 8) (g : α → α) :
    sum8 f base step (modify8 d t k g) =
      sum8 f base step t + (f (base + k * step) (g (get8 d t k)) - f (base + k * step) (get8 d t k)) := by
  cases t with
  | empty =>
    rcases nat_lt_eight hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [modify8, get8, sum8, Nat.zero_mul, Nat.one_mul, Nat.add_zero, hd]; grind only)
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    rcases nat_lt_eight hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [modify8, get8, sum8, Nat.zero_mul, Nat.one_mul, Nat.add_zero]; grind only)

/-- Sparse simultaneous zip-sum over two 8-way nodes; skips `.empty` right subtrees in one match. -/
def zipSum8 (da : α) (f : α → β → Option Int) (a : OctNode α) (b : OctNode β) : Option Int :=
  match b with
  | .empty => some 0
  | .node b0 b1 b2 b3 b4 b5 b6 b7 =>
    let (a0, a1, a2, a3, a4, a5, a6, a7) :=
      match a with
      | .empty => (da, da, da, da, da, da, da, da)
      | .node a0 a1 a2 a3 a4 a5 a6 a7 => (a0, a1, a2, a3, a4, a5, a6, a7)
    match f a0 b0, f a1 b1, f a2 b2, f a3 b3, f a4 b4, f a5 b5, f a6 b6, f a7 b7 with
    | some s0, some s1, some s2, some s3, some s4, some s5, some s6, some s7 =>
      some (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7)
    | _, _, _, _, _, _, _, _ => none

theorem zipSum8_sound {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    {α β : Type} (da : α) (f : α → β → Option Int) (g : Nat → β → R) (P : Nat → α → Prop)
    (hSlot : ∀ idx a b s, P idx a → f a b = some s → (Int.cast s : R) ≤ g idx b)
    (a : OctNode α) (b : OctNode β) (base step : Nat) (s : Int)
    (hP : ∀ k, k < 8 → P (base + k * step) (get8 da a k))
    (hz : zipSum8 da f a b = some s) :
    (Int.cast s : R) ≤ sum8 g base step b := by
  cases b with
  | empty =>
    simp only [zipSum8, Option.some.injEq] at hz
    subst hz
    simp only [sum8, Ring.intCast_zero]
    exact Std.le_refl _
  | node b0 b1 b2 b3 b4 b5 b6 b7 =>
    have hp0 : P base (get8 da a 0) := by simpa using hP 0 (by omega)
    have hp1 : P (base + step) (get8 da a 1) := by simpa using hP 1 (by omega)
    have hp2 : P (base + 2 * step) (get8 da a 2) := hP 2 (by omega)
    have hp3 : P (base + 3 * step) (get8 da a 3) := hP 3 (by omega)
    have hp4 : P (base + 4 * step) (get8 da a 4) := hP 4 (by omega)
    have hp5 : P (base + 5 * step) (get8 da a 5) := hP 5 (by omega)
    have hp6 : P (base + 6 * step) (get8 da a 6) := hP 6 (by omega)
    have hp7 : P (base + 7 * step) (get8 da a 7) := hP 7 (by omega)
    cases a with
    | empty =>
      simp only [get8] at hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
      simp only [zipSum8] at hz
      split at hz <;> try contradiction
      rename_i s0 s1 s2 s3 s4 s5 s6 s7 h0 h1 h2 h3 h4 h5 h6 h7
      simp only [Option.some.injEq] at hz
      subst hz
      have l0 := hSlot _ _ _ _ hp0 h0
      have l1 := hSlot _ _ _ _ hp1 h1
      have l2 := hSlot _ _ _ _ hp2 h2
      have l3 := hSlot _ _ _ _ hp3 h3
      have l4 := hSlot _ _ _ _ hp4 h4
      have l5 := hSlot _ _ _ _ hp5 h5
      have l6 := hSlot _ _ _ _ hp6 h6
      have l7 := hSlot _ _ _ _ hp7 h7
      simp only [sum8, Ring.intCast_add]
      grind only
    | node a0 a1 a2 a3 a4 a5 a6 a7 =>
      simp only [get8] at hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7
      simp only [zipSum8] at hz
      split at hz <;> try contradiction
      rename_i s0 s1 s2 s3 s4 s5 s6 s7 h0 h1 h2 h3 h4 h5 h6 h7
      simp only [Option.some.injEq] at hz
      subst hz
      have l0 := hSlot _ _ _ _ hp0 h0
      have l1 := hSlot _ _ _ _ hp1 h1
      have l2 := hSlot _ _ _ _ hp2 h2
      have l3 := hSlot _ _ _ _ hp3 h3
      have l4 := hSlot _ _ _ _ hp4 h4
      have l5 := hSlot _ _ _ _ hp5 h5
      have l6 := hSlot _ _ _ _ hp6 h6
      have l7 := hSlot _ _ _ _ hp7 h7
      simp only [sum8, Ring.intCast_add]
      grind only

end OctNode

/-- Level-1 radix-8 leaf bucket storing 8 optional entries. -/
abbrev OctL1 (α : Type) := OctNode (Option α)

/-- Level-2 radix-8 subtree storing `8^2 = 64` optional entries. -/
abbrev OctL2 (α : Type) := OctNode (OctL1 α)

/-- Height-3 radix-8 lookup tree storing up to `8^3 = 512` optional entries with O(1) depth-3 access. -/
abbrev OctTree (α : Type) := OctNode (OctL2 α)

namespace OctTree

/-- Empty height-3 radix-8 tree. -/
def empty {α : Type} : OctTree α := OctNode.empty

/-- O(1) depth-3 lookup (`i / 64`, `(i / 8) % 8`, `i % 8`); returns `none` for `i ≥ 512`. -/
def get {α : Type} (t : OctTree α) (i : Nat) : Option α :=
  if i < 512 then
    let l2 := OctNode.get8 OctNode.empty t (i / 64)
    let l1 := OctNode.get8 OctNode.empty l2 ((i / 8) % 8)
    OctNode.get8 none l1 (i % 8)
  else
    none

/-- O(1) depth-3 functional modification at index `i < 512`. -/
def modify {α : Type} (t : OctTree α) (i : Nat) (f : Option α → Option α) : OctTree α :=
  if i < 512 then
    OctNode.modify8 OctNode.empty t (i / 64) fun l2 =>
      OctNode.modify8 OctNode.empty l2 ((i / 8) % 8) fun l1 =>
        OctNode.modify8 none l1 (i % 8) f
  else
    t

/-- O(1) depth-3 point update at index `i < 512`. -/
def set {α : Type} (t : OctTree α) (i : Nat) (v : α) : OctTree α :=
  modify t i (fun _ => some v)

/-- Build an `OctTree` from an association list (indices `≥ 512` are ignored). -/
def ofList {α : Type} (xs : List (Nat × α)) : OctTree α :=
  xs.foldl (fun acc p => set acc p.1 p.2) OctNode.empty

theorem get_empty {α : Type} (i : Nat) : get (empty : OctTree α) i = none := by
  unfold get empty
  split <;> rfl

theorem get_of_ge {α : Type} (t : OctTree α) {i : Nat} (hi : 512 ≤ i) : get t i = none := by
  unfold get
  have h : ¬ (i < 512) := by omega
  simp [h]

theorem get_modify {α : Type} (t : OctTree α) {i : Nat} (j : Nat) (hi : i < 512)
    (f : Option α → Option α) :
    get (modify t i f) j = if j = i then f (get t j) else get t j := by
  unfold get modify
  simp only [hi, ↓reduceIte]
  by_cases hj : j < 512
  · simp only [hj, ↓reduceIte]
    have hi2 : i / 64 < 8 := by omega
    have hi1 : (i / 8) % 8 < 8 := by omega
    have hi0 : i % 8 < 8 := by omega
    have hj2 : j / 64 < 8 := by omega
    have hj1 : (j / 8) % 8 < 8 := by omega
    have hj0 : j % 8 < 8 := by omega
    rw [OctNode.get8_modify8 OctNode.empty t hi2 hj2]
    by_cases h2 : j / 64 = i / 64
    · simp only [h2, ↓reduceIte]
      rw [OctNode.get8_modify8 OctNode.empty _ hi1 hj1]
      by_cases h1 : (j / 8) % 8 = (i / 8) % 8
      · simp only [h1, ↓reduceIte]
        rw [OctNode.get8_modify8 none _ hi0 hj0]
        by_cases h0 : j % 8 = i % 8
        · have hji : j = i := by omega
          simp [hji]
        · have hne : j ≠ i := by omega
          simp [h0, hne]
      · have hne : j ≠ i := by omega
        simp [h1, hne]
    · have hne : j ≠ i := by omega
      simp [h2, hne]
  · have hne : j ≠ i := by omega
    simp [hj, hne]

theorem get_set {α : Type} (t : OctTree α) {i : Nat} (j : Nat) (hi : i < 512) (v : α) :
    get (set t i v) j = if j = i then some v else get t j :=
  get_modify t j hi (fun _ => some v)

end OctTree

/-! ## Section 2: Exact Grid Interval Arithmetic over Any Linearly Ordered `CommRing` -/

/-- Fixed-point scaling factor `S = 10^8` matching `certificate generator`. -/
def scale : Int := 100000000

/-- LP dual tightening scale `D = 2^24 * 10^8` matching `certificate generator`. -/
def dualScale : Int := 16777216 * scale

/-- Exact floor division `⌊a / d⌋` for `d > 0` (Euclidean division coincides with floor for `d > 0`). -/
def floorDiv (a d : Int) : Int := a / d

/-- Exact ceiling division `⌈a / d⌉` for `d > 0`. -/
def ceilDiv (a d : Int) : Int := -((-a) / d)

/-- Closed integer-endpoint interval `[lo, hi]` on the `scale`-scaled coordinate grid. -/
structure Interval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- Sparse variable box stored in a height-3 radix-8 `OctTree` (capacity `512`). -/
abbrev Box := OctTree Interval

def Interval.point (n : Int) : Interval := ⟨n, n⟩
def Interval.add (i j : Interval) : Interval := ⟨i.lo + j.lo, i.hi + j.hi⟩
def Interval.neg (i : Interval) : Interval := ⟨-i.hi, -i.lo⟩
def Interval.scaleBy (a : Int) (i : Interval) : Interval :=
  if 0 ≤ a then ⟨a * i.lo, a * i.hi⟩ else ⟨a * i.hi, a * i.lo⟩
def Interval.hull (i j : Interval) : Interval := ⟨min i.lo j.lo, max i.hi j.hi⟩
def Interval.meet (i j : Interval) : Interval := ⟨max i.lo j.lo, min i.hi j.hi⟩
def Interval.mul (i j : Interval) : Interval :=
  Interval.hull (Interval.scaleBy i.lo j) (Interval.scaleBy i.hi j)
def Interval.outDiv (i : Interval) (d : Int) : Interval := ⟨floorDiv i.lo d, ceilDiv i.hi d⟩
def Interval.fixedMul (i j : Interval) : Interval := Interval.outDiv (Interval.mul i j) scale
def Interval.posDiv (i j : Interval) : Interval :=
  ⟨floorDiv i.lo (if 0 ≤ i.lo then j.hi else j.lo),
   ceilDiv i.hi (if 0 ≤ i.hi then j.lo else j.hi)⟩
def Interval.posPart (i : Interval) : Interval := ⟨max 0 i.lo, max 0 i.hi⟩

section RingArithmetic

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Membership of a ring element `v : R` in an integer-endpoint interval `[iv.lo, iv.hi]`. -/
def Within (v : R) (iv : Interval) : Prop :=
  (Int.cast iv.lo : R) ≤ v ∧ v ≤ (Int.cast iv.hi : R)

/-- Membership of an assignment `x : Nat → R` in all populated slots of an `OctTree` box. -/
def InBox (B : Box) (x : Nat → R) : Prop :=
  ∀ i iv, OctTree.get B i = some iv → Within (x i) iv

private theorem cast_mono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have h' := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b - a) (by omega)
  rw [Ring.intCast_sub] at h'
  grind only

private theorem cast_pos {a : Int} (h : 0 < a) : (0 : R) < Int.cast a := by
  have h' := cast_mono (R := R) (show 1 ≤ a by omega)
  rw [Ring.intCast_ofNat] at h'
  grind only

private theorem cancel_pos_right {a b c : R} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by grind only
    have := OrderedRing.mul_lt_mul_of_pos_right hlt hc
    grind only

private theorem cancel_pos_left {a b c : R} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  cancel_pos_right hc (by grind only)

private theorem floor_lower {v : R} {a d : Int} (hd : 0 < d)
    (ha : (Int.cast a : R) ≤ v * Int.cast d) : (Int.cast (floorDiv a d) : R) ≤ v := by
  have hh := cast_mono (R := R) (Int.ediv_mul_le a (show d ≠ 0 by omega))
  rw [Ring.intCast_mul] at hh
  exact cancel_pos_right (cast_pos hd) (Std.le_trans hh ha)

private theorem ceil_upper {v : R} {a d : Int} (hd : 0 < d)
    (ha : v * Int.cast d ≤ (Int.cast a : R)) : v ≤ (Int.cast (ceilDiv a d) : R) := by
  have h := floor_lower (v := -v) (a := -a) hd (by rw [Ring.intCast_neg]; grind only)
  unfold ceilDiv floorDiv at *
  rw [Ring.intCast_neg]
  grind only

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem point_sound (a : Int) : Within (Int.cast a : R) (Interval.point a) :=
  ⟨Std.le_refl _, Std.le_refl _⟩

private theorem add_sound {u v : R} {i j : Interval} (hu : Within u i) (hv : Within v j) :
    Within (u + v) (Interval.add i j) := by
  obtain ⟨a, b⟩ := hu; obtain ⟨c, d⟩ := hv
  simp only [Within, Interval.add, Ring.intCast_add]
  constructor <;> grind only

private theorem neg_sound {v : R} {i : Interval} (h : Within v i) :
    Within (-v) (Interval.neg i) := by
  obtain ⟨a, b⟩ := h
  simp only [Within, Interval.neg, Ring.intCast_neg]
  constructor <;> grind only

private theorem scaleBy_sound (k : Int) {v : R} {i : Interval} (h : Within v i) :
    Within ((Int.cast k : R) * v) (Interval.scaleBy k i) := by
  obtain ⟨l, u⟩ := h
  by_cases hk : 0 ≤ k
  · have hh := OrderedRing.nonneg_intCast_of_nonneg (R := R) k hk
    simpa only [Within, Interval.scaleBy, hk, ↓reduceIte, Ring.intCast_mul] using
      And.intro (OrderedRing.mul_le_mul_of_nonneg_left l hh)
        (OrderedRing.mul_le_mul_of_nonneg_left u hh)
  · have hh := cast_mono (R := R) (show k ≤ 0 by omega)
    rw [Ring.intCast_zero] at hh
    simpa only [Within, Interval.scaleBy, hk, ↓reduceIte, Ring.intCast_mul] using
      And.intro (OrderedRing.mul_le_mul_of_nonpos_left u hh)
        (OrderedRing.mul_le_mul_of_nonpos_left l hh)

private theorem hull_left {i j : Interval} {v : R} (h : Within v i) :
    Within v (Interval.hull i j) :=
  ⟨Std.le_trans (cast_mono (Int.min_le_left ..)) h.1,
   Std.le_trans h.2 (cast_mono (Int.le_max_left ..))⟩

private theorem hull_right {i j : Interval} {v : R} (h : Within v j) :
    Within v (Interval.hull i j) :=
  ⟨Std.le_trans (cast_mono (Int.min_le_right ..)) h.1,
   Std.le_trans h.2 (cast_mono (Int.le_max_right ..))⟩

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem meet_sound {i j : Interval} {v : R} (ha : Within v i) (hb : Within v j) :
    Within v (Interval.meet i j) := by
  simp only [Within, Interval.meet]
  constructor
  · rw [Int.max_def]; split <;> first | exact ha.1 | exact hb.1
  · rw [Int.min_def]; split <;> first | exact ha.2 | exact hb.2

private theorem mul_sound {u v : R} {i j : Interval} (hu : Within u i) (hv : Within v j) :
    Within (u * v) (Interval.mul i j) := by
  have l : Within ((Int.cast i.lo : R) * v) (Interval.mul i j) := hull_left (scaleBy_sound _ hv)
  have h : Within ((Int.cast i.hi : R) * v) (Interval.mul i j) := hull_right (scaleBy_sound _ hv)
  rcases Std.le_total (a := (0 : R)) (b := v) with hp | hn
  · exact ⟨Std.le_trans l.1 (OrderedRing.mul_le_mul_of_nonneg_right hu.1 hp),
           Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right hu.2 hp) h.2⟩
  · exact ⟨Std.le_trans h.1 (OrderedRing.mul_le_mul_of_nonpos_right hu.2 hn),
           Std.le_trans (OrderedRing.mul_le_mul_of_nonpos_right hu.1 hn) l.2⟩

private theorem outDiv_sound {v : R} {i : Interval} {d : Int} (hd : 0 < d)
    (h : Within (v * Int.cast d) i) : Within v (Interval.outDiv i d) :=
  ⟨floor_lower hd h.1, ceil_upper hd h.2⟩

private theorem fixedMul_sound {u v p : R} {i j : Interval}
    (hu : Within u i) (hv : Within v j) (hp : (Int.cast scale : R) * p = u * v) :
    Within p (Interval.fixedMul i j) := by
  apply outDiv_sound (show 0 < scale by decide)
  have heq : p * Int.cast scale = u * v := by grind only
  rw [heq]
  exact mul_sound hu hv

private theorem ediv_le_zero_of_neg_pos {a d : Int} (ha : a ≤ 0) (hd : 0 < d) : a / d ≤ 0 := by
  have hm := Int.ediv_mul_le a (show d ≠ 0 by omega)
  by_cases h : a / d ≤ 0
  · exact h
  · exfalso
    have hpos : 0 < a / d := by omega
    have hmul : 0 < (a / d) * d := Int.mul_pos hpos hd
    omega

private theorem posDiv_sound {q d : R} {num den : Interval} (hd : 0 < den.lo)
    (hden : Within d den) (hnum : Within (q * d) num) :
    Within q (Interval.posDiv num den) := by
  have hd_pos : (0 : R) < d := Std.lt_of_lt_of_le (cast_pos hd) hden.1
  have hle_den : den.lo ≤ den.hi :=
    OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (Std.le_trans hden.1 hden.2)
  have hhi_pos : 0 < den.hi := by omega
  constructor
  · change (Int.cast (floorDiv num.lo (if 0 ≤ num.lo then den.hi else den.lo)) : R) ≤ q
    by_cases h0 : 0 ≤ num.lo
    · simp only [h0, ↓reduceIte]
      have hqnn : (0 : R) ≤ q :=
        cancel_pos_right hd_pos (by
          have hnn := OrderedRing.nonneg_intCast_of_nonneg (R := R) num.lo h0
          have h1 := hnum.1
          grind only)
      have hmul : q * d ≤ q * Int.cast den.hi := OrderedRing.mul_le_mul_of_nonneg_left hden.2 hqnn
      exact floor_lower hhi_pos (Std.le_trans hnum.1 hmul)
    · simp only [h0, ↓reduceIte]
      rcases Std.le_total (a := (0 : R)) (b := q) with hqnn | hqnp
      · have hf : floorDiv num.lo den.lo ≤ 0 := ediv_le_zero_of_neg_pos (by omega) hd
        have hc := cast_mono (R := R) hf
        rw [Ring.intCast_zero] at hc
        exact Std.le_trans hc hqnn
      · have hmul : q * d ≤ q * Int.cast den.lo := OrderedRing.mul_le_mul_of_nonpos_left hden.1 hqnp
        exact floor_lower hd (Std.le_trans hnum.1 hmul)
  · change q ≤ (Int.cast (ceilDiv num.hi (if 0 ≤ num.hi then den.lo else den.hi)) : R)
    by_cases h0 : 0 ≤ num.hi
    · simp only [h0, ↓reduceIte]
      rcases Std.le_total (a := (0 : R)) (b := q) with hqnn | hqnp
      · have hmul : q * Int.cast den.lo ≤ q * d := OrderedRing.mul_le_mul_of_nonneg_left hden.1 hqnn
        exact ceil_upper hd (Std.le_trans hmul hnum.2)
      · have hc0 : 0 ≤ ceilDiv num.hi den.lo := by
          have hf := ediv_le_zero_of_neg_pos (show -num.hi ≤ 0 by omega) hd
          unfold ceilDiv
          omega
        have hc := OrderedRing.nonneg_intCast_of_nonneg (R := R) _ hc0
        exact Std.le_trans hqnp hc
    · simp only [h0, ↓reduceIte]
      have hqnp : q ≤ (0 : R) :=
        cancel_pos_right hd_pos (by
          have hnp := cast_mono (R := R) (show num.hi ≤ 0 by omega)
          rw [Ring.intCast_zero] at hnp
          have h2 := hnum.2
          grind only)
      have hmul : q * Int.cast den.hi ≤ q * d := OrderedRing.mul_le_mul_of_nonpos_left hden.2 hqnp
      exact ceil_upper hhi_pos (Std.le_trans hmul hnum.2)

private theorem posPart_sound {u v : R} {i : Interval} (hu : Within u i)
    (hp : (0 ≤ u → v = u) ∧ (u ≤ 0 → v = 0)) : Within v (Interval.posPart i) := by
  simp only [Within, Interval.posPart]
  rcases Std.le_total (a := (0 : R)) (b := u) with h0 | h0
  · rw [hp.1 h0]
    constructor
    · rw [Int.max_def]; split
      · exact hu.1
      · rw [Ring.intCast_zero]; exact h0
    · exact Std.le_trans hu.2 (cast_mono (Int.le_max_right 0 i.hi))
  · rw [hp.2 h0]
    have hil : i.lo ≤ 0 := by
      have hle : (Int.cast i.lo : R) ≤ Int.cast (0 : Int) := by
        rw [Ring.intCast_zero]; exact Std.le_trans hu.1 h0
      exact OrderedRing.le_of_intCast_le_intCast (R := R) _ _ hle
    constructor
    · have hmax : max (0 : Int) i.lo = 0 := by omega
      rw [hmax, Ring.intCast_zero]
      exact Std.le_refl _
    · have hmax : (0 : Int) ≤ max 0 i.hi := Int.le_max_left 0 i.hi
      exact OrderedRing.nonneg_intCast_of_nonneg (R := R) _ hmax

end RingArithmetic

/-! ## Section 3: Sparse Model, `OctTree` Dual Accumulator, and Reflection Verifiers -/

/-- A linear inequality `∑ a_j * x_j ≤ rhs` on the `scale`-scaled coordinate grid. -/
structure Row where
  terms : List (Nat × Int)
  rhs : Int
  deriving Repr, DecidableEq

/-- Column defining operation in a Leaf 4 lifting model (matches `certificate generator`). -/
inductive Op where
  | prim
  | lin (c den : Int) (ts : List (Nat × Int))
  | mul (i j : Nat)
  | div (i j : Nat)
  | pos (i : Nat)
  deriving Repr, DecidableEq

/-- Full optimization model stored in height-3 radix-8 `OctTree`s (O(1) lookup on 512 slots). -/
structure Model where
  ops : OctTree Op
  rows : OctTree Row

/-- McCormick envelope facet selector for bilinear relations `scale * p = u * v`. -/
inductive Facet where
  | ll
  | uu
  | lu
  | ul
  deriving Repr, DecidableEq

/-- Reference to a linear inequality in a Farkas / tightening dual certificate. -/
inductive RowRef where
  | stat (rIdx : Nat)
  | facet (opCol : Nat) (f : Facet)
  deriving Repr, DecidableEq

/-- Sparse dual combination: list of `(RowRef, nonnegative integer multiplier)`. -/
abbrev Dual := List (RowRef × Int)

/-- Elementary trace step recorded in a sparse certificate node. -/
inductive Step where
  | evalOp (col : Nat)
  | rowTighten (rIdx col : Nat)
  | backMul (opCol : Nat) (swap : Bool)
  | dualTighten (col : Nat) (isUpper : Bool) (cScale : Int) (y : Dual)
  deriving Repr, DecidableEq

/-- Leaf exclusion certificate: either a sparse Farkas dual or an empty interval slot. -/
inductive LeafCert where
  | farkas (steps : List Step) (y : Dual)
  | emptyCol (steps : List Step) (col : Nat)
  deriving Repr, DecidableEq

/-- Compressed branch-and-bound split tree with sparse trace steps at each node. -/
inductive SplitTree where
  | leaf (cert : LeafCert)
  | split (steps : List Step) (col : Nat) (cut : Int) (left right : SplitTree)
  deriving Repr, DecidableEq

/-- Update box `B` at slot `col < 512` by intersecting with `iv` (or inserting `iv` if absent). -/
def meetBox (B : Box) (col : Nat) (iv : Interval) : Option Box :=
  if col < 512 then
    some (OctTree.modify B col fun
      | none => some iv
      | some old => some (Interval.meet old iv))
  else
    none

/-- Evaluate a linear combination of box intervals (`∑ a_j * B[j]`), starting from `init`. -/
def evalTerms (B : Box) : Interval → List (Nat × Int) → Option Interval
  | acc, [] => some acc
  | acc, (j, a) :: ts =>
    match OctTree.get B j with
    | none => none
    | some iv => evalTerms B (Interval.add acc (Interval.scaleBy a iv)) ts

/-- Split a row's term list into the accumulated coefficient of `col` and all other terms. -/
def splitTerm (col : Nat) : List (Nat × Int) → Int × List (Nat × Int)
  | [] => (0, [])
  | (j, c) :: ts =>
    let (a, rest) := splitTerm col ts
    if j == col then (a + c, rest) else (a, (j, c) :: rest)

/-- Additive slot combiner for dual accumulation; erases cancelled zero entries to `none`. -/
def addOpt (c : Int) : Option Int → Option Int
  | none => if c == 0 then none else some c
  | some old =>
    let s := old + c
    if s == 0 then none else some s

/-- Add `c * x_k` into the sparse `OctTree` dual accumulator (checks `k < 512`). -/
def addCoeff (acc : OctTree Int) (k : Nat) (c : Int) : Option (OctTree Int) :=
  if k < 512 then
    if c == 0 then some acc else some (OctTree.modify acc k (addOpt c))
  else
    none

/-- Add `mult * (∑ a_j * x_j)` into the sparse `OctTree` dual accumulator. -/
def addScaledTerms (mult : Int) (acc : OctTree Int) : List (Nat × Int) → Option (OctTree Int)
  | [] => some acc
  | (j, a) :: ts =>
    match addCoeff acc j (mult * a) with
    | none => none
    | some acc' => addScaledTerms mult acc' ts

/-- Construct the outward-rounded McCormick facet row for `(u, v, p)` with `scale * p = u * v`. -/
def mkFacetRow (B : Box) (u v p : Nat) (f : Facet) : Option Row :=
  match OctTree.get B u, OctTree.get B v with
  | some iu, some iv =>
    let (a, b, sign) : Int × Int × Int :=
      match f with
      | .ll => (iu.lo, iv.lo, 1)
      | .uu => (iu.hi, iv.hi, 1)
      | .lu => (iu.lo, iv.hi, -1)
      | .ul => (iu.hi, iv.lo, -1)
    some {
      terms := [(u, sign * b), (v, sign * a), (p, -sign * scale)]
      rhs := scale * ceilDiv (sign * a * b) scale
    }
  | _, _ => none

/-- Look up the linear inequality referenced by a `RowRef` under box `B`. -/
def resolveRow (m : Model) (B : Box) : RowRef → Option Row
  | .stat rIdx => OctTree.get m.rows rIdx
  | .facet opCol f =>
    match OctTree.get m.ops opCol with
    | some (.mul i j) => mkFacetRow B i j opCol f
    | some (.div i j) => mkFacetRow B opCol j i f
    | _ => none

/-- Accumulate a nonnegative dual combination into `(acc : OctTree Int, rhsSum : Int)`. -/
def accumDual (m : Model) (B : Box) :
    OctTree Int → Int → Dual → Option (OctTree Int × Int)
  | acc, rhsSum, [] => some (acc, rhsSum)
  | acc, rhsSum, (ref, mult) :: rest =>
    if 0 ≤ mult then
      if mult == 0 then
        accumDual m B acc rhsSum rest
      else
        match resolveRow m B ref with
        | none => none
        | some row =>
          match addScaledTerms mult acc row.terms with
          | none => none
          | some acc' => accumDual m B acc' (rhsSum + mult * row.rhs) rest
    else
      none

/-- Leaf-slot minimum of `c * x` over interval `iv`; cancelled slots (`none` / `0`) need no box bound. -/
def boxMinSlot : Option Interval → Option Int → Option Int
  | _, none => some 0
  | _, some 0 => some 0
  | some iv, some c => some (if 0 ≤ c then c * iv.lo else c * iv.hi)
  | none, some _ => none

/-- Level-1 simultaneous box minimum (8 slots). -/
def boxMinL1 : OctL1 Interval → OctL1 Int → Option Int :=
  OctNode.zipSum8 none boxMinSlot

/-- Level-2 simultaneous box minimum (64 slots). -/
def boxMinL2 : OctL2 Interval → OctL2 Int → Option Int :=
  OctNode.zipSum8 .empty boxMinL1

/-- Height-3 simultaneous sparse box minimum (`512` slots; skips `.empty` subtrees in O(1)). -/
def boxMinOct : Box → OctTree Int → Option Int :=
  OctNode.zipSum8 .empty boxMinL2

/-- Execute a single elementary trace step on `B`. -/
def applyStep (m : Model) (B : Box) : Step → Option Box
  | .evalOp col =>
    match OctTree.get m.ops col with
    | some .prim => some B
    | some (.lin c den ts) =>
      if 0 < den then
        match evalTerms B (Interval.point c) ts with
        | none => none
        | some iv => meetBox B col (Interval.outDiv iv den)
      else
        none
    | some (.mul i j) =>
      match OctTree.get B i, OctTree.get B j with
      | some ivI, some ivJ => meetBox B col (Interval.fixedMul ivI ivJ)
      | _, _ => none
    | some (.div i j) =>
      match OctTree.get B i, OctTree.get B j with
      | some ivI, some ivJ =>
        if 0 < ivJ.lo then
          meetBox B col (Interval.posDiv (Interval.scaleBy scale ivI) ivJ)
        else
          none
      | _, _ => none
    | some (.pos i) =>
      match OctTree.get B i with
      | some ivI => meetBox B col (Interval.posPart ivI)
      | none => none
    | none => none
  | .rowTighten rIdx col =>
    match OctTree.get m.rows rIdx, OctTree.get B col with
    | some row, some old =>
      let (a, rest) := splitTerm col row.terms
      match evalTerms B (Interval.point 0) rest with
      | none => none
      | some restIv =>
        if 0 < a then
          meetBox B col ⟨old.lo, ceilDiv (row.rhs - restIv.lo) a⟩
        else if a < 0 then
          meetBox B col ⟨floorDiv (restIv.lo - row.rhs) (-a), old.hi⟩
        else
          none
    | _, _ => none
  | .backMul opCol swap =>
    match OctTree.get m.ops opCol, OctTree.get B opCol with
    | some (.mul i j), some ivP =>
      let target := if swap then j else i
      let denom := if swap then i else j
      match OctTree.get B denom with
      | none => none
      | some ivD =>
        let num := Interval.scaleBy scale ivP
        if 0 < ivD.lo then
          meetBox B target (Interval.posDiv num ivD)
        else if ivD.hi < 0 then
          meetBox B target (Interval.posDiv (Interval.neg num) (Interval.neg ivD))
        else
          none
    | _, _ => none
  | .dualTighten col isUpper cScale y =>
    if 0 < cScale then
      match OctTree.get B col with
      | none => none
      | some old =>
        match accumDual m B OctTree.empty 0 y with
        | none => none
        | some (acc, rhsSum) =>
          let costCoeff := if isUpper then -cScale else cScale
          match addCoeff acc col costCoeff with
          | none => none
          | some acc' =>
            match boxMinOct B acc' with
            | none => none
            | some bmin =>
              let q := floorDiv (bmin - rhsSum) cScale
              if isUpper then
                meetBox B col ⟨old.lo, -q⟩
              else
                meetBox B col ⟨q, old.hi⟩
    else
      none

/-- Execute a sequence of elementary trace steps on `B`. -/
def applySteps (m : Model) (B : Box) : List Step → Option Box
  | [] => some B
  | st :: sts =>
    match applyStep m B st with
    | none => none
    | some B' => applySteps m B' sts

/-- Verify a single leaf exclusion certificate (`.farkas` or `.emptyCol`) directly in the kernel. -/
def verifyLeafCert (m : Model) (B : Box) : LeafCert → Bool
  | .farkas steps y =>
    match applySteps m B steps with
    | none => false
    | some B' =>
      match accumDual m B' OctTree.empty 0 y with
      | none => false
      | some (acc, rhsSum) =>
        match boxMinOct B' acc with
        | none => false
        | some bmin => decide (rhsSum < bmin)
  | .emptyCol steps col =>
    match applySteps m B steps with
    | none => false
    | some B' =>
      match OctTree.get B' col with
      | none => false
      | some iv => decide (iv.hi < iv.lo)

/-- Verify a compressed branch-and-bound split-and-Farkas certificate tree directly in the kernel. -/
def verifySplitTree (m : Model) (B : Box) : SplitTree → Bool
  | .leaf cert => verifyLeafCert m B cert
  | .split steps col cut left right =>
    match applySteps m B steps with
    | none => false
    | some B' =>
      if col < 512 then
        match OctTree.get B' col with
        | none => false
        | some iv =>
          let bLeft := OctTree.set B' col ⟨iv.lo, min iv.hi cut⟩
          let bRight := OctTree.set B' col ⟨max iv.lo cut, iv.hi⟩
          verifySplitTree m bLeft left && verifySplitTree m bRight right
      else
        false

/-! ## Section 4: Complete Soundness Theorems over Any Ordered `CommRing` and Ordered `Field` -/

section Soundness

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Dot product of a sparse list of `(col, coeff)` terms against an assignment `x : Nat → R`. -/
def dotList (x : Nat → R) : List (Nat × Int) → R
  | [] => 0
  | (j, a) :: ts => (Int.cast a : R) * x j + dotList x ts

/-- Satisfaction of a static linear inequality `r` on the `scale`-scaled grid. -/
def RowSatisfied (x : Nat → R) (r : Row) : Prop :=
  dotList x r.terms ≤ (Int.cast r.rhs : R)

/-- Satisfaction of column `col`'s defining equation `op` on the `scale`-scaled grid. -/
def OpSatisfied (x : Nat → R) (col : Nat) : Op → Prop
  | .prim => True
  | .lin c den ts => (Int.cast den : R) * x col = (Int.cast c : R) + dotList x ts
  | .mul i j => (Int.cast scale : R) * x col = x i * x j
  | .div i j => x col * x j = (Int.cast scale : R) * x i
  | .pos i => ((0 : R) ≤ x i → x col = x i) ∧ (x i ≤ (0 : R) → x col = 0)

/-- Satisfaction of all populated operations and static rows of a `Model`. -/
def ModelSatisfied (m : Model) (x : Nat → R) : Prop :=
  (∀ col op, OctTree.get m.ops col = some op → OpSatisfied x col op) ∧
  (∀ rIdx r, OctTree.get m.rows rIdx = some r → RowSatisfied x r)

private def valOpt : Option Int → Int
  | none => 0
  | some c => c

private def dotL1 (x : Nat → R) (base : Nat) (t : OctL1 Int) : R :=
  OctNode.sum8 (fun idx opt => (Int.cast (valOpt opt) : R) * x idx) base 1 t

private def dotL2 (x : Nat → R) (base : Nat) (t : OctL2 Int) : R :=
  OctNode.sum8 (fun idx l1 => dotL1 x idx l1) base 8 t

/-- Structural linear combination represented by a sparse `OctTree Int` accumulator. -/
def dotOct (x : Nat → R) (t : OctTree Int) : R :=
  OctNode.sum8 (fun idx l2 => dotL2 x idx l2) 0 64 t

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotOct_empty (x : Nat → R) : dotOct x OctTree.empty = 0 := rfl

private theorem valOpt_addOpt (c : Int) (o : Option Int) : valOpt (addOpt c o) = valOpt o + c := by
  cases o with
  | none =>
    unfold addOpt valOpt
    by_cases h : c = 0
    · subst h; rfl
    · simp [h]
  | some old =>
    unfold addOpt valOpt
    by_cases h : old + c = 0
    · simp [h]
    · simp [h]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotL1_modify8 (x : Nat → R) (base : Nat) (t : OctL1 Int)
    {k : Nat} (hk : k < 8) (c : Int) :
    dotL1 x base (OctNode.modify8 none t k (addOpt c)) =
      dotL1 x base t + (Int.cast c : R) * x (base + k) := by
  unfold dotL1
  rw [OctNode.sum8_modify8 none _ (fun idx => by simp [valOpt, Ring.intCast_zero]; grind only) t base 1 hk]
  rw [Nat.mul_one, valOpt_addOpt, Ring.intCast_add]
  grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotL2_modify8 (x : Nat → R) (base : Nat) (t : OctL2 Int)
    {k1 k0 : Nat} (hk1 : k1 < 8) (hk0 : k0 < 8) (c : Int) :
    dotL2 x base (OctNode.modify8 .empty t k1 (fun l1 => OctNode.modify8 none l1 k0 (addOpt c))) =
      dotL2 x base t + (Int.cast c : R) * x (base + k1 * 8 + k0) := by
  unfold dotL2
  rw [OctNode.sum8_modify8 .empty _ (fun idx => rfl) t base 8 hk1]
  rw [dotL1_modify8 x (base + k1 * 8) _ hk0 c]
  grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotOct_addCoeff {acc acc' : OctTree Int} {k : Nat} {c : Int}
    (x : Nat → R) (h : addCoeff acc k c = some acc') :
    dotOct x acc' = dotOct x acc + (Int.cast c : R) * x k := by
  unfold addCoeff at h
  split at h
  · rename_i hk
    by_cases hc : c = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Ring.intCast_zero]; grind only
    · have hbeq : (c == 0) = false := beq_false_of_ne hc
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold dotOct OctTree.modify
      simp only [hk, ↓reduceIte]
      have hk2 : k / 64 < 8 := by omega
      have hk1 : (k / 8) % 8 < 8 := by omega
      have hk0 : k % 8 < 8 := by omega
      rw [OctNode.sum8_modify8 .empty _ (fun idx => rfl) acc 0 64 hk2]
      rw [dotL2_modify8 x (0 + (k / 64) * 64) _ hk1 hk0 c]
      have hidx : 0 + (k / 64) * 64 + ((k / 8) % 8) * 8 + k % 8 = k := by omega
      rw [hidx]
      grind only
  · contradiction

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotOct_addScaledTerms (x : Nat → R) (mult : Int)
    {acc acc' : OctTree Int} {ts : List (Nat × Int)}
    (h : addScaledTerms mult acc ts = some acc') :
    dotOct x acc' = dotOct x acc + (Int.cast mult : R) * dotList x ts := by
  induction ts generalizing acc with
  | nil =>
    simp only [addScaledTerms, Option.some.injEq] at h
    subst h
    simp only [dotList]; grind only
  | cons p ts ih =>
    obtain ⟨j, a⟩ := p
    simp only [addScaledTerms] at h
    split at h
    · contradiction
    · rename_i acc1 h1
      rw [ih h, dotOct_addCoeff x h1]
      simp only [dotList, Ring.intCast_mul]
      grind only

private theorem boxMinSlot_sound {x : Nat → R} {idx : Nat} {a : Option Interval} {b : Option Int}
    {s : Int} (hP : ∀ iv, a = some iv → Within (x idx) iv) (hf : boxMinSlot a b = some s) :
    (Int.cast s : R) ≤ (Int.cast (valOpt b) : R) * x idx := by
  cases b with
  | none =>
    simp only [boxMinSlot, Option.some.injEq] at hf
    subst hf
    simp only [valOpt, Ring.intCast_zero]; grind only
  | some c =>
    by_cases hc0 : c = 0
    · subst hc0
      simp only [boxMinSlot, Option.some.injEq] at hf
      subst hf
      simp only [valOpt, Ring.intCast_zero]; grind only
    · cases a with
      | none =>
        cases c with
        | ofNat n =>
          cases n with
          | zero => exfalso; exact hc0 rfl
          | succ m => simp only [boxMinSlot] at hf; contradiction
        | negSucc m => simp only [boxMinSlot] at hf; contradiction
      | some iv =>
        have hiv : Within (x idx) iv := hP iv rfl
        have hval : s = if 0 ≤ c then c * iv.lo else c * iv.hi := by
          cases c with
          | ofNat n =>
            cases n with
            | zero => exfalso; exact hc0 rfl
            | succ m =>
              simp only [boxMinSlot, Option.some.injEq] at hf
              exact hf.symm
          | negSucc m =>
            simp only [boxMinSlot, Option.some.injEq] at hf
            exact hf.symm
        subst hval
        simp only [valOpt]
        by_cases hc : 0 ≤ c
        · simp only [hc, ↓reduceIte, Ring.intCast_mul]
          exact OrderedRing.mul_le_mul_of_nonneg_left hiv.1
            (OrderedRing.nonneg_intCast_of_nonneg (R := R) c hc)
        · simp only [hc, ↓reduceIte, Ring.intCast_mul]
          have hnp := cast_mono (R := R) (show c ≤ 0 by omega)
          rw [Ring.intCast_zero] at hnp
          exact OrderedRing.mul_le_mul_of_nonpos_left hiv.2 hnp

private theorem boxMinL1_sound {x : Nat → R} {base : Nat} {a : OctL1 Interval} {b : OctL1 Int}
    {s : Int}
    (hP : ∀ k, k < 8 → ∀ iv, OctNode.get8 none a k = some iv → Within (x (base + k)) iv)
    (hz : boxMinL1 a b = some s) :
    (Int.cast s : R) ≤ dotL1 x base b := by
  unfold boxMinL1 at hz
  unfold dotL1
  exact OctNode.zipSum8_sound none boxMinSlot
    (fun idx opt => (Int.cast (valOpt opt) : R) * x idx)
    (fun idx opt => ∀ iv, opt = some iv → Within (x idx) iv)
    (fun idx oa ob os hp hf => boxMinSlot_sound hp hf)
    a b base 1 s
    (fun k hk => by simpa [Nat.mul_one] using hP k hk)
    hz

private theorem boxMinL2_sound {x : Nat → R} {base : Nat} {a : OctL2 Interval} {b : OctL2 Int}
    {s : Int}
    (hP : ∀ k1 k0, k1 < 8 → k0 < 8 → ∀ iv,
      OctNode.get8 none (OctNode.get8 .empty a k1) k0 = some iv →
      Within (x (base + k1 * 8 + k0)) iv)
    (hz : boxMinL2 a b = some s) :
    (Int.cast s : R) ≤ dotL2 x base b := by
  unfold boxMinL2 at hz
  unfold dotL2
  exact OctNode.zipSum8_sound .empty boxMinL1
    (fun idx l1 => dotL1 x idx l1)
    (fun idx l1 => ∀ k0, k0 < 8 → ∀ iv, OctNode.get8 none l1 k0 = some iv → Within (x (idx + k0)) iv)
    (fun idx l1a l1b os hp hf => boxMinL1_sound hp hf)
    a b base 8 s
    (fun k1 hk1 k0 hk0 => hP k1 k0 hk1 hk0)
    hz

/-- Soundness of sparse simultaneous height-3 `OctTree` box-minimum evaluation. -/
theorem boxMinOct_sound {x : Nat → R} {B : Box} {acc : OctTree Int} {s : Int}
    (hB : InBox B x) (hz : boxMinOct B acc = some s) :
    (Int.cast s : R) ≤ dotOct x acc := by
  unfold boxMinOct at hz
  unfold dotOct
  refine OctNode.zipSum8_sound .empty boxMinL2
    (fun idx l2 => dotL2 x idx l2)
    (fun idx l2 => ∀ k1 k0, k1 < 8 → k0 < 8 → ∀ iv,
      OctNode.get8 none (OctNode.get8 .empty l2 k1) k0 = some iv →
      Within (x (idx + k1 * 8 + k0)) iv)
    (fun idx l2a l2b os hp hf => boxMinL2_sound hp hf)
    B acc 0 64 s ?_ hz
  intro k2 hk2 k1 k0 hk1 hk0 iv hiv
  let idx := 0 + k2 * 64 + k1 * 8 + k0
  have hlt : idx < 512 := by omega
  have hq2 : idx / 64 = k2 := by omega
  have hq1 : (idx / 8) % 8 = k1 := by omega
  have hq0 : idx % 8 = k0 := by omega
  apply hB idx iv
  unfold OctTree.get
  simp only [hlt, ↓reduceIte, hq2, hq1, hq0]
  exact hiv

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem meetBox_sound {x : Nat → R} {B B' : Box} {col : Nat} {iv : Interval}
    (hB : InBox B x) (hiv : Within (x col) iv) (hm : meetBox B col iv = some B') :
    InBox B' x := by
  unfold meetBox at hm
  split at hm
  · rename_i hlt
    simp only [Option.some.injEq] at hm
    subst hm
    intro j jv hj
    rw [OctTree.get_modify B j hlt] at hj
    by_cases hjeq : j = col
    · subst hjeq
      simp only [↓reduceIte] at hj
      cases hget : OctTree.get B j with
      | none =>
        rw [hget] at hj
        simp only [Option.some.injEq] at hj
        subst hj; exact hiv
      | some old =>
        rw [hget] at hj
        simp only [Option.some.injEq] at hj
        subst hj
        exact meet_sound (hB j old hget) hiv
    · simp only [hjeq, ↓reduceIte] at hj
      exact hB j jv hj
  · contradiction

private theorem evalTerms_sound {x : Nat → R} {B : Box} {init res : Interval} {v : R}
    {ts : List (Nat × Int)} (hB : InBox B x) (hv : Within v init)
    (he : evalTerms B init ts = some res) :
    Within (v + dotList x ts) res := by
  induction ts generalizing init v with
  | nil =>
    simp only [evalTerms, Option.some.injEq] at he
    subst he
    simp only [dotList]
    have h0 : v + 0 = v := by grind only
    rw [h0]; exact hv
  | cons p ts ih =>
    obtain ⟨j, a⟩ := p
    simp only [evalTerms] at he
    split at he
    · contradiction
    · rename_i iv hget
      have hadd := add_sound hv (scaleBy_sound a (hB j iv hget))
      have hrec := ih hadd he
      simp only [dotList]
      have heq : v + ((Int.cast a : R) * x j + dotList x ts) = (v + (Int.cast a : R) * x j) + dotList x ts := by
        grind only
      rw [heq]; exact hrec

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotList_splitTerm (x : Nat → R) (col : Nat) (ts : List (Nat × Int)) :
    dotList x ts = (Int.cast (splitTerm col ts).1 : R) * x col + dotList x (splitTerm col ts).2 := by
  induction ts with
  | nil =>
    simp only [splitTerm, dotList, Ring.intCast_zero]; grind only
  | cons p ts ih =>
    obtain ⟨j, c⟩ := p
    simp only [splitTerm]
    by_cases hjeq : j = col
    · subst hjeq
      simp only [beq_self_eq_true, ↓reduceIte, dotList, Ring.intCast_add]
      rw [ih]; grind only
    · have hbeq : (j == col) = false := beq_false_of_ne hjeq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, dotList]
      rw [ih]; grind only

private theorem outward_rhs (n : Int) : n ≤ scale * ceilDiv n scale := by
  have h := Int.ediv_mul_le (-n) (b := scale) (by decide)
  unfold scale ceilDiv at *
  omega

private theorem mkFacetRow_sound {x : Nat → R} {B : Box} {u v p : Nat} {f : Facet} {row : Row}
    (hB : InBox B x) (hprod : (Int.cast scale : R) * x p = x u * x v)
    (hm : mkFacetRow B u v p f = some row) :
    RowSatisfied x row := by
  unfold mkFacetRow at hm
  split at hm <;> try contradiction
  rename_i iu iv hu hv
  simp only [Option.some.injEq] at hm
  subst hm
  have hxu := hB u iu hu
  have hxv := hB v iv hv
  have plane : ∀ (a b sign : Int),
      (0 : R) ≤ (Int.cast sign : R) * (x u - Int.cast a) * (x v - Int.cast b) →
      RowSatisfied x { terms := [(u, sign * b), (v, sign * a), (p, -sign * scale)]
                       rhs := scale * ceilDiv (sign * a * b) scale } := by
    intro a b sign hnn
    unfold RowSatisfied
    have hmul : (Int.cast sign : R) * ((Int.cast scale : R) * x p) = (Int.cast sign : R) * (x u * x v) :=
      congrArg (fun w : R => (Int.cast sign : R) * w) hprod
    apply Std.le_trans (b := (Int.cast (sign * a * b) : R)) ?_ (cast_mono (outward_rhs _))
    simp only [dotList, Ring.intCast_mul, Ring.intCast_neg]
    grind only
  cases f
  · exact plane iu.lo iv.lo 1 (by
      have h1 : (0 : R) ≤ x u - Int.cast iu.lo := by grind only [hxu.1]
      have h2 : (0 : R) ≤ x v - Int.cast iv.lo := by grind only [hxv.1]
      have h3 := OrderedRing.mul_nonneg h1 h2
      rw [Ring.intCast_ofNat]; grind only)
  · exact plane iu.hi iv.hi 1 (by
      have h1 : (0 : R) ≤ Int.cast iu.hi - x u := by grind only [hxu.2]
      have h2 : (0 : R) ≤ Int.cast iv.hi - x v := by grind only [hxv.2]
      have h3 := OrderedRing.mul_nonneg h1 h2
      rw [Ring.intCast_ofNat]; grind only)
  · exact plane iu.lo iv.hi (-1) (by
      have h1 : (0 : R) ≤ x u - Int.cast iu.lo := by grind only [hxu.1]
      have h2 : (0 : R) ≤ Int.cast iv.hi - x v := by grind only [hxv.2]
      have h3 := OrderedRing.mul_nonneg h1 h2
      rw [Ring.intCast_neg, Ring.intCast_ofNat]; grind only)
  · exact plane iu.hi iv.lo (-1) (by
      have h1 : (0 : R) ≤ Int.cast iu.hi - x u := by grind only [hxu.2]
      have h2 : (0 : R) ≤ x v - Int.cast iv.lo := by grind only [hxv.1]
      have h3 := OrderedRing.mul_nonneg h1 h2
      rw [Ring.intCast_neg, Ring.intCast_ofNat]; grind only)

private theorem resolveRow_sound {m : Model} {x : Nat → R} {B : Box} {ref : RowRef} {row : Row}
    (hB : InBox B x) (hM : ModelSatisfied m x) (hr : resolveRow m B ref = some row) :
    RowSatisfied x row := by
  cases ref with
  | stat rIdx =>
    exact hM.2 rIdx row hr
  | facet opCol f =>
    simp only [resolveRow] at hr
    cases hop : OctTree.get m.ops opCol with
    | none => simp only [hop] at hr; contradiction
    | some op =>
      simp only [hop] at hr
      cases op with
      | mul i j =>
        have hp : (Int.cast scale : R) * x opCol = x i * x j := hM.1 opCol (.mul i j) hop
        exact mkFacetRow_sound hB hp hr
      | div i j =>
        have hd : x opCol * x j = (Int.cast scale : R) * x i := hM.1 opCol (.div i j) hop
        exact mkFacetRow_sound hB (by grind only) hr
      | _ => contradiction

private theorem accumDual_sound {m : Model} {x : Nat → R} {B : Box}
    {acc acc' : OctTree Int} {rhs rhs' : Int} {y : Dual}
    (hB : InBox B x) (hM : ModelSatisfied m x)
    (hacc : dotOct x acc ≤ (Int.cast rhs : R))
    (ha : accumDual m B acc rhs y = some (acc', rhs')) :
    dotOct x acc' ≤ (Int.cast rhs' : R) := by
  induction y generalizing acc rhs with
  | nil =>
    simp only [accumDual, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact hacc
  | cons item rest ih =>
    obtain ⟨ref, mult⟩ := item
    simp only [accumDual] at ha
    split at ha
    · rename_i hnn
      split at ha
      · exact ih hacc ha
      · split at ha
        · contradiction
        · rename_i row hrow
          split at ha
          · contradiction
          · rename_i acc1 hadd
            have hsat : RowSatisfied x row := resolveRow_sound hB hM hrow
            have hscaled : (Int.cast mult : R) * dotList x row.terms ≤ (Int.cast mult : R) * Int.cast row.rhs :=
              OrderedRing.mul_le_mul_of_nonneg_left hsat
                (OrderedRing.nonneg_intCast_of_nonneg (R := R) mult hnn)
            have hnext : dotOct x acc1 ≤ (Int.cast (rhs + mult * row.rhs) : R) := by
              rw [dotOct_addScaledTerms x mult hadd, Ring.intCast_add, Ring.intCast_mul]
              grind only
            exact ih hnext ha
    · contradiction

private theorem applyStep_sound {m : Model} {x : Nat → R} {B B' : Box} {st : Step}
    (hB : InBox B x) (hM : ModelSatisfied m x) (hs : applyStep m B st = some B') :
    InBox B' x := by
  cases st with
  | evalOp col =>
    simp only [applyStep] at hs
    cases hop : OctTree.get m.ops col with
    | none => simp only [hop] at hs; contradiction
    | some op =>
      simp only [hop] at hs
      have hsat := hM.1 col op hop
      cases op with
      | prim =>
        simp only [Option.some.injEq] at hs; subst hs; exact hB
      | lin c den ts =>
        dsimp only at hs
        split at hs
        · rename_i hden
          cases hev : evalTerms B (Interval.point c) ts with
          | none => simp only [hev] at hs; contradiction
          | some iv =>
            simp only [hev] at hs
            have hterms := evalTerms_sound hB (point_sound c) hev
            have heq : x col * Int.cast den = (Int.cast c : R) + dotList x ts := by
              change (Int.cast den : R) * x col = (Int.cast c : R) + dotList x ts at hsat
              grind only
            have hout : Within (x col) (Interval.outDiv iv den) :=
              outDiv_sound hden (by rw [heq]; exact hterms)
            exact meetBox_sound hB hout hs
        · contradiction
      | mul i j =>
        dsimp only at hs
        cases hi : OctTree.get B i with
        | none => simp only [hi] at hs; contradiction
        | some ivI =>
          cases hj : OctTree.get B j with
          | none => simp only [hi, hj] at hs; contradiction
          | some ivJ =>
            simp only [hi, hj] at hs
            exact meetBox_sound hB (fixedMul_sound (hB i ivI hi) (hB j ivJ hj) hsat) hs
      | div i j =>
        dsimp only at hs
        cases hi : OctTree.get B i with
        | none => simp only [hi] at hs; contradiction
        | some ivI =>
          cases hj : OctTree.get B j with
          | none => simp only [hi, hj] at hs; contradiction
          | some ivJ =>
            simp only [hi, hj] at hs
            split at hs
            · rename_i hpos
              have hnum : Within (x col * x j) (Interval.scaleBy scale ivI) := by
                change x col * x j = (Int.cast scale : R) * x i at hsat
                rw [hsat]
                exact scaleBy_sound scale (hB i ivI hi)
              exact meetBox_sound hB (posDiv_sound hpos (hB j ivJ hj) hnum) hs
            · contradiction
      | pos i =>
        dsimp only at hs
        cases hi : OctTree.get B i with
        | none => simp only [hi] at hs; contradiction
        | some ivI =>
          simp only [hi] at hs
          exact meetBox_sound hB (posPart_sound (hB i ivI hi) hsat) hs
  | rowTighten rIdx col =>
    simp only [applyStep] at hs
    cases hrow : OctTree.get m.rows rIdx with
    | none => simp only [hrow] at hs; contradiction
    | some row =>
      cases hcol : OctTree.get B col with
      | none => simp only [hrow, hcol] at hs; contradiction
      | some old =>
        simp only [hrow, hcol] at hs
        cases hev : evalTerms B (Interval.point 0) (splitTerm col row.terms).2 with
        | none => simp only [hev] at hs; contradiction
        | some restIv =>
          simp only [hev] at hs
          have hrest : Within (dotList x (splitTerm col row.terms).2) restIv := by
            have h := evalTerms_sound hB (point_sound (0 : Int)) hev
            rw [Ring.intCast_zero] at h
            have h0 : (0 : R) + dotList x (splitTerm col row.terms).2 =
                dotList x (splitTerm col row.terms).2 := by grind only
            rwa [h0] at h
          have hsat : dotList x row.terms ≤ (Int.cast row.rhs : R) := hM.2 rIdx row hrow
          have hsplit := dotList_splitTerm x col row.terms
          have hold := hB col old hcol
          split at hs
          · rename_i ha
            have hle : x col * Int.cast (splitTerm col row.terms).1 ≤
                (Int.cast (row.rhs - restIv.lo) : R) := by
              rw [Ring.intCast_sub]
              have hrlo := hrest.1
              grind only
            have hup : x col ≤ (Int.cast (ceilDiv (row.rhs - restIv.lo) (splitTerm col row.terms).1) : R) :=
              ceil_upper ha hle
            exact meetBox_sound hB
              (iv := { lo := old.lo, hi := ceilDiv (row.rhs - restIv.lo) (splitTerm col row.terms).1 })
              ⟨hold.1, hup⟩ hs
          · split at hs
            · rename_i hna ha
              have hle : (Int.cast (restIv.lo - row.rhs) : R) ≤
                  x col * Int.cast (-(splitTerm col row.terms).1) := by
                rw [Ring.intCast_sub, Ring.intCast_neg]
                have hrlo := hrest.1
                grind only
              have hlo : (Int.cast (floorDiv (restIv.lo - row.rhs) (-(splitTerm col row.terms).1)) : R) ≤ x col :=
                floor_lower (show 0 < -(splitTerm col row.terms).1 by omega) hle
              exact meetBox_sound hB
                (iv := { lo := floorDiv (restIv.lo - row.rhs) (-(splitTerm col row.terms).1), hi := old.hi })
                ⟨hlo, hold.2⟩ hs
            · contradiction
  | backMul opCol swap =>
    simp only [applyStep] at hs
    cases hop : OctTree.get m.ops opCol with
    | none => simp only [hop] at hs; contradiction
    | some op =>
      simp only [hop] at hs
      cases op with
      | mul i j =>
        cases hP : OctTree.get B opCol with
        | none => simp only [hP] at hs; contradiction
        | some ivP =>
          simp only [hP] at hs
          cases hD : OctTree.get B (if swap then i else j) with
          | none => simp only [hD] at hs; contradiction
          | some ivD =>
            simp only [hD] at hs
            have hmul : (Int.cast scale : R) * x opCol = x i * x j := hM.1 opCol (.mul i j) hop
            have hprod : x (if swap then j else i) * x (if swap then i else j) =
                (Int.cast scale : R) * x opCol := by
              cases swap <;> simp only [↓reduceIte, Bool.false_eq_true] <;> grind only
            have hnum : Within (x (if swap then j else i) * x (if swap then i else j))
                (Interval.scaleBy scale ivP) := by
              rw [hprod]
              exact scaleBy_sound scale (hB opCol ivP hP)
            have hdIv := hB (if swap then i else j) ivD hD
            split at hs
            · rename_i hpos
              exact meetBox_sound hB (posDiv_sound hpos hdIv hnum) hs
            · split at hs
              · rename_i _ hneg
                have hnegNum : Within (x (if swap then j else i) * (-x (if swap then i else j)))
                    (Interval.neg (Interval.scaleBy scale ivP)) := by
                  have heq : x (if swap then j else i) * (-x (if swap then i else j)) =
                      -(x (if swap then j else i) * x (if swap then i else j)) := by grind only
                  rw [heq]; exact neg_sound hnum
                exact meetBox_sound hB
                  (posDiv_sound (show 0 < (Interval.neg ivD).lo by change 0 < -ivD.hi; omega)
                    (neg_sound hdIv) hnegNum) hs
              · contradiction
      | _ => contradiction
  | dualTighten col isUpper cScale y =>
    simp only [applyStep] at hs
    split at hs
    · rename_i hcs
      cases hcol : OctTree.get B col with
      | none => simp only [hcol] at hs; contradiction
      | some old =>
        simp only [hcol] at hs
        cases hacc : accumDual m B OctTree.empty 0 y with
        | none => simp only [hacc] at hs; contradiction
        | some p =>
          obtain ⟨acc, rhsSum⟩ := p
          simp only [hacc] at hs
          cases hadd : addCoeff acc col (if isUpper then -cScale else cScale) with
          | none => simp only [hadd] at hs; contradiction
          | some acc' =>
            simp only [hadd] at hs
            cases hbmin : boxMinOct B acc' with
            | none => simp only [hbmin] at hs; contradiction
            | some bmin =>
              simp only [hbmin] at hs
              have hdual : dotOct x acc ≤ (Int.cast rhsSum : R) :=
                accumDual_sound hB hM (by simp [dotOct_empty, Ring.intCast_zero, Std.le_refl]) hacc
              have hbox : (Int.cast bmin : R) ≤ dotOct x acc' := boxMinOct_sound hB hbmin
              have hdot : dotOct x acc' =
                  dotOct x acc + (Int.cast (if isUpper then -cScale else cScale) : R) * x col :=
                dotOct_addCoeff x hadd
              have hold := hB col old hcol
              cases isUpper with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hdot hs
                have hle : (Int.cast (bmin - rhsSum) : R) ≤ x col * Int.cast cScale := by
                  rw [Ring.intCast_sub]; grind only
                have hlo : (Int.cast (floorDiv (bmin - rhsSum) cScale) : R) ≤ x col :=
                  floor_lower hcs hle
                exact meetBox_sound hB
                  (iv := { lo := floorDiv (bmin - rhsSum) cScale, hi := old.hi })
                  ⟨hlo, hold.2⟩ hs
              | true =>
                simp only [↓reduceIte, Ring.intCast_neg] at hdot hs
                have hle : (Int.cast (bmin - rhsSum) : R) ≤ (-x col) * Int.cast cScale := by
                  rw [Ring.intCast_sub]; grind only
                have hneg : (Int.cast (floorDiv (bmin - rhsSum) cScale) : R) ≤ -x col :=
                  floor_lower hcs hle
                have hup : x col ≤ (Int.cast (-floorDiv (bmin - rhsSum) cScale) : R) := by
                  rw [Ring.intCast_neg]; grind only
                exact meetBox_sound hB
                  (iv := { lo := old.lo, hi := -floorDiv (bmin - rhsSum) cScale })
                  ⟨hold.1, hup⟩ hs
    · contradiction

private theorem applySteps_sound {m : Model} {x : Nat → R} {B B' : Box} {sts : List Step}
    (hB : InBox B x) (hM : ModelSatisfied m x) (hs : applySteps m B sts = some B') :
    InBox B' x := by
  induction sts generalizing B with
  | nil =>
    simp only [applySteps, Option.some.injEq] at hs; subst hs; exact hB
  | cons st sts ih =>
    simp only [applySteps] at hs
    cases h1 : applyStep m B st with
    | none => simp only [h1] at hs; contradiction
    | some B1 =>
      simp only [h1] at hs
      exact ih (applyStep_sound hB hM h1) hs

/-- **Soundness of `verifyLeafCert`**: if the kernel accepts a leaf certificate on box `B`,
no point `x : Nat → R` in any linearly ordered commutative ring `R` (e.g., `Rat` or `ℝ`)
can simultaneously lie in `B` and satisfy `m`. -/
theorem verifyLeafCert_sound {m : Model} {B : Box} {cert : LeafCert}
    (hv : verifyLeafCert m B cert = true) :
    ¬ ∃ x : Nat → R, InBox B x ∧ ModelSatisfied m x := by
  rintro ⟨x, hB, hM⟩
  cases cert with
  | farkas steps y =>
    simp only [verifyLeafCert] at hv
    cases hst : applySteps m B steps with
    | none => simp only [hst] at hv; contradiction
    | some B' =>
      simp only [hst] at hv
      cases hacc : accumDual m B' OctTree.empty 0 y with
      | none => simp only [hacc] at hv; contradiction
      | some p =>
        obtain ⟨acc, rhsSum⟩ := p
        simp only [hacc] at hv
        cases hbmin : boxMinOct B' acc with
        | none => simp only [hbmin] at hv; contradiction
        | some bmin =>
          simp only [hbmin] at hv
          have hB' : InBox B' x := applySteps_sound hB hM hst
          have hdual : dotOct x acc ≤ (Int.cast rhsSum : R) :=
            accumDual_sound hB' hM (by simp [dotOct_empty, Ring.intCast_zero, Std.le_refl]) hacc
          have hbox : (Int.cast bmin : R) ≤ dotOct x acc := boxMinOct_sound hB' hbmin
          have hle : bmin ≤ rhsSum :=
            OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (Std.le_trans hbox hdual)
          have hlt : rhsSum < bmin := of_decide_eq_true hv
          omega
  | emptyCol steps col =>
    simp only [verifyLeafCert] at hv
    cases hst : applySteps m B steps with
    | none => simp only [hst] at hv; contradiction
    | some B' =>
      simp only [hst] at hv
      cases hiv : OctTree.get B' col with
      | none => simp only [hiv] at hv; contradiction
      | some iv =>
        simp only [hiv] at hv
        have hB' : InBox B' x := applySteps_sound hB hM hst
        have hwithin : Within (x col) iv := hB' col iv hiv
        have hle : iv.lo ≤ iv.hi :=
          OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (Std.le_trans hwithin.1 hwithin.2)
        have hlt : iv.hi < iv.lo := of_decide_eq_true hv
        omega

/-- **Soundness of `verifySplitTree`**: if the kernel accepts a split-and-Farkas certificate tree
on `root`, then no point `x : Nat → R` in any linearly ordered commutative ring `R` (`Rat` or `ℝ`)
simultaneously lies in `root` and satisfies `m`. -/
theorem verifySplitTree_sound {m : Model} {root : Box} {tree : SplitTree}
    (hv : verifySplitTree m root tree = true) :
    ¬ ∃ x : Nat → R, InBox root x ∧ ModelSatisfied m x := by
  induction tree generalizing root with
  | leaf cert =>
    exact verifyLeafCert_sound hv
  | split steps col cut left right ihl ihr =>
    rintro ⟨x, hB, hM⟩
    unfold verifySplitTree at hv
    split at hv
    · contradiction
    · rename_i B' hst
      split at hv
      · rename_i hlt
        split at hv
        · contradiction
        · rename_i iv hiv
          have hbool := Bool.and_eq_true_iff.mp hv
          have hB' : InBox B' x := applySteps_sound hB hM hst
          have hcol : Within (x col) iv := hB' col iv hiv
          rcases Std.le_total (a := x col) (b := (Int.cast cut : R)) with hle | hge
          · have hLeft : InBox (OctTree.set B' col ⟨iv.lo, min iv.hi cut⟩) x := by
              intro j jv hj
              rw [OctTree.get_set B' j hlt] at hj
              by_cases hjeq : j = col
              · subst hjeq
                simp only [↓reduceIte, Option.some.injEq] at hj
                subst hj
                refine ⟨hcol.1, ?_⟩
                rw [Int.min_def]; split <;> first | exact hcol.2 | exact hle
              · simp only [hjeq, ↓reduceIte] at hj
                exact hB' j jv hj
            exact ihl hbool.1 ⟨x, hLeft, hM⟩
          · have hRight : InBox (OctTree.set B' col ⟨max iv.lo cut, iv.hi⟩) x := by
              intro j jv hj
              rw [OctTree.get_set B' j hlt] at hj
              by_cases hjeq : j = col
              · subst hjeq
                simp only [↓reduceIte, Option.some.injEq] at hj
                subst hj
                refine ⟨?_, hcol.2⟩
                rw [Int.max_def]; split <;> first | exact hcol.1 | exact hge
              · simp only [hjeq, ↓reduceIte] at hj
                exact hB' j jv hj
            exact ihr hbool.2 ⟨x, hRight, hM⟩
      · contradiction

end Soundness

/-! ### Unscaled Physical-Coordinate Soundness over Any Linearly Ordered `Field` -/

section PhysicalSoundness

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Unscaled physical box membership `iv.lo / scale ≤ u i ≤ iv.hi / scale`. -/
def PhysicalInBox (B : Box) (u : Nat → F) : Prop :=
  ∀ i iv, OctTree.get B i = some iv →
    (Int.cast iv.lo : F) / (Int.cast scale : F) ≤ u i ∧
    u i ≤ (Int.cast iv.hi : F) / (Int.cast scale : F)

/-- Unscaled physical static inequality `dotList u r.terms ≤ r.rhs / scale`. -/
def PhysicalRowSatisfied (u : Nat → F) (r : Row) : Prop :=
  dotList u r.terms ≤ (Int.cast r.rhs : F) / (Int.cast scale : F)

/-- Unscaled physical column defining equation (matching `certificate generator`). -/
def PhysicalOpSatisfied (u : Nat → F) (col : Nat) : Op → Prop
  | .prim => True
  | .lin c den ts =>
      (Int.cast den : F) * u col = (Int.cast c : F) / (Int.cast scale : F) + dotList u ts
  | .mul i j => u col = u i * u j
  | .div i j => u col * u j = u i
  | .pos i => ((0 : F) ≤ u i → u col = u i) ∧ (u i ≤ (0 : F) → u col = 0)

/-- Satisfaction of all populated physical operations and static inequalities of `m`. -/
def PhysicalModelSatisfied (m : Model) (u : Nat → F) : Prop :=
  (∀ col op, OctTree.get m.ops col = some op → PhysicalOpSatisfied u col op) ∧
  (∀ rIdx r, OctTree.get m.rows rIdx = some r → PhysicalRowSatisfied u r)

private theorem scale_pos_F : (0 : F) < (Int.cast scale : F) :=
  cast_pos (R := F) (show 0 < scale by decide)

private theorem scale_ne_zero_F : (Int.cast scale : F) ≠ 0 := by
  have h := scale_pos_F (F := F)
  grind only

private theorem scale_mul_div (a : F) : (Int.cast scale : F) * (a / (Int.cast scale : F)) = a := by
  have hne := scale_ne_zero_F (F := F)
  have h1 : (Int.cast scale : F) * (Int.cast scale : F)⁻¹ = 1 := Field.mul_inv_cancel hne
  rw [Field.div_eq_mul_inv]
  grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dotList_scale (u : Nat → F) (ts : List (Nat × Int)) :
    dotList (fun j => (Int.cast scale : F) * u j) ts = (Int.cast scale : F) * dotList u ts := by
  induction ts with
  | nil => simp only [dotList]; grind only
  | cons p ts ih =>
    obtain ⟨j, a⟩ := p
    simp only [dotList, ih]; grind only

/-- **Physical-coordinate soundness of `verifySplitTree`**: if `verifySplitTree m root tree = true`,
no unscaled real or rational point `u : Nat → F` in any linearly ordered field `F` satisfies both
`PhysicalInBox root u` and `PhysicalModelSatisfied m u`. -/
theorem verifySplitTree_physical_sound {m : Model} {root : Box} {tree : SplitTree}
    (hv : verifySplitTree m root tree = true) :
    ¬ ∃ u : Nat → F, PhysicalInBox root u ∧ PhysicalModelSatisfied m u := by
  rintro ⟨u, hB, hM⟩
  let x : Nat → F := fun i => (Int.cast scale : F) * u i
  have hSpos : (0 : F) < (Int.cast scale : F) := scale_pos_F
  have hSnn : (0 : F) ≤ (Int.cast scale : F) := by grind only
  have hBox : InBox root x := by
    intro i iv hiv
    obtain ⟨hlo, hhi⟩ := hB i iv hiv
    constructor
    · have h1 := OrderedRing.mul_le_mul_of_nonneg_left hlo hSnn
      rwa [scale_mul_div] at h1
    · have h2 := OrderedRing.mul_le_mul_of_nonneg_left hhi hSnn
      rwa [scale_mul_div] at h2
  have hMod : ModelSatisfied m x := by
    refine ⟨?_, ?_⟩
    · intro col op hop
      have hsat := hM.1 col op hop
      cases op with
      | prim => trivial
      | lin c den ts =>
        change (Int.cast den : F) * ((Int.cast scale : F) * u col) =
          (Int.cast c : F) + dotList x ts
        change (Int.cast den : F) * u col =
          (Int.cast c : F) / (Int.cast scale : F) + dotList u ts at hsat
        have hm := congrArg (fun w : F => (Int.cast scale : F) * w) hsat
        have hsd := scale_mul_div (F := F) (Int.cast c : F)
        rw [dotList_scale]
        grind only
      | mul i j =>
        change (Int.cast scale : F) * ((Int.cast scale : F) * u col) =
          ((Int.cast scale : F) * u i) * ((Int.cast scale : F) * u j)
        change u col = u i * u j at hsat
        rw [hsat]; grind only
      | div i j =>
        change ((Int.cast scale : F) * u col) * ((Int.cast scale : F) * u j) =
          (Int.cast scale : F) * ((Int.cast scale : F) * u i)
        change u col * u j = u i at hsat
        have hm := congrArg (fun w : F => (Int.cast scale : F) * ((Int.cast scale : F) * w)) hsat
        grind only
      | pos i =>
        obtain ⟨h1, h2⟩ := hsat
        constructor
        · intro hnn
          have hu : (0 : F) ≤ u i := cancel_pos_left hSpos (by grind only)
          change (Int.cast scale : F) * u col = (Int.cast scale : F) * u i
          rw [h1 hu]
        · intro hnp
          have hu : u i ≤ (0 : F) := cancel_pos_left hSpos (by grind only)
          change (Int.cast scale : F) * u col = 0
          rw [h2 hu]; grind only
    · intro rIdx r hr
      have hsat := hM.2 rIdx r hr
      unfold RowSatisfied
      rw [dotList_scale]
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left hsat hSnn
      rwa [scale_mul_div] at h1
  exact verifySplitTree_sound hv ⟨x, hBox, hMod⟩

end PhysicalSoundness

/-! ## Section 5: Benchmark A — Direct Apples-to-Apples vs Dense Narrowing (`Band8Noncheap`)

This reproduces the exact 7-coordinate, 9-raw-inequality Band 8 `high/noncheap` refutation from
`lean/standalone/NarrowingSoundnessEndToEnd.lean`, replacing 18 dense narrowing rounds (~1,098
dense updates on `Vector 14`, 8.71 s wall-clock, 1.24 GB max RSS, `maxHeartbeats 4000000`) with a
70-step pruned sparse trace on `OctTree` starting from only the 7 primitive coordinates `0..6`.
-/

namespace Band8Noncheap

/-- The 7 physical coordinates `(d, s, q, g, x, b, w)` matching `Narrowing1033.Band8.State`. -/
structure RawState (F : Type) where
  d : F
  s : F
  q : F
  g : F
  x : F
  b : F
  w : F

def dBox : Interval := ⟨3612270, 3940000⟩
def sBox : Interval := ⟨2300000, 16666670⟩
def qBox : Interval := ⟨50000000, 94000000⟩
def gBox : Interval := ⟨161000, 18500100⟩
def xBox : Interval := ⟨80500, 9250100⟩
def bBox : Interval := ⟨161000, 16666670⟩
def wBox : Interval := ⟨4000000, 4950000⟩

/-- Sparse root box storing ONLY the 7 primitive variable intervals `0..6` (derived slots start `none`). -/
def rootBox : Box :=
  .node
    (.node
      (.node (some dBox) (some sBox) (some qBox) (some gBox)
             (some xBox) (some bBox) (some wBox) none)
      .empty .empty .empty .empty .empty .empty .empty)
    .empty .empty .empty .empty .empty .empty .empty

/-- The 14-column lifting model for Band 8 `high/noncheap` stored directly as height-3 `OctTree`s. -/
def model : Model := {
  ops :=
    .node
      (.node
        (.node (some .prim) (some .prim) (some .prim) (some .prim)
               (some .prim) (some .prim) (some .prim) (some (.mul 0 1)))
        (.node (some (.lin scale 1 [(2, -1)])) (some (.mul 3 8))
               (some (.lin 0 1 [(2, 1), (1, -3)])) (some (.mul 4 10))
               (some (.lin 50000000 1 [(0, -1), (3, -1)])) (some (.mul 2 12))
               none none)
        .empty .empty .empty .empty .empty .empty)
      .empty .empty .empty .empty .empty .empty .empty
  rows :=
    .node
      (.node
        (.node (some ⟨[(2, 1), (8, 1)], scale⟩)
               (some ⟨[(2, -1), (1, 3), (10, 1)], 0⟩)
               (some ⟨[(12, -1), (0, -1), (3, -1)], -50000000⟩)
               (some ⟨[(0, 1), (3, 1), (12, 1)], 50000000⟩)
               (some ⟨[(1, -1), (6, 2)], 0⟩)
               (some ⟨[(5, -100), (1, 7)], 0⟩)
               (some ⟨[(9, -1), (7, 2)], 0⟩)
               (some ⟨[(4, -2), (3, 1)], 0⟩))
        (.node (some ⟨[(11, -1), (7, 1)], 0⟩)
               (some ⟨[(5, -1), (3, 1), (7, -2)], 0⟩)
               (some ⟨[(1, 3), (7, -2), (13, 2)], scale⟩)
               (some ⟨[(1, -3), (7, -2), (0, 2), (3, 4), (5, 2)], 0⟩)
               (some ⟨[(1, -1), (6, 2), (5, 4), (4, 2), (7, -2)], 0⟩)
               none none none)
        .empty .empty .empty .empty .empty .empty)
      .empty .empty .empty .empty .empty .empty .empty
}

/-- 70-step pruned sparse trace + 12-row Farkas dual (notice col `13 = qm` cancels to 0 in `acc`
and is never even evaluated via `evalOp`!). -/
def cert : SplitTree :=
  .leaf (.farkas [
    .evalOp 7, .evalOp 8, .evalOp 9, .evalOp 10, .evalOp 11, .evalOp 12,
    .rowTighten 4 1, .rowTighten 5 5, .rowTighten 6 9, .rowTighten 8 11, .rowTighten 12 1,
    .evalOp 7, .backMul 9 false, .backMul 11 true,
    .rowTighten 5 5, .rowTighten 6 9, .rowTighten 7 4, .rowTighten 12 1, .rowTighten 12 5,
    .evalOp 7, .backMul 9 false,
    .rowTighten 5 5, .rowTighten 6 9, .rowTighten 7 4, .rowTighten 9 3, .rowTighten 12 1, .rowTighten 12 5,
    .evalOp 7, .backMul 9 false, .backMul 9 true,
    .rowTighten 0 2, .rowTighten 1 10, .rowTighten 5 5, .rowTighten 6 9, .rowTighten 7 4, .rowTighten 8 11, .rowTighten 9 3, .rowTighten 12 1,
    .evalOp 7, .backMul 11 false, .backMul 9 true,
    .rowTighten 0 2, .rowTighten 1 10, .rowTighten 2 12, .rowTighten 5 5, .rowTighten 8 11, .rowTighten 12 1, .rowTighten 12 5,
    .evalOp 7, .backMul 11 false,
    .rowTighten 5 5, .rowTighten 6 9, .rowTighten 8 11, .rowTighten 9 3, .rowTighten 12 1, .rowTighten 12 5, .rowTighten 12 4,
    .evalOp 7, .backMul 9 false, .backMul 9 true, .backMul 11 true,
    .rowTighten 0 2, .rowTighten 1 10, .rowTighten 3 12, .rowTighten 6 9, .rowTighten 8 11, .rowTighten 9 3,
    .backMul 9 false, .backMul 11 false, .backMul 9 true
  ] [
    (.stat 0, 85028 * scale),
    (.stat 1, 128951 * scale),
    (.stat 2, 70431 * scale),
    (.stat 6, 3018233 * scale),
    (.stat 9, 2206082 * scale),
    (.stat 10, 98678 * (scale / 2)),
    (.stat 12, 1103041 * (scale / 2)),
    (.facet 7 .uu, 422584),
    (.facet 13 .uu, 98678),
    (.facet 9 .lu, 4433076),
    (.facet 11 .lu, 1946860),
    (.facet 11 .ul, 3165575)
  ])

/-- Pure kernel reduction check (`rfl`, default heartbeats, zero `native_decide`). -/
theorem cert_ok : verifySplitTree model rootBox cert = true := by rfl

section RawRefutation

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def grid (v : F) : F := (Int.cast scale : F) * v
def A (p : RawState F) : F := 1 - p.q
def Nl (p : RawState F) : F := p.q - 3 * p.s
def mVal (p : RawState F) : F := 1 / 2 - p.d - p.g
def cVal (p : RawState F) : F := 1 / 2 - (3 / 2 - p.d) * p.s
def eVal (p : RawState F) : F := p.g - 2 * p.d * p.s
def alpha (p : RawState F) : F := p.x + (3 / 2 - p.d) * p.s - p.s

/-- Exact 7-variable root box matching `Narrowing1033.Band8.Original`. -/
structure OriginalBox (p : RawState F) : Prop where
  d : Within (grid p.d) dBox
  s : Within (grid p.s) sBox
  q : Within (grid p.q) qBox
  g : Within (grid p.g) gBox
  x : Within (grid p.x) xBox
  b : Within (grid p.b) bBox
  w : Within (grid p.w) wBox

/-- Exact 9 raw Leaf 4 bills matching `Narrowing1033.Band8.Raw`. -/
structure RawBills (p : RawState F) : Prop where
  halfS : p.w ≤ p.s / 2
  bottom : 7 * p.s ≤ 100 * p.b
  K : 2 * p.d * p.s ≤ A p * p.g
  dt : p.g ≤ 2 * p.x
  V0 : p.d * p.s ≤ Nl p * p.x
  paid : eVal p ≤ p.b
  gamma : 0 ≤ cVal p - p.q * mVal p
  capacity : p.b + eVal p ≤ mVal p - cVal p
  noncheap : alpha p + p.b ≤ p.s - p.w - p.b

def lift (p : RawState F) : Nat → F
  | 0 => grid p.d
  | 1 => grid p.s
  | 2 => grid p.q
  | 3 => grid p.g
  | 4 => grid p.x
  | 5 => grid p.b
  | 6 => grid p.w
  | 7 => grid (p.d * p.s)
  | 8 => grid (A p)
  | 9 => grid (p.g * A p)
  | 10 => grid (Nl p)
  | 11 => grid (p.x * Nl p)
  | 12 => grid (mVal p)
  | 13 => grid (p.q * mVal p)
  | _ => 0

private theorem get8_empty_tail {α : Type} {d : α} {c0 : α} {k : Nat} (hk : 0 < k) :
    OctNode.get8 d (.node c0 d d d d d d d) k = d := by
  unfold OctNode.get8
  have h0 : (k == 0) = false := beq_false_of_ne (by omega)
  by_cases h4 : k < 4
  · by_cases h2 : k < 2
    · simp [h4, h2, h0]
    · by_cases heq2 : k == 2 <;> simp [h4, h2, heq2]
  · by_cases h6 : k < 6
    · by_cases heq4 : k == 4 <;> simp [h4, h6, heq4]
    · by_cases heq6 : k == 6 <;> simp [h4, h6, heq6]

private theorem get8_empty_tail2 {α : Type} {d : α} {c0 c1 : α} {k : Nat} (hk : 2 ≤ k) :
    OctNode.get8 d (.node c0 c1 d d d d d d) k = d := by
  unfold OctNode.get8
  have h2 : ¬ (k < 2) := by omega
  by_cases h4 : k < 4
  · by_cases heq2 : k == 2 <;> simp [h4, h2, heq2]
  · by_cases h6 : k < 6
    · by_cases heq4 : k == 4 <;> simp [h4, h6, heq4]
    · by_cases heq6 : k == 6 <;> simp [h4, h6, heq6]

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem lift_inBox {p : RawState F} (h : OriginalBox p) : InBox rootBox (lift p) := by
  intro i iv hi
  by_cases hlt : i < 7
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (injection hi with hEq; subst hEq)
    · exact h.d
    · exact h.s
    · exact h.q
    · exact h.g
    · exact h.x
    · exact h.b
    · exact h.w
  · exfalso
    by_cases h512 : i < 512
    · unfold OctTree.get rootBox at hi
      simp only [h512, ↓reduceIte] at hi
      by_cases h2 : i / 64 = 0
      · simp only [h2] at hi
        by_cases h1 : (i / 8) % 8 = 0
        · simp only [h1] at hi
          have h0 : i % 8 = 7 := by omega
          simp only [h0] at hi
          contradiction
        · have hge1 : 0 < (i / 8) % 8 := by omega
          rw [show OctNode.get8 OctNode.empty
            (OctNode.node (OctNode.node (OctNode.node (some dBox) (some sBox) (some qBox) (some gBox)
              (some xBox) (some bBox) (some wBox) none)
              .empty .empty .empty .empty .empty .empty .empty)
              .empty .empty .empty .empty .empty .empty .empty) 0 =
            OctNode.node (OctNode.node (some dBox) (some sBox) (some qBox) (some gBox)
              (some xBox) (some bBox) (some wBox) none)
              .empty .empty .empty .empty .empty .empty .empty from rfl] at hi
          rw [get8_empty_tail hge1] at hi
          contradiction
      · have hge2 : 0 < i / 64 := by omega
        rw [get8_empty_tail hge2] at hi
        contradiction
    · rw [OctTree.get_of_ge rootBox (by omega)] at hi
      contradiction

private theorem lift_modelSatisfied {p : RawState F} (bills : RawBills p) :
    ModelSatisfied model (lift p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := bills
  simp only [A, Nl, mVal, cVal, eVal, alpha] at *
  constructor
  · intro col op hop
    by_cases hlt : col < 14
    · have : col = 0 ∨ col = 1 ∨ col = 2 ∨ col = 3 ∨ col = 4 ∨ col = 5 ∨ col = 6 ∨
          col = 7 ∨ col = 8 ∨ col = 9 ∨ col = 10 ∨ col = 11 ∨ col = 12 ∨ col = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (injection hop with hEq; subst hEq;
         simp only [OpSatisfied, dotList, lift, grid, A, Nl, mVal, scale,
           Ring.intCast_neg];
         try trivial;
         try grind only)
    · exfalso
      by_cases h512 : col < 512
      · unfold OctTree.get model at hop
        simp only [h512, ↓reduceIte] at hop
        by_cases h2 : col / 64 = 0
        · simp only [h2] at hop
          by_cases h1 : (col / 8) % 8 < 2
          · have h1eq : (col / 8) % 8 = 1 := by omega
            have h0 : col % 8 = 6 ∨ col % 8 = 7 := by omega
            simp only [h1eq] at hop
            rcases h0 with h0 | h0 <;> (simp only [h0] at hop; contradiction)
          · have hge : 2 ≤ (col / 8) % 8 := by omega
            change OctNode.get8 none (OctNode.get8 OctNode.empty
              (OctNode.node _ _ .empty .empty .empty .empty .empty .empty)
              ((col / 8) % 8)) (col % 8) = some op at hop
            rw [get8_empty_tail2 hge] at hop
            contradiction
        · have hge2 : 0 < col / 64 := by omega
          rw [get8_empty_tail hge2] at hop
          contradiction
      · rw [OctTree.get_of_ge model.ops (by omega)] at hop
        contradiction
  · intro rIdx r hr
    by_cases hlt : rIdx < 13
    · have : rIdx = 0 ∨ rIdx = 1 ∨ rIdx = 2 ∨ rIdx = 3 ∨ rIdx = 4 ∨ rIdx = 5 ∨ rIdx = 6 ∨
          rIdx = 7 ∨ rIdx = 8 ∨ rIdx = 9 ∨ rIdx = 10 ∨ rIdx = 11 ∨ rIdx = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;>
        (injection hr with hEq; subst hEq;
         simp only [RowSatisfied, dotList, lift, grid, A, Nl, mVal, scale,
           Ring.intCast_neg];
         grind only)
    · exfalso
      by_cases h512 : rIdx < 512
      · unfold OctTree.get model at hr
        simp only [h512, ↓reduceIte] at hr
        by_cases h2 : rIdx / 64 = 0
        · simp only [h2] at hr
          by_cases h1 : (rIdx / 8) % 8 < 2
          · have h1eq : (rIdx / 8) % 8 = 1 := by omega
            have h0 : rIdx % 8 = 5 ∨ rIdx % 8 = 6 ∨ rIdx % 8 = 7 := by omega
            simp only [h1eq] at hr
            rcases h0 with h0 | h0 | h0 <;> (simp only [h0] at hr; contradiction)
          · have hge : 2 ≤ (rIdx / 8) % 8 := by omega
            change OctNode.get8 none (OctNode.get8 OctNode.empty
              (OctNode.node _ _ .empty .empty .empty .empty .empty .empty)
              ((rIdx / 8) % 8)) (rIdx % 8) = some r at hr
            rw [get8_empty_tail2 hge] at hr
            contradiction
        · have hge2 : 0 < rIdx / 64 := by omega
          rw [get8_empty_tail hge2] at hr
          contradiction
      · rw [OctTree.get_of_ge model.rows (by omega)] at hr
        contradiction

/-- **End-to-end refutation of Band 8 `high/noncheap`** over any linearly ordered field `F`
(covering both `Rat` and `ℝ`), proved directly from the 7-coordinate box and 9 raw Leaf 4 bills
via the 70-step sparse `OctTree` reflection verifier. -/
theorem raw_unsat : ¬ ∃ p : RawState F, OriginalBox p ∧ RawBills p := by
  rintro ⟨p, hbox, hbills⟩
  exact verifySplitTree_sound cert_ok ⟨lift p, lift_inBox hbox, lift_modelSatisfied hbills⟩

end RawRefutation

end Band8Noncheap


/-!
## Section 6. Multi-Leaf Real-Data Benchmark: Band 8 `high/smallH` (`certificate generator`)

This benchmark embeds the **complete, unmodified 188-column, 196-static-row, 112-nonlinear-op**
Band 8 (`w ∈ [0.040, 0.0495]`, `w/s ≥ 1/100`) `high/smallH` factor-graph model directly from
the certificate generator at its native `scale = 10^8` grid resolution, together
with its pruned **9-node, 4-split, 5-Farkas-leaf** sparse `SplitTree` certificate (`136` total
elementary steps vs `~86,000` dense propagation operations in `certificate generator`).
All 5 Farkas leaves and all 4 splits are checked directly in Lean's kernel by `rfl`
(no `native_decide`, no custom axioms, default heartbeats).
-/

namespace Band8SmallH

/-- Pre-assembled height-3 `OctTree` of all 188 column operations (`13` prim, `101` mul,
`63` lin, `11` div) for Band 8 `high/smallH` from `certificate generator`. -/
def ops : OctTree Op :=
.node
    (.node
      (.node (some (.prim)) (some (.prim)) (some (.prim)) (some (.prim)) (some (.prim)) (some (.prim)) (some (.prim)) (some (.prim)))
      (.node (some (.prim)) (some (.prim)) (some (.prim)) (some (.mul 0 1)) (some (.lin 100000000 1 [(2, (-1))])) (some (.mul 3 12)) (some (.mul 4 12)) (some (.lin 0 1 [(2, 1), (1, (-3))])))
      (.node (some (.mul 4 15)) (some (.lin 0 1 [(4, 2), (3, (-1))])) (some (.lin 0 2 [(2, 1), (1, (-3)), (11, 2), (14, (-2))])) (some (.mul 17 18)) (some (.lin 50000000 1 [(0, (-1)), (3, (-1))])) (some (.mul 2 20)) (some (.div 5 2)) (some (.lin (-100000000) 1 [(2, 2)])))
      (.node (some (.mul 22 23)) (some (.lin 0 1 [(0, 1), (3, 1), (4, 1)])) (some (.lin (-100000000) 2 [(1, 3), (2, 2), (11, 2), (21, (-2))])) (some (.mul 25 26)) (some (.lin 0 1 [(4, 3), (0, 1)])) (some (.mul 1 28)) (some (.lin 0 1 [(1, 1), (6, (-1))])) (some (.mul 23 30)))
      (.node (some (.div 31 12)) (some (.div 5 12)) (some (.div 30 12)) (some (.lin 0 1 [(1, 3)])) (some (.div 35 2)) (some (.lin 100000000 1 [(36, (-1))])) (some (.mul 12 37)) (some (.lin 100000000 2 [(1, (-3)), (11, 2), (21, (-2))])))
      (.node (some (.mul 25 39)) (some (.lin 0 1 [(0, 1), (3, 1)])) (some (.mul 12 41)) (some (.lin 0 1 [(0, 2), (3, 3)])) (some (.mul 1 43)) (some (.lin 0 2 [(1, 3), (11, (-2)), (0, (-2)), (3, (-2)), (5, (-2))])) (some (.mul 5 45)) (some (.lin 0 1 [(3, 1), (11, (-2))])))
      (.node (some (.mul 1 47)) (some (.lin 0 2 [(1, 3), (11, 2), (0, (-2)), (3, (-4)), (5, (-2))])) (some (.mul 5 49)) (some (.lin 0 1 [(1, 1), (6, (-1)), (5, (-1))])) (some (.mul 47 51)) (some (.lin 0 2 [(4, 2), (1, (-1)), (11, (-2)), (6, 2), (5, 2)])) (some (.mul 51 53)) (some (.lin (-100000000) 1 [(7, 1), (8, 1)])))
      (.node (some (.mul 5 55)) (some (.mul 5 7)) (some (.mul 7 51)) (some (.mul 6 8)) (some (.lin (-200000000) 1 [(2, 4)])) (some (.mul 6 60)) (some (.lin 0 2 [(32, 2), (61, 2), (2, (-1)), (1, 3), (11, 2), (14, (-2))])) (some (.mul 12 62))))
    (.node
      (.node (some (.div 63 2)) (some (.lin 100000000 1 [(7, (-1))])) (some (.mul 22 65)) (some (.lin 50000000 1 [(4, (-1)), (66, (-1))])) (some (.mul 12 67)) (some (.lin 0 1 [(0, 1), (3, 2), (4, (-1))])) (some (.mul 51 69)) (some (.lin 0 2 [(1, 1), (4, (-2)), (11, 2), (6, 2)])))
      (.node (some (.mul 30 71)) (some (.mul 5 69)) (some (.lin 0 1 [(70, 1), (9, (-1))])) (some (.mul 23 74)) (some (.mul 2 10)) (some (.div 76 12)) (some (.lin 0 1 [(33, 1), (1, 2), (6, (-2)), (5, (-2))])) (some (.mul 23 78)))
      (.node (some (.lin 0 1 [(77, 1), (79, 1)])) (some (.mul 17 80)) (some (.lin 200000000 1 [(2, (-2))])) (some (.lin 0 1 [(16, 1), (11, (-1)), (19, (-1))])) (some (.mul 82 83)) (some (.mul 2 69)) (some (.lin (-100000000) 2 [(1, 3), (2, 2), (11, 2), (21, (-2)), (24, (-2))])) (some (.mul 85 86)))
      (.node (some (.lin 0 1 [(1, 2), (6, (-1)), (5, (-2))])) (some (.mul 69 88)) (some (.lin 0 1 [(89, 1), (9, (-1))])) (some (.mul 23 90)) (some (.mul 12 83)) (some (.mul 2 26)) (some (.mul 1 23)) (some (.lin 0 1 [(93, 1), (94, (-1))])))
      (.node (some (.mul 69 95)) (some (.mul 2 25)) (some (.mul 86 97)) (some (.mul 6 25)) (some (.lin 0 1 [(70, 1), (99, 1)])) (some (.mul 23 100)) (some (.lin 0 1 [(1, 2), (6, (-1))])) (some (.mul 23 102)))
      (.node (some (.lin 0 1 [(93, 1), (103, (-1))])) (some (.mul 69 104)) (some (.mul 31 71)) (some (.mul 60 69)) (some (.mul 51 107)) (some (.mul 9 23)) (some (.mul 51 60)) (some (.mul 85 110)))
      (.node (some (.lin 0 1 [(4, 2)])) (some (.lin 0 1 [(14, 1), (11, (-1))])) (some (.mul 112 113)) (some (.mul 3 18)) (some (.mul 2 3)) (some (.mul 0 2)) (some (.lin 0 2 [(1, 1), (6, (-2)), (4, (-2)), (11, 2)])) (some (.div 118 2)))
      (.node (some (.lin 50000000 1 [(4, (-1)), (6, (-4)), (119, (-1))])) (some (.mul 12 120)) (some (.lin (-300000000) 1 [(2, 6)])) (some (.mul 6 122)) (some (.mul 10 17)) (some (.lin 0 1 [(2, 2)])) (some (.lin 0 1 [(14, 1), (27, 1), (29, (-1)), (124, (-1))])) (some (.mul 125 126))))
    (.node
      (.node (some (.lin (-100000000) 2 [(1, 3), (2, 2), (11, 2), (21, (-2)), (24, (-2)), (123, (-2))])) (some (.mul 85 128)) (some (.lin 0 1 [(16, 1), (11, (-1))])) (some (.mul 12 130)) (some (.mul 2 17)) (some (.mul 10 132)) (some (.mul 17 23)) (some (.mul 5 134)))
      (.node (some (.mul 23 28)) (some (.lin 0 1 [(1, 1), (5, (-1))])) (some (.mul 136 137)) (some (.mul 82 130)) (some (.mul 2 28)) (some (.mul 86 140)) (some (.mul 17 125)) (some (.mul 10 142)))
      (.node (some (.mul 17 60)) (some (.mul 5 144)) (some (.lin 0 1 [(0, 2), (4, 6)])) (some (.mul 51 146)) (some (.lin 0 1 [(0, 1), (3, (-2)), (4, 7)])) (some (.mul 6 148)) (some (.lin 0 1 [(147, 1), (9, (-1)), (149, 1)])) (some (.mul 23 150)))
      (.node (some (.lin 0 1 [(13, 1), (11, (-2))])) (some (.mul 82 152)) (some (.mul 5 23)) (some (.div 154 12)) (some (.lin 150000000 1 [(0, (-1))])) (some (.mul 12 156)) (some (.mul 2 5)) (some (.div 158 12)))
      (.node (some (.lin 0 1 [(1, 1), (6, 1), (0, (-1)), (3, (-2)), (4, 1)])) (some (.mul 5 160)) (some (.mul 30 53)) (some (.prim)) (some (.mul 5 51)) (some (.lin 0 1 [(161, 1), (162, (-1))])) (some (.mul 154 165)) (some (.mul 12 152)))
      (.node (some (.lin 0 1 [(31, 1), (167, (-1))])) (some (.mul 163 168)) (some (.lin 0 1 [(6, 3)])) (some (.mul 51 170)) (some (.lin 0 1 [(1, 2), (6, (-2)), (5, (-1))])) (some (.mul 165 172)) (some (.lin 0 1 [(9, 1), (163, (-1)), (171, (-1))])) (some (.mul 30 174)))
      (.node (some (.prim)) (some (.mul 137 176)) (some (.mul 28 177)) (some (.mul 2 2)) (some (.lin 100000000 1 [(2, (-1)), (176, 1)])) (some (.div 179 180)) (some (.lin (-100000000) 1 [(181, 2), (2, 1)])) (some (.mul 177 182)))
      (.node (some (.lin (-100000000) 1 [(181, 1), (2, 1)])) (some (.mul 177 184)) (some (.mul 2 23)) (some (.mul 6 186)) none none none none))
    .empty
    .empty
    .empty
    .empty
    .empty

/-- Pre-assembled height-3 `OctTree` of all 196 static linear rows (`py_prop_rows`)
for Band 8 `high/smallH` from `certificate generator`. -/
def rows : OctTree Row :=
.node
    (.node
      (.node (some (⟨[(12, (-1)), (2, (-1))], (-100000000)⟩)) (some (⟨[(2, 1), (12, 1)], 100000000⟩)) (some (⟨[(15, (-1)), (2, 1), (1, (-3))], 0⟩)) (some (⟨[(2, (-1)), (1, 3), (15, 1)], 0⟩)) (some (⟨[(17, (-1)), (4, 2), (3, (-1))], 0⟩)) (some (⟨[(4, (-2)), (3, 1), (17, 1)], 0⟩)) (some (⟨[(18, (-2)), (2, 1), (1, (-3)), (11, 2), (14, (-2))], 0⟩)) (some (⟨[(2, (-1)), (1, 3), (11, (-2)), (14, 2), (18, 2)], 0⟩)))
      (.node (some (⟨[(20, (-1)), (0, (-1)), (3, (-1))], (-50000000)⟩)) (some (⟨[(0, 1), (3, 1), (20, 1)], 50000000⟩)) (some (⟨[(23, (-1)), (2, 2)], 100000000⟩)) (some (⟨[(2, (-2)), (23, 1)], (-100000000)⟩)) (some (⟨[(25, (-1)), (0, 1), (3, 1), (4, 1)], 0⟩)) (some (⟨[(0, (-1)), (3, (-1)), (4, (-1)), (25, 1)], 0⟩)) (some (⟨[(26, (-2)), (1, 3), (2, 2), (11, 2), (21, (-2))], 100000000⟩)) (some (⟨[(1, (-3)), (2, (-2)), (11, (-2)), (21, 2), (26, 2)], (-100000000)⟩)))
      (.node (some (⟨[(28, (-1)), (4, 3), (0, 1)], 0⟩)) (some (⟨[(4, (-3)), (0, (-1)), (28, 1)], 0⟩)) (some (⟨[(30, (-1)), (1, 1), (6, (-1))], 0⟩)) (some (⟨[(1, (-1)), (6, 1), (30, 1)], 0⟩)) (some (⟨[(6, (-100)), (1, 1)], 0⟩)) (some (⟨[(35, (-1)), (1, 3)], 0⟩)) (some (⟨[(1, (-3)), (35, 1)], 0⟩)) (some (⟨[(37, (-1)), (36, (-1))], (-100000000)⟩)))
      (.node (some (⟨[(36, 1), (37, 1)], 100000000⟩)) (some (⟨[(39, (-2)), (1, (-3)), (11, 2), (21, (-2))], (-100000000)⟩)) (some (⟨[(1, 3), (11, (-2)), (21, 2), (39, 2)], 100000000⟩)) (some (⟨[(41, (-1)), (0, 1), (3, 1)], 0⟩)) (some (⟨[(0, (-1)), (3, (-1)), (41, 1)], 0⟩)) (some (⟨[(43, (-1)), (0, 2), (3, 3)], 0⟩)) (some (⟨[(0, (-2)), (3, (-3)), (43, 1)], 0⟩)) (some (⟨[(45, (-2)), (1, 3), (11, (-2)), (0, (-2)), (3, (-2)), (5, (-2))], 0⟩)))
      (.node (some (⟨[(1, (-3)), (11, 2), (0, 2), (3, 2), (5, 2), (45, 2)], 0⟩)) (some (⟨[(47, (-1)), (3, 1), (11, (-2))], 0⟩)) (some (⟨[(3, (-1)), (11, 2), (47, 1)], 0⟩)) (some (⟨[(49, (-2)), (1, 3), (11, 2), (0, (-2)), (3, (-4)), (5, (-2))], 0⟩)) (some (⟨[(1, (-3)), (11, (-2)), (0, 2), (3, 4), (5, 2), (49, 2)], 0⟩)) (some (⟨[(51, (-1)), (1, 1), (6, (-1)), (5, (-1))], 0⟩)) (some (⟨[(1, (-1)), (6, 1), (5, 1), (51, 1)], 0⟩)) (some (⟨[(53, (-2)), (4, 2), (1, (-1)), (11, (-2)), (6, 2), (5, 2)], 0⟩)))
      (.node (some (⟨[(4, (-2)), (1, 1), (11, 2), (6, (-2)), (5, (-2)), (53, 2)], 0⟩)) (some (⟨[(55, (-1)), (7, 1), (8, 1)], 100000000⟩)) (some (⟨[(7, (-1)), (8, (-1)), (55, 1)], (-100000000)⟩)) (some (⟨[(60, (-1)), (2, 4)], 200000000⟩)) (some (⟨[(2, (-4)), (60, 1)], (-200000000)⟩)) (some (⟨[(62, (-2)), (32, 2), (61, 2), (2, (-1)), (1, 3), (11, 2), (14, (-2))], 0⟩)) (some (⟨[(32, (-2)), (61, (-2)), (2, 1), (1, (-3)), (11, (-2)), (14, 2), (62, 2)], 0⟩)) (some (⟨[(65, (-1)), (7, (-1))], (-100000000)⟩)))
      (.node (some (⟨[(7, 1), (65, 1)], 100000000⟩)) (some (⟨[(67, (-1)), (4, (-1)), (66, (-1))], (-50000000)⟩)) (some (⟨[(4, 1), (66, 1), (67, 1)], 50000000⟩)) (some (⟨[(69, (-1)), (0, 1), (3, 2), (4, (-1))], 0⟩)) (some (⟨[(0, (-1)), (3, (-2)), (4, 1), (69, 1)], 0⟩)) (some (⟨[(71, (-2)), (1, 1), (4, (-2)), (11, 2), (6, 2)], 0⟩)) (some (⟨[(1, (-1)), (4, 2), (11, (-2)), (6, (-2)), (71, 2)], 0⟩)) (some (⟨[(74, (-1)), (70, 1), (9, (-1))], 0⟩)))
      (.node (some (⟨[(70, (-1)), (9, 1), (74, 1)], 0⟩)) (some (⟨[(78, (-1)), (33, 1), (1, 2), (6, (-2)), (5, (-2))], 0⟩)) (some (⟨[(33, (-1)), (1, (-2)), (6, 2), (5, 2), (78, 1)], 0⟩)) (some (⟨[(80, (-1)), (77, 1), (79, 1)], 0⟩)) (some (⟨[(77, (-1)), (79, (-1)), (80, 1)], 0⟩)) (some (⟨[(82, (-1)), (2, (-2))], (-200000000)⟩)) (some (⟨[(2, 2), (82, 1)], 200000000⟩)) (some (⟨[(83, (-1)), (16, 1), (11, (-1)), (19, (-1))], 0⟩))))
    (.node
      (.node (some (⟨[(16, (-1)), (11, 1), (19, 1), (83, 1)], 0⟩)) (some (⟨[(86, (-2)), (1, 3), (2, 2), (11, 2), (21, (-2)), (24, (-2))], 100000000⟩)) (some (⟨[(1, (-3)), (2, (-2)), (11, (-2)), (21, 2), (24, 2), (86, 2)], (-100000000)⟩)) (some (⟨[(88, (-1)), (1, 2), (6, (-1)), (5, (-2))], 0⟩)) (some (⟨[(1, (-2)), (6, 1), (5, 2), (88, 1)], 0⟩)) (some (⟨[(90, (-1)), (89, 1), (9, (-1))], 0⟩)) (some (⟨[(89, (-1)), (9, 1), (90, 1)], 0⟩)) (some (⟨[(95, (-1)), (93, 1), (94, (-1))], 0⟩)))
      (.node (some (⟨[(93, (-1)), (94, 1), (95, 1)], 0⟩)) (some (⟨[(100, (-1)), (70, 1), (99, 1)], 0⟩)) (some (⟨[(70, (-1)), (99, (-1)), (100, 1)], 0⟩)) (some (⟨[(102, (-1)), (1, 2), (6, (-1))], 0⟩)) (some (⟨[(1, (-2)), (6, 1), (102, 1)], 0⟩)) (some (⟨[(104, (-1)), (93, 1), (103, (-1))], 0⟩)) (some (⟨[(93, (-1)), (103, 1), (104, 1)], 0⟩)) (some (⟨[(1, (-1)), (6, 2)], 0⟩)))
      (.node (some (⟨[(3, (-100)), (1, 7)], 0⟩)) (some (⟨[(1, (-111)), (3, 100)], 0⟩)) (some (⟨[(4, (-200)), (1, 7)], 0⟩)) (some (⟨[(1, (-111)), (4, 200)], 0⟩)) (some (⟨[(5, (-100)), (1, 7)], 0⟩)) (some (⟨[(1, (-1)), (6, 1), (5, 1)], 0⟩)) (some (⟨[(13, (-1)), (11, 2)], 0⟩)) (some (⟨[(3, (-1)), (11, 2)], 0⟩)))
      (.node (some (⟨[(4, (-2)), (3, 1)], 0⟩)) (some (⟨[(0, (-1)), (3, (-2)), (4, 1)], 0⟩)) (some (⟨[(0, (-1)), (3, (-1)), (4, (-1))], 0⟩)) (some (⟨[(2, (-1)), (1, 3)], 0⟩)) (some (⟨[(2, (-1)), (1, 3), (11, (-2)), (14, 2)], 0⟩)) (some (⟨[(16, (-1)), (11, 1), (19, 1)], 0⟩)) (some (⟨[(16, (-1)), (11, 1)], 0⟩)) (some (⟨[(3, (-3)), (4, 3), (0, (-1))], 0⟩)))
      (.node (some (⟨[(1, (-1)), (6, 2), (4, 2), (11, (-2))], 0⟩)) (some (⟨[(5, (-1)), (3, 1), (11, (-2))], 0⟩)) (some (⟨[(1, 3), (11, (-2)), (21, 2)], 100000000⟩)) (some (⟨[(38, (-2)), (1, (-3)), (11, 2), (21, (-2))], (-100000000)⟩)) (some (⟨[(1, (-3)), (2, (-2)), (11, (-2)), (21, 2), (24, 2)], (-100000000)⟩)) (some (⟨[(40, (-1)), (42, 1), (44, (-1))], 0⟩)) (some (⟨[(1, (-3)), (11, (-2)), (0, 2), (3, 4), (5, 2)], 0⟩)) (some (⟨[(46, (-1)), (48, 1)], 0⟩)))
      (.node (some (⟨[(50, (-1)), (52, 1)], 0⟩)) (some (⟨[(50, (-1)), (54, 1)], 0⟩)) (some (⟨[(56, (-1)), (3, 1), (11, (-2))], 0⟩)) (some (⟨[(57, (-2)), (4, 2), (1, (-1)), (11, (-2)), (6, 2), (5, 2)], 0⟩)) (some (⟨[(1, (-3)), (11, (-2)), (0, 2), (3, 4), (5, 2), (58, 2), (59, 2)], 0⟩)) (some (⟨[(1, 3), (11, (-2)), (21, 2), (10, 2)], 100000000⟩)) (some (⟨[(10, (-2)), (1, (-3)), (11, 2), (21, (-2)), (64, 2)], (-100000000)⟩)) (some (⟨[(10, (-2)), (1, (-1)), (11, 2), (21, (-2)), (68, (-2)), (6, (-2))], (-100000000)⟩)))
      (.node (some (⟨[(4, 1), (34, 1), (6, 4), (66, 1)], 50000000⟩)) (some (⟨[(22, 1), (34, 1), (33, 1), (1, 4), (6, (-4)), (5, (-4))], 100000000⟩)) (some (⟨[(70, (-1)), (9, 1)], 0⟩)) (some (⟨[(72, (-1)), (73, 1), (9, 1)], 0⟩)) (some (⟨[(16, (-1)), (11, 1), (19, 1), (75, 1)], 0⟩)) (some (⟨[(16, (-1)), (11, 1), (81, 1), (75, 1)], 0⟩)) (some (⟨[(84, (-1)), (87, (-1)), (91, 1)], 0⟩)) (some (⟨[(92, (-1)), (96, (-1))], 0⟩)))
      (.node (some (⟨[(92, (-1)), (98, (-1)), (101, 1)], 0⟩)) (some (⟨[(84, (-1)), (105, (-1)), (106, (-1))], 0⟩)) (some (⟨[(84, (-1)), (108, 1), (87, (-1)), (109, (-1))], 0⟩)) (some (⟨[(84, (-1)), (108, 1), (111, (-1)), (109, (-1))], 0⟩)) (some (⟨[(112, (-1)), (4, 2)], 0⟩)) (some (⟨[(4, (-2)), (112, 1)], 0⟩)) (some (⟨[(113, (-1)), (14, 1), (11, (-1))], 0⟩)) (some (⟨[(14, (-1)), (11, 1), (113, 1)], 0⟩))))
    (.node
      (.node (some (⟨[(16, (-1)), (19, 1), (114, 1), (115, 1)], 0⟩)) (some (⟨[(114, (-1)), (115, (-1)), (16, 1), (19, (-1))], 0⟩)) (some (⟨[(2, (-1)), (21, 2), (116, 2), (117, 2)], 0⟩)) (some (⟨[(116, (-2)), (117, (-2)), (2, 1), (21, (-2))], 0⟩)) (some (⟨[(118, (-2)), (1, 1), (6, (-2)), (4, (-2)), (11, 2)], 0⟩)) (some (⟨[(1, (-1)), (6, 2), (4, 2), (11, (-2)), (118, 2)], 0⟩)) (some (⟨[(120, (-1)), (4, (-1)), (6, (-4)), (119, (-1))], (-50000000)⟩)) (some (⟨[(4, 1), (6, 4), (119, 1), (120, 1)], 50000000⟩)))
      (.node (some (⟨[(122, (-1)), (2, 6)], 300000000⟩)) (some (⟨[(2, (-6)), (122, 1)], (-300000000)⟩)) (some (⟨[(125, (-1)), (2, 2)], 0⟩)) (some (⟨[(2, (-2)), (125, 1)], 0⟩)) (some (⟨[(126, (-1)), (14, 1), (27, 1), (29, (-1)), (124, (-1))], 0⟩)) (some (⟨[(14, (-1)), (27, (-1)), (29, 1), (124, 1), (126, 1)], 0⟩)) (some (⟨[(128, (-2)), (1, 3), (2, 2), (11, 2), (21, (-2)), (24, (-2)), (123, (-2))], 100000000⟩)) (some (⟨[(1, (-3)), (2, (-2)), (11, (-2)), (21, 2), (24, 2), (123, 2), (128, 2)], (-100000000)⟩)))
      (.node (some (⟨[(130, (-1)), (16, 1), (11, (-1))], 0⟩)) (some (⟨[(16, (-1)), (11, 1), (130, 1)], 0⟩)) (some (⟨[(137, (-1)), (1, 1), (5, (-1))], 0⟩)) (some (⟨[(1, (-1)), (5, 1), (137, 1)], 0⟩)) (some (⟨[(146, (-1)), (0, 2), (4, 6)], 0⟩)) (some (⟨[(0, (-2)), (4, (-6)), (146, 1)], 0⟩)) (some (⟨[(148, (-1)), (0, 1), (3, (-2)), (4, 7)], 0⟩)) (some (⟨[(0, (-1)), (3, 2), (4, (-7)), (148, 1)], 0⟩)))
      (.node (some (⟨[(150, (-1)), (147, 1), (9, (-1)), (149, 1)], 0⟩)) (some (⟨[(147, (-1)), (9, 1), (149, (-1)), (150, 1)], 0⟩)) (some (⟨[(10, (-2)), (1, (-1)), (11, 2), (21, (-2)), (6, (-2)), (121, (-2))], (-100000000)⟩)) (some (⟨[(110, (-2)), (123, (-2)), (1, 3), (2, 2), (11, 2), (21, (-2)), (24, (-2))], 100000000⟩)) (some (⟨[(127, (-1)), (129, 1), (109, (-1))], 0⟩)) (some (⟨[(131, (-1)), (98, (-1)), (133, 1), (135, 1), (138, 1)], 0⟩)) (some (⟨[(139, (-1)), (141, (-1)), (143, 1), (145, 1), (151, 1)], 0⟩)) (some (⟨[(152, (-1)), (13, 1), (11, (-2))], 0⟩)))
      (.node (some (⟨[(13, (-1)), (11, 2), (152, 1)], 0⟩)) (some (⟨[(4, (-2)), (1, 1), (11, 2), (5, (-4)), (6, (-2))], 0⟩)) (some (⟨[(153, (-1)), (31, 1)], 0⟩)) (some (⟨[(156, (-1)), (0, (-1))], (-150000000)⟩)) (some (⟨[(0, 1), (156, 1)], 150000000⟩)) (some (⟨[(2, (-6)), (1, 9), (11, 6), (157, (-2)), (32, 4), (155, 2)], (-300000000)⟩)) (some (⟨[(0, (-1)), (34, 2), (33, 1)], 150000000⟩)) (some (⟨[(1, 5), (11, 6), (34, 4), (6, 4), (159, 2)], 300000000⟩)))
      (.node (some (⟨[(1, (-5)), (11, (-6)), (0, (-2)), (6, (-4)), (5, 2)], 0⟩)) (some (⟨[(160, (-1)), (1, 1), (6, 1), (0, (-1)), (3, (-2)), (4, 1)], 0⟩)) (some (⟨[(1, (-1)), (6, (-1)), (0, 1), (3, 2), (4, (-1)), (160, 1)], 0⟩)) (some (⟨[(161, (-1)), (162, 1)], 0⟩)) (some (⟨[(165, (-1)), (161, 1), (162, (-1))], 0⟩)) (some (⟨[(161, (-1)), (162, 1), (165, 1)], 0⟩)) (some (⟨[(168, (-1)), (31, 1), (167, (-1))], 0⟩)) (some (⟨[(31, (-1)), (167, 1), (168, 1)], 0⟩)))
      (.node (some (⟨[(170, (-1)), (6, 3)], 0⟩)) (some (⟨[(6, (-3)), (170, 1)], 0⟩)) (some (⟨[(172, (-1)), (1, 2), (6, (-2)), (5, (-1))], 0⟩)) (some (⟨[(1, (-2)), (6, 2), (5, 1), (172, 1)], 0⟩)) (some (⟨[(174, (-1)), (9, 1), (163, (-1)), (171, (-1))], 0⟩)) (some (⟨[(9, (-1)), (163, 1), (171, 1), (174, 1)], 0⟩)) (some (⟨[(164, (-1)), (163, 1)], 0⟩)) (some (⟨[(166, (-1)), (169, 1)], 0⟩)))
      (.node (some (⟨[(161, (-2)), (162, 2), (163, (-1)), (171, (-1)), (9, 1)], 0⟩)) (some (⟨[(173, (-1)), (175, 1)], 0⟩)) (some (⟨[(2, (-2)), (176, 1)], (-100000000)⟩)) (some (⟨[(16, (-1)), (11, 1), (178, 1)], 0⟩)) (some (⟨[(180, (-1)), (2, (-1)), (176, 1)], (-100000000)⟩)) (some (⟨[(2, 1), (176, (-1)), (180, 1)], 100000000⟩)) (some (⟨[(182, (-1)), (181, 2), (2, 1)], 100000000⟩)) (some (⟨[(181, (-2)), (2, (-1)), (182, 1)], (-100000000)⟩))))
    (.node
      (.node (some (⟨[(94, (-1)), (183, (-1)), (93, 1)], 0⟩)) (some (⟨[(184, (-1)), (181, 1), (2, 1)], 100000000⟩)) (some (⟨[(181, (-1)), (2, (-1)), (184, 1)], (-100000000)⟩)) (some (⟨[(94, (-1)), (185, (-1)), (187, (-1)), (93, 1)], 0⟩)) none none none none)
      .empty
      .empty
      .empty
      .empty
      .empty
      .empty
      .empty)
    .empty
    .empty
    .empty
    .empty

/-- Full 188-column, 196-row Band 8 `high/smallH` model. -/
def model : Model := { ops := ops, rows := rows }

/-- Pre-assembled height-3 `OctTree` of the 13 primitive root intervals for Band 8 `high/smallH`. -/
def rootBox : Box :=
.node
    (.node
      (.node (some (⟨3612270, 3940000⟩)) (some (⟨2300000, 16666670⟩)) (some (⟨50000000, 94000000⟩)) (some (⟨161000, 18500100⟩)) (some (⟨80500, 9250100⟩)) (some (⟨161000, 16666670⟩)) (some (⟨4000000, 4950000⟩)) (some (⟨0, 100000000⟩)))
      (.node (some (⟨0, 100000000⟩)) (some (⟨0, 5000000⟩)) (some (⟨0, 50000000⟩)) none none none none none)
      .empty
      .empty
      .empty
      .empty
      .empty
      .empty)
    .empty
    (.node
      .empty
      .empty
      .empty
      .empty
      (.node none none none (some (⟨0, 3000000⟩)) none none none none)
      .empty
      (.node (some (⟨0, 88000000⟩)) none none none none none none none)
      .empty)
    .empty
    .empty
    .empty
    .empty
    .empty

/-- Pruned 9-node, 4-split, 5-Farkas-leaf sparse `SplitTree` certificate
(`65 evalOp`, `43 rowTighten`, `18 backMul`, `10 dualTighten`, `160` active leaf dual rows). -/
def cert : SplitTree :=
  .split [
      .evalOp 11,
      .evalOp 12,
      .evalOp 13,
      .evalOp 14,
      .evalOp 15,
      .evalOp 16,
      .evalOp 18,
      .evalOp 20,
      .evalOp 21,
      .evalOp 23,
      .evalOp 30,
      .evalOp 51,
      .evalOp 55,
      .evalOp 56,
      .evalOp 57,
      .evalOp 59,
      .evalOp 60,
      .evalOp 82,
      .evalOp 122,
      .evalOp 152,
      .evalOp 153,
      .evalOp 164,
      .evalOp 170,
      .rowTighten 79 1,
      .rowTighten 84 5,
      .rowTighten 85 5,
      .rowTighten 96 4,
      .rowTighten 182 164,
      .evalOp 11,
      .evalOp 22,
      .backMul 164 true,
      .rowTighten 18 30,
      .rowTighten 38 51,
      .rowTighten 86 13,
      .rowTighten 88 3,
      .rowTighten 94 16,
      .backMul 13 false,
      .backMul 16 true,
      .evalOp 31,
      .evalOp 58,
      .rowTighten 8 20,
      .rowTighten 9 20,
      .rowTighten 106 56,
      .rowTighten 162 153,
      .backMul 56 true,
      .backMul 153 true,
      .dualTighten 1 true 1677721600000000 [
          (.stat 1, 12723900000000), (.stat 3, 291583100000000), (.stat 10, 139429600000000), (.stat 18, 899855100000000),
          (.stat 37, 91351100000000), (.stat 42, 9164500000000), (.stat 94, 5843345700000000), (.stat 106, 180095300000000),
          (.stat 107, 169199900000000), (.stat 108, 92571100000000), (.stat 160, 1100759400000000), (.stat 162, 1100759400000000),
          (.stat 176, 155888100000000), (.facet 11 .ll, 71611318), (.facet 31 .uu, 11007594), (.facet 58 .uu, 913511),
          (.facet 59 .uu, 1851422), (.facet 13 .lu, 11007594), (.facet 56 .lu, 1127275), (.facet 57 .lu, 3383998),
          (.facet 16 .ul, 58433457), (.facet 56 .ul, 673679), (.facet 153 .ul, 11007594)
        ],
      .dualTighten 1 false 1677721600000000 [
          (.stat 1, 26733700000000), (.stat 8, 216646300000000), (.stat 10, 72467900000000), (.stat 37, 112480100000000),
          (.stat 88, 1215856300000000), (.stat 100, 156500600000000), (.stat 107, 1215856300000000), (.stat 108, 56240050000000),
          (.stat 131, 37299500000000), (.stat 160, 2312757700000000), (.stat 162, 2312757700000000), (.stat 177, 773077500000000),
          (.facet 11 .ll, 17683215), (.facet 24 .ll, 3130012), (.facet 31 .ll, 23127577), (.facet 21 .uu, 2384022),
          (.facet 58 .uu, 1124801), (.facet 13 .lu, 23127577), (.facet 57 .lu, 24317126), (.facet 116 .ul, 745990),
          (.facet 117 .ul, 745990), (.facet 153 .ul, 23127577)
        ],
      .dualTighten 2 true 1677721600000000 [
          (.stat 1, 156278500000000), (.stat 10, 760721600000000), (.stat 18, 2961377800000000), (.stat 37, 723881600000000),
          (.stat 42, 67000500000000), (.stat 88, 1842629700000000), (.stat 106, 1567238400000000), (.stat 107, 1842629700000000),
          (.stat 108, 837506250000000), (.stat 160, 13519786400000000), (.stat 162, 13519786400000000), (.facet 11 .ll, 185448240),
          (.facet 31 .ll, 98972425), (.facet 59 .ll, 16750125), (.facet 31 .uu, 36225439), (.facet 58 .uu, 7238816),
          (.facet 13 .lu, 135197864), (.facet 56 .lu, 10863137), (.facet 57 .lu, 36852594), (.facet 56 .ul, 4809247),
          (.facet 153 .ul, 135197864)
        ],
      .dualTighten 2 false 1677721600000000 [
          (.stat 3, 791382300000000), (.stat 8, 20196100000000), (.stat 10, 8757400000000), (.stat 37, 124290300000000),
          (.stat 42, 9904100000000), (.stat 94, 15859358400000000), (.stat 100, 710559400000000), (.stat 106, 215353500000000),
          (.stat 107, 459223600000000), (.stat 108, 123801450000000), (.stat 131, 690363300000000), (.stat 177, 264718900000000),
          (.facet 11 .ll, 128414824), (.facet 21 .ll, 403923), (.facet 24 .ll, 14211188), (.facet 59 .ll, 2476029),
          (.facet 58 .uu, 1242903), (.facet 56 .lu, 1435077), (.facet 57 .lu, 9184472), (.facet 116 .lu, 13807266),
          (.facet 117 .lu, 13807266), (.facet 16 .ul, 158593584), (.facet 56 .ul, 718458)
        ],
      .dualTighten 3 true 1677721600000000 [
          (.stat 1, 5112200000000), (.stat 3, 117150600000000), (.stat 10, 56019200000000), (.stat 18, 361538800000000),
          (.stat 37, 250119600000000), (.stat 42, 29519800000000), (.stat 94, 2347707400000000), (.stat 106, 648818000000000),
          (.stat 107, 67980200000000), (.stat 108, 312508050000000), (.stat 160, 442257100000000), (.stat 162, 442257100000000),
          (.facet 11 .ll, 11736091), (.facet 59 .ll, 1493181), (.facet 31 .uu, 4422571), (.facet 58 .uu, 2501196),
          (.facet 59 .uu, 4756980), (.facet 13 .lu, 4422571), (.facet 56 .lu, 4349988), (.facet 57 .lu, 1359604),
          (.facet 16 .ul, 23477074), (.facet 56 .ul, 2138193), (.facet 153 .ul, 4422571)
        ],
      .dualTighten 3 false 1677721600000000 [
          (.stat 1, 35725800000000), (.stat 3, 59142500000000), (.stat 10, 95897000000000), (.stat 94, 1185220400000000),
          (.stat 100, 132388100000000), (.stat 107, 34319250000000), (.stat 131, 132388100000000), (.stat 160, 3090667000000000),
          (.stat 162, 3090667000000000), (.stat 177, 22879500000000), (.facet 11 .ll, 70331397), (.facet 24 .ll, 2647762),
          (.facet 31 .ll, 30906670), (.facet 13 .lu, 30906670), (.facet 57 .lu, 686385), (.facet 116 .lu, 2647762),
          (.facet 117 .lu, 2647762), (.facet 16 .ul, 11852204), (.facet 153 .ul, 30906670)
        ],
      .dualTighten 4 true 1677721600000000 [
          (.stat 1, 6524200000000), (.stat 3, 149509500000000), (.stat 10, 71492600000000), (.stat 18, 461401600000000),
          (.stat 37, 117606700000000), (.stat 42, 4704300000000), (.stat 94, 2996181100000000), (.stat 106, 46994300000000),
          (.stat 107, 925618200000000), (.stat 108, 58803350000000), (.stat 160, 564415500000000), (.stat 162, 564415500000000),
          (.stat 177, 424076100000000), (.facet 11 .ll, 20621803), (.facet 59 .ll, 1176067), (.facet 31 .uu, 5644155),
          (.facet 58 .uu, 1176067), (.facet 13 .lu, 5644155), (.facet 56 .lu, 103112), (.facet 57 .lu, 18512364),
          (.facet 16 .ul, 29961811), (.facet 56 .ul, 366831), (.facet 153 .ul, 5644155)
        ],
      .dualTighten 4 false 1677721600000000 [
          (.stat 1, 17491300000000), (.stat 3, 26044300000000), (.stat 10, 46980000000000), (.stat 88, 823747800000000),
          (.stat 94, 521929400000000), (.stat 100, 67152000000000), (.stat 131, 67152000000000), (.stat 160, 1513191600000000),
          (.stat 162, 1513191600000000), (.facet 11 .ll, 34140085), (.facet 24 .ll, 1343040), (.facet 31 .ll, 15131916),
          (.facet 13 .lu, 15131916), (.facet 116 .lu, 1343040), (.facet 117 .lu, 1343040), (.facet 16 .ul, 5219294),
          (.facet 153 .ul, 15131916)
        ],
      .dualTighten 5 true 1677721600000000 [
          (.stat 1, 7501600000000), (.stat 3, 33343500000000), (.stat 9, 324483700000000), (.stat 11, 82202600000000),
          (.stat 18, 530521600000000), (.stat 38, 1061043200000000), (.stat 85, 616678400000000), (.stat 94, 668205700000000),
          (.stat 107, 19348550000000), (.stat 137, 27530100000000), (.stat 155, 324483750000000), (.stat 160, 648967500000000),
          (.stat 162, 648967500000000), (.facet 11 .ll, 25764109), (.facet 31 .uu, 6489675), (.facet 58 .uu, 17900),
          (.facet 13 .lu, 6489675), (.facet 21 .lu, 6489675), (.facet 57 .lu, 386971), (.facet 110 .lu, 6489675),
          (.facet 123 .lu, 4835547), (.facet 16 .ul, 6682057), (.facet 24 .ul, 6489675), (.facet 58 .ul, 17900),
          (.facet 123 .ul, 1654128), (.facet 153 .ul, 6489675)
        ],
      .dualTighten 5 false 1677721600000000 [
          (.stat 1, 39757200000000), (.stat 3, 95567200000000), (.stat 10, 106424500000000), (.stat 37, 82734100000000),
          (.stat 42, 9395200000000), (.stat 94, 1915172800000000), (.stat 100, 123473350000000), (.stat 106, 1677721600000000),
          (.stat 107, 55455750000000), (.stat 108, 41367050000000), (.stat 131, 123473350000000), (.stat 160, 3439432900000000),
          (.stat 162, 3439432900000000), (.stat 177, 9392500000000), (.facet 11 .ll, 49980031), (.facet 24 .ll, 2469467),
          (.facet 31 .ll, 34394329), (.facet 59 .ll, 827341), (.facet 58 .uu, 827341), (.facet 13 .lu, 34394329),
          (.facet 56 .lu, 16777216), (.facet 57 .lu, 1109115), (.facet 116 .lu, 2469467), (.facet 117 .lu, 2469467),
          (.facet 16 .ul, 19151728), (.facet 153 .ul, 34394329)
        ]
    ] 5 6183307
    (.split [
        .evalOp 11,
        .evalOp 12,
        .evalOp 14,
        .evalOp 15,
        .evalOp 20,
        .evalOp 22,
        .evalOp 23,
        .evalOp 30,
        .evalOp 51,
        .evalOp 82,
        .evalOp 112,
        .evalOp 113,
        .rowTighten 94 16,
        .rowTighten 106 56,
        .backMul 16 true,
        .backMul 56 true,
        .rowTighten 42 7
      ] 3 4224294
      (.split [
          .evalOp 13,
          .evalOp 152,
          .evalOp 153,
          .rowTighten 162 31,
          .backMul 31 false,
          .rowTighten 10 2,
          .rowTighten 3 15,
          .rowTighten 7 18
        ] 5 3760784
        (.leaf (.farkas [
            .backMul 56 true
          ] [
            (.stat 1, 833700000000), (.stat 7, 3019450000000), (.stat 8, 1730600000000), (.stat 10, 2038100000000),
            (.stat 18, 837000000000), (.stat 37, 14312000000000), (.stat 42, 1172500000000), (.stat 62, 44800000000),
            (.stat 93, 266543300000000), (.stat 100, 1692800000000), (.stat 106, 31178100000000), (.stat 107, 4555300000000),
            (.stat 108, 7862750000000), (.stat 125, 4506300000000), (.stat 127, 6239300000000), (.stat 129, 266543300000000),
            (.stat 160, 36694200000000), (.stat 162, 37531200000000), (.facet 11 .ll, 2495544), (.facet 21 .ll, 33856),
            (.facet 24 .ll, 33856), (.facet 31 .ll, 375312), (.facet 58 .ll, 19228), (.facet 58 .uu, 138027),
            (.facet 59 .uu, 157255), (.facet 13 .lu, 366942), (.facet 14 .lu, 2004), (.facet 114 .lu, 2665433),
            (.facet 115 .lu, 2665433), (.facet 22 .ul, 1477), (.facet 56 .ul, 311781), (.facet 57 .ul, 91106),
            (.facet 153 .ul, 375312)
          ]))
        (.leaf (.farkas [
            .evalOp 51
          ] [
            (.stat 1, 581700000000), (.stat 3, 474600000000), (.stat 7, 2912700000000), (.stat 10, 1371500000000),
            (.stat 18, 584000000000), (.stat 37, 20055000000000), (.stat 42, 802200000000), (.stat 62, 31300000000),
            (.stat 93, 254627600000000), (.stat 94, 40546000000000), (.stat 106, 12973600000000), (.stat 107, 10793950000000),
            (.stat 108, 10027500000000), (.stat 125, 4304900000000), (.stat 127, 5960400000000), (.stat 129, 254627600000000),
            (.stat 160, 25605000000000), (.stat 162, 26189000000000), (.facet 11 .ll, 2789283), (.facet 31 .ll, 261890),
            (.facet 59 .ll, 200550), (.facet 58 .uu, 200550), (.facet 13 .lu, 256050), (.facet 14 .lu, 1350),
            (.facet 16 .lu, 405460), (.facet 57 .lu, 190964), (.facet 114 .lu, 2546276), (.facet 115 .lu, 2517446),
            (.facet 56 .ul, 129736), (.facet 57 .ul, 24915), (.facet 115 .ul, 28830), (.facet 153 .ul, 261890)
          ])))
      (.leaf (.farkas [
          .rowTighten 97 5,
          .rowTighten 106 56,
          .backMul 56 true,
          .rowTighten 38 51,
          .rowTighten 42 7
        ] [
          (.stat 1, 2888900000000), (.stat 3, 19731500000000), (.stat 10, 8338600000000), (.stat 18, 25409500000000),
          (.stat 37, 91087600000000), (.stat 42, 4581600000000), (.stat 44, 100000000000), (.stat 62, 95800000000),
          (.stat 94, 157898900000000), (.stat 106, 74096700000000), (.stat 107, 22014600000000), (.stat 108, 51771550000000),
          (.stat 137, 43700000000), (.stat 155, 545900000000), (.stat 160, 68387500000000), (.stat 162, 69947400000000),
          (.facet 58 .ll, 237621), (.facet 59 .ll, 572377), (.facet 22 .uu, 357), (.facet 31 .uu, 699474),
          (.facet 58 .uu, 797811), (.facet 59 .uu, 463054), (.facet 13 .lu, 683875), (.facet 21 .lu, 10918),
          (.facet 123 .lu, 10918), (.facet 16 .ul, 4685525), (.facet 24 .ul, 10918), (.facet 56 .ul, 740967),
          (.facet 57 .ul, 440292), (.facet 110 .ul, 10918), (.facet 153 .ul, 699474)
        ])))
    (.split [
        .evalOp 11,
        .evalOp 12,
        .evalOp 13,
        .evalOp 14,
        .evalOp 18,
        .evalOp 22,
        .evalOp 23,
        .evalOp 30,
        .evalOp 31,
        .evalOp 51,
        .evalOp 82,
        .evalOp 112,
        .evalOp 113,
        .evalOp 152,
        .evalOp 153,
        .rowTighten 94 16,
        .rowTighten 106 56,
        .rowTighten 107 57,
        .rowTighten 162 153,
        .rowTighten 162 31,
        .backMul 16 true,
        .backMul 56 true,
        .backMul 57 true,
        .backMul 153 true,
        .rowTighten 42 8,
        .evalOp 59
      ] 3 4224294
      (.leaf (.farkas [
          .evalOp 13,
          .evalOp 152,
          .evalOp 153,
          .rowTighten 162 31,
          .backMul 31 false,
          .rowTighten 10 2,
          .evalOp 22,
          .rowTighten 0 12
        ] [
          (.stat 1, 2555400000000), (.stat 7, 4765700000000), (.stat 10, 4477400000000), (.stat 18, 1406700000000),
          (.stat 37, 11828600000000), (.stat 42, 537900000000), (.stat 62, 75300000000), (.stat 93, 225631800000000),
          (.stat 96, 1696500000000), (.stat 100, 5924700000000), (.stat 106, 4877300000000), (.stat 107, 1319350000000),
          (.stat 108, 5922850000000), (.stat 125, 3814600000000), (.stat 127, 5281700000000), (.stat 129, 225631800000000),
          (.stat 131, 5924700000000), (.stat 160, 61671300000000), (.stat 162, 63078000000000), (.facet 11 .ll, 3052435),
          (.facet 14 .ll, 42497), (.facet 24 .ll, 118494), (.facet 31 .ll, 630780), (.facet 59 .ll, 51030),
          (.facet 58 .uu, 118286), (.facet 59 .uu, 67426), (.facet 22 .lu, 4234), (.facet 57 .lu, 26387),
          (.facet 114 .lu, 2256318), (.facet 116 .lu, 118494), (.facet 117 .lu, 118494), (.facet 13 .ul, 616713),
          (.facet 56 .ul, 48773), (.facet 115 .ul, 2256318), (.facet 153 .ul, 630780)
        ]))
      (.leaf (.farkas [
          .evalOp 20,
          .rowTighten 88 4,
          .rowTighten 106 56,
          .rowTighten 107 57,
          .rowTighten 108 1,
          .evalOp 11,
          .backMul 56 true,
          .backMul 57 true,
          .rowTighten 18 30,
          .rowTighten 42 8,
          .rowTighten 94 16,
          .backMul 31 false,
          .rowTighten 10 2,
          .rowTighten 44 60
        ] [
          (.stat 1, 2557600000000), (.stat 3, 13097900000000), (.stat 10, 434300000000), (.stat 18, 17126900000000),
          (.stat 37, 127873100000000), (.stat 42, 6867400000000), (.stat 62, 160100000000), (.stat 94, 145557200000000),
          (.stat 106, 62270100000000), (.stat 107, 14431900000000), (.stat 108, 72992900000000), (.stat 137, 1620900000000),
          (.stat 155, 16372300000000), (.stat 160, 60544000000000), (.stat 162, 61925000000000), (.facet 22 .ll, 14286),
          (.facet 59 .ll, 377817), (.facet 31 .uu, 619250), (.facet 58 .uu, 1459858), (.facet 59 .uu, 1082041),
          (.facet 13 .lu, 605440), (.facet 21 .lu, 327446), (.facet 57 .lu, 288638), (.facet 110 .lu, 327446),
          (.facet 16 .ul, 2701867), (.facet 24 .ul, 327446), (.facet 56 .ul, 622701), (.facet 123 .ul, 327446),
          (.facet 153 .ul, 619250)
        ])))

set_option maxRecDepth 2048 in
/-- **Kernel reflection check for the 9-node / 4-split / 5-leaf Band 8 `high/smallH` tree**
(pure kernel `rfl`, zero `native_decide`, zero `sorry`, default `maxHeartbeats`). -/
theorem cert_ok : verifySplitTree model rootBox cert = true := by rfl

/-- **Scaled-grid unsatisfiability of Band 8 `high/smallH`** over any linearly ordered
commutative ring `R` (covering both `Rat` and `ℝ`). -/
theorem scaled_unsat {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] :
    ¬ ∃ x : Nat → R, InBox rootBox x ∧ ModelSatisfied model x :=
  verifySplitTree_sound cert_ok

/-- **Unscaled physical-coordinate unsatisfiability of Band 8 `high/smallH`** over any
linearly ordered field `F` (covering both `Rat` and `ℝ`). -/
theorem physical_unsat {F : Type} [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] :
    ¬ ∃ u : Nat → F, PhysicalInBox rootBox u ∧ PhysicalModelSatisfied model u :=
  verifySplitTree_physical_sound cert_ok

end Band8SmallH

end Leaf4OctTreeKernel

/-!
## Section 7. Axiom Audit (`#print axioms` on every public theorem)
-/
