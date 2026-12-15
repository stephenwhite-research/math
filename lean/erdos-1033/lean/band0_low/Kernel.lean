import Std

set_option Elab.async false

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
set_option autoImplicit false

namespace Erdos1033.Band0Low.Kernel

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
  | backDiv (opCol : Nat) (swap : Bool)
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
  | .backDiv opCol swap =>
    match OctTree.get m.ops opCol, OctTree.get B opCol with
    | some (.div i j), some ivQ =>
      if swap then
        match OctTree.get B j with
        | none => none
        | some ivJ => meetBox B i (Interval.fixedMul ivQ ivJ)
      else
        match OctTree.get B i with
        | none => none
        | some ivI =>
          let num := Interval.scaleBy scale ivI
          if 0 < ivQ.lo then
            meetBox B j (Interval.posDiv num ivQ)
          else if ivQ.hi < 0 then
            meetBox B j (Interval.posDiv (Interval.neg num) (Interval.neg ivQ))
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
  | backDiv opCol swap =>
    simp only [applyStep] at hs
    cases hop : OctTree.get m.ops opCol with
    | none => simp only [hop] at hs; contradiction
    | some op =>
      simp only [hop] at hs
      cases op with
      | div i j =>
        cases hQ : OctTree.get B opCol with
        | none => simp only [hQ] at hs; contradiction
        | some ivQ =>
          simp only [hQ] at hs
          have hdiv : x opCol * x j = (Int.cast scale : R) * x i := hM.1 opCol (.div i j) hop
          cases swap with
          | true =>
            simp only [↓reduceIte] at hs
            cases hJ : OctTree.get B j with
            | none => simp only [hJ] at hs; contradiction
            | some ivJ =>
              simp only [hJ] at hs
              have hmul : (Int.cast scale : R) * x i = x opCol * x j := by grind only
              exact meetBox_sound hB
                (fixedMul_sound (hB opCol ivQ hQ) (hB j ivJ hJ) hmul) hs
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            cases hI : OctTree.get B i with
            | none => simp only [hI] at hs; contradiction
            | some ivI =>
              simp only [hI] at hs
              have hprod : x j * x opCol = (Int.cast scale : R) * x i := by grind only
              have hnum : Within (x j * x opCol) (Interval.scaleBy scale ivI) := by
                rw [hprod]
                exact scaleBy_sound scale (hB i ivI hI)
              have hqIv := hB opCol ivQ hQ
              split at hs
              · rename_i hpos
                exact meetBox_sound hB (posDiv_sound hpos hqIv hnum) hs
              · split at hs
                · rename_i _ hneg
                  have hnegNum : Within (x j * (-x opCol))
                      (Interval.neg (Interval.scaleBy scale ivI)) := by
                    have heq : x j * (-x opCol) = -(x j * x opCol) := by grind only
                    rw [heq]; exact neg_sound hnum
                  exact meetBox_sound hB
                    (posDiv_sound (show 0 < (Interval.neg ivQ).lo by change 0 < -ivQ.hi; omega)
                      (neg_sound hqIv) hnegNum) hs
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

theorem applySteps_sound {m : Model} {x : Nat → R} {B B' : Box} {sts : List Step}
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


/-! ## Section 5: Modular Subtree Stitching, Counts, and Un-Narrowed Primitive Root Lifting -/

/-- Exact `(nodes, leaves)` count of a `SplitTree`. -/
def SplitTree.count : SplitTree → Nat × Nat
  | .leaf _ => (1, 1)
  | .split _ _ _ l r =>
    let (nl, ll) := l.count
    let (nr, lr) := r.count
    (1 + nl + nr, ll + lr)

/-- Pointwise 8-way boolean check on two `OctNode`s; `.empty` on the right succeeds in O(1). -/
def OctNode.zipAll8 {α β : Type} (dA : α) (f : α → β → Bool) :
    OctNode α → OctNode β → Bool
  | _, .empty => true
  | .empty, .node b0 b1 b2 b3 b4 b5 b6 b7 =>
    f dA b0 && f dA b1 && f dA b2 && f dA b3 &&
    f dA b4 && f dA b5 && f dA b6 && f dA b7
  | .node a0 a1 a2 a3 a4 a5 a6 a7, .node b0 b1 b2 b3 b4 b5 b6 b7 =>
    f a0 b0 && f a1 b1 && f a2 b2 && f a3 b3 &&
    f a4 b4 && f a5 b5 && f a6 b6 && f a7 b7

theorem OctNode.zipAll8_sound {α β : Type} {dA : α} {dB : β} {f : α → β → Bool}
    (hdef : ∀ a, f a dB = true)
    {tA : OctNode α} {tB : OctNode β}
    (hall : OctNode.zipAll8 dA f tA tB = true) (k : Nat) :
    f (OctNode.get8 dA tA k) (OctNode.get8 dB tB k) = true := by
  cases tB with
  | empty =>
    simp only [OctNode.get8]; exact hdef _
  | node b0 b1 b2 b3 b4 b5 b6 b7 =>
    cases tA with
    | empty =>
      simp only [OctNode.zipAll8, Bool.and_eq_true] at hall
      obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hall
      simp only [OctNode.get8]
      split
      · split
        · split <;> assumption
        · split <;> assumption
      · split
        · split <;> assumption
        · split <;> assumption
    | node a0 a1 a2 a3 a4 a5 a6 a7 =>
      simp only [OctNode.zipAll8, Bool.and_eq_true] at hall
      obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hall
      simp only [OctNode.get8]
      split
      · split
        · split <;> assumption
        · split <;> assumption
      · split
        · split <;> assumption
        · split <;> assumption

/-- Check `tight ⊆ coarse` for two integer intervals. -/
def ivSubsumes (tight coarse : Interval) : Bool :=
  decide (coarse.lo ≤ tight.lo ∧ tight.hi ≤ coarse.hi)

/-- Check `tight ⊆ coarse` for optional interval slots (`none` on right is unconstrained). -/
def slotSubsumes : Option Interval → Option Interval → Bool
  | _, none => true
  | some t, some c => ivSubsumes t c
  | none, some _ => false

def boxSubsumesL1 : OctL1 Interval → OctL1 Interval → Bool :=
  OctNode.zipAll8 none slotSubsumes

def boxSubsumesL2 : OctL2 Interval → OctL2 Interval → Bool :=
  OctNode.zipAll8 .empty boxSubsumesL1

/-- Height-3 box subsumption: every bound in `Bcoarse` is satisfied by `Btight`. -/
def boxSubsumes : Box → Box → Bool :=
  OctNode.zipAll8 .empty boxSubsumesL2

theorem boxSubsumes_sound {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    {Btight Bcoarse : Box} {x : Nat → R}
    (hsub : boxSubsumes Btight Bcoarse = true) (hT : InBox Btight x) :
    InBox Bcoarse x := by
  intro i ivC hivC
  by_cases hi : i < 512
  · have h2 : boxSubsumesL2 (OctNode.get8 .empty Btight (i / 64))
        (OctNode.get8 .empty Bcoarse (i / 64)) = true :=
      OctNode.zipAll8_sound (dB := .empty) (fun _ => rfl) hsub (i / 64)
    have h1 : boxSubsumesL1 (OctNode.get8 .empty (OctNode.get8 .empty Btight (i / 64)) ((i / 8) % 8))
        (OctNode.get8 .empty (OctNode.get8 .empty Bcoarse (i / 64)) ((i / 8) % 8)) = true :=
      OctNode.zipAll8_sound (dB := .empty) (fun _ => rfl) h2 ((i / 8) % 8)
    have h0 : slotSubsumes (OctTree.get Btight i) (OctTree.get Bcoarse i) = true := by
      unfold OctTree.get
      simp only [hi, ↓reduceIte]
      exact OctNode.zipAll8_sound (dB := none) (fun _ => rfl) h1 (i % 8)
    rw [hivC] at h0
    cases hgetT : OctTree.get Btight i with
    | none => rw [hgetT] at h0; simp [slotSubsumes] at h0
    | some ivT =>
      rw [hgetT] at h0
      simp only [slotSubsumes, ivSubsumes, decide_eq_true_eq] at h0
      obtain ⟨hlo, hhi⟩ := h0
      obtain ⟨hxlo, hxhi⟩ := hT i ivT hgetT
      have hloR : (Int.cast ivC.lo : R) ≤ (Int.cast ivT.lo : R) := cast_mono hlo
      have hhiR : (Int.cast ivT.hi : R) ≤ (Int.cast ivC.hi : R) := cast_mono hhi
      exact ⟨Std.le_trans hloR hxlo, Std.le_trans hxhi hhiR⟩
  · have hnone := OctTree.get_of_ge Bcoarse (Nat.le_of_not_lt hi)
    rw [hnone] at hivC; contradiction

/-- Polymorphic scaled-grid refutation predicate on a box `B`. -/
def Refutes (m : Model) (B : Box) : Prop :=
  ∀ {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R],
    ¬ ∃ x : Nat → R, InBox B x ∧ ModelSatisfied m x

theorem refutes_of_verifySplitTree {m : Model} {B : Box} {tree : SplitTree}
    (hv : verifySplitTree m B tree = true) : Refutes m B :=
  fun {_} _ _ _ _ _ _ => verifySplitTree_sound hv

/-- Upper cap tree stitching independently compiled `SplitTree` chunks together. -/
inductive StitchTree where
  | chunk (idx : Nat)
  | split (steps : List Step) (col : Nat) (cut : Int) (left right : StitchTree)
  deriving Repr, DecidableEq

/-- Exact `(nodes, leaves)` count of a stitched tree given each chunk's `(nodes, leaves)`. -/
def StitchTree.totalCount (chunkCounts : Nat → Nat × Nat) : StitchTree → Nat × Nat
  | .chunk idx => chunkCounts idx
  | .split _ _ _ l r =>
    let (nl, ll) := l.totalCount chunkCounts
    let (nr, lr) := r.totalCount chunkCounts
    (1 + nl + nr, ll + lr)

/-- Verify a cap tree against chunk entry boxes using height-3 `boxSubsumes`. -/
def verifyStitch (m : Model) (B : Box) (chunks : Nat → Option Box) : StitchTree → Bool
  | .chunk idx =>
    match chunks idx with
    | none => false
    | some Bchunk => boxSubsumes B Bchunk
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
          verifyStitch m bLeft chunks left && verifyStitch m bRight chunks right
      else
        false

theorem verifyStitch_sound {m : Model} {root : Box} {chunks : Nat → Option Box} {st : StitchTree}
    (hv : verifyStitch m root chunks st = true)
    (hchunks : ∀ idx Bchunk, chunks idx = some Bchunk → Refutes m Bchunk) :
    Refutes m root := by
  induction st generalizing root with
  | chunk idx =>
    intro R _ _ _ _ _ _
    rintro ⟨x, hB, hM⟩
    simp only [verifyStitch] at hv
    cases hc : chunks idx with
    | none => simp only [hc] at hv; contradiction
    | some Bchunk =>
      simp only [hc] at hv
      have hBc : InBox Bchunk x := boxSubsumes_sound hv hB
      exact hchunks idx Bchunk hc ⟨x, hBc, hM⟩
  | split steps col cut left right ihl ihr =>
    intro R _ _ _ _ _ _
    rintro ⟨x, hB, hM⟩
    unfold verifyStitch at hv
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
                rw [Int.max_def]; split <;> first | exact hge | exact hcol.1
              · simp only [hjeq, ↓reduceIte] at hj
                exact hB' j jv hj
            exact ihr hbool.2 ⟨x, hRight, hM⟩
      · contradiction

/-! ### Un-Narrowed Primitive-Only Root Lifting (`liftScaled` / `liftPhysical`) -/

/-- Check that `op` at column `k` references only strictly smaller columns `< k` and has positive `den`. -/
def opValidBelow (k : Nat) : Op → Bool
  | .prim => true
  | .lin _ den ts => decide (0 < den) && ts.all (fun p => decide (p.1 < k))
  | .mul i j => decide (i < k ∧ j < k)
  | .div i j => decide (i < k ∧ j < k)
  | .pos i => decide (i < k)

private def layoutCheckAux (m : Model) (nCols : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      if k < nCols then
        match OctTree.get m.ops k with
        | none => true
        | some op => opValidBelow k op
      else
        match OctTree.get m.ops k with
        | none => true
        | some _ => false
    ok && layoutCheckAux m nCols k

/-- Verify topological ordering of all ops in `0..nCols-1` and emptiness of `nCols..511`. -/
def layoutOK (m : Model) (nCols : Nat) : Bool :=
  decide (nCols ≤ 512) && layoutCheckAux m nCols 512

private theorem layoutCheckAux_spec {m : Model} {nCols limit k : Nat}
    (h : layoutCheckAux m nCols limit = true) (hk : k < limit) :
    (if k < nCols then
      match OctTree.get m.ops k with
      | none => true
      | some op => opValidBelow k op
    else
      match OctTree.get m.ops k with
      | none => true
      | some _ => false) = true := by
  induction limit with
  | zero => omega
  | succ l ih =>
    simp only [layoutCheckAux, Bool.and_eq_true] at h
    by_cases heq : k = l
    · subst heq; exact h.1
    · exact ih h.2 (by omega)

private def rootPrimOnlyAux (m : Model) (root : Box) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      match OctTree.get root k with
      | none => true
      | some _ =>
        match OctTree.get m.ops k with
        | some .prim => true
        | _ => false
    ok && rootPrimOnlyAux m root k

/-- Verify that `root` constrains ONLY primitive columns (no derived columns, no pre-narrowing). -/
def rootPrimOnly (m : Model) (root : Box) : Bool :=
  rootPrimOnlyAux m root 512

private theorem rootPrimOnlyAux_spec {m : Model} {root : Box} {limit k : Nat}
    (h : rootPrimOnlyAux m root limit = true) (hk : k < limit) :
    (match OctTree.get root k with
      | none => true
      | some _ =>
        match OctTree.get m.ops k with
        | some .prim => true
        | _ => false) = true := by
  induction limit with
  | zero => omega
  | succ l ih =>
    simp only [rootPrimOnlyAux, Bool.and_eq_true] at h
    by_cases heq : k = l
    · subst heq; exact h.1
    · exact ih h.2 (by omega)

/-- Forward-evaluate columns `0, 1, ..., k-1` starting from the un-narrowed primitive `root`. -/
def rootEnvRun (m : Model) (root : Box) : Nat → Option Box
  | 0 => some root
  | k + 1 =>
    match rootEnvRun m root k with
    | none => none
    | some B =>
      match OctTree.get m.ops k with
      | none => some B
      | some .prim =>
        match OctTree.get B k with
        | some _ => some B
        | none => none
      | some _ => applyStep m B (.evalOp k)

/-- Certifies that every division in `m` has strictly positive divisor on the un-narrowed `root`. -/
def rootEnvOK (m : Model) (root : Box) (nCols : Nat) : Bool :=
  match rootEnvRun m root nCols with
  | some _ => true
  | none => false

section PrimitiveLifting

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

/-- Dot product against a bounded function `f : ∀ j, j < k → F`. -/
def dotListBelow (k : Nat) (f : ∀ j, j < k → F) : List (Nat × Int) → F
  | [] => 0
  | (j, a) :: ts =>
    (if h : j < k then (Int.cast a : F) * f j h else 0) + dotListBelow k f ts

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem dotListBelow_eq_dotList {k : Nat} {g : Nat → F} {ts : List (Nat × Int)}
    (hall : ts.all (fun p => decide (p.1 < k)) = true) :
    dotListBelow k (fun j _ => g j) ts = dotList g ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨j, a⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [dotListBelow, dotList, hall.1, ↓reduceDIte]
    rw [ih hall.2]

/-- Evaluate all derived columns of `m` recursively from primitive physical inputs `u : Nat → F`
on the `scale`-scaled grid. -/
noncomputable def liftScaled (m : Model) (u : Nat → F) (k : Nat) : F :=
  match OctTree.get m.ops k with
  | some (.lin c den ts) =>
    ((Int.cast c : F) + dotListBelow k (fun j _ => liftScaled m u j) ts) / (Int.cast den : F)
  | some (.mul i j) =>
    if _ : i < k ∧ j < k then
      (liftScaled m u i * liftScaled m u j) / (Int.cast scale : F)
    else
      0
  | some (.div i j) =>
    if _ : i < k ∧ j < k then
      ((Int.cast scale : F) * liftScaled m u i) / liftScaled m u j
    else
      0
  | some (.pos i) =>
    if _ : i < k then
      let v := liftScaled m u i
      haveI := Classical.propDecidable ((0 : F) ≤ v)
      if (0 : F) ≤ v then v else 0
    else
      0
  | _ => (Int.cast scale : F) * u k
termination_by k

/-- Unscaled physical value of every column (derived columns evaluated from primitive `u`). -/
noncomputable def liftPhysical (m : Model) (u : Nat → F) (k : Nat) : F :=
  liftScaled m u k / (Int.cast scale : F)

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem liftScaled_prim {m : Model} {u : Nat → F} {k : Nat}
    (hp : OctTree.get m.ops k = some .prim) :
    liftScaled m u k = (Int.cast scale : F) * u k := by
  rw [liftScaled, hp]

theorem liftPhysical_prim {m : Model} {u : Nat → F} {k : Nat}
    (hp : OctTree.get m.ops k = some .prim) :
    liftPhysical m u k = u k := by
  unfold liftPhysical
  rw [liftScaled_prim hp]
  have hne := scale_ne_zero_F (F := F)
  have h1 : (Int.cast scale : F) * (Int.cast scale : F)⁻¹ = 1 := Field.mul_inv_cancel hne
  rw [Field.div_eq_mul_inv]
  grind only

private theorem div_mul_cancel_F {a b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  have h1 : b * b⁻¹ = 1 := Field.mul_inv_cancel hb
  rw [Field.div_eq_mul_inv]
  grind only

private theorem rootEnvRun_sound {m : Model} {root : Box} {nCols : Nat} {u : Nat → F}
    (hlay : layoutOK m nCols = true)
    (hprim : rootPrimOnly m root = true)
    (hBox : PhysicalInBox root u)
    (k : Nat) (hk : k ≤ nCols) {Bk : Box} (hrun : rootEnvRun m root k = some Bk) :
    InBox Bk (liftScaled m u) ∧
    (∀ j < k, ∀ op, OctTree.get m.ops j = some op → OpSatisfied (liftScaled m u) j op) := by
  simp only [layoutOK, Bool.and_eq_true, decide_eq_true_eq] at hlay
  obtain ⟨hnle, hlaux⟩ := hlay
  induction k generalizing Bk with
  | zero =>
    simp only [rootEnvRun, Option.some.injEq] at hrun
    subst hrun
    refine ⟨?_, fun j hj => by omega⟩
    intro i iv hiv
    by_cases hi : i < 512
    · have hp := rootPrimOnlyAux_spec hprim hi
      rw [hiv] at hp
      cases hop : OctTree.get m.ops i with
      | none => rw [hop] at hp; contradiction
      | some op =>
        rw [hop] at hp
        cases op with
        | prim =>
          rw [liftScaled_prim hop]
          obtain ⟨hlo, hhi⟩ := hBox i iv hiv
          have hSnn : (0 : F) ≤ (Int.cast scale : F) := by
            have h := scale_pos_F (F := F); grind only
          constructor
          · have h1 := OrderedRing.mul_le_mul_of_nonneg_left hlo hSnn
            rwa [scale_mul_div] at h1
          · have h2 := OrderedRing.mul_le_mul_of_nonneg_left hhi hSnn
            rwa [scale_mul_div] at h2
        | _ => contradiction
    · have hnone := OctTree.get_of_ge root (Nat.le_of_not_lt hi)
      rw [hnone] at hiv; contradiction
  | succ k ih =>
    simp only [rootEnvRun] at hrun
    cases hprev : rootEnvRun m root k with
    | none => rw [hprev] at hrun; contradiction
    | some B =>
      rw [hprev] at hrun
      obtain ⟨hIB, hOps⟩ := ih (by omega) hprev
      have hk512 : k < 512 := by omega
      have hspec := layoutCheckAux_spec hlaux hk512
      have hklt : k < nCols := by omega
      simp only [hklt, ↓reduceIte] at hspec
      cases hop : OctTree.get m.ops k with
      | none =>
        rw [hop] at hrun
        simp only [Option.some.injEq] at hrun
        subst hrun
        refine ⟨hIB, ?_⟩
        intro j hj op' hop'
        by_cases hjk : j = k
        · subst hjk; rw [hop] at hop'; contradiction
        · exact hOps j (by omega) op' hop'
      | some op =>
        rw [hop] at hspec
        have hsatK : OpSatisfied (liftScaled m u) k op := by
          cases op with
          | prim => trivial
          | lin c den ts =>
            simp only [opValidBelow, Bool.and_eq_true, decide_eq_true_eq] at hspec
            obtain ⟨hden, hts⟩ := hspec
            have hdenF : (0 : F) < (Int.cast den : F) := cast_pos (R := F) hden
            have hdenNe : (Int.cast den : F) ≠ 0 := by grind only
            change (Int.cast den : F) * liftScaled m u k =
              (Int.cast c : F) + dotList (liftScaled m u) ts
            rw [liftScaled, hop]; dsimp only; rw [dotListBelow_eq_dotList hts]
            have hc := div_mul_cancel_F (a := (Int.cast c : F) + dotList (liftScaled m u) ts) hdenNe
            grind only
          | mul i j =>
            simp only [opValidBelow, decide_eq_true_eq] at hspec
            change (Int.cast scale : F) * liftScaled m u k = liftScaled m u i * liftScaled m u j
            rw [liftScaled, hop]; simp only [hspec]
            exact scale_mul_div (liftScaled m u i * liftScaled m u j)
          | div i j =>
            simp only [opValidBelow, decide_eq_true_eq] at hspec
            rw [hop] at hrun
            simp only [applyStep, hop] at hrun
            cases hI : OctTree.get B i with
            | none => simp only [hI] at hrun; contradiction
            | some ivI =>
              cases hJ : OctTree.get B j with
              | none => simp only [hI, hJ] at hrun; contradiction
              | some ivJ =>
                simp only [hI, hJ] at hrun
                split at hrun
                · rename_i hpos
                  have hJpos : (0 : F) < liftScaled m u j := by
                    have h1 : (0 : F) < (Int.cast ivJ.lo : F) := cast_pos (R := F) hpos
                    have h2 := (hIB j ivJ hJ).1
                    grind only
                  have hJne : liftScaled m u j ≠ 0 := by grind only
                  change liftScaled m u k * liftScaled m u j =
                    (Int.cast scale : F) * liftScaled m u i
                  rw [liftScaled, hop]; simp only [hspec]
                  exact div_mul_cancel_F hJne
                · contradiction
          | pos i =>
            simp only [opValidBelow, decide_eq_true_eq] at hspec
            change ((0 : F) ≤ liftScaled m u i → liftScaled m u k = liftScaled m u i) ∧
                   (liftScaled m u i ≤ (0 : F) → liftScaled m u k = 0)
            constructor
            · intro hnn
              rw [liftScaled, hop]; simp only [hspec, hnn, ↓reduceDIte, ↓reduceIte]
            · intro hnp
              rw [liftScaled, hop]; simp only [hspec, ↓reduceDIte]
              split
              · rename_i hnn; grind only
              · rfl
        have hOps' : ∀ j < k + 1, ∀ op', OctTree.get m.ops j = some op' →
            OpSatisfied (liftScaled m u) j op' := by
          intro j hj op' hop'
          by_cases hjk : j = k
          · subst hjk; rw [hop] at hop'; cases hop'; exact hsatK
          · exact hOps j (by omega) op' hop'
        refine ⟨?_, hOps'⟩
        cases op with
        | prim =>
          rw [hop] at hrun; dsimp only at hrun
          cases hBk : OctTree.get B k with
          | none => rw [hBk] at hrun; contradiction
          | some _ =>
            rw [hBk] at hrun
            simp only [Option.some.injEq] at hrun
            subst hrun; exact hIB
        | lin c den ts =>
          rw [hop] at hrun
          simp only [applyStep, hop] at hrun
          split at hrun
          · rename_i hden
            cases hev : evalTerms B (Interval.point c) ts with
            | none => simp only [hev] at hrun; contradiction
            | some iv =>
              simp only [hev] at hrun
              have hlin := hsatK
              change (Int.cast den : F) * liftScaled m u k =
                (Int.cast c : F) + dotList (liftScaled m u) ts at hlin
              have heval := evalTerms_sound hIB
                (show Within (Int.cast c : F) (Interval.point c) by
                  exact ⟨Std.le_refl _, Std.le_refl _⟩) hev
              rw [← hlin] at heval
              rw [show (Int.cast den : F) * liftScaled m u k =
                  liftScaled m u k * (Int.cast den : F) by grind only] at heval
              exact meetBox_sound hIB (outDiv_sound hden heval) hrun
          · contradiction
        | mul i j =>
          rw [hop] at hrun
          simp only [applyStep, hop] at hrun
          cases hI : OctTree.get B i with
          | none => simp only [hI] at hrun; contradiction
          | some ivI =>
            cases hJ : OctTree.get B j with
            | none => simp only [hI, hJ] at hrun; contradiction
            | some ivJ =>
              simp only [hI, hJ] at hrun
              exact meetBox_sound hIB
                (fixedMul_sound (hIB i ivI hI) (hIB j ivJ hJ) hsatK) hrun
        | div i j =>
          rw [hop] at hrun
          simp only [applyStep, hop] at hrun
          cases hI : OctTree.get B i with
          | none => simp only [hI] at hrun; contradiction
          | some ivI =>
            cases hJ : OctTree.get B j with
            | none => simp only [hI, hJ] at hrun; contradiction
            | some ivJ =>
              simp only [hI, hJ] at hrun
              split at hrun
              · rename_i hpos
                have hnum : Within (liftScaled m u k * liftScaled m u j)
                    (Interval.scaleBy scale ivI) := by
                  rw [hsatK]
                  exact scaleBy_sound scale (hIB i ivI hI)
                exact meetBox_sound hIB (posDiv_sound hpos (hIB j ivJ hJ) hnum) hrun
              · contradiction
        | pos i =>
          rw [hop] at hrun
          simp only [applyStep, hop] at hrun
          cases hI : OctTree.get B i with
          | none => simp only [hI] at hrun; contradiction
          | some ivI =>
            simp only [hI] at hrun
            exact meetBox_sound hIB (posPart_sound (hIB i ivI hI) hsatK) hrun

/-- **Un-narrowed primitive-only refutation theorem**: if `m` has valid topological layout,
`root` constrains only primitive columns, forward root evaluation succeeds (certifying every
divisor is strictly positive on the un-narrowed `root`), and `Refutes m root` holds, then
NO physical primitive assignment `u : Nat → F` satisfies `PhysicalInBox root u` and all
static bills evaluated on `liftPhysical m u`. -/
theorem refutes_primitive_physical {m : Model} {root : Box} {nCols : Nat}
    (hlay : layoutOK m nCols = true)
    (hprim : rootPrimOnly m root = true)
    (henv : rootEnvOK m root nCols = true)
    (href : Refutes m root)
    (u : Nat → F)
    (hBox : PhysicalInBox root u)
    (hBills : ∀ rIdx r, OctTree.get m.rows rIdx = some r →
      PhysicalRowSatisfied (liftPhysical m u) r) :
    False := by
  unfold rootEnvOK at henv
  cases hrun : rootEnvRun m root nCols with
  | none => rw [hrun] at henv; contradiction
  | some Bn =>
    have hOpsAll : ∀ col op, OctTree.get m.ops col = some op →
        OpSatisfied (liftScaled m u) col op := by
      have ⟨_, hOps⟩ := rootEnvRun_sound hlay hprim hBox nCols (Nat.le_refl _) hrun
      intro col op hop
      by_cases hlt : col < nCols
      · exact hOps col hlt op hop
      · by_cases h512 : col < 512
        · simp only [layoutOK, Bool.and_eq_true, decide_eq_true_eq] at hlay
          have hsp := layoutCheckAux_spec hlay.2 h512
          simp only [hlt, ↓reduceIte, hop] at hsp
          contradiction
        · have hnone := OctTree.get_of_ge m.ops (Nat.le_of_not_lt h512)
          rw [hnone] at hop; contradiction
    have hBoxScaled : InBox root (liftScaled m u) :=
      (rootEnvRun_sound hlay hprim hBox 0 (Nat.zero_le _) rfl).1
    have hRowsScaled : ∀ rIdx r, OctTree.get m.rows rIdx = some r →
        RowSatisfied (liftScaled m u) r := by
      intro rIdx r hr
      have hsat := hBills rIdx r hr
      have hSnn : (0 : F) ≤ (Int.cast scale : F) := by
        have h := scale_pos_F (F := F); grind only
      have hEqFun : liftScaled m u = fun j => (Int.cast scale : F) * liftPhysical m u j := by
        funext j
        unfold liftPhysical
        exact (scale_mul_div (liftScaled m u j)).symm
      unfold RowSatisfied
      rw [hEqFun, dotList_scale]
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left hsat hSnn
      rwa [scale_mul_div] at h1
    exact href ⟨liftScaled m u, hBoxScaled, hOpsAll, hRowsScaled⟩

/-- All populated static physical inequalities of `m` hold at unscaled `u`. -/
def AllPhysicalRowsSatisfied (m : Model) (u : Nat → F) : Prop :=
  ∀ rIdx r, OctTree.get m.rows rIdx = some r → PhysicalRowSatisfied u r

/-- **Un-narrowed primitive-only refutation theorem from evaluated root envelope `envBox`**:
if `m` has valid topological layout, `root` constrains only primitive columns,
`rootEnvRun m root nCols = some envBox` succeeds, and `Refutes m envBox` holds, then
NO physical primitive assignment `u : Nat → F` satisfies `PhysicalInBox root u` and
`AllPhysicalRowsSatisfied m (liftPhysical m u)`. -/
theorem refutes_primitive_physical_from_env {m : Model} {root envBox : Box} {nCols : Nat}
    (hlay : layoutOK m nCols = true)
    (hprim : rootPrimOnly m root = true)
    (hrun : rootEnvRun m root nCols = some envBox)
    (href : Refutes m envBox)
    {u : Nat → F}
    (hBox : PhysicalInBox root u)
    (hBills : AllPhysicalRowsSatisfied m (liftPhysical m u)) :
    False := by
  have ⟨hEnvBox, hOps⟩ := rootEnvRun_sound hlay hprim hBox nCols (Nat.le_refl _) hrun
  have hOpsAll : ∀ col op, OctTree.get m.ops col = some op →
      OpSatisfied (liftScaled m u) col op := by
    intro col op hop
    by_cases hlt : col < nCols
    · exact hOps col hlt op hop
    · by_cases h512 : col < 512
      · simp only [layoutOK, Bool.and_eq_true, decide_eq_true_eq] at hlay
        have hsp := layoutCheckAux_spec hlay.2 h512
        simp only [hlt, ↓reduceIte, hop] at hsp
        contradiction
      · have hnone := OctTree.get_of_ge m.ops (Nat.le_of_not_lt h512)
        rw [hnone] at hop; contradiction
  have hRowsScaled : ∀ rIdx r, OctTree.get m.rows rIdx = some r →
      RowSatisfied (liftScaled m u) r := by
    intro rIdx r hr
    have hsat := hBills rIdx r hr
    have hSnn : (0 : F) ≤ (Int.cast scale : F) := by
      have h := scale_pos_F (F := F); grind only
    have hEqFun : liftScaled m u = fun j => (Int.cast scale : F) * liftPhysical m u j := by
      funext j
      unfold liftPhysical
      exact (scale_mul_div (liftScaled m u j)).symm
    unfold RowSatisfied
    rw [hEqFun, dotList_scale]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hsat hSnn
    rwa [scale_mul_div] at h1
  exact href ⟨liftScaled m u, hEnvBox, hOpsAll, hRowsScaled⟩

end PrimitiveLifting

end Erdos1033.Band0Low.Kernel
