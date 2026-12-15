import Leaf4OctTreeKernel

/- The shared kernel exports whole-tree soundness, but not single-step soundness.
   Recheck the needed proof lemmas against its public types and operations. -/
set_option autoImplicit false
set_option Elab.async false
open Lean.Grind Leaf4OctTreeKernel
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band4V3.StepProof

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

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


private def valOpt : Option Int → Int
  | none => 0
  | some c => c

private def dotL1 (x : Nat → R) (base : Nat) (t : OctL1 Int) : R :=
  OctNode.sum8 (fun idx opt => (Int.cast (valOpt opt) : R) * x idx) base 1 t

private def dotL2 (x : Nat → R) (base : Nat) (t : OctL2 Int) : R :=
  OctNode.sum8 (fun idx l1 => dotL1 x idx l1) base 8 t

/-- Structural linear combination represented by a sparse `OctTree Int` accumulator. -/
private def proofDot (x : Nat → R) (t : OctTree Int) : R :=
  OctNode.sum8 (fun idx l2 => dotL2 x idx l2) 0 64 t

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotOct_empty (x : Nat → R) : proofDot x OctTree.empty = 0 := rfl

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
    proofDot x acc' = proofDot x acc + (Int.cast c : R) * x k := by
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
      unfold proofDot OctTree.modify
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
    proofDot x acc' = proofDot x acc + (Int.cast mult : R) * dotList x ts := by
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

private theorem min_le_proofDot {x : Nat → R} {B : Box} {acc : OctTree Int} {s : Int}
    (hB : InBox B x) (hz : boxMinOct B acc = some s) : Int.cast s ≤ proofDot x acc :=
  Leaf4OctTreeKernel.boxMinOct_sound hB hz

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
    (hacc : proofDot x acc ≤ (Int.cast rhs : R))
    (ha : accumDual m B acc rhs y = some (acc', rhs')) :
    proofDot x acc' ≤ (Int.cast rhs' : R) := by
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
            have hnext : proofDot x acc1 ≤ (Int.cast (rhs + mult * row.rhs) : R) := by
              rw [dotOct_addScaledTerms x mult hadd, Ring.intCast_add, Ring.intCast_mul]
              grind only
            exact ih hnext ha
    · contradiction

theorem applyStep_sound {m : Model} {x : Nat → R} {B B' : Box} {st : Step}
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
              have hdual : proofDot x acc ≤ (Int.cast rhsSum : R) :=
                accumDual_sound hB hM (by simp [dotOct_empty, Ring.intCast_zero, Std.le_refl]) hacc
              have hbox : (Int.cast bmin : R) ≤ proofDot x acc' := min_le_proofDot hB hbmin
              have hdot : proofDot x acc' =
                  proofDot x acc + (Int.cast (if isUpper then -cScale else cScale) : R) * x col :=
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

end Erdos1033.Band4V3.StepProof
