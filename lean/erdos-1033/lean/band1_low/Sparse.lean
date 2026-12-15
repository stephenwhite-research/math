import band1_low.Source
import band1_low.Oct

/-! A nonnegative row combination gives a necessary inequality on just the
primitive coordinates. Its residual is bounded by the sparse radix-8 checker.
Each original leaf separately tests this inequality against its closed path. -/

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1Low
namespace Sparse

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def load (p : Packed) : List Nat → Oct.Box
  | [] => Oct.OctTree.empty
  | j :: js =>
    let b := load p js
    if j < 512 then
      match p.read j with
      | some i => Oct.OctTree.set b j ⟨i.1,i.2⟩
      | none => b
    else b

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem load_sound {p : Packed} {z : Nat → R} (h : C.InBox p.read z) (js : List Nat) :
    Oct.InBox (load p js) z := by
  induction js with
  | nil => intro j i hi; rw [load,Oct.OctTree.get_empty] at hi; contradiction
  | cons j js ih =>
    intro k v hv
    unfold load at hv
    split at hv
    · rename_i hj
      cases hi : p.read j with
      | none => exact ih _ _ (by simpa only [hi] using hv)
      | some i =>
        simp only [hi,Oct.OctTree.get_set _ _ hj] at hv
        by_cases he : k = j
        · subst k; simp at hv
          subst v; exact h j _ hi
        · exact ih _ _ (by simpa only [ite_eq_right he] using hv)
    · exact ih _ _ hv

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem push_sound (z : Nat → R) (w : Int) {a b : Oct.OctTree Int} {ts : C.Terms Nat}
    (h : Oct.addScaledTerms w a ts = some b) :
    Oct.dotOct z b = Oct.dotOct z a + Int.cast w * C.dot z ts := by
  induction ts generalizing a with
  | nil => simp only [Oct.addScaledTerms,Option.some.injEq] at h; subst b; simp [Leaf4Cert.dot]; grind only
  | cons t ts ih =>
    obtain ⟨j,c⟩ := t
    simp only [Oct.addScaledTerms] at h
    split at h
    · contradiction
    · rename_i a' hw
      rw [ih h,Oct.dotOct_addCoeff z hw]
      simp only [Leaf4Cert.dot,Ring.intCast_mul]; grind only

def fuse (m : Model) (e : Packed) :
    Oct.OctTree Int → Int → Weights → Option (Oct.OctTree Int × Int)
  | a, v, [] => some (a,v)
  | a, v, (i,w) :: ys => do
    let r ← C.matrix S e.read (source m) i
    let b ← Oct.addScaledTerms (Int.ofNat w) a r.terms
    fuse m e b (v + Int.ofNat w * (r.rhs * S)) ys

private theorem fuse_sound {m : Model} {e : Packed} {z : Nat → R} (hm : Algebra m z)
    (he : C.InBox e.read z) (ys : Weights) {a b : Oct.OctTree Int} {u v : Int}
    (h : fuse m e a u ys = some (b,v)) :
    Oct.dotOct z b ≤ Oct.dotOct z a + Int.cast v - Int.cast u := by
  induction ys generalizing a u with
  | nil => simp only [fuse,Option.some.injEq,Prod.mk.injEq] at h
           obtain ⟨rfl,rfl⟩ := h; grind only
  | cons t ys ih =>
    obtain ⟨i,w⟩ := t
    cases hr : C.matrix S e.read (source m) i with
    | none => simp [fuse,hr] at h
    | some row =>
      cases hb : Oct.addScaledTerms (Int.ofNat w) a row.terms with
      | none =>
        rw [fuse,hr] at h
        change (Oct.addScaledTerms (Int.ofNat w) a row.terms).bind _ = _ at h
        rw [hb] at h; contradiction
      | some a' =>
        rw [fuse,hr] at h
        change (Oct.addScaledTerms (Int.ofNat w) a row.terms).bind _ = _ at h
        rw [hb] at h
        change fuse m e a' (u+Int.ofNat w*(row.rhs*S)) ys = some (b,v) at h
        have h₁ := ih h
        rw [push_sound z _ hb,Ring.intCast_add,Ring.intCast_mul] at h₁
        have hf := C.sourceFeasible_relaxes (by decide : 0 < S) he (source_sound hm) i row hr
        have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hf
          (OrderedRing.nonneg_intCast_of_nonneg (R := R) (Int.ofNat w) (Int.natCast_nonneg _))
        change Int.cast (Int.ofNat w) * C.dot z row.terms ≤
          Int.cast (Int.ofNat w) * Int.cast (row.rhs*S) at h₂
        grind only

/-- Subtract the selected columns before minimizing: a successful result is
an upper bound on their signed linear combination, not a negative answer. -/
def cut (m : Model) (e : Packed) (y : Weights) (a : C.Terms Nat) (keys : List Nat) : Option Int := do
  let (p,rhs) ← fuse m e Oct.OctTree.empty 0 y
  let q ← Oct.addScaledTerms (-1) p a
  let low ← Oct.boxMinOct (load e keys) q
  return rhs-low

theorem cut_sound {m : Model} {e : Packed} {z : Nat → R} {y : Weights}
    {a : C.Terms Nat} {keys : List Nat} {v : Int} (hm : Algebra m z) (he : C.InBox e.read z)
    (h : cut m e y a keys = some v) : C.dot z a ≤ Int.cast v := by
  cases hp : fuse m e Oct.OctTree.empty 0 y with
  | none => simp [cut,hp] at h
  | some p =>
    obtain ⟨p,rhs⟩ := p
    cases hq : Oct.addScaledTerms (-1) p a with
    | none => simp [cut,hp,hq] at h
    | some q =>
      cases hh : Oct.boxMinOct (load e keys) q with
      | none => simp [cut,hp,hq,hh] at h
      | some lo =>
        simp [cut,hp,hq,hh] at h; subst v
        have hu := fuse_sound hm he y hp
        have hl := Oct.boxMinOct_sound (load_sound he keys) hh
        rw [push_sound z _ hq] at hl
        have hz : Oct.dotOct z Oct.OctTree.empty = 0 := rfl
        simp only [hz,Ring.intCast_zero,Ring.intCast_neg,Ring.intCast_one,Ring.intCast_sub] at *
        grind only

abbrev W := List (Nat × Weights × List Nat)
def objective (m : Model) (e : Packed) (j : Nat) (up : Bool) (job : Weights × List Nat) :
    Option Int := do
  let v ← cut m e job.1 [(j,if up then D else -D)] job.2
  return if up then ceilDiv v D else (-v)/D

private theorem objective_sound {m : Model} {e : Packed} {z : Nat → R} {j : Nat} {up : Bool}
    {w : Weights × List Nat} {v : Int} (hm : Algebra m z) (he : C.InBox e.read z)
    (h : objective m e j up w = some v) : if up then z j ≤ Int.cast v else Int.cast v ≤ z j := by
  cases hc : cut m e w.1 [(j,if up then D else -D)] w.2 with
  | none => simp [objective,hc] at h
  | some t =>
    have hh := cut_sound hm he hc
    simp [objective,hc] at h; subst v
    cases up
    · simp only [Bool.false_eq_true,ite_false,Leaf4Cert.dot,Ring.intCast_neg] at *
      apply floor_lower (by decide : 0 < D); rw [Ring.intCast_neg]; grind only
    · simp only [ite_true,Leaf4Cert.dot] at *
      apply ceil_upper (by decide : 0 < D); grind only

def side (m : Model) (e : Packed) (ws : W) (j : Nat) (up : Bool) (a b : Int) : Bool :=
  (if up then decide (a ≤ b) else decide (b ≤ a)) ||
    match (ws.lookup (2*j + if up then 1 else 0)).bind (objective m e j up) with
    | none => false
    | some v => if up then decide (v ≤ b) else decide (b ≤ v)

private theorem cast_mono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have hl := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at hl; grind only

private theorem side_sound {m : Model} {e : Packed} {z : Nat → R} {j : Nat} {up : Bool}
    {ws : W} {a b : Int} (hm : Algebra m z) (he : C.InBox e.read z)
    (ha : if up then z j ≤ Int.cast a else Int.cast a ≤ z j) (h : side m e ws j up a b = true) :
    if up then z j ≤ Int.cast b else Int.cast b ≤ z j := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · cases up <;> simp at h ha ⊢
    · exact Std.le_trans (cast_mono h) ha
    · exact Std.le_trans ha (cast_mono h)
  · cases hw : ws.lookup (2*j + if up then 1 else 0) with
    | none => simp [hw] at h
    | some w =>
      cases hv : objective m e j up w with
      | none => simp [hw,hv] at h
      | some v =>
        have hh := objective_sound hm he hv
        simp only [hw,Option.bind_some,hv] at h
        cases up <;> simp at h hh ⊢
        · exact Std.le_trans (cast_mono h) hh
        · exact Std.le_trans hh (cast_mono h)

def reaches (m : Model) (b e o : Packed) (ws : W) : Bool :=
  (List.range o.size).all fun j =>
    match o.read j with
    | none => true
    | some (l,u) =>
      match b.read j with
      | none => false
      | some (v,w) => side m e ws j false v l && side m e ws j true w u

theorem reaches_sound {m : Model} {z : Nat → R} {b e o : Packed} {ws : W}
    (hm : Algebra m z) (hb : C.InBox b.read z) (he : C.InBox e.read z)
    (h : reaches m b e o ws = true) : C.InBox o.read z := by
  intro j i hi
  have hj : j < o.size := by
    by_cases hj : j < o.size
    · exact hj
    · simp [Packed.read,hj] at hi
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  obtain ⟨l,u⟩ := i
  cases ho : b.read j with
  | none => simp [hi,ho] at hh
  | some i =>
    obtain ⟨v,w⟩ := i
    simp only [hi,ho,Bool.and_eq_true] at hh
    exact ⟨side_sound (up := false) hm he (hb _ _ ho).1 hh.1,
           side_sound (up := true) hm he (hb _ _ ho).2 hh.2⟩

def readBox (b : Oct.Box) : C.Box Nat :=
  fun j => (Oct.OctTree.get b j).map fun i => (i.lo,i.hi)

def halves (b : Oct.Box) (j : Nat) (v : Int) : Option (Oct.Box × Oct.Box) := do
  if j ≥ 512 then none else
    let i ← Oct.OctTree.get b j
    return (Oct.OctTree.set b j ⟨i.lo,min i.hi v⟩,Oct.OctTree.set b j ⟨max i.lo v,i.hi⟩)

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem halves_sound {b l r : Oct.Box} {j : Nat} {v : Int} {z : Nat → R}
    (hb : Oct.InBox b z) (h : halves b j v = some (l,r)) : Oct.InBox l z ∨ Oct.InBox r z := by
  by_cases hj : j < 512
  · cases hi : Oct.OctTree.get b j with
    | none => simp [halves,show ¬j ≥ 512 by omega,hi] at h
    | some i =>
      simp [halves,show ¬j ≥ 512 by omega,hi] at h
      obtain ⟨rfl,rfl⟩ := h
      have hv := hb _ _ hi
      rcases Std.le_total (a := z j) (b := Int.cast v) with hh|hh
      · left; intro k a ha; rw [Oct.OctTree.get_set _ _ hj] at ha
        by_cases hk : k = j
        · subst k; simp at ha; subst a
          refine ⟨hv.1,?_⟩
          change z j ≤ Int.cast (min i.hi v); rw [Int.min_def]; split <;> first | exact hv.2 | exact hh
        · exact hb _ _ (by simpa only [ite_eq_right hk] using ha)
      · right; intro k a ha; rw [Oct.OctTree.get_set _ _ hj] at ha
        by_cases hk : k = j
        · subst k; simp at ha; subst a
          refine ⟨?_,hv.2⟩
          change Int.cast (max i.lo v) ≤ z j; rw [Int.max_def]; split <;> first | exact hv.1 | exact hh
        · exact hb _ _ (by simpa only [ite_eq_right hk] using ha)
  · simp [halves,show j ≥ 512 by omega] at h

def walk (a : C.Terms Nat) (v : Int) : Shape → Oct.Box → Bool
  | .leaf _, b =>
    match Leaf4Cert.boxMin (readBox b) a with
    | none => false
    | some lo => v < lo
  | .fork j cut l r, b =>
    match halves b j cut with
    | none => false
    | some (bl,br) => walk a v l bl && walk a v r br

theorem walk_sound {a : C.Terms Nat} {v : Int} {b : Oct.Box} {t : Shape} {z : Nat → R}
    (ha : C.dot z a ≤ Int.cast v) (hb : Oct.InBox b z) (h : walk a v t b = true) : False := by
  induction t generalizing b with
  | leaf id =>
    cases hm : Leaf4Cert.boxMin (readBox b) a with
    | none => simp [walk,hm] at h
    | some lo =>
      have hB : C.InBox (readBox b) z := by
        intro j i hi
        obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hi
        exact hb j u hu
      have hh := Leaf4Cert.boxMin_sound hB a hm
      have := OrderedRing.le_of_intCast_le_intCast (R := R) _ _ (Std.le_trans hh ha)
      have : v < lo := by simpa [walk,hm] using h
      omega
  | fork j k l r il ir =>
    cases hp : halves b j k with
    | none => simp [walk,hp] at h
    | some p =>
      obtain ⟨bl,br⟩ := p
      simp only [walk,hp,Bool.and_eq_true] at h
      rcases halves_sound hb hp with hh|hh
      · exact il hh h.1
      · exact ir hh h.2

end Sparse

def Necessary (m : Model) (b : Packed) (a : C.Terms Nat) (v : Int) : Prop :=
  ∀ {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {z : Nat → R},
    Algebra m z → C.InBox b.read z → C.dot z a ≤ Int.cast v

inductive Cover (m : Model) : Shape → Packed → Prop where
  | region {b e t y a keys v} : envelopeOK m b e = true → Sparse.cut m e y a keys = some v →
      Sparse.walk a v t (Sparse.load b (List.range b.size)) = true → Cover m t b
  | empty {t b j i} : b.read j = some i →
      Sparse.walk [(j,1)] i.2 t (Sparse.load b (List.range b.size)) = true → Cover m t b
  | law {t b a v} : Necessary m b a v →
      Sparse.walk a v t (Sparse.load b (List.range b.size)) = true → Cover m t b
  | tighten {t b e o ws} : envelopeOK m b e = true → Sparse.reaches m b e o ws = true →
      Cover m t o → Cover m t b
  | split {j k l r b bl br} : covers (splitBox b j k false) bl = true →
      covers (splitBox b j k true) br = true →
      Cover m l bl → Cover m r br → Cover m (.fork j k l r) b
  | extraSplit {j k t b bl br} : covers (splitBox b j k false) bl = true →
      covers (splitBox b j k true) br = true →
      Cover m t bl → Cover m t br → Cover m t b

theorem Cover.excludes {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {m : Model} {z : Nat → R} {b : Packed} {t : Shape}
    (proof : Cover m t b) (hm : Algebra m z) (hb : C.InBox b.read z) : False := by
  induction proof with
  | region he hc hw =>
    exact Sparse.walk_sound (Sparse.cut_sound hm (envelope_sound hm hb he) hc) (Sparse.load_sound hb _) hw
  | empty hj hw =>
    apply Sparse.walk_sound ?_ (Sparse.load_sound hb _) hw
    have hu := (hb _ _ hj).2
    simp only [Leaf4Cert.dot,Ring.intCast_one]; grind only
  | law hl hw => exact Sparse.walk_sound (hl hm hb) (Sparse.load_sound hb _) hw
  | tighten he hr _ ih => exact ih (Sparse.reaches_sound hm hb (envelope_sound hm hb he) hr)
  | split hl hr _ _ il ir =>
    rcases split_sound hb _ _ with hh|hh
    · exact il (covers_sound hh hl)
    · exact ir (covers_sound hh hr)
  | extraSplit hl hr _ _ il ir =>
    rcases split_sound hb _ _ with hh|hh
    · exact il (covers_sound hh hl)
    · exact ir (covers_sound hh hr)

end Erdos1033.Band1Low
