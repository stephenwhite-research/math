import band0_high.Source
import band0_high.Sparse
import band0_high.Quadratic

/-! Sparse Farkas arithmetic for the primitive-only Band 7 replay interface. -/

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band0High
namespace Fast

private def eight {α : Type} (f : Nat → α) (a s : Nat) : Sparse.OctNode α :=
  .node (f a) (f (a+s)) (f (a+2*s)) (f (a+3*s))
    (f (a+4*s)) (f (a+5*s)) (f (a+6*s)) (f (a+7*s))

private theorem get_eight {α : Type} (f : Nat → α) (a s : Nat) (d : α) {k : Nat}
    (hk : k < 8) : Sparse.OctNode.get8 d (eight f a s) k = f (a+k*s) := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [eight,Sparse.OctNode.get8]

private def tabulate {α : Type} (f : Nat → Option α) : Sparse.OctTree α :=
  eight (fun a => eight (fun b => eight f b 1) a 8) 0 64

private theorem get_tabulate {α : Type} (f : Nat → Option α) (k : Nat) :
    Sparse.OctTree.get (tabulate f) k = if k < 512 then f k else none := by
  unfold Sparse.OctTree.get tabulate
  split
  · rename_i h
    dsimp only
    rw [get_eight _ _ _ _ (by omega : k / 64 < 8),
        get_eight _ _ _ _ (by omega : k / 8 % 8 < 8),
        get_eight _ _ _ _ (by omega : k % 8 < 8)]
    congr 1; omega
  · rfl

private def toBox (e : Packed) : Sparse.Box :=
  tabulate fun j => (e.read j).map fun iv => ⟨iv.1,iv.2⟩

private def sumRows (a : Leaf4Cert.Matrix Nat Nat) :
    Sparse.OctTree Int → Int → Weights → Option (Sparse.OctTree Int × Int)
  | acc, r, [] => some (acc,r)
  | acc, r, (k,w)::ys => do
    let row ← a k
    let acc' ← Sparse.addScaledTerms w acc row.terms
    sumRows a acc' (r+(w:Int)*row.rhs*S) ys

private def diff (m : Model) (e : Packed) (y : Weights) (cost : C.Terms Nat) : Option Int := do
  let init ← Sparse.addScaledTerms 1 Sparse.OctTree.empty cost
  let (acc,r) ← sumRows (C.matrix S e.read (source m)) init 0 y
  return (← Sparse.boxMinOct (toBox e) acc) - r

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem box_sound {z : Nat → R} {e : Packed} (he : C.InBox e.read z) :
    Sparse.InBox (toBox e) z := by
  intro j iv h
  rw [toBox,get_tabulate] at h
  split at h
  · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    exact he j v hv
  · contradiction

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dot_agrees (z : Nat → R) (ts : C.Terms Nat) : Sparse.dotList z ts = C.dot z ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => obtain ⟨j,c⟩ := t; simp only [Sparse.dotList,C.dot,ih]

private theorem sum_sound {z : Nat → R} {a : Leaf4Cert.Matrix Nat Nat}
    (ha : C.Feasible S a z) (ys : Weights) {acc out : Sparse.OctTree Int} {r q : Int}
    (h : sumRows a acc r ys = some (out,q)) :
    Sparse.dotOct z out - Int.cast q ≤ Sparse.dotOct z acc - Int.cast r := by
  induction ys generalizing acc r with
  | nil => simp only [sumRows,Option.some.injEq,Prod.mk.injEq] at h; obtain ⟨rfl,rfl⟩ := h; exact Std.le_refl _
  | cons t ys ih =>
    obtain ⟨k,w⟩ := t
    cases hk : a k with
    | none => simp [sumRows,hk] at h
    | some row =>
      cases ht : Sparse.addScaledTerms (w:Int) acc row.terms with
      | none => simp [sumRows,hk,ht] at h
      | some mid =>
        simp [sumRows,hk,ht] at h
        have hh := ih h
        rw [Sparse.dotOct_addScaledTerms z _ ht,dot_agrees] at hh
        have hr : C.dot z row.terms ≤ Int.cast (row.rhs*S) := ha k row hk
        have hw : (0 : R) ≤ Int.cast (w:Int) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
        have hp := OrderedRing.mul_le_mul_of_nonneg_left hr hw
        simp only [Ring.intCast_mul,Ring.intCast_add] at hh hp
        grind only

private theorem diff_sound {m : Model} {e : Packed} {z : Nat → R}
    (ha : Algebra m z) (he : C.InBox e.read z) (y : Weights) (c : C.Terms Nat) {v : Int}
    (h : diff m e y c = some v) : Int.cast v ≤ C.dot z c := by
  cases hi : Sparse.addScaledTerms 1 Sparse.OctTree.empty c with
  | none => simp [diff,hi] at h
  | some init =>
    cases hs : sumRows (C.matrix S e.read (source m)) init 0 y with
    | none => simp [diff,hi,hs] at h
    | some pair =>
      obtain ⟨acc,r⟩ := pair
      cases hm : Sparse.boxMinOct (toBox e) acc with
      | none => simp [diff,hi,hs,hm] at h
      | some x =>
        simp [diff,hi,hs,hm] at h; subst v
        have hr := sum_sound (C.sourceFeasible_relaxes (by decide : 0 < S) he (source_sound ha)) y hs
        have hl := Sparse.boxMinOct_sound (box_sound he) hm
        rw [Sparse.dotOct_addScaledTerms z _ hi,dot_agrees] at hr
        change Sparse.dotOct z acc - Int.cast r ≤ 0 + Int.cast (1:Int)*C.dot z c - Int.cast (0:Int) at hr
        simp only [Ring.intCast_one,Ring.intCast_zero] at hr
        rw [Ring.intCast_sub]; grind only

def close (m : Model) (e : Packed) (y : Weights) : Bool :=
  match diff m e y [] with | some v => 0 < v | none => false

private theorem close_sound {m : Model} {e : Packed} {z : Nat → R}
    (ha : Algebra m z) (he : C.InBox e.read z) {y : Weights} (hc : close m e y = true) : False := by
  cases h : diff m e y [] with
  | none => simp [close,h] at hc
  | some n =>
    have hp : 0 < n := by simpa [close,h] using hc
    have hh := diff_sound ha he y [] h
    have hz : (Int.cast n : R) ≤ Int.cast (0:Int) := by simpa only [C.dot,Ring.intCast_zero] using hh
    have := OrderedRing.le_of_intCast_le_intCast (R := R) n 0 hz
    omega

def objective (m : Model) (e : Packed) (j : Nat) (upper : Bool) (y : Weights) : Option Int := do
  let n ← diff m e y [(j,if upper then -D else D)]
  return if upper then -(n/D) else n/D

private theorem objective_sound {m : Model} {e : Packed} {z : Nat → R} (hb : C.InBox e.read z)
    (hr : Algebra m z) {j : Nat} {upper : Bool} {y : Weights} {v : Int}
    (h : objective m e j upper y = some v) :
    if upper then z j ≤ Int.cast v else Int.cast v ≤ z j := by
  cases hn : diff m e y [(j,if upper then -D else D)] with
  | none => simp [objective,hn] at h
  | some n =>
    have hh := diff_sound hr hb _ _ hn
    simp [objective,hn] at h; subst v
    cases upper
    · apply floor_lower (by decide : 0 < D)
      simp only [Bool.false_eq_true,ite_false,C.dot] at hh; grind only
    · simp only [ite_true,C.dot,Ring.intCast_neg] at hh
      have h₂ := floor_lower (v := -z j) (a := n) (d := D) (by decide) (by grind only)
      simp only [ite_true,Ring.intCast_neg]; grind only

def side (m : Model) (e : Packed) (w : Jobs) (j : Nat) (up : Bool) (old new : Int) : Bool :=
  (if up then decide (old ≤ new) else decide (new ≤ old)) ||
    match (w.lookup (2*j + if up then 1 else 0)).bind (objective m e j up) with
    | none => false
    | some v => if up then decide (v ≤ new) else decide (new ≤ v)

private theorem side_sound {m : Model} {e : Packed} {z : Nat → R} (he : C.InBox e.read z)
    (hr : Algebra m z) {j : Nat} {up : Bool} {jobs : Jobs} {a b : Int}
    (ha : if up then z j ≤ Int.cast a else Int.cast a ≤ z j)
    (hc : side m e jobs j up a b = true) : if up then z j ≤ Int.cast b else Int.cast b ≤ z j := by
  have mono {v u : Int} (h : v ≤ u) : (Int.cast v : R) ≤ Int.cast u := by
    have hn := OrderedRing.nonneg_intCast_of_nonneg (R := R) (u-v) (by omega)
    rw [Ring.intCast_sub] at hn; grind only
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · cases up <;> simp at h ha ⊢
    · exact Std.le_trans (mono h) ha
    · exact Std.le_trans ha (mono h)
  · cases hw : jobs.lookup (2*j + if up then 1 else 0) with
    | none => simp [hw] at h
    | some w =>
      cases hv : objective m e j up w with
      | none => simp [hw,hv] at h
      | some v =>
        have hh := objective_sound he hr hv
        simp only [hw,Option.bind_some,hv] at h
        cases up <;> simp at h hh ⊢
        · exact Std.le_trans (mono h) hh
        · exact Std.le_trans hh (mono h)

def reaches (m : Model) (b e out : Packed) (jobs : Jobs) : Bool :=
  (List.range out.size).all fun j =>
    match out.read j with
    | none => true
    | some (l,u) =>
      match b.read j with
      | none => false
      | some (a,c) => side m e jobs j false a l && side m e jobs j true c u

private theorem reaches_sound {m : Model} {z : Nat → R} (hr : Algebra m z) {b e out : Packed}
    (hb : C.InBox b.read z) (he : C.InBox e.read z) {jobs : Jobs}
    (hc : reaches m b e out jobs = true) : C.InBox out.read z := by
  intro j i hj
  have hj' : j < out.size := by
    by_cases h : j < out.size
    · exact h
    · simp [Packed.read,h] at hj
  have hh := List.all_eq_true.mp hc j (List.mem_range.mpr hj')
  obtain ⟨l,u⟩ := i
  cases ho : b.read j with
  | none => simp [hj,ho] at hh
  | some a =>
    obtain ⟨v,w⟩ := a
    simp only [hj,ho,Bool.and_eq_true] at hh
    have h := hb _ _ ho
    exact ⟨side_sound (up := false) he hr h.1 hh.1, side_sound (up := true) he hr h.2 hh.2⟩

end Fast

inductive Cover (m : Model) : Shape → Packed → Prop where
  | direct {b e y id} : envelopeOK m b e = true → Fast.close m e y = true → Cover m (.leaf id) b
  | quadratic {b e js id} : envelopeOK m b e = true → Quad.reject m e js = true → Cover m (.leaf id) b
  | empty {b j i id} : b.read j = some i → i.2 < i.1 → Cover m (.leaf id) b
  | tighten {t b e out w} : envelopeOK m b e = true → Fast.reaches m b e out w = true →
      Cover m t out → Cover m t b
  | split {k cut l r b bl br} : covers (splitBox b k cut false) bl = true →
      covers (splitBox b k cut true) br = true →
      Cover m l bl → Cover m r br → Cover m (.fork k cut l r) b

theorem Cover.excludes {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] {m : Model} {b : Packed} {t : Shape}
    (h : Cover m t b) {z : Nat → R} (ha : Algebra m z) (hb : C.InBox b.read z) : False := by
  induction h with
  | direct he hc => exact Fast.close_sound ha (envelope_sound ha hb he) hc
  | quadratic he hc => exact Quad.reject_sound ha (envelope_sound ha hb he) hc
  | empty h h' => exact empty_sound hb h h'
  | tighten he hc _ next => exact next (Fast.reaches_sound ha hb (envelope_sound ha hb he) hc)
  | split l r _ _ hl hr =>
    rcases split_sound hb _ _ with h|h
    · exact hl (covers_sound h l)
    · exact hr (covers_sound h r)

end Erdos1033.Band0High
