import band2.QuadFacts
import band2.Oct

/-! Sparse quadratic reflection. Group monomials by first coordinate, accumulate
the second coordinate in a radix-eight tree, and take exact interval minima.
Only populated buckets of the coefficient tree request a box calculation. -/

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band2Replay.Quad

private def eight {α : Type} (f : Nat → α) (a s : Nat) : Sparse.OctNode α :=
  .node (f a) (f (a+s)) (f (a+2*s)) (f (a+3*s))
    (f (a+4*s)) (f (a+5*s)) (f (a+6*s)) (f (a+7*s))

private theorem get_eight {α : Type} (f : Nat → α) (a s : Nat) (d : α) {k : Nat}
    (hk : k < 8) : Sparse.OctNode.get8 d (eight f a s) k = f (a+k*s) := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [eight,Sparse.OctNode.get8]

private def tabulate {α : Type} (f : Nat → Option α) : Sparse.OctTree α :=
  eight (fun a => eight (fun b => eight f b 1) a 8) 0 64

private theorem tabulate_get {α : Type} (f : Nat → Option α) (k : Nat) :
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

private def octI (i : I) : Sparse.Interval := ⟨i.1,i.2⟩

private def rowBox (e : Packed) (i : Nat) : Sparse.Box :=
  tabulate fun j => (moments e (i,j)).map octI

private def rowMin (e : Packed) (i : Nat) (a : Sparse.OctTree Int) : Option Int :=
  Sparse.boxMinOct (rowBox e i) a

private def groupedMin (e : Packed) (i : Nat) (a : Sparse.OctTree Int) : Poly → Option Int
  | [] => rowMin e i a
  | ((k,j),v)::ts => do
    if k = i then
      groupedMin e i (← Sparse.addCoeff a j v) ts
    else
      let first ← rowMin e i a
      let next ← Sparse.addCoeff Sparse.OctTree.empty j v
      return first + (← groupedMin e k next ts)

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem row_lower {z : Nat → R} {e : Packed} (he : C.InBox e.read z) (i : Nat)
    {a : Sparse.OctTree Int} {v : Int} (h : rowMin e i a = some v) :
    Int.cast v ≤ Sparse.dotOct (fun j => mon z (i,j)) a := by
  apply Sparse.boxMinOct_sound (hz := h)
  intro j iv hj
  rw [rowBox,tabulate_get] at hj
  split at hj
  · obtain ⟨iv',hi,rfl⟩ := Option.map_eq_some_iff.mp hj
    exact moments_sound he (i,j) iv' hi
  · contradiction

private theorem grouped_lower {z : Nat → R} {e : Packed} (he : C.InBox e.read z)
    (ts : Poly) (i : Nat) (a : Sparse.OctTree Int) {v : Int} (h : groupedMin e i a ts = some v) :
    Int.cast v ≤ Sparse.dotOct (fun j => mon z (i,j)) a + C.dot (mon z) ts := by
  induction ts generalizing i a v with
  | nil =>
    have hh := row_lower he i h
    simpa only [C.dot,Semiring.add_zero] using hh
  | cons t ts ih =>
    obtain ⟨⟨k,j⟩,c⟩ := t
    by_cases hk : k = i
    · subst k
      cases hb : Sparse.addCoeff a j c with
      | none => simp [groupedMin,hb] at h
      | some b =>
        simp [groupedMin,hb] at h
        have hh := ih i b h
        rw [Sparse.dotOct_addCoeff _ hb] at hh
        simp only [C.dot]; grind only
    · cases hv : rowMin e i a with
      | none => simp [groupedMin,hk,hv] at h
      | some u =>
        cases hb : Sparse.addCoeff Sparse.OctTree.empty j c with
        | none => simp [groupedMin,hk,hv,hb] at h
        | some b =>
          cases hw : groupedMin e k b ts with
          | none => simp [groupedMin,hk,hv,hb,hw] at h
          | some w =>
            simp [groupedMin,hk,hv,hb,hw] at h
            subst v
            have hu := row_lower he i hv
            have hh := ih k b hw
            rw [Sparse.dotOct_addCoeff _ hb] at hh
            change Int.cast w ≤ 0 + Int.cast c * mon z (k,j) + C.dot (mon z) ts at hh
            simp only [Ring.intCast_add,C.dot]; grind only

private def partitionRows (mask : Nat) : Poly → Poly × Poly
  | [] => ([],[])
  | t::ts =>
    let p := partitionRows mask ts
    if t.1.1 &&& mask = 0 then (t::p.1,p.2) else (p.1,t::p.2)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dot_cat (z : Key → R) (a b : Poly) :
    C.dot z (a++b) = C.dot z a + C.dot z b := by
  induction a with
  | nil => simp only [List.nil_append,C.dot]; grind only
  | cons p a ih =>
    obtain ⟨k,c⟩ := p
    simp only [List.cons_append,C.dot,ih]; grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem partition_dot (z : Key → R) (mask : Nat) (ts : Poly) :
    C.dot z (partitionRows mask ts).1 + C.dot z (partitionRows mask ts).2 = C.dot z ts := by
  induction ts with
  | nil => simp only [partitionRows,C.dot]; grind only
  | cons t ts ih =>
    obtain ⟨k,c⟩ := t
    simp only [partitionRows]; split <;> simp only [C.dot] <;> grind only

private def radix : List Nat → Poly → Poly
  | [], p => p
  | mask::ms, p =>
    let t := partitionRows mask p
    radix ms (t.1++t.2)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem radix_dot (z : Key → R) (ms : List Nat) (p : Poly) :
    C.dot z (radix ms p) = C.dot z p := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih => simp only [radix,ih,dot_cat,partition_dot]

private def byRow := radix [1,2,4,8,16,32,64,128,256]

def octReject (m : Model) (e : Packed) (js : Jobs) : Bool :=
  match (collect m e js).bind (fun p =>
      groupedMin e 0 Sparse.OctTree.empty (byRow (scaled (-1) p))) with
  | none => false
  | some v => 0 < v

def unpack (bits : Nat) : Nat → Nat → Jobs
  | 0, _ => []
  | n+1, data =>
    let c := data % (2^bits)
    let a := (c >>> 2) &&& 4095
    let b := (c >>> 14) &&& 4095
    let mag : Int := Int.ofNat (c >>> 27)
    let w := if (c >>> 26) % 2 = 0 then mag else -mag
    let fact := match c % 4 with
      | 0 => Fact.product a b
      | 1 => Fact.relation a
      | _ => Fact.linear a b
    (w,fact) :: unpack bits n (data >>> bits)

theorem octReject_sound {m : Model} {e : Packed} {z : Nat → R} {js : Jobs}
    (ha : Algebra m z) (he : C.InBox e.read z) (check : octReject m e js = true) : False := by
  cases hp : collect m e js with
  | none => simp [octReject,hp] at check
  | some p =>
    have hn := collect_sound ha he js hp
    cases hv : groupedMin e 0 Sparse.OctTree.empty (byRow (scaled (-1) p)) with
    | none => simp [octReject,hp,hv] at check
    | some v =>
      have hpos : 0 < v := by simpa [octReject,hp,hv] using check
      have hl := grouped_lower he _ _ _ hv
      change Int.cast v ≤ 0 + C.dot (mon z) (byRow (scaled (-1) p)) at hl
      unfold byRow at hl
      rw [radix_dot,scaled_dot,Ring.intCast_neg,Ring.intCast_one] at hl
      have := OrderedRing.pos_intCast_of_pos (R := R) v hpos
      grind only

namespace Lin

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem accumulate_terms (x : Nat → R) (w : Int) (ts : C.Terms Nat)
    {a b : Sparse.OctTree Int} (h : Sparse.addScaledTerms w a ts = some b) :
    Sparse.dotOct x b = Sparse.dotOct x a + Int.cast w * C.dot x ts := by
  induction ts generalizing a with
  | nil =>
    simp [Sparse.addScaledTerms] at h; subst b
    simp only [C.dot]; grind only
  | cons p ts ih =>
    obtain ⟨j,c⟩ := p
    cases hh : Sparse.addCoeff a j (w*c) with
    | none => simp [Sparse.addScaledTerms,hh] at h
    | some a' =>
      simp [Sparse.addScaledTerms,hh] at h
      rw [ih h,Sparse.dotOct_addCoeff x hh,Ring.intCast_mul]; simp only [C.dot]; grind only

private def sumRows (A : Leaf4Cert.Matrix Nat Nat) (a : Sparse.OctTree Int) (rhs : Int) :
    Weights → Option (Sparse.OctTree Int × Int)
  | [] => some (a,rhs)
  | (k,w)::ys => do
    let r ← A k
    let next ← Sparse.addScaledTerms w a r.terms
    sumRows A next (rhs + w*r.rhs) ys

private theorem sumRows_sound {A : Leaf4Cert.Matrix Nat Nat} {x : Nat → R}
    (hf : C.Feasible S A x) (ys : Weights) (a : Sparse.OctTree Int) (rhs : Int)
    {b : Sparse.OctTree Int × Int} (h : sumRows A a rhs ys = some b) :
    Sparse.dotOct x b.1 - Int.cast (b.2*S) ≤ Sparse.dotOct x a - Int.cast (rhs*S) := by
  induction ys generalizing a rhs with
  | nil => simp [sumRows] at h; subst b; exact Std.le_refl _
  | cons t ys ih =>
    obtain ⟨k,w⟩ := t
    cases hr : A k with
    | none => simp [sumRows,hr] at h
    | some r =>
      cases hn : Sparse.addScaledTerms (w:Int) a r.terms with
      | none => simp [sumRows,hr,hn] at h
      | some a' =>
        simp [sumRows,hr,hn] at h
        have ht := ih a' _ h
        rw [accumulate_terms x _ _ hn] at ht
        have hh := hf k r hr
        change C.dot x r.terms ≤ Int.cast (r.rhs*S) at hh
        have hu := OrderedRing.mul_le_mul_of_nonneg_left hh
          (OrderedRing.nonneg_intCast_of_nonneg (R := R) (w:Int) (Int.natCast_nonneg _))
        simp only [Ring.intCast_mul,Ring.intCast_add] at *; grind only

private def box (e : Packed) : Sparse.Box :=
  tabulate fun j => (e.read j).map octI

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem box_sound {z : Nat → R} {e : Packed} (he : C.InBox e.read z) :
    Sparse.InBox (box e) z := by
  intro j iv hj
  rw [box,tabulate_get] at hj
  split at hj
  · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hj
    exact he _ _ hv
  · contradiction

def diff (m : Model) (e : Packed) (ys : Weights) (cost : C.Terms Nat) : Option Int := do
  let init ← Sparse.addScaledTerms 1 Sparse.OctTree.empty cost
  let (t,rhs) ← sumRows (C.matrix S e.read (source m)) init 0 ys
  return (← Sparse.boxMinOct (box e) t) - rhs*S

theorem diff_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) (ys : Weights) (cost : C.Terms Nat) {v : Int}
    (h : diff m e ys cost = some v) : Int.cast v ≤ C.dot z cost := by
  cases hi : Sparse.addScaledTerms 1 Sparse.OctTree.empty cost with
  | none => simp [diff,hi] at h
  | some a =>
    cases hs : sumRows (C.matrix S e.read (source m)) a 0 ys with
    | none => simp [diff,hi,hs] at h
    | some b =>
      obtain ⟨t,rhs⟩ := b
      cases hm : Sparse.boxMinOct (box e) t with
      | none => simp [diff,hi,hs,hm] at h
      | some n =>
        simp [diff,hi,hs,hm] at h; subst v
        have hl := Sparse.boxMinOct_sound (box_sound he) hm
        have hh := sumRows_sound (C.sourceFeasible_relaxes (by decide : 0 < S) he (source_sound ha)) ys a 0 hs
        have hi' := accumulate_terms z 1 _ hi
        change Sparse.dotOct z a = 0 + Int.cast (1:Int) * C.dot z cost at hi'
        simp only [Int.zero_mul,Ring.intCast_zero,Ring.intCast_one] at hh hi'
        rw [Ring.intCast_sub]; grind only

private def bound (m : Model) (e : Packed) (j : Nat) (up : Bool) (y : Weights) : Option Int := do
  let n ← diff m e y [(j,if up then -D else D)]
  return if up then -(n/D) else n/D

private theorem bound_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) {j : Nat} {up : Bool} {y : Weights} {v : Int}
    (h : bound m e j up y = some v) : if up then z j ≤ Int.cast v else Int.cast v ≤ z j := by
  cases hn : diff m e y [(j,if up then -D else D)] with
  | none => simp [bound,hn] at h
  | some n =>
    have h₁ := diff_sound ha he _ _ hn
    simp [bound,hn] at h; subst v
    cases up
    · apply floor_lower (by decide : 0 < D)
      simp only [Bool.false_eq_true,ite_false,C.dot] at h₁; grind only
    · simp only [ite_true,C.dot,Ring.intCast_neg] at h₁
      have h₂ := floor_lower (v := -z j) (a := n) (d := D) (by decide)
        (by grind only)
      simp only [ite_true,Ring.intCast_neg]; grind only

private def side (m : Model) (e : Packed) (jobs : Erdos1033.Band2Replay.Jobs)
    (j : Nat) (up : Bool) (a b : Int) : Bool :=
  (if up then decide (a ≤ b) else decide (b ≤ a)) ||
    match (jobs.lookup (2*j + if up then 1 else 0)).bind (bound m e j up) with
    | none => false
    | some v => if up then decide (v ≤ b) else decide (b ≤ v)

private theorem cast_mono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have hg := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at hg; grind only

private theorem side_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) {j : Nat} {up : Bool} {jobs : Erdos1033.Band2Replay.Jobs} {a b : Int}
    (old : if up then z j ≤ Int.cast a else Int.cast a ≤ z j)
    (hc : side m e jobs j up a b = true) : if up then z j ≤ Int.cast b else Int.cast b ≤ z j := by
  rcases Bool.or_eq_true_iff.mp hc with h|h
  · cases up <;> simp at h old ⊢
    · exact Std.le_trans (cast_mono h) old
    · exact Std.le_trans old (cast_mono h)
  · cases hw : jobs.lookup (2*j + if up then 1 else 0) with
    | none => simp [hw] at h
    | some w =>
      cases hv : bound m e j up w with
      | none => simp [hw,hv] at h
      | some v =>
        have hh := bound_sound ha he hv
        simp only [hw,Option.bind_some,hv] at h
        cases up <;> simp at h hh ⊢
        · exact Std.le_trans (cast_mono h) hh
        · exact Std.le_trans hh (cast_mono h)

def reaches (m : Model) (b e out : Packed) (jobs : Erdos1033.Band2Replay.Jobs) : Bool :=
  (List.range out.size).all fun j =>
    match out.read j with
    | none => true
    | some (l,u) =>
      match b.read j with
      | none => false
      | some (a,c) => side m e jobs j false a l && side m e jobs j true c u

theorem reaches_sound {m : Model} {z : Nat → R} {b e out : Packed}
    {jobs : Erdos1033.Band2Replay.Jobs} (ha : Algebra m z) (hb : C.InBox b.read z)
    (he : C.InBox e.read z) (hc : reaches m b e out jobs = true) : C.InBox out.read z := by
  intro j i hi
  have hj : j < out.size := by
    by_cases h : j < out.size
    · exact h
    · simp [Packed.read,h] at hi
  have h := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
  obtain ⟨l,u⟩ := i
  cases ho : b.read j with
  | none => simp [hi,ho] at h
  | some a =>
    obtain ⟨v,w⟩ := a
    simp only [hi,ho,Bool.and_eq_true] at h
    have old := hb j _ ho
    exact ⟨side_sound (up := false) ha he old.1 h.1, side_sound (up := true) ha he old.2 h.2⟩

def close (m : Model) (e : Packed) (y : Weights) : Bool :=
  match diff m e y [] with | none => false | some v => decide (0 < v)

theorem close_sound {m : Model} {e : Packed} {z : Nat → R} {y : Weights}
    (ha : Algebra m z) (he : C.InBox e.read z) (h : close m e y = true) : False := by
  cases hv : diff m e y [] with
  | none => simp [close,hv] at h
  | some v =>
    have hh := diff_sound ha he y [] hv
    have hp : 0 < v := by simpa [close,hv] using h
    have := OrderedRing.pos_intCast_of_pos (R := R) v hp
    simp only [C.dot] at hh; grind only

end Lin

inductive Cover (m : Model) : Shape → Packed → Prop where
  | quadratic {b e js id} : envelopeOK m b e = true → octReject m e js = true → Cover m (.leaf id) b
  | direct {b e y id} : envelopeOK m b e = true → Lin.close m e y = true → Cover m (.leaf id) b
  | empty {b j i id} : b.read j = some i → i.2 < i.1 → Cover m (.leaf id) b
  | tighten {t b e out w} : envelopeOK m b e = true → Lin.reaches m b e out w = true →
      Cover m t out → Cover m t b
  | split {k cut l r b bl br} : covers (splitBox b k cut false) bl = true →
      covers (splitBox b k cut true) br = true →
      Cover m l bl → Cover m r br → Cover m (.fork k cut l r) b

theorem Cover.excludes {m : Model} {z : Nat → R} {b : Packed} {t : Shape}
    (h : Cover m t b) (ha : Algebra m z) (hb : C.InBox b.read z) : False := by
  induction h with
  | quadratic he hc => exact octReject_sound ha (envelope_sound ha hb he) hc
  | direct he hc => exact Lin.close_sound ha (envelope_sound ha hb he) hc
  | empty h h' => exact empty_sound hb h h'
  | tighten he hc _ ih => exact ih (Lin.reaches_sound ha hb (envelope_sound ha hb he) hc)
  | split l r _ _ hl hr =>
    rcases split_sound hb _ _ with h|h
    · exact hl (covers_sound h l)
    · exact hr (covers_sound h r)

end Erdos1033.Band2Replay.Quad
