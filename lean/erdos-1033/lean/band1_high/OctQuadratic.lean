import band1_high.QuadFacts
import band1_high.OctLinear

/-! Sparse quadratic reflection. Group monomials by first coordinate, accumulate
the second coordinate in a radix-eight tree, and take exact interval minima.
Only populated buckets of the coefficient tree request a box calculation. -/

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band1High.Quad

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

private def bitZero (k : Nat) (v : Key × Int) : Bool :=
  ((v.1.1 >>> k) &&& 1) == 0

/-- Structural radix passes keep the grouping reducible in the Lean kernel. -/
private def byBits (p : Poly) : Nat → Poly
  | 0 => p
  | k+1 =>
    let q := byBits p k
    q.filter (bitZero k) ++ q.filter (fun v => !bitZero k v)

private theorem byBits_perm (p : Poly) (k : Nat) : (byBits p k).Perm p := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih => exact (List.filter_append_perm (bitZero k) _).trans ih

private def byRow (p : Poly) : Poly := byBits p 9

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
      rw [perm_dot (mon z) (byBits_perm _ 9),scaled_dot,Ring.intCast_neg,Ring.intCast_one] at hl
      have := OrderedRing.pos_intCast_of_pos (R := R) v hpos
      grind only

inductive Cover (m : Model) : Shape → Packed → Prop where
  | quadratic {b e js id} : envelopeOK m b e = true → octReject m e js = true → Cover m (.leaf id) b
  | direct {b e y id} : envelopeOK m b e = true → Fast.reject m e y = true → Cover m (.leaf id) b
  | empty {b j i id} : b.read j = some i → i.2 < i.1 → Cover m (.leaf id) b
  | tighten {t b e out w} : envelopeOK m b e = true → reaches m b e out w = true →
      Cover m t out → Cover m t b
  | split {k cut l r b bl br} : covers (splitBox b k cut false) bl = true →
      covers (splitBox b k cut true) br = true →
      Cover m l bl → Cover m r br → Cover m (.fork k cut l r) b

theorem Cover.excludes {m : Model} {z : Nat → R} {b : Packed} {t : Shape}
    (h : Cover m t b) (ha : Algebra m z) (hb : C.InBox b.read z) : False := by
  induction h with
  | quadratic he hc => exact octReject_sound ha (envelope_sound ha hb he) hc
  | direct he hc => exact Fast.reject_sound ha (envelope_sound ha hb he) hc
  | empty h h' => exact empty_sound hb h h'
  | tighten he hc _ ih => exact ih (reaches_sound ha hb (envelope_sound ha hb he) hc)
  | split l r _ _ hl hr =>
    rcases split_sound hb _ _ with h|h
    · exact hl (covers_sound h l)
    · exact hr (covers_sound h r)

end Erdos1033.Band1High.Quad
