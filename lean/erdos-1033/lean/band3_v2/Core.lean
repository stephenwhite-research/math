import Leaf4OctTreeKernel
import band3.Core

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast

namespace Erdos1033.Band3Replay.OctV2

namespace K
export Leaf4OctTreeKernel (OctNode OctTree Model Interval Op Row Box Dual RowRef Facet
  InBox Within ModelSatisfied RowSatisfied OpSatisfied dotList verifyLeafCert verifyLeafCert_sound)
end K

private def fill {α : Type} (f : Nat → α) (base step : Nat) : K.OctNode α :=
  .node (f base) (f (base+step)) (f (base+2*step)) (f (base+3*step))
    (f (base+4*step)) (f (base+5*step)) (f (base+6*step)) (f (base+7*step))

def tab {α : Type} (f : Nat → Option α) : K.OctTree α :=
  fill (fun i => fill (fun j => fill f j 1) i 8) 0 64

private theorem getFill {α : Type} (f : Nat → α) (d : α) (b s k : Nat) (hk : k < 8) :
    Leaf4OctTreeKernel.OctNode.get8 d (fill f b s) k = f (b+k*s) := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [fill,Leaf4OctTreeKernel.OctNode.get8]

private theorem getTab {α : Type} (f : Nat → Option α) (j : Nat) :
    Leaf4OctTreeKernel.OctTree.get (tab f) j = if j<512 then f j else none := by
  unfold Leaf4OctTreeKernel.OctTree.get tab
  split
  · rename_i h
    dsimp only
    rw [getFill _ _ _ _ _ (by omega),getFill _ _ _ _ _ (by omega),getFill _ _ _ _ _ (by omega)]
    congr 1
    omega
  · rfl

def cvOp : Op → K.Op
  | .prim => .prim
  | .lin c d t => .lin c d t
  | .mul i j => .mul i j
  | .div i j => .div i j
  | .pos i => .pos i

def cvRow (r : C.Row Nat) : K.Row := ⟨r.terms,r.rhs*S⟩

def octModel (m : Model) : K.Model :=
  ⟨tab (fun j => (m.ops.at? j).map cvOp),tab (fun j => (m.rows.at? j).map cvRow)⟩

def octBox (b : Packed) : K.Box := tab (fun j => (b.read j).map fun i => ⟨i.1,i.2⟩)

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem dotEq (x : Nat → R) (ts : C.Terms Nat) : K.dotList x ts = C.dot x ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => simp only [Leaf4OctTreeKernel.dotList, C.dot, ih]

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem opSound {x : Nat → R} {i : Nat} {op : Op} (h : op.Holds x i) :
    K.OpSatisfied x i (cvOp op) := by
  cases op with
  | prim => trivial
  | lin c d ts =>
    change x i * Int.cast d = Int.cast c + C.dot x ts at h
    change Int.cast d * x i = Int.cast c + K.dotList x ts
    rw [dotEq]; grind only
  | mul u v =>
    change x i * Int.cast S = x u * x v at h
    change Int.cast S * x i = x u * x v
    grind only
  | div u v =>
    change x i * x v = x u * Int.cast S at h
    change x i * x v = Int.cast S * x u
    grind only
  | pos u =>
    change (x i = 0 ∧ x u ≤ 0) ∨ (x i = x u ∧ 0 ≤ x u) at h
    change (0 ≤ x u → x i = x u) ∧ (x u ≤ 0 → x i = 0)
    grind only

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem modelSound {m : Model} {x : Nat → R} (h : Algebra m x) :
    K.ModelSatisfied (octModel m) x := by
  constructor
  · intro j o hj
    change Leaf4OctTreeKernel.OctTree.get (tab _) j = some o at hj
    rw [getTab] at hj
    split at hj <;> try contradiction
    obtain ⟨old,ho,rfl⟩ := Option.map_eq_some_iff.mp hj
    exact opSound (h.op j old ho)
  · intro j r hj
    change Leaf4OctTreeKernel.OctTree.get (tab _) j = some r at hj
    rw [getTab] at hj
    split at hj <;> try contradiction
    obtain ⟨old,ho,rfl⟩ := Option.map_eq_some_iff.mp hj
    change K.dotList x old.terms ≤ Int.cast (old.rhs*S)
    rw [dotEq]; exact h.row j old ho

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem boxSound {b : Packed} {x : Nat → R} (h : C.InBox b.read x) :
    K.InBox (octBox b) x := by
  intro j i hj
  change Leaf4OctTreeKernel.OctTree.get (tab _) j = some i at hj
  rw [getTab] at hj
  split at hj <;> try contradiction
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hj
  exact h j v hv

/-- Bytecode is just data: the two low bits of a non-static reference select a facet. -/
def decode : Nat → Nat → K.Dual
  | 0,_ => []
  | n+1,w =>
    let ref := w%4096
    let a : K.RowRef := if ref<512 then .stat ref else
      .facet ((ref-512)/4) (match ref%4 with | 0 => .ll | 1 => .uu | 2 => .lu | _ => .ul)
    (a,Int.ofNat ((w/4096)%4503599627370496)) :: decode n (w >>> 64)

structure Shot where
  col : Nat
  upper : Bool
  bound : Int
  weights : K.Dual

def Shot.coeff (s : Shot) : Int := if s.upper then -1677721600000000 else 1677721600000000
def Shot.row (s : Shot) : K.Row := ⟨[(s.col,s.coeff)],s.coeff*s.bound⟩
def Shot.withOpposite (s : Shot) (m : K.Model) : K.Model :=
  {m with rows := Leaf4OctTreeKernel.OctTree.set m.rows 511 s.row}
def Shot.check (m : K.Model) (e : K.Box) (s : Shot) : Bool :=
  K.verifyLeafCert (s.withOpposite m) e (.farkas [] ((.stat 511,1)::s.weights))
def Shot.Holds (x : Nat → R) (s : Shot) : Prop :=
  if s.upper then x s.col ≤ Int.cast s.bound else Int.cast s.bound ≤ x s.col

private theorem shotSound {m : K.Model} {e : K.Box} {s : Shot} {x : Nat → R}
    (hm : K.ModelSatisfied m x) (hb : K.InBox e x) (hv : s.check m e = true) : s.Holds x := by
  apply Classical.byContradiction
  intro hn
  apply K.verifyLeafCert_sound hv ⟨x,hb,hm.1,?_⟩
  intro j r hj
  change Leaf4OctTreeKernel.OctTree.get (Leaf4OctTreeKernel.OctTree.set m.rows 511 s.row) j = some r at hj
  rw [Leaf4OctTreeKernel.OctTree.get_set _ _ (by decide)] at hj
  split at hj
  · cases hj
    change Int.cast s.coeff * x s.col + 0 ≤ Int.cast (s.coeff*s.bound)
    rw [Ring.intCast_mul]
    cases h : s.upper <;> simp only [Shot.coeff,Shot.Holds,h,Bool.false_eq_true,↓reduceIte] at * <;>
      grind only
  · exact hm.2 j r hj

def Cmp (up : Bool) (a b : Int) : Bool := if up then decide (a ≤ b) else decide (b ≤ a)

def side (b : Packed) (ss : List Shot) (j : Nat) (up : Bool) (v : Int) : Bool :=
  ((b.read j).any fun i => Cmp up (if up then i.2 else i.1) v) ||
  ss.any fun s => s.col == j && s.upper == up && Cmp up s.bound v

def fits (b out : Packed) (ss : List Shot) : Bool :=
  (List.range out.size).all fun j => (out.read j).all fun i =>
    side b ss j false i.1 && side b ss j true i.2

private theorem castMono {a b : Int} (h : a ≤ b) : (Int.cast a : R) ≤ Int.cast b := by
  have hp := OrderedRing.nonneg_intCast_of_nonneg (R := R) (b-a) (by omega)
  rw [Ring.intCast_sub] at hp; grind only

private theorem sideSound {b : Packed} {ss : List Shot} {j : Nat} {v : Int} {x : Nat → R}
    (hb : C.InBox b.read x) (hs : ∀ s ∈ ss, s.Holds x)
    (up : Bool) (ok : side b ss j up v = true) :
    if up then x j ≤ Int.cast v else Int.cast v ≤ x j := by
  obtain h|h := Bool.or_eq_true_iff.mp ok
  · cases hh : b.read j with
    | none => simp [hh] at h
    | some i =>
      have hi := hb j i hh
      cases up
      · simp [hh,Cmp] at h; exact Std.le_trans (castMono h) hi.1
      · simp [hh,Cmp] at h; exact Std.le_trans hi.2 (castMono h)
  · obtain ⟨s,hm,hw⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq] at hw
    obtain ⟨⟨hc,hu⟩,hv⟩ := hw
    have hh := hs s hm
    cases up
    · simp [Cmp] at hv; simp [Shot.Holds,hu,hc] at hh
      exact Std.le_trans (castMono hv) hh
    · simp [Cmp] at hv; simp [Shot.Holds,hu,hc] at hh
      exact Std.le_trans hh (castMono hv)

def Excludes (m : Model) (b : Packed) : Prop :=
  ∀ {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (x : Nat → R), Algebra m x → C.InBox b.read x → False

theorem closeOct {m : Model} {b e : Packed} {om : K.Model} {w : K.Dual}
    (hm : om = octModel m) (he : envelopeOK m b e = true)
    (hw : K.verifyLeafCert om (octBox e) (.farkas [] w) = true) : Excludes m b := by
  intro R _ _ _ _ _ _ x hr hb
  subst om
  exact K.verifyLeafCert_sound hw ⟨x,boxSound (envelope_sound hr hb he),modelSound hr⟩

theorem narrowOct {m : Model} {b e out : Packed} {om : K.Model} {ss : List Shot}
    (hm : om = octModel m) (he : envelopeOK m b e = true)
    (hw : ss.all (Shot.check om (octBox e)) = true) (hc : fits b out ss = true)
    (tail : Excludes m out) : Excludes m b := by
  intro R _ _ _ _ _ _ x hr hb
  subst om
  have env := boxSound (envelope_sound hr hb he)
  have hss (s : Shot) (hs : s ∈ ss) : s.Holds x :=
    shotSound (modelSound hr) env (List.all_eq_true.mp hw s hs)
  apply tail x hr
  intro j i hj
  have hsize : j < out.size := by
    by_cases h : j < out.size
    · exact h
    · simp [Packed.read,h] at hj
  have h := List.all_eq_true.mp hc j (List.mem_range.mpr hsize)
  simp only [hj,Option.all_some,Bool.and_eq_true] at h
  exact ⟨sideSound hb hss false h.1,sideSound hb hss true h.2⟩

theorem forkOct {m : Model} {b l r : Packed} {j : Nat} {v : Int}
    (hl : covers (splitBox b j v false) l = true) (hr : covers (splitBox b j v true) r = true)
    (lh : Excludes m l) (rh : Excludes m r) : Excludes m b := by
  intro R _ _ _ _ _ _ x hm hb
  rcases split_sound hb j v with h|h
  · exact lh x hm (covers_sound h hl)
  · exact rh x hm (covers_sound h hr)

theorem emptyOct {m : Model} {b : Packed} {j : Nat} {i : I} (h : b.read j = some i)
    (bad : i.2 < i.1) : Excludes m b := by
  intro R _ _ _ _ _ _ x _ hb
  exact empty_sound hb h bad

end Erdos1033.Band3Replay.OctV2
