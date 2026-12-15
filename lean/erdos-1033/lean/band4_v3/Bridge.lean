import Leaf4OctTreeKernel
import band4_v3.StepSound
import band4.Core

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band4V3

open Leaf4OctTreeKernel in
theorem step_keeps_point {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    {m : Model} {x : Nat → R} {b b' : Box} {s : Step}
    (hb : InBox b x) (hm : ModelSatisfied m x) (h : applyStep m b s = some b') :
    InBox b' x := StepProof.applyStep_sound hb hm h


open Band4Replay
namespace K
export Leaf4OctTreeKernel (OctNode OctTree Box Model Row Op Interval RowRef Dual LeafCert
  InBox ModelSatisfied dotList RowSatisfied OpSatisfied verifyLeafCert verifyLeafCert_sound)
end K

def eight {α : Type} (f : Nat → α) : K.OctNode α :=
  .node (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
private theorem get_eight {α : Type} (d : α) (f : Nat → α) {j : Nat} (h : j < 8) :
    Leaf4OctTreeKernel.OctNode.get8 d (eight f) j = f j := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def tab {α : Type} (f : Nat → Option α) : K.OctTree α :=
  eight fun a => eight fun b => eight fun c => f (64*a + 8*b + c)
private theorem get_tab {α : Type} {f : Nat → Option α} {i : Nat} {v : α}
    (h : Leaf4OctTreeKernel.OctTree.get (tab f) i = some v) : f i = some v := by
  unfold Leaf4OctTreeKernel.OctTree.get at h
  split at h
  · rename_i hi
    simp only [tab,get_eight _ _ (show i/64 < 8 by omega),
      get_eight _ _ (Nat.mod_lt _ (by decide : 0 < 8))] at h
    rwa [show 64*(i/64)+8*(i/8%8)+i%8=i by omega] at h
  · contradiction

def toOp : Op → K.Op
  | .prim => .prim
  | .lin c d ts => .lin c d ts
  | .mul i j => .mul i j
  | .div i j => .div i j
  | .pos i => .pos i
def toRow (r : C.Row Nat) : K.Row := ⟨r.terms,r.rhs*S⟩
def octModel (m : Model) : K.Model :=
  ⟨tab fun j => (m.ops.at? j).map toOp, tab fun j => (m.rows.at? j).map toRow⟩
def octBox (b : Packed) : K.Box := tab fun j => (b.read j).map fun i => ⟨i.1,i.2⟩
def ref (i : Nat) : K.RowRef :=
  match i%5 with
  | 0 => .stat (i/5) | 1 => .facet (i/5) .ll | 2 => .facet (i/5) .uu
  | 3 => .facet (i/5) .lu | _ => .facet (i/5) .ul
def dual (y : Weights) : K.Dual := y.map fun (i,w) => (ref i,(w:Int))
def close (m : Model) (e : Packed) (y : Weights) : Bool :=
  K.verifyLeafCert (octModel m) (octBox e) (.farkas [] (dual y))

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem dot_same (z : Nat → R) (ts : C.Terms Nat) : K.dotList z ts = C.dot z ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => obtain ⟨j,a⟩ := p; simp only [K.dotList,C.dot,ih]

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem octModel_sound {m : Model} {z : Nat → R} (ha : Algebra m z) :
    K.ModelSatisfied (octModel m) z := by
  constructor
  · intro j o ho
    change (tab fun i => (m.ops.at? i).map toOp).get j = some o at ho
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp (get_tab ho)
    have h := ha.op j p hp
    cases p with
    | prim => trivial
    | lin c d ts =>
      change (Int.cast d:R)*z j = Int.cast c + K.dotList z ts
      rw [dot_same]; change z j*Int.cast d = _ at h; grind only
    | mul a b =>
      change (Int.cast S:R)*z j = z a*z b
      change z j*Int.cast S = z a*z b at h; grind only
    | div a b =>
      change z j*z b = (Int.cast S:R)*z a
      change z j*z b = z a*Int.cast S at h; grind only
    | pos i =>
      change (0 ≤ z i → z j = z i) ∧ (z i ≤ 0 → z j = 0)
      rcases h with ⟨h,h'⟩|⟨h,h'⟩ <;> grind only
  · intro j r hr
    change (tab fun i => (m.rows.at? i).map toRow).get j = some r at hr
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp (get_tab hr)
    change K.dotList z p.terms ≤ Int.cast (p.rhs*S)
    rw [dot_same]; exact ha.row j p hp

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem octBox_sound {b : Packed} {z : Nat → R} (hb : C.InBox b.read z) :
    K.InBox (octBox b) z := by
  intro j i hi
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp (get_tab hi)
  exact hb j p hp

theorem close_sound {m : Model} {e : Packed} {z : Nat → R} (ha : Algebra m z)
    (he : C.InBox e.read z) {w : Weights} (hc : close m e w = true) : False :=
  K.verifyLeafCert_sound hc ⟨z,octBox_sound he,octModel_sound ha⟩

end Erdos1033.Band4V3
