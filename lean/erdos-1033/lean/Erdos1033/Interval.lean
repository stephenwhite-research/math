import Std

namespace Erdos1033
open Lean.Grind

structure I where
  l : Rat
  h : Rat
  deriving DecidableEq, Repr

def I.Has (r : I) (x : Rat) := r.l ≤ x ∧ x ≤ r.h
def I.point (x : Rat) : I := ⟨x,x⟩
def I.plus (a b : I) : I := ⟨a.l+b.l,a.h+b.h⟩
def I.minus (a : I) : I := ⟨-a.h,-a.l⟩
def I.times (a b : I) : I :=
  ⟨min (min (a.l*b.l) (a.h*b.l)) (min (a.l*b.h) (a.h*b.h)),
   max (max (a.l*b.l) (a.h*b.l)) (max (a.l*b.h) (a.h*b.h))⟩

private theorem linBox {a : I} {x c : Rat} {r : I} (hx : a.Has x)
    (hl : r.Has (a.l*c)) (hh : r.Has (a.h*c)) : r.Has (x*c) := by
  obtain ⟨al,au⟩ := hx
  obtain ⟨ll,lu⟩ := hl
  obtain ⟨hl,hu⟩ := hh
  by_cases k : 0 ≤ c
  · have := OrderedRing.mul_le_mul_of_nonneg_right al k
    have := OrderedRing.mul_le_mul_of_nonneg_right au k
    constructor <;> grind
  · have h : c ≤ 0 := by grind
    have := OrderedRing.mul_le_mul_of_nonpos_right al h
    have := OrderedRing.mul_le_mul_of_nonpos_right au h
    constructor <;> grind

theorem I.timesHas {a b : I} {x y : Rat} (hx : a.Has x) (hy : b.Has y) :
    (a.times b).Has (x*y) := by
  have hl : (a.times b).Has (x*b.l) := linBox hx
    (by unfold I.Has I.times; dsimp; grind) (by unfold I.Has I.times; dsimp; grind)
  have hu : (a.times b).Has (x*b.h) := linBox hx
    (by unfold I.Has I.times; dsimp; grind) (by unfold I.Has I.times; dsimp; grind)
  simpa only [Rat.mul_comm _ x] using linBox hy
    (show (a.times b).Has (b.l*x) by simpa only [Rat.mul_comm _ x] using hl)
    (show (a.times b).Has (b.h*x) by simpa only [Rat.mul_comm _ x] using hu)

private theorem invOrder {a b : Rat} (h : a ≤ b) (p : 0 < a*b) : b⁻¹ ≤ a⁻¹ := by
  have an : a ≠ 0 := by intro z; rw [z] at p; grind
  have bn : b ≠ 0 := by intro z; rw [z] at p; grind
  have ai := Field.mul_inv_cancel an
  have bi := Field.mul_inv_cancel bn
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left p).mp
  grind only

def I.recip (a : I) : Option I :=
  if a.l > 0 ∨ a.h < 0 then some ⟨a.h⁻¹,a.l⁻¹⟩ else none

theorem I.recipHas {a r : I} {x : Rat} (hx : a.Has x) (h : a.recip = some r) :
    r.Has x⁻¹ := by
  obtain ⟨lo,hi⟩ := hx
  unfold I.recip at h
  split at h
  next sign =>
    cases h
    rcases sign with pos | neg
    · exact ⟨invOrder hi (OrderedRing.mul_pos (by grind) (by grind)),
             invOrder lo (OrderedRing.mul_pos (by grind) (by grind))⟩
    · exact ⟨invOrder hi (OrderedRing.mul_pos_of_neg_of_neg (by grind) (by grind)),
             invOrder lo (OrderedRing.mul_pos_of_neg_of_neg (by grind) (by grind))⟩
  next => contradiction

inductive E where
  | lit (c : Rat) | var (i : Nat)
  | add (a b : E) | neg (a : E) | mul (a b : E) | inv (a : E)

instance : Add E := ⟨E.add⟩
instance : Neg E := ⟨E.neg⟩
instance : Sub E := ⟨fun a b => a + -b⟩
instance : Mul E := ⟨E.mul⟩
instance : Div E := ⟨fun a b => a * b.inv⟩
instance (n : Nat) : OfNat E n := ⟨.lit n⟩

def E.val (env : Nat → Rat) : E → Rat
  | .lit c => c
  | .var i => env i
  | .add a b => a.val env + b.val env
  | .neg a => -a.val env
  | .mul a b => a.val env*b.val env
  | .inv a => (a.val env)⁻¹

def E.range (env : Nat → I) : E → Option I
  | .lit c => some (.point c)
  | .var i => some (env i)
  | .add a b => return (← a.range env).plus (← b.range env)
  | .neg a => return (← a.range env).minus
  | .mul a b => return (← a.range env).times (← b.range env)
  | .inv a => do (← a.range env).recip

theorem E.sound (e : E) {v : Nat → Rat} {w : Nat → I} (hw : ∀ i, (w i).Has (v i))
    {r : I} (hr : e.range w = some r) : r.Has (e.val v) := by
  induction e generalizing r with
  | lit c => simp [E.range] at hr; subst r; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | var i => simp [E.range] at hr; subst r; exact hw i
  | add a b ia ib =>
    cases ha : a.range w <;> cases hb : b.range w <;> simp [E.range,ha,hb] at hr
    subst r; obtain ⟨al,ah⟩ := ia ha; obtain ⟨bl,bh⟩ := ib hb
    constructor <;> dsimp [E.val,I.plus] <;> grind
  | neg a ia =>
    cases ha : a.range w <;> simp [E.range,ha] at hr
    subst r; obtain ⟨al,ah⟩ := ia ha
    constructor <;> dsimp [E.val,I.minus] <;> grind
  | mul a b ia ib =>
    cases ha : a.range w <;> cases hb : b.range w <;> simp [E.range,ha,hb] at hr
    subst r; exact I.timesHas (ia ha) (ib hb)
  | inv a ia =>
    cases ha : a.range w <;> simp [E.range,ha] at hr
    exact I.recipHas (ia ha) hr

def E.within (e : E) (w : Nat → I) (l h : Rat) : Bool :=
  match e.range w with
  | some r => decide (l ≤ r.l ∧ r.h ≤ h)
  | none => false

theorem E.bounds (e : E) {v : Nat → Rat} {w : Nat → I} (hw : ∀ i, (w i).Has (v i))
    {l h : Rat} (ok : e.within w l h = true) : l ≤ e.val v ∧ e.val v ≤ h := by
  cases he : e.range w <;> simp [E.within,he] at ok
  obtain ⟨h1,h2⟩ := e.sound hw he
  grind

end Erdos1033
