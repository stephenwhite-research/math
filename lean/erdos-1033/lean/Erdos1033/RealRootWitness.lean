import Erdos1033.MinimalPoly
import Erdos1033.FiniteGraphMoments
import Erdos1033.EndToEndBridgeV2

/-! The rational completion, its least-upper-bound property, polynomial IVT,
and the butterfly root. A name is a rational net indexed by positive rational
precisions tending to zero. Quotient equality identifies precisely the names
whose distance tends to zero. -/

set_option autoImplicit false
set_option Elab.async false

noncomputable section
open Lean.Grind Classical
namespace Erdos1033

namespace RealConstruction

section Estimates
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

private def mag (x : K) : K := if 0 ≤ x then x else -x

private theorem mag_pos (x : K) : 0 ≤ mag x := by unfold mag; split <;> grind only

private theorem mag_le {x e : K} : mag x ≤ e ↔ -e ≤ x ∧ x ≤ e := by
  unfold mag; split <;> grind only

private theorem mag_neg (x : K) : mag (-x) = mag x := by
  unfold mag; split <;> split <;> grind only

private theorem mag_add (a b : K) : mag (a+b) ≤ mag a + mag b := by
  have ha := (mag_le (x := a) (e := mag a)).mp (Std.le_refl _)
  have hb := (mag_le (x := b) (e := mag b)).mp (Std.le_refl _)
  apply mag_le.mpr; grind only

private theorem mag_mul (a b : K) : mag (a*b) = mag a * mag b := by
  unfold mag
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp only [ite_eq_left ha, ite_eq_left hb, ite_eq_left (OrderedRing.mul_nonneg ha hb)]
  · have hn := OrderedRing.mul_nonneg ha (show 0 ≤ -b by grind only)
    simp only [ite_eq_left ha,ite_eq_right hb]
    split <;> grind only
  · have hn := OrderedRing.mul_nonneg (show 0 ≤ -a by grind only) hb
    simp only [ite_eq_right ha,ite_eq_left hb]
    split <;> grind only
  · have hn := OrderedRing.mul_nonneg (show 0 ≤ -a by grind only) (show 0 ≤ -b by grind only)
    simp only [ite_eq_right ha,ite_eq_right hb]
    split <;> grind only

private theorem product_error {a b c d A D t : K}
    (ha : mag a ≤ A) (hd : mag d ≤ D) (hac : mag (a-c) ≤ t) (hbd : mag (b-d) ≤ t) :
    mag (a*b-c*d) ≤ (A+D)*t := by
  have ht : 0 ≤ t := Std.le_trans (mag_pos _) hac
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hbd (mag_pos a)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right ha ht
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hac (mag_pos d)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hd ht
  have h := mag_add (a*(b-d)) ((a-c)*d)
  rw [mag_mul a, mag_mul (a-c)] at h
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by grind only]
  grind +distrib only

end Estimates

private abbrev Precision := {q : Rat // 0 < q}
private abbrev Net := Precision → Rat
private def Tail (P : Precision → Precision → Prop) : Prop :=
  ∃ d : Precision, ∀ i j : Precision, i.val ≤ d.val → j.val ≤ d.val → P i j

private def smaller (i j : Precision) : Precision :=
  ⟨min i.val j.val, by have := i.property; have := j.property; grind⟩

private theorem tail_all {P : Precision → Precision → Prop} (h : ∀ i j, P i j) : Tail P :=
  ⟨⟨1,by decide⟩,fun i j _ _ => h i j⟩

private theorem tail_map {P Q : Precision → Precision → Prop}
    (h : Tail P) (hq : ∀ i j, P i j → Q i j) : Tail Q := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun i j hi hj => hq i j (hd i j hi hj)⟩

private theorem tail_pair {P Q : Precision → Precision → Prop}
    (hp : Tail P) (hq : Tail Q) : Tail (fun i j => P i j ∧ Q i j) := by
  obtain ⟨d,hd⟩ := hp; obtain ⟨e,he⟩ := hq
  refine ⟨smaller d e, fun i j hi hj => ?_⟩
  change _ ≤ min _ _ at hi hj
  exact ⟨hd i j (by grind) (by grind),he i j (by grind) (by grind)⟩

private theorem tail_swap {P : Precision → Precision → Prop} (h : Tail P) :
    Tail (fun i j => P j i) := by
  obtain ⟨d,hd⟩ := h; exact ⟨d,fun i j hi hj => hd j i hj hi⟩

private theorem tail_diag {P : Precision → Precision → Prop} (h : Tail P) :
    Tail (fun _ j => P j j) := by
  obtain ⟨d,hd⟩ := h; exact ⟨d,fun _ j _ hj => hd j j hj hj⟩

private theorem tail_some {P : Precision → Precision → Prop} (h : Tail P) :
    ∃ i, P i i := by
  obtain ⟨d,hd⟩ := h; exact ⟨d,hd d d (Std.le_refl _) (Std.le_refl _)⟩

-- Independent indices make `Weak f f` the Cauchy condition, not a tautology.
private def Weak (f g : Net) : Prop :=
  ∀ e : Rat, 0 < e → Tail (fun i j => f i ≤ g j + e)

private theorem weak_trans {f g h : Net} (a : Weak f g) (b : Weak g h) : Weak f h := by
  intro e he
  have he' : 0 < e/2 := by grind only
  exact tail_map (tail_pair (a _ he') (tail_diag (b _ he'))) (by
    intro i j ⟨h₁,h₂⟩; grind only)

private abbrev Close (f g : Net) := Weak f g ∧ Weak g f
private structure Name where
  v : Net
  c : Weak v v

private instance nameSetoid : Setoid Name where
  r f g := Close f.v g.v
  iseqv := ⟨fun f => ⟨f.c,f.c⟩, fun h => h.symm,
    fun h k => ⟨weak_trans h.1 k.1,weak_trans k.2 h.2⟩⟩

private theorem ball_of_close {f g : Net} (h : Close f g) (e : Rat) (he : 0 < e) :
    Tail (fun i j => mag (f i-g j) ≤ e) :=
  tail_map (tail_pair (h.1 e he) (tail_swap (h.2 e he))) (by
    intro i j ⟨h₁,h₂⟩; apply mag_le.mpr; grind only)

private theorem weak_of_ball {f g : Net}
    (h : ∀ e : Rat, 0 < e → Tail (fun i j => mag (f i-g j) ≤ e)) : Weak f g := by
  intro e he
  exact tail_map (h e he) (by
    intro i j hij; obtain ⟨_,hu⟩ := mag_le.mp hij; grind only)

private theorem bounded (f : Name) : ∃ A : Rat, 0 < A ∧ Tail (fun i _ => mag (f.v i) ≤ A) := by
  obtain ⟨d,hd⟩ := ball_of_close ⟨f.c,f.c⟩ 1 (by decide)
  refine ⟨mag (f.v d)+1,by have := mag_pos (f.v d); grind only,d,?_⟩
  intro i _ hi _
  obtain ⟨hl,hu⟩ := mag_le.mp (hd i d hi (Std.le_refl _))
  have := (mag_le (x := f.v d) (e := mag (f.v d))).mp (Std.le_refl _)
  apply mag_le.mpr; grind only

private theorem add_weak {f g h k : Net} (a : Weak f g) (b : Weak h k) :
    Weak (fun i => f i+h i) (fun j => g j+k j) := by
  intro e he
  have he' : 0 < e/2 := by grind only
  exact tail_map (tail_pair (a _ he') (b _ he')) (by
    intro i j ⟨h₁,h₂⟩; dsimp at *; grind only)

private theorem neg_weak {f g : Net} (a : Weak f g) :
    Weak (fun i => -g i) (fun j => -f j) := by
  intro e he
  exact tail_map (tail_swap (a _ he)) (by intro i j h; dsimp at *; grind only)

private theorem mul_weak {f g h k : Name} (a : Close f.v g.v) (b : Close h.v k.v) :
    Weak (fun i => f.v i*h.v i) (fun j => g.v j*k.v j) := by
  obtain ⟨A,hA,hf⟩ := bounded f
  obtain ⟨D,hD,hk⟩ := bounded k
  apply weak_of_ball
  intro e he
  let t := e/(A+D)
  have pos : 0 < A+D := by grind only
  have ht : 0 < t := (Rat.lt_div_iff pos).mpr (by grind only)
  have ht' : (A+D)*t = e := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt pos)
  exact tail_map (tail_pair (tail_pair hf (tail_swap hk))
    (tail_pair (ball_of_close a t ht) (ball_of_close b t ht))) (by
      intro i j ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ht' ▸ product_error h₁ h₂ h₃ h₄)

private def constN (q : Rat) : Name :=
  ⟨fun _ => q,fun _ he => tail_all (by intros; grind only)⟩
private def addN (a b : Name) : Name := ⟨_,add_weak a.c b.c⟩
private def negN (a : Name) : Name := ⟨_,neg_weak a.c⟩
private def mulN (a b : Name) : Name := ⟨_,mul_weak (f := a) (g := a) (h := b) (k := b)
  ⟨a.c,a.c⟩ ⟨b.c,b.c⟩⟩

end RealConstruction

open RealConstruction

/-- Real numbers as the Cauchy completion of the rational numbers. -/
def Real1033 : Type := Quotient nameSetoid

namespace Real1033

private abbrev mk (a : Name) : Real1033 := Quotient.mk nameSetoid a

/-- Embed a rational as a constant name. -/
def rat (q : Rat) : Real1033 := mk (constN q)

private theorem same {a b : Name} (h : ∀ i, a.v i = b.v i) : mk a = mk b := by
  obtain ⟨a,ha⟩ := a; obtain ⟨b,hb⟩ := b
  have : a = b := funext h
  cases this; rfl

instance : Add Real1033 where
  add x y := Quotient.liftOn₂ x y (fun a b => mk (addN a b))
    (fun _ _ _ _ h k => Quotient.sound ⟨add_weak h.1 k.1,add_weak h.2 k.2⟩)
instance : Neg Real1033 where
  neg x := Quotient.liftOn x (fun a => mk (negN a))
    (fun _ _ h => Quotient.sound ⟨neg_weak h.2,neg_weak h.1⟩)
instance : Mul Real1033 where
  mul x y := Quotient.liftOn₂ x y (fun a b => mk (mulN a b))
    (fun _ _ _ _ h k => Quotient.sound ⟨mul_weak h k,mul_weak h.symm k.symm⟩)

instance : Sub Real1033 := ⟨fun x y => x + -y⟩
instance : NatCast Real1033 := ⟨fun n => rat n⟩
instance (n : Nat) : OfNat Real1033 n := ⟨rat n⟩
instance : IntCast Real1033 := ⟨fun n => rat n⟩
instance : SMul Nat Real1033 := ⟨fun n a => rat n * a⟩
instance : SMul Int Real1033 := ⟨fun n a => rat n * a⟩
instance : HPow Real1033 Nat Real1033 :=
  ⟨fun a n => Nat.rec 1 (fun _ b => b*a) n⟩

instance instCommRing : CommRing Real1033 where
  add_zero a := Quotient.inductionOn a fun x => same (fun i => Rat.add_zero (x.v i))
  add_comm a b := Quotient.inductionOn₂ a b fun x y => same (fun i => Rat.add_comm (x.v i) (y.v i))
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    same (fun i => Rat.add_assoc (x.v i) (y.v i) (z.v i))
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => same (fun i => Rat.mul_comm (x.v i) (y.v i))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    same (fun i => Rat.mul_assoc (x.v i) (y.v i) (z.v i))
  mul_one a := Quotient.inductionOn a fun x => same (fun i => Rat.mul_one (x.v i))
  one_mul a := Quotient.inductionOn a fun x => same (fun i => Rat.one_mul (x.v i))
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z =>
    same (fun i => Rat.mul_add (x.v i) (y.v i) (z.v i))
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z =>
    same (fun i => Rat.add_mul (x.v i) (y.v i) (z.v i))
  zero_mul a := Quotient.inductionOn a fun x => same (fun i => Rat.zero_mul (x.v i))
  mul_zero a := Quotient.inductionOn a fun x => same (fun i => Rat.mul_zero (x.v i))
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := congrArg rat (Rat.natCast_add n 1)
  neg_add_cancel a := Quotient.inductionOn a fun x => same (fun i => Rat.neg_add_cancel (x.v i))
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n a := Quotient.inductionOn a fun x => same (fun i =>
    show ((-n : Int) : Rat)*x.v i = -((n : Rat)*x.v i) by rw [Rat.intCast_neg,Rat.neg_mul])
  intCast_neg n := congrArg rat (Rat.intCast_neg n)

instance : LE Real1033 where
  le x y := Quotient.liftOn₂ x y (fun a b => Weak a.v b.v)
    (fun _ _ _ _ h k => propext
      ⟨fun w => weak_trans h.2 (weak_trans w k.1),fun w => weak_trans h.1 (weak_trans w k.2)⟩)
instance : LT Real1033 := ⟨fun x y => ¬ y ≤ x⟩

private def Gap (f g : Net) : Prop :=
  ∃ e : Rat, 0 < e ∧ Tail (fun i j => f i+e ≤ g j)

-- A failed weak comparison produces a uniform positive gap on a smaller tail.
private theorem gap_of_lt {a b : Name} (h : mk a < mk b) : Gap a.v b.v := by
  change ¬ Weak b.v a.v at h
  apply Classical.byContradiction
  intro hn
  apply h
  intro e he
  have he' : 0 < e/4 := by grind only
  obtain ⟨d,hd⟩ := tail_pair (a.c _ he') (b.c _ he')
  refine ⟨d,fun i j hi hj => ?_⟩
  apply Classical.byContradiction
  intro hbad
  apply hn
  refine ⟨e/2,by grind only,d,fun k l hk hl => ?_⟩
  have h₁ := (hd k j hk hj).1
  have h₂ := (hd i l hi hl).2
  grind only

private theorem lt_of_gap {a b : Name} (h : Gap a.v b.v) : mk a < mk b := by
  change ¬ Weak b.v a.v
  obtain ⟨e,he,h⟩ := h
  intro hw
  obtain ⟨i,h₁,h₂⟩ := tail_some (tail_pair h (hw (e/2) (by grind only)))
  grind only

private theorem weak_of_gap {a b : Name} (h : Gap a.v b.v) : Weak a.v b.v := by
  obtain ⟨d,hd,h⟩ := h
  intro e he
  exact tail_map h (by intro i j hij; grind only)

private theorem weak_diag {a b : Name} (h : Tail (fun i _ => a.v i ≤ b.v i)) :
    Weak a.v b.v := by
  intro e he
  exact tail_map (tail_pair h (b.c e he)) (by intro i j ⟨h₁,h₂⟩; grind only)

private theorem gap_diag {a b : Name} {r : Rat} (hr : 0 < r)
    (h : Tail (fun i _ => a.v i+r ≤ b.v i)) : Gap a.v b.v := by
  refine ⟨r/2,by grind only,?_⟩
  exact tail_map (tail_pair h (b.c (r/2) (by grind only))) (by
    intro i j ⟨h₁,h₂⟩; grind only)

instance instLinearOrder : Std.IsLinearOrder Real1033 where
  le_refl x := Quotient.inductionOn x fun a => a.c
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ => weak_trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h k => Quotient.sound ⟨h,k⟩
  le_total x y := Quotient.inductionOn₂ x y fun a b => by
    by_cases h : mk a ≤ mk b
    · exact Or.inl h
    · exact Or.inr (weak_of_gap (gap_of_lt (a := b) (b := a) h))

instance instLawfulOrderLT : Std.LawfulOrderLT Real1033 where
  lt_iff x y := by
    change (¬ y ≤ x) ↔ x ≤ y ∧ ¬ y ≤ x
    have := Std.le_total (a := x) (b := y); grind only

/-- The embedding preserves and reflects strict order. -/
theorem rat_lt {a b : Rat} : rat a < rat b ↔ a < b := by
  constructor
  · intro h
    obtain ⟨e,he,hg⟩ := gap_of_lt h
    obtain ⟨i,hi⟩ := tail_some hg
    change a+e ≤ b at hi; grind only
  · intro h
    apply lt_of_gap
    exact ⟨b-a,by grind only,tail_all (by intro i j; change a+(b-a) ≤ b; grind only)⟩

private theorem left_strict {a b c : Name} (hab : mk a < mk b) (hc : rat 0 < mk c) :
    mk c * mk a < mk c * mk b := by
  obtain ⟨r,hr,h₁⟩ := gap_of_lt hab
  obtain ⟨s,hs,h₂⟩ := gap_of_lt hc
  apply lt_of_gap (a := mulN c a) (b := mulN c b)
  apply gap_diag (Rat.mul_pos hr hs)
  obtain ⟨d,hd⟩ := tail_pair h₁ h₂
  refine ⟨d,fun i _ hi _ => ?_⟩
  obtain ⟨h₁',h₂'⟩ := hd i i hi hi
  change a.v i+r ≤ b.v i at h₁'
  change 0+s ≤ c.v i at h₂'
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (show s ≤ c.v i by grind only)
    (show 0 ≤ r by grind only)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left (show r ≤ b.v i-a.v i by grind only)
    (show 0 ≤ c.v i by grind only)
  change c.v i*a.v i+r*s ≤ c.v i*b.v i
  grind +distrib only

instance instOrderedRing : OrderedRing Real1033 where
  zero_lt_one := rat_lt.mpr (by decide)
  add_le_left_iff := by
    intro x y z
    induction x,y,z using Quotient.inductionOn₃ with
    | _ a b c =>
      constructor
      · intro h; exact add_weak h c.c
      · intro h e he
        change Weak (addN a c).v (addN b c).v at h
        have he' : 0 < e/2 := by grind only
        exact tail_map (tail_pair (h _ he') (tail_swap (c.c _ he'))) (by
          intro i j ⟨h₁,h₂⟩
          change a.v i+c.v i ≤ b.v j+c.v j+e/2 at h₁
          change c.v j ≤ c.v i+e/2 at h₂
          grind only)
  mul_lt_mul_of_pos_left := by
    intro x y z; exact Quotient.inductionOn₃ x y z fun _ _ _ => left_strict
  mul_lt_mul_of_pos_right := by
    intro x y z h hz
    rw [CommSemiring.mul_comm x,CommSemiring.mul_comm y]
    revert h hz
    exact Quotient.inductionOn₃ x y z fun _ _ _ => left_strict

private theorem eq_diag {a b : Name} (h : Tail (fun i _ => a.v i = b.v i)) : mk a = mk b :=
  Std.le_antisymm (weak_diag (tail_map h (fun _ _ h => Std.le_of_eq h)))
    (weak_diag (tail_map h (fun _ _ h => Std.le_of_eq h.symm)))

private theorem nonzero_of_bound {r x : Rat} (hr : 0 < r) (hx : r ≤ mag x) : x ≠ 0 := by
  intro h; rw [h] at hx
  have : mag (0 : Rat) = 0 := by unfold mag; split <;> grind only
  grind only

private theorem inverse_error {x y r e : Rat} (hr : 0 < r)
    (hx : r ≤ mag x) (hy : r ≤ mag y) (h : mag (x-y) ≤ e*(r*r)) :
    mag (x⁻¹-y⁻¹) ≤ e := by
  have ix := Field.mul_inv_cancel (nonzero_of_bound hr hx)
  have iy := Field.mul_inv_cancel (nonzero_of_bound hr hy)
  have hid : (x⁻¹-y⁻¹)*(x*y) = -(x-y) := by
    calc _ = (x*x⁻¹)*y-(y*y⁻¹)*x := by grind only
         _ = _ := by rw [ix,iy]; grind only
  have hm := congrArg mag hid
  rw [mag_mul,mag_mul,mag_neg] at hm
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hx (show 0 ≤ r by grind only)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hy (mag_pos x)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans h₁ h₂) (mag_pos (x⁻¹-y⁻¹))
  exact Rat.le_of_mul_le_mul_right (by grind only) (Rat.mul_pos hr hr)

private theorem inverse_exists (x : Real1033) (hne : x ≠ 0) : ∃ b, x*b = 1 := by
  induction x using Quotient.inductionOn with
  | _ a =>
    have away : ∃ r : Rat, 0 < r ∧ Tail (fun i _ => r ≤ mag (a.v i)) := by
      rcases Std.lt_trichotomy (0 : Real1033) (mk a) with h | h | h
      · obtain ⟨r,hr,hg⟩ := gap_of_lt (a := constN 0) h
        exact ⟨r,hr,tail_map (tail_swap hg) (by
          intro i j hh; change 0+r ≤ a.v i at hh; unfold mag; split <;> grind only)⟩
      · exact False.elim (hne h.symm)
      · obtain ⟨r,hr,hg⟩ := gap_of_lt (b := constN 0) h
        exact ⟨r,hr,tail_map hg (by
          intro i j hh; change a.v i+r ≤ 0 at hh; unfold mag; split <;> grind only)⟩
    obtain ⟨r,hr,haway⟩ := away
    let b : Name := ⟨fun i => (a.v i)⁻¹, by
      apply weak_of_ball
      intro e he
      have hδ := Rat.mul_pos he (Rat.mul_pos hr hr)
      exact tail_map (tail_pair (tail_pair haway (tail_swap haway))
        (ball_of_close ⟨a.c,a.c⟩ _ hδ)) (by
          intro i j ⟨⟨h₁,h₂⟩,h₃⟩
          exact inverse_error hr h₁ h₂ h₃)⟩
    refine ⟨mk b,eq_diag (a := mulN a b) (b := constN 1) ?_⟩
    exact tail_map haway (fun _ _ h => Field.mul_inv_cancel (nonzero_of_bound hr h))

instance : Inv Real1033 := ⟨fun x => if h : x = 0 then 0 else (inverse_exists x h).choose⟩
instance : Div Real1033 := ⟨fun x y => x * y⁻¹⟩
instance : HPow Real1033 Int Real1033 :=
  ⟨fun x n => match n with | .ofNat k => x^k | .negSucc k => (x^(k+1))⁻¹⟩

private theorem inverse_zero : (0 : Real1033)⁻¹ = 0 := dite_eq_left rfl
private theorem times_inverse {x : Real1033} (hx : x ≠ 0) : x*x⁻¹ = 1 := by
  change x*(if h : x = 0 then 0 else _) = _
  rw [dite_eq_right hx]; exact (inverse_exists x hx).choose_spec

private theorem one_not_zero : (1 : Real1033) ≠ 0 := by
  have h : (0 : Real1033) < 1 := rat_lt.mpr (by decide)
  grind only

private theorem inverse_one : (1 : Real1033)⁻¹ = 1 := by
  have h := times_inverse one_not_zero; rwa [Semiring.one_mul] at h

private theorem inverse_twice (x : Real1033) : (x⁻¹)⁻¹ = x := by
  by_cases hx : x = 0
  · rw [hx,inverse_zero,inverse_zero]
  have h := times_inverse hx
  have hi : x⁻¹ ≠ 0 := by intro hh; rw [hh,Semiring.mul_zero] at h; exact one_not_zero h.symm
  have hh := times_inverse hi
  calc (x⁻¹)⁻¹ = (x*x⁻¹)*(x⁻¹)⁻¹ := by rw [h,Semiring.one_mul]
       _ = x := by rw [Semiring.mul_assoc,hh,Semiring.mul_one]

instance instField : Field Real1033 where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := Ne.symm one_not_zero
  inv_zero := inverse_zero
  mul_inv_cancel := times_inverse
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x n := by
    cases n with
    | ofNat n => cases n with
                 | zero => exact inverse_one.symm
                 | succ k => rfl
    | negSucc k => exact (inverse_twice (x^(k+1))).symm

/-- Every nonempty open interval contains an embedded rational. -/
theorem rational_between {x y : Real1033} (hxy : x < y) : ∃ q : Rat, x < rat q ∧ rat q < y := by
  induction x,y using Quotient.inductionOn₂ with
  | _ a b =>
    obtain ⟨e,he,hg⟩ := gap_of_lt hxy
    have he' : 0 < e/4 := by grind only
    obtain ⟨d,hd⟩ := tail_pair hg (a.c _ he')
    let q := a.v d+e/2
    refine ⟨q,lt_of_gap ⟨e/4,he',d,?_⟩,lt_of_gap ⟨e/4,he',d,?_⟩⟩
    · intro i j hi _
      have h := (hd i d hi (Std.le_refl _)).2
      change a.v i+e/4 ≤ a.v d+e/2
      grind only
    · intro i j _ hj
      have h := (hd d j (Std.le_refl _) hj).1
      change a.v d+e/2+e/4 ≤ b.v j
      grind only

private theorem rational_bounds (x : Real1033) :
    ∃ a b : Rat, rat a < x ∧ x < rat b := by
  induction x using Quotient.inductionOn with
  | _ f =>
    obtain ⟨A,_,hA⟩ := bounded f
    refine ⟨-A-1,A+1,lt_of_gap ⟨1,by decide,?_⟩,lt_of_gap ⟨1,by decide,?_⟩⟩
    · exact tail_map (tail_swap hA) (by
        intro i j h; obtain ⟨hl,hu⟩ := mag_le.mp h; change -A-1+1 ≤ f.v j; grind only)
    · exact tail_map hA (by
        intro i j h; obtain ⟨hl,hu⟩ := mag_le.mp h; change f.v i+1 ≤ A+1; grind only)

private theorem rational_grid {L : Rat → Prop} (lo : ∃ a, L a) (hi : ∃ b, ¬L b)
    (down : ∀ {a b}, a ≤ b → L b → L a) (e : Precision) : ∃ q, L q ∧ ¬L (q+e.val) := by
  apply Classical.byContradiction
  intro hn
  have step (q : Rat) (h : L q) : L (q+e.val) := by
    apply Classical.byContradiction; intro h'; exact hn ⟨q,h,h'⟩
  obtain ⟨a,ha⟩ := lo; obtain ⟨b,hb⟩ := hi
  have march (n : Nat) : L (a+(n : Rat)*e.val) := by
    induction n with
    | zero => change L (a+0*e.val); simpa only [Rat.zero_mul,Rat.add_zero] using ha
    | succ n ih =>
      have h := step _ ih
      rw [show (↑(n+1) : Rat) = (n : Rat)+1 from Rat.natCast_add n 1]
      rw [show a+((n : Rat)+1)*e.val = (a+(n : Rat)*e.val)+e.val by grind only]
      exact h
  let t := (b-a)/e.val
  let n := t.ceil.toNat
  have hint : t.ceil ≤ (n : Int) := by dsimp [n]; omega
  have hcast : t ≤ (n : Rat) :=
    Std.le_trans (Rat.le_ceil (x := t)) (Rat.intCast_le_intCast.mpr hint)
  have he := e.property
  have hm := OrderedRing.mul_le_mul_of_nonneg_right hcast (Std.le_of_lt he)
  have heq : t*e.val = b-a := Rat.div_mul_cancel (Rat.ne_of_gt he)
  exact hb (down (by grind only : b ≤ a+(n : Rat)*e.val) (march n))

/-- Dedekind completeness: every nonempty bounded-above subset has a least upper bound. -/
theorem least_upper_bound (S : Real1033 → Prop) (nonempty : ∃ x, S x)
    (boundedAbove : ∃ u, ∀ x, S x → x ≤ u) :
    ∃ s, (∀ x, S x → x ≤ s) ∧ (∀ u, (∀ x, S x → x ≤ u) → s ≤ u) := by
  let L (q : Rat) := ∃ x, S x ∧ rat q < x
  have down {a b : Rat} (h : a ≤ b) (hb : L b) : L a := by
    obtain ⟨x,hx,hb⟩ := hb
    by_cases hab : a = b
    · exact hab ▸ ⟨x,hx,hb⟩
    · exact ⟨x,hx,Std.lt_trans (rat_lt.mpr (Rat.lt_of_le_of_ne h hab)) hb⟩
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨l,_,hl,_⟩ := rational_bounds x
  obtain ⟨u,hu⟩ := boundedAbove
  obtain ⟨_,v,_,hv⟩ := rational_bounds u
  have lo : ∃ a, L a := ⟨l,x,hx,hl⟩
  have hi : ∃ b, ¬L b := by
    refine ⟨v,?_⟩
    rintro ⟨y,hy,hvy⟩
    exact Std.lt_irrefl (Std.lt_of_lt_of_le (Std.lt_trans hv hvy) (hu y hy))
  -- The grid puts the top of the rational lower cut between q(i) and q(i)+i.
  let q (i : Precision) := (rational_grid lo hi down i).choose
  have spec (i : Precision) : L (q i) ∧ ¬L (q i+i.val) := (rational_grid lo hi down i).choose_spec
  have cap (i : Precision) {z : Rat} (hz : L z) : z ≤ q i+i.val := by
    apply Classical.byContradiction
    intro hn
    exact (spec i).2 (down (by grind only) hz)
  let f : Name := ⟨q,fun e he => ⟨⟨e,he⟩,fun i j _ hj => by
    have := cap j (spec i).1
    change j.val ≤ e at hj; grind only⟩⟩
  have cut (z : Rat) : rat z < mk f ↔ L z := by
    constructor
    · intro h
      obtain ⟨e,he,hg⟩ := gap_of_lt h
      obtain ⟨i,hi'⟩ := tail_some hg
      change z+e ≤ q i at hi'
      exact down (by grind only) (spec i).1
    · rintro ⟨y,hy,hzy⟩
      obtain ⟨w,hzw,hwy⟩ := rational_between hzy
      have hzw' := rat_lt.mp hzw
      have hw : L w := ⟨y,hy,hwy⟩
      have he : 0 < (w-z)/2 := by grind only
      apply lt_of_gap
      refine ⟨(w-z)/2,he,⟨(w-z)/2,he⟩,fun _ j _ hj => ?_⟩
      have hc := cap j hw
      change j.val ≤ (w-z)/2 at hj
      change z+(w-z)/2 ≤ q j
      grind only
  refine ⟨mk f,?_,?_⟩
  · intro y hy
    apply Classical.byContradiction
    intro hn
    obtain ⟨w,hsw,hwy⟩ := rational_between (show mk f < y from hn)
    exact Std.lt_irrefl (Std.lt_trans hsw ((cut w).mpr ⟨y,hy,hwy⟩))
  · intro b hb
    apply Classical.byContradiction
    intro hn
    obtain ⟨w,hbw,hws⟩ := rational_between (show b < mk f from hn)
    obtain ⟨y,hy,hwy⟩ := (cut w).mp hws
    exact Std.lt_irrefl (Std.lt_of_lt_of_le (Std.lt_trans hbw hwy) (hb y hy))

private abbrev R := Real1033
private def Continuous (f : R → R) : Prop :=
  ∀ c e, 0 < e → ∃ d, 0 < d ∧ ∀ x, mag (x-c) ≤ d → mag (f x-f c) ≤ e

private theorem common_radius {a b : R} (ha : 0 < a) (hb : 0 < b) :
    ∃ d, 0 < d ∧ d ≤ a ∧ d ≤ b := by
  rcases Std.le_total (a := a) (b := b) with h | h
  · exact ⟨a,ha,Std.le_refl _,h⟩
  · exact ⟨b,hb,h,Std.le_refl _⟩

private theorem polynomial_continuous (p : List R) : Continuous (peval p) := by
  induction p with
  | nil =>
    intro c e he
    refine ⟨1,OrderedRing.zero_lt_one,?_⟩
    intro x _
    change mag (0-0 : R) ≤ e
    apply mag_le.mpr; grind only
  | cons a p ih =>
    intro c e he
    let v := peval p c
    let A := mag c+1
    let M := A+mag v
    have hM : 0 < M := by dsimp [M,A]; have := mag_pos c; have := mag_pos v; grind only
    let t := e/M
    have ht : 0 < t := by
      change 0 < e/M
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hM)
    have hcancel : M*t = e := by
      rw [CommSemiring.mul_comm]; exact Field.div_mul_cancel (by grind only)
    obtain ⟨d,hd,hcont⟩ := ih c t ht
    obtain ⟨d',hd',hd'd,hd't⟩ := common_radius hd ht
    obtain ⟨r,hr,hrr,hr1⟩ := common_radius hd' (OrderedRing.zero_lt_one (R := R))
    refine ⟨r,hr,fun x hx => ?_⟩
    have hb : mag (peval p x-v) ≤ t := hcont x (Std.le_trans hx (Std.le_trans hrr hd'd))
    have ha : mag x ≤ A := by
      have h := mag_add (x-c) c
      rw [show x-c+c = x by grind only] at h
      dsimp [A]; grind only
    have h := product_error ha (Std.le_refl (mag v)) (Std.le_trans hx (Std.le_trans hrr hd't)) hb
    change mag ((a+x*peval p x)-(a+c*v)) ≤ e
    rw [show (a+x*peval p x)-(a+c*v) = x*peval p x-c*v by grind only]
    exact hcancel ▸ h

private theorem crossing {f : R → R} (cont : Continuous f) {a b : R}
    (hab : a < b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x, a < x ∧ x < b ∧ f x = 0 := by
  let S (x : R) := a ≤ x ∧ x ≤ b ∧ f x ≤ 0
  have hsa : S a := ⟨Std.le_refl _,Std.le_of_lt hab,Std.le_of_lt ha⟩
  obtain ⟨s,upper,least⟩ := least_upper_bound S ⟨a,hsa⟩ ⟨b,fun _ h => h.2.1⟩
  have has := upper a hsa
  have hsb := least b (fun _ h => h.2.1)
  have root : f s = 0 := by
    rcases Std.lt_trichotomy (f s) 0 with hneg | hz | hpos
    · have hsb' : s < b := by
        by_cases h : s = b
        · rw [h] at hneg; exact False.elim (Std.lt_irrefl (Std.lt_trans hneg hb))
        · exact Std.lt_of_le_of_ne hsb h
      have he : 0 < -(f s)/2 := by grind only
      obtain ⟨d,hd,hh⟩ := cont s _ he
      obtain ⟨r,hr,hrd,hrb⟩ := common_radius hd (by grind only : 0 < b-s)
      have hmag : mag ((s+r)-s) ≤ d := by apply mag_le.mpr; grind only
      have hfx := (mag_le.mp (hh (s+r) hmag)).2
      have hS : S (s+r) := ⟨by grind only,by grind only,by grind only⟩
      have hup := upper (s+r) hS
      exact False.elim (by grind only)
    · exact hz
    · have he : 0 < f s/2 := by grind only
      obtain ⟨d,hd,hh⟩ := cont s _ he
      have hsmall : ∀ x, S x → x ≤ s-d := by
        intro x hx
        have hxs := upper x hx
        have hfx := hx.2.2
        apply Classical.byContradiction
        intro hn
        have hmag : mag (x-s) ≤ d := by apply mag_le.mpr; grind only
        have hf := (mag_le.mp (hh x hmag)).1
        grind only
      have hls := least _ hsmall
      exact False.elim (by grind only)
  refine ⟨s,Std.lt_of_le_of_ne has ?_,Std.lt_of_le_of_ne hsb ?_,root⟩
  · intro h; rw [← h] at root; grind only
  · intro h; rw [h] at root; grind only

/-- Every polynomial with opposite endpoint signs has a zero strictly between them. -/
theorem polynomial_ivt : HasPolynomialIVT Real1033 := by
  intro p a b hab hm
  let f := peval p
  change f a*f b < 0 at hm
  have hc : Continuous f := polynomial_continuous p
  by_cases ha : f a < 0
  · have hb : 0 < f b := by
      apply Classical.byContradiction
      intro hn
      have h := OrderedRing.mul_nonneg (by grind only : 0 ≤ -f a) (by grind only : 0 ≤ -f b)
      grind only
    exact crossing hc hab ha hb
  · have hb : f b < 0 := by
      apply Classical.byContradiction
      intro hn
      have h := OrderedRing.mul_nonneg (by grind only : 0 ≤ f a) (by grind only : 0 ≤ f b)
      grind only
    have ha' : 0 < f a := by
      by_cases h : f a = 0
      · rw [h,Semiring.zero_mul] at hm; exact False.elim (Std.lt_irrefl hm)
      · grind only
    have hc' : Continuous (fun x => -f x) := by
      intro c e he
      obtain ⟨d,hd,h⟩ := hc c e he
      refine ⟨d,hd,fun x hx => ?_⟩
      change mag (-f x - -f c) ≤ e
      rw [show -f x - -f c = -(f x-f c) by grind only,mag_neg]
      exact h x hx
    obtain ⟨x,hax,hxb,hx⟩ := crossing hc' hab (by grind only) (by grind only)
    exact ⟨x,hax,hxb,by change f x = 0; change -f x = 0 at hx; grind only⟩

/-- A zero in the upstream 40-place butterfly window, without an IVT hypothesis. -/
def rootWitness : EndToEndBridgeV2.RootWitness Real1033 :=
  let h := EndToEndBridgeV2.rootWitness_of_hasPolynomialIVT polynomial_ivt
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2⟩

/-- The shorter decimal enclosure is strict on both ends. -/
theorem decimal_enclosure :
    (1463877226961 : Real1033)/1000000000000 < rootWitness.y₀ ∧
    rootWitness.y₀ < (1463877226962 : Real1033)/1000000000000 := by
  have h := EndToEndBridgeV2.root_cutoff_chain rootWitness.inWindow
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩

/-- Uniqueness holds even in the larger, twelve-place open interval. -/
theorem unique_in_decimal_interval {x : Real1033}
    (lo : (1463877226961 : Real1033)/1000000000000 < x)
    (hi : x < (1463877226962 : Real1033)/1000000000000) (hx : P x = 0) : x = rootWitness.y₀ := by
  have w := EndToEndBridgeV2.rootWitness_in_box rootWitness
  have xl : (7319 : R)/5000 ≤ x := by grind only
  have xu : x ≤ (7320 : R)/5000 := by grind only
  rcases Std.lt_trichotomy x rootWitness.y₀ with h | h | h
  · have hm := EndToEndBridgeV2.P_strictMono_on_box xl h w.2
    rw [hx,rootWitness.isRoot] at hm; exact False.elim (Std.lt_irrefl hm)
  · exact h
  · have hm := EndToEndBridgeV2.P_strictMono_on_box w.1 h xu
    rw [hx,rootWitness.isRoot] at hm; exact False.elim (Std.lt_irrefl hm)

/-- The unique zero in the twelve-place open interval also lies in the forty-place window. -/
theorem exists_unique_butterfly_root :
    ∃ y : Real1033, P y = 0 ∧ Leaf4UpperCutoff.ButterflyWindow y ∧
      ((1463877226961 : Real1033)/1000000000000 < y ∧ y < 1463877226962/1000000000000) ∧
      ∀ x : Real1033, 1463877226961/1000000000000 < x → x < 1463877226962/1000000000000 →
        P x = 0 → x = y :=
  ⟨rootWitness.y₀,rootWitness.isRoot,rootWitness.inWindow,decimal_enclosure,
    fun _ => unique_in_decimal_interval⟩


end Real1033
end Erdos1033
