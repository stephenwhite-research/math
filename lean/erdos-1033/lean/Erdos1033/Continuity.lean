import Erdos1033.Interval

namespace Erdos1033
open Lean.Grind

def Within (d x : Rat) := -d ≤ x ∧ x ≤ d

private def magnitude (a : I) := max 0 (max (-a.l) a.h)

private theorem boundedVal {r : I} {x : Rat} (h : r.Has x) : Within (magnitude r) x := by
  obtain ⟨hl,hh⟩ := h
  unfold Within magnitude
  grind

private theorem timesWithin {a b x y : Rat} (hx : Within a x) (hy : Within b y) :
    Within (a*b) (x*y) := by
  have h := I.timesHas (a := ⟨-a,a⟩) (b := ⟨-b,b⟩) hx hy
  have pos := OrderedRing.mul_nonneg (by obtain ⟨_,_⟩ := hx; grind : 0 ≤ a)
    (by obtain ⟨_,_⟩ := hy; grind : 0 ≤ b)
  unfold I.Has I.times at h
  dsimp at h
  unfold Within; grind

/-- Quantitative continuity, using only rationals and explicit distances. -/
def Lip (f : Rat → Rat) (s : I) (C : Rat) : Prop :=
  0 ≤ C ∧ ∀ x y d, s.Has x → s.Has y → 0 ≤ d → Within d (x-y) → Within (C*d) (f x-f y)

theorem E.lipschitz (e : E) {s r : I} (ok : e.range (fun _ => s) = some r) :
    ∃ C, Lip (fun x => e.val (fun _ => x)) s C := by
  induction e generalizing r with
  | lit c =>
    refine ⟨0,by decide,?_⟩
    intro x y d _ _ _ _; unfold Within; dsimp [E.val]; grind
  | var i =>
    refine ⟨1,by decide,?_⟩
    intro x y d _ _ _ h; simpa only [E.val,Rat.one_mul] using h
  | add a b ia ib =>
    cases ha : a.range (fun _ => s) <;> cases hb : b.range (fun _ => s) <;> simp [E.range,ha,hb] at ok
    obtain ⟨A,hA,hf⟩ := ia ha; obtain ⟨B,hB,hg⟩ := ib hb
    refine ⟨A+B,by grind,?_⟩
    intro x y d hx hy hd xy
    obtain ⟨al,au⟩ := hf x y d hx hy hd xy
    obtain ⟨bl,bu⟩ := hg x y d hx hy hd xy
    unfold Within; dsimp [E.val]; grind +distrib only
  | neg a ia =>
    cases ha : a.range (fun _ => s) <;> simp [E.range,ha] at ok
    obtain ⟨A,hA,hf⟩ := ia ha
    refine ⟨A,hA,?_⟩
    intro x y d hx hy hd xy
    obtain ⟨al,au⟩ := hf x y d hx hy hd xy
    unfold Within; dsimp [E.val]; grind only
  | mul a b ia ib =>
    cases ha : a.range (fun _ => s) with
    | none => simp [E.range,ha] at ok
    | some ra =>
      cases hb : b.range (fun _ => s) with
      | none => simp [E.range,ha,hb] at ok
      | some rb =>
        obtain ⟨A,hA,hf⟩ := ia ha; obtain ⟨B,hB,hg⟩ := ib hb
        have ma : 0 ≤ magnitude ra := by unfold magnitude; grind
        have mb : 0 ≤ magnitude rb := by unfold magnitude; grind
        refine ⟨magnitude ra*B + magnitude rb*A,by
          have := OrderedRing.mul_nonneg ma hB; have := OrderedRing.mul_nonneg mb hA; grind only,?_⟩
        intro x y d hx hy hd xy
        obtain ⟨al,au⟩ := timesWithin (boundedVal (a.sound (fun _ => hx) ha)) (hg x y d hx hy hd xy)
        obtain ⟨bl,bu⟩ := timesWithin (boundedVal (b.sound (fun _ => hy) hb)) (hf x y d hx hy hd xy)
        unfold Within; dsimp [E.val]; grind +distrib only
  | inv a ia =>
    cases ha : a.range (fun _ => s) with
    | none => simp [E.range,ha] at ok
    | some ra =>
      have reci : ra.recip = some r := by simpa [E.range,ha] using ok
      have away {x : Rat} (hx : ra.Has x) : x ≠ 0 := by
        unfold I.recip at reci
        obtain ⟨hl,hh⟩ := hx; split at reci <;> grind
      obtain ⟨A,hA,hf⟩ := ia ha
      have mr : 0 ≤ magnitude r := by unfold magnitude; grind
      refine ⟨magnitude r*(magnitude r*A),OrderedRing.mul_nonneg mr (OrderedRing.mul_nonneg mr hA),?_⟩
      intro x y d hx hy hd xy
      have fx := a.sound (fun _ => hx) ha
      have fy := a.sound (fun _ => hy) ha
      have ix := Field.mul_inv_cancel (away fx)
      have iy := Field.mul_inv_cancel (away fy)
      obtain ⟨ll,uu⟩ := timesWithin (boundedVal (I.recipHas fx reci))
        (timesWithin (boundedVal (I.recipHas fy reci)) (hf x y d hx hy hd xy))
      have id : (a.val (fun _ => x))⁻¹-(a.val (fun _ => y))⁻¹ =
          -((a.val (fun _ => x))⁻¹*((a.val (fun _ => y))⁻¹*(a.val (fun _ => x)-a.val (fun _ => y)))) := by grind only
      unfold Within; dsimp [E.val]; rw [id]; grind +distrib only

end Erdos1033
