import Erdos1033.Continuity

namespace Erdos1033
open Lean.Grind

def bisect (f : Rat → Rat) (s : I) : Nat → I
  | 0 => s
  | j+1 =>
    let b := bisect f s j
    let m := (b.l+b.h)/2
    if f m < 0 then ⟨m,b.h⟩ else ⟨b.l,m⟩

theorem bisectData (f : Rat → Rat) (s : I) (valid : s.l < s.h) (sl : f s.l ≤ 0)
    (sh : 0 ≤ f s.h) (j : Nat) :
    s.l ≤ (bisect f s j).l ∧ (bisect f s j).h ≤ s.h ∧
    (bisect f s j).l < (bisect f s j).h ∧ f (bisect f s j).l ≤ 0 ∧ 0 ≤ f (bisect f s j).h ∧
    (bisect f s j).h-(bisect f s j).l = (s.h-s.l)*(1/2)^j := by
  induction j with
  | zero => simp [bisect,valid,sl,sh]
  | succ j ih =>
    simp only [bisect,Rat.pow_succ]
    split <;> dsimp <;> grind

theorem nested (f : Rat → Rat) (s : I) (valid : s.l < s.h) (sl : f s.l ≤ 0) (sh : 0 ≤ f s.h)
    {j k : Nat} (jk : j ≤ k) : (bisect f s j).l ≤ (bisect f s k).l ∧
    (bisect f s k).h ≤ (bisect f s j).h := by
  induction k with
  | zero =>
    have je : j=0 := by omega
    subst j; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ k ih =>
    by_cases h : j=k+1
    · subst j; exact ⟨Rat.le_refl,Rat.le_refl⟩
    · obtain ⟨ll,uu⟩ := ih (by omega)
      have hh := (bisectData f s valid sl sh k).2.2.1
      simp only [bisect]; split <;> dsimp <;> grind

private theorem largerNat (b : Rat) : ∃ j : Nat, b < (j : Rat) := by
  refine ⟨b.floor.toNat+1,?_⟩
  have le : b.floor ≤ (b.floor.toNat : Int) := by omega
  have cast := Rat.intCast_le_intCast.mpr le
  have h := Rat.lt_floor_add_one b
  rw [Rat.intCast_add] at h
  rw [Rat.natCast_add]; rw [Rat.intCast_natCast] at cast; grind

theorem meshSmall (f : Rat → Rat) (s : I) (valid : s.l < s.h) (sl : f s.l ≤ 0)
    (sh : 0 ≤ f s.h) (ε : Rat) (ep : 0 < ε) :
    ∃ j, (bisect f s j).h-(bisect f s j).l < ε := by
  let w (j : Nat) := (bisect f s j).h-(bisect f s j).l
  have wpos (j : Nat) : 0 ≤ w j := by
    have := (bisectData f s valid sl sh j).2.2.1; dsimp [w]; grind
  have bound (j : Nat) : ((j : Rat)+1)*w j ≤ s.h-s.l := by
    induction j with
    | zero => dsimp [w,bisect]; grind
    | succ j ih =>
      have a := (bisectData f s valid sl sh j).2.2.2.2.2
      have b := (bisectData f s valid sl sh (j+1)).2.2.2.2.2
      rw [Rat.pow_succ] at b
      have hh : 2*w (j+1) = w j := by dsimp [w]; grind only
      have := OrderedRing.mul_nonneg (Rat.natCast_nonneg (a := j)) (wpos (j+1))
      rw [show ((j+1 : Nat) : Rat) = (j : Rat)+1 by simp]
      rw [← hh] at ih
      grind +distrib only
  obtain ⟨j,hj⟩ := largerNat ((s.h-s.l)/ε)
  have high := (Rat.div_lt_iff ep).mp hj
  refine ⟨j,?_⟩
  change w j < ε
  apply Classical.byContradiction; intro h
  have := OrderedRing.mul_le_mul_of_nonneg_left (show ε ≤ w j by grind)
    (show (0 : Rat) ≤ (j : Rat)+1 by have := Rat.natCast_nonneg (a := j); grind)
  have := bound j
  grind +distrib only

/-- A real zero named by rational intervals: they nest, shrink below every
    positive rational tolerance, and the polynomial tends to zero uniformly on them. -/
structure RootName (f : Rat → Rat) where
  box : Nat → I
  nonempty (j) : (box j).l < (box j).h
  contained {j k : Nat} : j ≤ k → (box j).l ≤ (box k).l ∧ (box k).h ≤ (box j).h
  small (ε : Rat) : 0 < ε → ∃ j, (box j).h-(box j).l < ε
  zero (ε : Rat) : 0 < ε → ∃ j, ∀ t, (box j).Has t → Within ε (f t)

def bisectRoot (f : Rat → Rat) (s : I) (good : s.l < s.h) (sl : f s.l ≤ 0) (sh : 0 ≤ f s.h)
    (lip : ∃ C, Lip f s C) : RootName f where
  box := bisect f s
  nonempty j := (bisectData f s good sl sh j).2.2.1
  contained := nested f s good sl sh
  small := meshSmall f s good sl sh
  zero ε ep := by
    obtain ⟨C,c0,fC⟩ := lip
    have cp : 0 < C+1 := by grind
    have δp : 0 < ε/(C+1) := by
      apply (Rat.lt_div_iff cp).mpr; grind
    obtain ⟨j,jm⟩ := meshSmall f s good sl sh _ δp
    have cap := (Rat.lt_div_iff cp).mp jm
    obtain ⟨a,b,c,sg1,sg2,_⟩ := bisectData f s good sl sh j
    refine ⟨j,?_⟩
    rintro t ⟨tl,tu⟩
    have ht : s.Has t := ⟨by grind,by grind⟩
    have hl := fC t _ _ ht (show s.Has (bisect f s j).l from ⟨a,by grind⟩)
      (by grind : 0 ≤ (bisect f s j).h-(bisect f s j).l) (by unfold Within; grind)
    have hr := fC t _ _ ht (show s.Has (bisect f s j).h from ⟨by grind,b⟩)
      (by grind : 0 ≤ (bisect f s j).h-(bisect f s j).l) (by unfold Within; grind)
    obtain ⟨_,lu⟩ := hl; obtain ⟨rl,_⟩ := hr
    unfold Within; grind +distrib only

end Erdos1033
