import band0_high.Link

set_option autoImplicit false
set_option Elab.async false
open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast
namespace Erdos1033.Band0High
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def InBand0 (s w : F) : Prop :=
  13/100000 ≤ w ∧ w ≤ 167/100000 ∧ (3/500)*s ≤ w ∧ w ≤ (1/100)*s

def PrimitiveFeasible (m : Model) (u : Nat → F) : Prop :=
  InBand0 (u 1) (u 6) ∧
  (∀ j, j ≠ 6 → ∀ i, m.root.read j = some i → Within (100000000*u j) i) ∧
  C.Feasible S m.rows.at? (lift m (fun j => 100000000*u j))

theorem physicalModelExcluded {m : Model} {t : Shape} (cover : SourceCover m t m.root)
    (data : ∃ e, envelopeOK m m.root e = true ∧ layout m e = true)
    (mass : m.root.read 6 = some (13000,167000)) (u : Nat → F) (h : PrimitiveFeasible m u) : False := by
  rcases h with ⟨⟨lo,hi,_,_⟩,other,bills⟩
  have root : C.InBox m.root.read (fun j => 100000000*u j) := by
    intro j i hj
    by_cases hw : j = 6
    · subst j; rw [mass] at hj; cases hj
      change Int.cast (13000:Int) ≤ 100000000*u 6 ∧ 100000000*u 6 ≤ Int.cast (167000:Int)
      constructor <;> grind only
    · exact other j hw i hj
  obtain ⟨_,he,hl⟩ := data
  obtain ⟨ops,hb⟩ := lift_sound he hl root
  exact cover.excludes ⟨ops,bills⟩ hb

theorem ratioStripInMassBox (s w : F) (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000)
    (wl : (3/500)*s ≤ w) (wu : w ≤ (1/100)*s) : InBand0 s w := by
  exact ⟨by grind only,by grind only,wl,wu⟩

/-- Both equality slices lie inside Band 0. The upper slice lies inside
Band 1's actual mass window too, including the corner at `s = .023`. -/
theorem closedSeams (s : F) (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000) :
    InBand0 s ((3/500)*s) ∧ InBand0 s ((1/100)*s) ∧
    23/100000 ≤ (1/100)*s ∧ (1/100)*s ≤ 3/1000 := by
  refine ⟨ratioStripInMassBox _ _ sl su (Std.le_refl _) (by grind only),
    ratioStripInMassBox _ _ sl su (by grind only) (Std.le_refl _),?_,?_⟩ <;> grind only

theorem adjacentBandsCover (s w : F) (sl : 23/1000 ≤ s) (su : s ≤ 1666667/10000000)
    (wl : 0 ≤ w) (wu : w ≤ 3/1000) :
    (0 ≤ w ∧ w ≤ (3/500)*s) ∨ InBand0 s w ∨
    ((1/100)*s ≤ w ∧ 23/100000 ≤ w ∧ w ≤ 3/1000) := by
  rcases Std.le_total (a := w) (b := (3/500)*s) with low|low
  · exact .inl ⟨wl,low⟩
  rcases Std.le_total (a := w) (b := (1/100)*s) with high|high
  · exact .inr (.inl (ratioStripInMassBox s w sl su low high))
  · exact .inr (.inr ⟨high,Std.le_trans (closedSeams s sl su).2.2.1 high,wu⟩)

end Erdos1033.Band0High
