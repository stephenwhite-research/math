import Erdos1033.MinimalPoly
import Erdos1033.Interval

namespace Erdos1033.Butterfly
open Lean.Grind

def initial := rootStart

def bracket := y0Name.box

theorem brackets (j : Nat) :
    initial.l ≤ (bracket j).l ∧ (bracket j).h ≤ initial.h ∧
    (bracket j).l < (bracket j).h ∧ P (bracket j).l ≤ 0 ∧ 0 ≤ P (bracket j).h ∧
    (bracket j).h-(bracket j).l = (initial.h-initial.l)*(1/2)^j := by
  exact bisectData P initial (by decide +kernel) (by decide +kernel) (by decide +kernel) j

def nu : E :=
  let y := E.var 0
  (((76*y-388)*y+703)*y-436)/(((4*y-428)*y+1269)*y-953)
def massA : E :=
  let y := E.var 0
  (((-13988*y+69464)*y-131761)*y+87992)/(((25500*y-203232)*y+389219)*y-214046)
def lam := (nu-(nu+2)*massA)/(2*nu*(nu-1)*(nu-1))
def massB := lam*(4*nu*nu-5*nu+2)/2
def massC := lam*nu/2
def wing := (1-massA-massB-massC)/2
def weight := lam/(2*wing)

/-- In decreasing degree order: four cumulative masses, then the DE weight. -/
def param : Fin 5 → E
  | 0 => massA
  | 1 => massA+massB
  | 2 => massA+massB+wing
  | 3 => massA+massB+2*wing
  | 4 => weight

def digits : Fin 5 → Nat
  | 0 => 42727843463555175277
  | 1 => 67436906079644524582
  | 2 => 80171279473430453692
  | 3 => 92905652867216382801
  | 4 => 30104857712788896591

def cell (i : Fin 5) : I := ⟨(digits i : Rat)/10^20,((digits i : Rat)+1)/10^20⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem profileCheck : ∀ i : Fin 5, (param i).within (fun _ => initial) (cell i).l (cell i).h = true := by
  decide +kernel

theorem paramBounds (i : Fin 5) (t : Rat) (ht : initial.Has t) :
    (cell i).Has ((param i).val (fun _ => t)) :=
  E.bounds _ (fun _ => ht) (profileCheck i)

theorem cellsUnit : ∀ i : Fin 5, 0 ≤ (cell i).l ∧ (cell i).l ≤ (cell i).h ∧ (cell i).h ≤ 1 := by
  decide +kernel

/-- Closed comparison with the value at the root represented by `bracket`.
    Using a closed comparison (arbitrarily small positive tolerances) rounds
    exact ties upwards. It does not choose a fixed precision as `n` grows. -/
def below (i : Fin 5) (n : Nat) (offset : Rat) (k : Nat) : Prop :=
  ∀ j (ε : Rat), 0 < ε → ∃ t, (bracket j).Has t ∧
    (k : Rat) ≤ n*(param i).val (fun _ => t)+offset+ε

private theorem osc (i : Fin 5) (n : Nat) {ε : Rat} (ep : 0 < ε) :
    ∃ j, ∀ t u, (bracket j).Has t → (bracket j).Has u →
      Within ε ((n : Rat)*(param i).val (fun _ => t)-n*(param i).val (fun _ => u)) := by
  have ok := profileCheck i
  cases he : (param i).range (fun _ => initial) with
  | none => simp [E.within,he] at ok
  | some r =>
    obtain ⟨C,c0,lip⟩ := E.lipschitz (param i) he
    have np := Rat.natCast_nonneg (a := n)
    have nc := OrderedRing.mul_nonneg np c0
    have cp : 0 < (n : Rat)*C+1 := by grind
    have jp : 0 < ε/((n : Rat)*C+1) := (Rat.lt_div_iff cp).mpr (by grind)
    obtain ⟨j,hj⟩ := y0Name.small _ jp
    change (bracket j).h-(bracket j).l < _ at hj
    have cap := (Rat.lt_div_iff cp).mp hj
    obtain ⟨a,b,c,_⟩ := brackets j
    refine ⟨j,?_⟩
    rintro t u ⟨tl,tu⟩ ⟨ul,uu⟩
    have diff := lip t u _ ⟨by grind,by grind⟩ ⟨by grind,by grind⟩
      (by grind : 0 ≤ (bracket j).h-(bracket j).l) (by unfold Within; grind)
    have low := OrderedRing.mul_le_mul_of_nonneg_left diff.1 np
    have high := OrderedRing.mul_le_mul_of_nonneg_left diff.2 np
    unfold Within; grind +distrib only

private theorem later {j k : Nat} (jk : j ≤ k) : (bracket j).Has (bracket k).l := by
  obtain ⟨hl,hu⟩ := y0Name.contained jk
  have h := y0Name.nonempty k
  exact ⟨hl,by change (y0Name.box k).l ≤ (y0Name.box j).h; grind⟩

/-- In the usual Cauchy order this says `k ≤ n f(y₀) + offset`: the same
    comparison holds to every tolerance on the entire tail of root samples. -/
theorem belowIff (i : Fin 5) (n k : Nat) (o : Rat) : below i n o k ↔
    ∀ ε : Rat, 0 < ε → ∃ j, ∀ l, j ≤ l →
      (k : Rat) ≤ n*(param i).val (fun _ => (bracket l).l)+o+ε := by
  constructor
  · intro h ε ep
    have half : 0 < ε/2 := by grind
    obtain ⟨j,oscj⟩ := osc i n half
    obtain ⟨t,tj,tk⟩ := h j (ε/2) half
    refine ⟨j,?_⟩; intro l jl
    have up := (oscj t _ tj (later jl)).2
    grind only
  · intro h j ε ep
    obtain ⟨l,hl⟩ := h ε ep
    exact ⟨(bracket (max l j)).l,later (by omega),hl _ (by omega)⟩

private noncomputable def greatest (p : Nat → Prop) : Nat → Nat :=
  @go p (fun x => Classical.propDecidable (p x))
where
  go (p : Nat → Prop) [DecidablePred p] : Nat → Nat
    | 0 => 0
    | k+1 => if p (k+1) then k+1 else go p k

private theorem greatestOk (p : Nat → Prop) (h : p 0) (n : Nat) : p (greatest p n) := by
  classical
  induction n with
  | zero => exact h
  | succ n ih =>
    change p (if p (n+1) then n+1 else greatest p n)
    split <;> assumption

private theorem leGreatest (p : Nat → Prop) {k n : Nat} (h : p k) (hkn : k ≤ n) :
    k ≤ greatest p n := by
  classical
  induction n with
  | zero => exact hkn
  | succ n ih =>
    change k ≤ (if p (n+1) then n+1 else greatest p n)
    split
    · exact hkn
    · apply ih
      by_cases he : k = n+1
      · subst k; contradiction
      · omega

noncomputable def rounded (i : Fin 5) (n : Nat) (offset : Rat) : Nat :=
  greatest (below i n offset) (n+2)

theorem floorAtRoot (i : Fin 5) (n : Nat) (o : Rat) (o0 : 0 ≤ o) (o1 : o ≤ 1) :
    below i n o (rounded i n o) ∧ ¬below i n o (rounded i n o+1) := by
  have z : below i n o 0 := by
    intro j ε ep
    have bj := later (j := j) (Nat.le_refl j)
    have val := (paramBounds i _ (show initial.Has (bracket j).l from later (Nat.zero_le j))).1
    have c := (cellsUnit i).1
    have prod := OrderedRing.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_trans c val)
    exact ⟨_,bj,by grind only⟩
  refine ⟨greatestOk _ z _,?_⟩
  intro h
  obtain ⟨t,t0,ht⟩ := h 0 1 (by decide)
  have v := (paramBounds i t t0).2
  have vu := Rat.le_trans v (cellsUnit i).2.2
  have prod := OrderedRing.mul_le_mul_of_nonneg_left vu (Rat.natCast_nonneg (a := n))
  have kmax : rounded i n o+1 ≤ n+2 := Rat.natCast_le_natCast.mp (by
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at ht ⊢; grind only)
  have contradiction : rounded i n o+1 ≤ rounded i n o := leGreatest _ h kmax
  omega

/-- A rational point in the tight mass enclosure realizes the one-unit
    rounding error. It may depend on `n`; no finite-precision floor is assumed. -/
theorem roundWitness (i : Fin 5) (n : Nat) (hn : 0 < n) (o : Rat) (o0 : 0 ≤ o) (o1 : o ≤ 1) :
    ∃ z, (cell i).Has z ∧ (rounded i n o : Rat) ≤ n*z+o ∧ n*z+o ≤ (rounded i n o : Rat)+1 := by
  classical
  have np := Rat.natCast_pos.mpr hn
  obtain ⟨l0,lh,h1⟩ := cellsUnit i
  let l := (cell i).l
  let h := (cell i).h
  let f := ((n : Rat)*l+o).floor
  have f0 : 0 ≤ f := Rat.le_floor_iff.mpr (by
    have := OrderedRing.mul_nonneg (Rat.natCast_nonneg (a := n)) l0; dsimp [l]; grind)
  let k := f.toNat
  have ki : (k : Int) = f := Int.toNat_of_nonneg f0
  have kr : (k : Rat) = (f : Rat) := by rw [← ki]; rfl
  have fk := Rat.floor_le ((n : Rat)*l+o)
  have fn := Rat.lt_floor_add_one ((n : Rat)*l+o)
  change (f : Rat) ≤ _ at fk
  change _ < ((f+1 : Int) : Rat) at fn
  rw [Rat.intCast_add] at fn
  have kc : k ≤ n+2 := Rat.natCast_le_natCast.mp (by
    have le := OrderedRing.mul_le_mul_of_nonneg_left (show l ≤ 1 by dsimp [l]; grind) (Preorder.le_of_lt np)
    rw [Rat.natCast_add]; grind)
  have low (v : Nat) (hv : (v : Rat) ≤ n*l+o) : below i n o v := by
    intro j ε ep
    obtain ⟨ll,uu,lu,_⟩ := brackets j
    have hbr : initial.Has (bracket j).l := ⟨ll,by grind⟩
    have hb := (paramBounds i _ hbr).1
    have := OrderedRing.mul_le_mul_of_nonneg_left hb (Preorder.le_of_lt np)
    exact ⟨(bracket j).l,⟨by grind,by grind⟩,by dsimp [l] at hv; grind⟩
  have kl := leGreatest _ (low k (by grind)) kc
  have lowerBound : n*l+o ≤ (rounded i n o : Rat)+1 := by
    have cmp : (k : Rat) ≤ (rounded i n o : Rat) := Rat.natCast_le_natCast.mpr kl
    grind
  have cand : below i n o (rounded i n o) := greatestOk _ (low 0 (by
    have := OrderedRing.mul_nonneg (Preorder.le_of_lt np) l0; dsimp [l]; grind)) _
  have upperBound : (rounded i n o : Rat) ≤ n*h+o := by
    apply Classical.byContradiction; intro bad
    obtain ⟨t,tb,bound⟩ := cand 0 (((rounded i n o : Rat)-(n*h+o))/2) (by grind)
    have bov := (paramBounds i t tb).2
    have := OrderedRing.mul_le_mul_of_nonneg_left bov (Preorder.le_of_lt np)
    dsimp [h] at *; grind
  by_cases small : (rounded i n o : Rat) ≤ n*l+o
  · exact ⟨l,⟨by grind,lh⟩,small,lowerBound⟩
  · let z := ((rounded i n o : Rat)-o)/(n : Rat)
    have inv := Field.mul_inv_cancel (show (n : Rat) ≠ 0 by grind)
    have ze : (n : Rat)*z = (rounded i n o : Rat)-o := by dsimp [z]; rw [Field.div_eq_mul_inv]; grind only
    refine ⟨z,⟨?_,?_⟩,by grind,by grind⟩
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left np).mp
      change (n : Rat)*l ≤ _; grind only
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left np).mp
      change _ ≤ (n : Rat)*h; grind only

end Erdos1033.Butterfly
