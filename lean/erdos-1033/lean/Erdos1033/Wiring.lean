import Std

namespace Erdos1033.Wire

def start (u k i : Nat) := i*k/u
def row (u k t : Nat) := ((t+1)*u-1)/k
def rowsize (u k i : Nat) := start u k (i+1)-start u k i
def colsize (v k j : Nat) := k/v + if j < k%v then 1 else 0

theorem row_lt {u k t i : Nat} (hu : 0 < u) (hk : 0 < k) :
    row u k t < i ↔ t < start u k i := by
  have h : t+1 ≤ i*k/u ↔ (t+1)*u ≤ i*k := Nat.le_div_iff_mul_le hu
  have pos := Nat.mul_pos (Nat.succ_pos t) hu
  unfold row start
  rw [Nat.div_lt_iff_lt_mul hk]
  constructor
  · intro l
    have := h.mpr (by omega)
    omega
  · intro l
    exact Nat.lt_of_lt_of_le (Nat.sub_lt pos (Nat.succ_pos 0)) (h.mp (Nat.succ_le_iff.mpr l))

theorem row_spec {u k t : Nat} (hu : 0 < u) (ht : t < k) :
    row u k t < u ∧ start u k (row u k t) ≤ t ∧ t < start u k (row u k t+1) := by
  have hk : 0 < k := by omega
  refine ⟨(row_lt hu hk).mpr (by simpa only [start,Nat.mul_div_cancel_left _ hu] using ht),?_,?_⟩
  · have := (row_lt (t := t) (i := row u k t) hu hk).mpr; omega
  · exact (row_lt hu hk).mp (Nat.lt_succ_self _)

theorem row_iff {u k t i : Nat} (hu : 0 < u) (hk : 0 < k) :
    row u k t = i ↔ start u k i ≤ t ∧ t < start u k (i+1) := by
  have h := row_lt (t := t) (i := i) hu hk
  have hh := row_lt (t := t) (i := i+1) hu hk
  omega

theorem monotone (u k i : Nat) : start u k i ≤ start u k (i+1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right k (Nat.le_succ i))

theorem rowSlots (u k i : Nat) : start u k i+rowsize u k i = start u k (i+1) := by
  have := monotone u k i
  unfold rowsize; omega

theorem rowBound {u k : Nat} (hu : 0 < u) (i : Nat) : rowsize u k i*u < k+u := by
  have h0 := Nat.mod_add_div' (i*k) u
  have h1 := Nat.mod_add_div' ((i+1)*k) u
  have h2 := Nat.mod_lt (i*k) hu
  have h3 := congrArg (·*u) (rowSlots u k i)
  simp only [Nat.add_mul, Nat.one_mul, start] at h0 h1 h3
  omega

theorem rowFits {u v k : Nat} (hu : 0 < u) (cap : k ≤ u*v) (i : Nat) : rowsize u k i ≤ v := by
  have h := rowBound (k := k) hu i
  rw [Nat.mul_comm u v] at cap
  by_cases hv : rowsize u k i ≤ v
  · exact hv
  · have hh := Nat.mul_le_mul_right u (show v+1 ≤ rowsize u k i by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega

theorem colSlots {v k j z : Nat} (hv : 0 < v) (hj : j < v) :
    j+v*z < k ↔ z < colsize v k j := by
  have hr := Nat.mod_add_div k v
  have hm := Nat.mod_lt k hv
  by_cases h : z < k/v
  · have ht := Nat.mul_le_mul_left v (show z+1 ≤ k/v by omega)
    rw [Nat.mul_add,Nat.mul_one] at ht
    simp only [colsize]; split <;> omega
  · by_cases eq : z = k/v
    · subst z; simp only [colsize]; split <;> omega
    · have ht := Nat.mul_le_mul_left v (show k/v+1 ≤ z by omega)
      rw [Nat.mul_add,Nat.mul_one] at ht
      simp only [colsize]; split <;> omega

theorem colBound {v k j : Nat} (hv : 0 < v) : colsize v k j*v < k+v := by
  have := Nat.mod_add_div' k v
  unfold colsize
  split <;> simp only [Nat.add_mul,Nat.one_mul,Nat.add_zero] <;> omega

private theorem sameMod {v t t' : Nat} (h : t ≤ t') (near : t' < t+v)
    (same : t%v = t'%v) : t = t' := by
  have a := Nat.mod_add_div t v
  have b := Nat.mod_add_div t' v
  have le := Nat.div_le_div_right (c := v) h
  by_cases eq : t/v = t'/v
  · rw [eq] at a; omega
  · have hh := Nat.mul_le_mul_left v (show t/v+1 ≤ t'/v by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega

/-- Distinct tokens in `[0,k)` have distinct endpoint pairs. -/
theorem simple {u v k t t' : Nat} (hu : 0 < u) (cap : k ≤ u*v)
    (h : t < k) (h' : t' < k) (sameR : row u k t = row u k t')
    (sameC : t%v = t'%v) : t = t' := by
  obtain ⟨_,l,r⟩ := row_spec hu h
  obtain ⟨_,l',r'⟩ := row_spec hu h'
  rw [← sameR] at l' r'
  have fits := rowFits hu cap (row u k t)
  have ends := rowSlots u k (row u k t)
  by_cases hh : t ≤ t'
  · exact sameMod hh (by omega) sameC
  · exact (sameMod (by omega) (by omega) sameC.symm).symm

/-- The row incidences are indexed without gaps or duplicates by the local slot. -/
theorem rowNumbering {u k i : Nat} (hu : 0 < u) (hi : i < u) :
    ∀ t, t < k ∧ row u k t = i ↔
      ∃ s, s < rowsize u k i ∧ t = start u k i+s := by
  intro t
  have ends := rowSlots u k i
  have bound : start u k (i+1) ≤ k := by
    have := Nat.div_le_div_right (c := u) (Nat.mul_le_mul_right k (show i+1 ≤ u by omega))
    simpa only [start,Nat.mul_div_cancel_left _ hu] using this
  by_cases hk : 0 < k
  · rw [row_iff hu hk]
    constructor
    · rintro ⟨_,h1,h2⟩; exact ⟨t-start u k i,by omega,by omega⟩
    · rintro ⟨s,hs,rfl⟩; omega
  · have : k = 0 := by omega
    subst k; simp [rowsize,start]

/-- Column incidences are exactly `j+v*s` for the stated number of slots. -/
theorem colNumbering {v k j : Nat} (hv : 0 < v) (hj : j < v) :
    ∀ t, t < k ∧ t%v = j ↔ ∃ s, s < colsize v k j ∧ t = j+v*s := by
  intro t
  constructor
  · rintro ⟨ht,hm⟩
    have he := Nat.mod_add_div t v
    rw [hm] at he
    exact ⟨t/v,(colSlots hv hj).mp (by omega),he.symm⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨(colSlots hv hj).mpr hs,by simp [Nat.add_mod,Nat.mod_eq_of_lt hj]⟩

end Erdos1033.Wire
