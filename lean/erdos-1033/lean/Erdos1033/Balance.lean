import Erdos1033.SharpBounds

namespace Erdos1033.Butterfly
open Lean.Grind

structure Parts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving Repr

noncomputable def cutSize (n : Nat) (i : Fin 5) := rounded i n (1/2)
noncomputable def parts (n : Nat) : Parts :=
  ⟨cutSize n 0, cutSize n 1-cutSize n 0, n-cutSize n 3,
   cutSize n 2-cutSize n 1, cutSize n 3-cutSize n 2⟩

def target (n : Nat) := n*n/4+1
def fixed (p : Parts) := p.a*(p.b+p.d+p.e)+p.b*p.c
noncomputable def wingCount (p : Parts) := rounded 4 (p.d*p.e) 0
noncomputable def crossCount (n : Nat) := target n-(fixed (parts n)+wingCount (parts n))

structure Balance (n : Nat) (p : Parts) (M R : Nat) : Prop where
  sum : p.a+p.b+p.c+p.d+p.e = n
  sizes : 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e
  total : fixed p+M+R = target n
  cross : 0 < M ∧ M < p.a*p.c
  wing : 0 < R ∧ R < p.d*p.e
  abc : (M : Rat)*(p.a+p.c : Rat) <
    (yHi*n-n-p.b+3 : Rat)*p.a*p.c
  ade : ∃ q : Rat, (R : Rat) ≤ q*p.d*p.e ∧
    (M : Rat) < (yHi*n-n-p.a+p.c+2-q*(p.d+p.e) : Rat)*p.a

private theorem separate {n s t : Nat} {p q : Rat} {l r : I}
    (hn : 100 ≤ (n : Rat)) (pl : l.Has p) (ql : r.Has q) (gap : 1/20 ≤ r.l-l.h)
    (hs : (s : Rat) ≤ n*p+1/2) (ht : n*q+1/2 ≤ (t : Rat)+1) : s+4 ≤ t := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (show (1/20 : Rat) ≤ q-p by
    obtain ⟨_,pu⟩ := pl; obtain ⟨qu,_⟩ := ql; grind) (Rat.natCast_nonneg (a := n))
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_add]; grind +distrib only

private theorem scaleABC (N t a b c m y : Rat) (hp : 0 < N) (ht : N*t=1)
    (h : 0 < (y-1-b+3*t)*a*c-m*(a+c)) :
    (N*N*m)*(N*a+N*c) < (y*N-N-N*b+3)*(N*a)*(N*c) := by
  have pos := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) hp) h
  have id : (y*N-N-N*b+3)*(N*a)*(N*c) - (N*N*m)*(N*a+N*c) =
      (N*N*N)*((y-1-b+3*t)*a*c-m*(a+c)) := by grind only
  grind only

private theorem scaleADE (N t a c d e m y q : Rat) (hp : 0 < N) (ht : N*t=1)
    (h : 0 < (y-1-a+c+2*t-q*(d+e))*a-m) :
    N*N*m < (y*N-N-N*a+N*c+2-q*(N*d+N*e))*(N*a) := by
  have pos := OrderedRing.mul_pos (OrderedRing.mul_pos hp hp) h
  have id : (y*N-N-N*a+N*c+2-q*(N*d+N*e))*(N*a)-N*N*m =
      (N*N)*((y-1-a+c+2*t-q*(d+e))*a-m) := by grind only
  grind only

set_option maxHeartbeats 1500000 in
theorem balance (n : Nat) (hn : n ≥ 100) : Balance n (parts n) (crossCount n) (wingCount (parts n)) := by
  let N := (n : Rat)
  have N100 : 100 ≤ N := Rat.natCast_le_natCast.mpr hn
  have Np : 0 < N := by grind
  have nn : 0 < n := by omega
  obtain ⟨u0,h0,lo0,hi0⟩ := roundWitness 0 n nn (1/2) (by decide +kernel) (by decide +kernel)
  obtain ⟨u1,h1,lo1,hi1⟩ := roundWitness 1 n nn (1/2) (by decide +kernel) (by decide +kernel)
  obtain ⟨u2,h2,lo2,hi2⟩ := roundWitness 2 n nn (1/2) (by decide +kernel) (by decide +kernel)
  obtain ⟨u3,h3,lo3,hi3⟩ := roundWitness 3 n nn (1/2) (by decide +kernel) (by decide +kernel)
  let k := cutSize n
  have ss0 : 0+4 ≤ k 0 := separate (l := I.point 0) (p := 0) N100 ⟨Rat.le_refl,Rat.le_refl⟩ h0
    (by decide +kernel) (by grind) hi0
  have ss1 : k 0+4 ≤ k 1 := separate N100 h0 h1 (by decide +kernel) lo0 hi1
  have ss2 : k 1+4 ≤ k 2 := separate N100 h1 h2 (by decide +kernel) lo1 hi2
  have ss3 : k 2+4 ≤ k 3 := separate N100 h2 h3 (by decide +kernel) lo2 hi3
  have ss4 : k 3+4 ≤ n := separate (r := I.point 1) (q := 1) N100 h3 ⟨Rat.le_refl,Rat.le_refl⟩
    (by decide +kernel) lo3 (by grind)
  let p := parts n
  have pa : p.a = k 0 := rfl
  have pb : p.b+k 0 = k 1 := by change k 1-k 0+k 0 = k 1; omega
  have pd : p.d+k 1 = k 2 := by change k 2-k 1+k 1 = k 2; omega
  have pe : p.e+k 2 = k 3 := by change k 3-k 2+k 2 = k 3; omega
  have pc : p.c+k 3 = n := by change n-k 3+k 3 = n; omega
  have ple : p.a+p.b+p.c+p.d+p.e = n := by omega
  have ps : 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e := by omega
  have de : 0 < p.d*p.e := Nat.mul_pos ps.2.2.2.1 ps.2.2.2.2
  obtain ⟨q,hq,rlo,rhi⟩ := roundWitness 4 (p.d*p.e) de 0 (by decide) (by decide)
  let R := wingCount p
  change (R : Rat) ≤ _ at rlo
  change _ ≤ (R : Rat)+1 at rhi
  rw [Rat.natCast_mul, Rat.add_zero] at rlo rhi
  have qmin : (1/4 : Rat) ≤ q := by
    exact Rat.le_trans (show (1/4 : Rat) ≤ (cell 4).l by decide +kernel) hq.1
  have qmax : q < 1 := by
    exact Preorder.lt_of_le_of_lt hq.2 (by decide +kernel)
  have de16 : 16 ≤ p.d*p.e := Nat.mul_le_mul (by omega : 4 ≤ p.d) (by omega : 4 ≤ p.e)
  have deQ : (16 : Rat) ≤ p.d*p.e := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using (Rat.natCast_le_natCast.mpr de16)
  have wingPos : 0 < R ∧ R < p.d*p.e := by
    have hh := OrderedRing.mul_le_mul_of_nonneg_right qmin (by grind : (0 : Rat) ≤ p.d*p.e)
    have hh' := OrderedRing.mul_lt_mul_of_pos_right qmax (by grind : (0 : Rat) < p.d*p.e)
    constructor
    · apply Rat.natCast_pos.mp; grind only
    · apply Rat.natCast_lt_natCast.mp; rw [Rat.natCast_mul]; grind only
  have tv1 : n*n < 4*target n := by unfold target; omega
  have tv2 : 4*target n ≤ n*n+4 := by unfold target; omega
  have tl := Rat.natCast_lt_natCast.mpr tv1
  have th := Rat.natCast_le_natCast.mpr tv2
  simp only [Rat.natCast_mul,Rat.natCast_add] at tl th
  let err := (target n : Rat)-N*N/4 + (q*p.d*p.e-R)
  have ne : N ≠ 0 := by grind
  have inv := Field.mul_inv_cancel ne
  have ip := Field.IsOrdered.inv_pos_iff.mpr Np
  let v : Nat → Rat
    | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => q
    | 5 => (k 0 : Rat)-N*u0 | 6 => (k 1 : Rat)-N*u1
    | 7 => (k 2 : Rat)-N*u2 | 8 => (k 3 : Rat)-N*u3
    | 9 => err | 10 => N⁻¹ | _ => 0
  have tau : 0 ≤ N⁻¹ ∧ N⁻¹ ≤ 1/100 := by
    refine ⟨by grind, (Field.IsOrdered.mul_le_mul_iff_of_pos_left Np).mp ?_⟩; grind only
  have error : 0 ≤ err ∧ err ≤ 2 := by dsimp [err,N]; grind only
  have hw (i : Nat) : (windows i).Has (v i) := by
    cases i with | zero => exact h0 | succ i =>
    cases i with | zero => exact h1 | succ i =>
    cases i with | zero => exact h2 | succ i =>
    cases i with | zero => exact h3 | succ i =>
    cases i with | zero => exact hq | succ i =>
    cases i with
    | zero => change -1/2 ≤ (k 0 : Rat)-N*u0 ∧ _ ≤ 1/2; change (k 0 : Rat) ≤ _ at lo0; change _ ≤ (k 0 : Rat)+1 at hi0; dsimp [N]; grind
    | succ i =>
    cases i with
    | zero => change -1/2 ≤ (k 1 : Rat)-N*u1 ∧ _ ≤ 1/2; change (k 1 : Rat) ≤ _ at lo1; change _ ≤ (k 1 : Rat)+1 at hi1; dsimp [N]; grind
    | succ i =>
    cases i with
    | zero => change -1/2 ≤ (k 2 : Rat)-N*u2 ∧ _ ≤ 1/2; change (k 2 : Rat) ≤ _ at lo2; change _ ≤ (k 2 : Rat)+1 at hi2; dsimp [N]; grind
    | succ i =>
    cases i with
    | zero => change -1/2 ≤ (k 3 : Rat)-N*u3 ∧ _ ≤ 1/2; change (k 3 : Rat) ≤ _ at lo3; change _ ≤ (k 3 : Rat)+1 at hi3; dsimp [N]; grind
    | succ i =>
    cases i with | zero => exact error | succ i =>
    cases i with | zero => exact tau | succ i => exact ⟨Rat.le_refl,Rat.le_refl⟩
  have c0 : N*cut v 0 = (k 0 : Rat) := by dsimp [v,cut]; grind only
  have c1 : N*cut v 1 = (k 1 : Rat) := by dsimp [v,cut]; grind only
  have c2 : N*cut v 2 = (k 2 : Rat) := by dsimp [v,cut]; grind only
  have c3 : N*cut v 3 = (k 3 : Rat) := by dsimp [v,cut]; grind only
  have addCast (a b c : Nat) (h : a+b = c) : (a : Rat)+b = c := by rw [← Rat.natCast_add,h]
  have ba := addCast _ _ _ pb
  have da := addCast _ _ _ pd
  have ea := addCast _ _ _ pe
  have ca := addCast _ _ _ pc
  have sa : N*aN v = (p.a : Rat) := by rw [pa]; exact c0
  have sb : N*bN v = (p.b : Rat) := by unfold bN; grind only
  have sc : N*cN v = (p.c : Rat) := by unfold cN; change (p.c : Rat)+_ = N at ca; grind only
  have sd : N*dN v = (p.d : Rat) := by unfold dN; grind only
  have se : N*eN v = (p.e : Rat) := by unfold eN; grind only
  have rt : N*(v 10) = 1 := inv
  have vq : v 4 = q := rfl
  have r9 : v 9 = err := rfl
  have n2 := OrderedRing.mul_pos Np Np
  have sm : (N*N)*mN v = (target n : Rat)-(fixed p : Nat)-R := by
    unfold fixed
    simp only [Rat.natCast_mul,Rat.natCast_add]
    rw [← sa,←sb,←sc,←sd,←se]
    unfold mN
    rw [r9,vq]
    dsimp [err]
    rw [←sd,←se]
    grind only
  have mp := OrderedRing.mul_pos n2 (positiveMBound v hw)
  have ms := OrderedRing.mul_pos n2 (spaceMBound v hw)
  have add : fixed p+R ≤ target n := Rat.natCast_le_natCast.mp (by rw [Rat.natCast_add]; grind only)
  let M := crossCount n
  have eqN : M+(fixed p+R) = target n := Nat.sub_add_cancel add
  have eqQ := addCast _ _ _ eqN
  rw [Rat.natCast_add] at eqQ
  have mEq : (N*N)*mN v = (M : Rat) := by grind only
  have mpos : 0 < M := Rat.natCast_pos.mp (by grind only)
  have mcap : M < p.a*p.c := Rat.natCast_lt_natCast.mp (by
    rw [Rat.natCast_mul,←sa,←sc,←mEq]; grind only)
  refine ⟨ple,ps,by change fixed p+M+R=target n; omega,⟨mpos,mcap⟩,wingPos,?_,q,by grind only,?_⟩
  · change (M : Rat)*(p.a+p.c : Rat) < (yHi*N-N-p.b+3)*p.a*p.c
    rw [←sa,←sb,←sc,←mEq]
    exact scaleABC _ _ _ _ _ _ _ Np rt (abcBound v hw)
  · change (M : Rat) < (yHi*N-N-p.a+p.c+2-q*(p.d+p.e))*p.a
    rw [←sa,←sc,←sd,←se,←mEq,←vq]
    exact scaleADE _ _ _ _ _ _ _ _ _ Np rt (adeBound v hw)

end Erdos1033.Butterfly
