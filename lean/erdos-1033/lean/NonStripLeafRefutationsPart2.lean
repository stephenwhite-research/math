import Erdos1033.MasterGlueExhaustion
import Erdos1033.Leaf1AndLeaf2Core
import Erdos1033.Leaf3AndForcedInvariants
import Erdos1033.FarkasAndLowerCutoff
import NonStripLeafRefutations
import Leaf4MarkedDataToLPRows

/-! Same-profile deductions for the non-strip branches. Integer weights select
nonnegative combinations; all signs are checked over continuous closed boxes.
Neither rational approximation of a profile nor an external solver is trusted. -/

set_option autoImplicit false
namespace Erdos1033.NonStripPart2
open Lean.Grind MasterGlue NonStrip
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

namespace Boxes
open SlotBounds.Check NonStrip.SlotField
attribute [local instance] Ring.intCast Semiring.natCast

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem additive (u : Nat → F) {n : Nat} (a b : Poly n) :
    value u (add a b) = value u a + value u b := by
  induction n with
  | zero => cases a; cases b; simp only [add,value,Ring.intCast_add]
  | succ n ih =>
    cases a <;> cases b <;> simp only [add,value,ih,Ring.intCast_add] <;> grind only

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem scaled (u : Nat → F) {n : Nat} (k : Int) (p : Poly n) :
    value u (mul k p) = Int.cast k * value u p := by
  induction p <;> simp_all only [mul,value,Ring.intCast_mul] <;> grind only

private theorem weighted {u : Nat → F} {n} {ps : List (Poly n)}
    (h : ∀ p ∈ ps, 0 ≤ value u p) (w : List Weight) : 0 ≤ value u (combo ps w) := by
  induction w with
  | nil => simp only [combo,value,Ring.intCast_zero,Std.le_refl]
  | cons a t ih =>
    obtain ⟨i,k⟩ := a
    have v : 0 ≤ value u (ps[i]?.getD (.c 0)) := by
      cases eqn : ps[i]? with
      | none => simp [value,Ring.intCast_zero]
      | some p => exact h p (List.mem_of_getElem? eqn)
    have kn := OrderedRing.nonneg_intCast_of_nonneg (R := F) (k:Int) (by omega)
    have := OrderedRing.mul_nonneg kn v
    simp only [combo,additive,scaled]; grind only

private theorem interpolate {l h x c k : F} (lo : l ≤ x) (hi : x ≤ h)
    (a : c+l*k < 0) (b : c+h*k < 0) : c+x*k < 0 := by
  rcases Std.le_total (a := 0) (b := k) with pos | neg
  · have := OrderedRing.mul_le_mul_of_nonneg_right hi pos; grind only
  · have := OrderedRing.mul_le_mul_of_nonpos_right lo neg; grind only

private theorem polarized {l h d x a b c : F} (dp : 0 < d) (lo : l ≤ x*d) (hi : x*d ≤ h)
    (ll : 2*d*d*a+2*l*d*b+2*l*l*c < 0) (lh : 2*d*d*a+(l+h)*d*b+2*l*h*c < 0)
    (hh : 2*d*d*a+2*h*d*b+2*h*h*c < 0) : a+x*(b+x*c) < 0 := by
  let f (z t : F) := 2*d*d*a+(z+t)*d*b+2*z*t*c
  have lin (z : F) (a' : f z l < 0) (b' : f z h < 0) : f z (x*d) < 0 := by
    have := interpolate (c := 2*d*d*a+z*d*b) (k := d*b+2*z*c) lo hi
      (by dsimp [f] at a'; grind only) (by dsimp [f] at b'; grind only)
    dsimp [f]; grind only
  have la := lin l (by dsimp [f]; grind only) lh
  have ha := lin h (by dsimp [f]; grind only) (by dsimp [f]; grind only)
  have mid := lin (x*d) (by dsimp [f] at la ⊢; grind only) (by dsimp [f] at ha ⊢; grind only)
  dsimp [f] at mid
  apply Std.not_le.mp; intro bad
  have := OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos dp dp)) bad
  grind only

/- Integer packing estimates from v3 §3061, independent of the field. -/
private theorem norm_add {n} (p q : Poly n) : norm (add p q) ≤ norm p+norm q := by
  induction n with
  | zero => cases p with | c i => cases q with | c j => exact Int.natAbs_add_le i j
  | succ n ih =>
    cases p <;> cases q <;> simp only [add,norm]
    · apply Int.natAbs_add_le
    · rename_i i a b c; have h := ih (.c i) a; simp only [norm] at h; omega
    · rename_i a b c i; have h := ih a (.c i); simp only [norm] at h; omega
    · rename_i a b c d e f; have := ih a d; have := ih b e; have := ih c f; omega

private theorem norm_mul {n} (i : Int) (p : Poly n) : norm (mul i p)=i.natAbs*norm p := by
  induction p <;> simp_all [mul,norm,Int.natAbs_mul,Nat.mul_add]

private theorem norm_fix {n} (p : Poly (n+1)) (f : Co) {k : Nat} (h : f.bound ≤ k) :
    norm (fix f p) ≤ k*norm p := by
  have hu : f.u.natAbs ≤ k := by unfold Co.bound at h; omega
  have hv : f.v.natAbs ≤ k := by unfold Co.bound at h; omega
  have hw : f.w.natAbs ≤ k := by unfold Co.bound at h; omega
  cases p with
  | c i => simp only [fix,norm,Int.natAbs_mul]; exact Nat.mul_le_mul_right _ hu
  | x a b c =>
    have h1 := norm_add (add (mul f.u a) (mul f.v b)) (mul f.w c)
    have h2 := norm_add (mul f.u a) (mul f.v b)
    simp only [norm_mul] at h1 h2
    have := Nat.mul_le_mul_right (norm a) hu
    have := Nat.mul_le_mul_right (norm b) hv
    have := Nat.mul_le_mul_right (norm c) hw
    simp only [fix,norm,Nat.mul_add]; omega

private theorem gridBound (b : Nat → I) {n} (p : Poly n) {H} (h : amp b n * norm p < H) :
    (grid b p).All (fun i => i.natAbs < H) := by
  induction n with
  | zero => cases p <;> simpa only [amp,Nat.one_mul,norm,grid,Grid.All] using h
  | succ n ih =>
    have aux (f : Co) (hf : f.bound ≤ (b n).bound) :=
      ih (fix f p) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (amp b n) (norm_fix p f hf))
        (show amp b n*((b n).bound*norm p) < H by simpa only [amp,Nat.mul_assoc] using h))
    exact ⟨aux _ (by unfold I.bound; omega),aux _ (by unfold I.bound; omega),
      aux _ (by unfold I.bound; omega)⟩

private theorem base_succ (m n : Nat) : base m (n+1)=base m n*(base m n*base m n) := by
  have hw : width m (n+1)=width m n+(width m n+width m n) := by
    simp only [width,Nat.pow_succ]; grind
  simp only [base,hw,Nat.pow_add]

private theorem mask_succ (m n : Nat) :
    mask m (n+1)=mask m n+base m n*(mask m n+base m n*mask m n) := by
  simp only [mask,Nat.shiftLeft_eq,base]; grind

private theorem append_lt {x y b t : Nat} (hx : x<b) (hy : y<t) : x+b*y < b*t := by
  have h := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hy)
  rw [Nat.mul_succ] at h
  omega

private theorem mask_lt (m n : Nat) : mask m n < base m n := by
  induction n with
  | zero => simp [mask,base,width,Nat.pow_succ]; have := Nat.two_pow_pos m; omega
  | succ n ih => rw [mask_succ,base_succ]; exact append_lt ih (append_lt ih ih)

private theorem bias {m n} (g : Grid n) (h : g.All (fun i => i.natAbs < 2^m)) :
    0 ≤ pack m g+(mask m n:Int) ∧ pack m g+(mask m n:Int) < (base m n:Int) := by
  induction g with
  | one i =>
    change i.natAbs < 2^m at h
    have h1 := Int.le_natAbs (a := i)
    have h2 := Int.le_natAbs (a := -i)
    simp only [Int.natAbs_neg] at h2
    simp only [pack,mask,base,width,Nat.pow_zero,Nat.mul_one,Nat.pow_succ,Int.natCast_mul]
    omega
  | @three n a b c ia ib ic =>
    have ⟨ha,ua⟩ := ia h.1; have ⟨hb,ub⟩ := ib h.2.1; have ⟨hc,uc⟩ := ic h.2.2
    let B : Int := base m n
    have hB : 0 ≤ B := Int.natCast_nonneg _
    have join {x y cap : Int} (hx : 0 ≤ x ∧ x < B) (hy : 0 ≤ y ∧ y < cap) :
        0 ≤ x+B*y ∧ x+B*y < B*cap := by
      have := Int.mul_nonneg hB hy.1
      have hm := Int.mul_le_mul_of_nonneg_left (show y+1 ≤ cap by omega) hB
      constructor <;> grind
    have := join ⟨ha,ua⟩ (join ⟨hb,ub⟩ ⟨hc,uc⟩)
    simp only [pack,mask_succ,base_succ,Int.natCast_mul,Int.natCast_add]
    dsimp [B] at this; grind

private theorem splitMask {a b c d k : Nat} (ha : a<2^k) (hc : c<2^k)
    (h : ((a+2^k*b) &&& (c+2^k*d)) = 0) : a &&& c = 0 ∧ b &&& d = 0 := by
  have l := congrArg (· % 2^k) h
  have r := congrArg (· / 2^k) h
  simp only [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hc,Nat.zero_mod] at l
  simp only [Nat.and_div_two_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,Nat.zero_add,Nat.zero_div] at r
  exact ⟨l,r⟩

private theorem mask_sound {m n} (g : Grid n) (fits : g.All (fun i => i.natAbs < 2^m))
    (zero : (pack m g+(mask m n:Int)).toNat &&& mask m n = 0) : g.All (· < 0) := by
  induction g with
  | one i =>
    let H := 2^m
    let z := (i+(H:Int)).toNat
    change z &&& H = 0 at zero
    obtain ⟨hb,hu⟩ := bias (.one i) fits
    change 0 ≤ i+(H:Int) at hb
    have hz : z < H*2 := (Int.toNat_lt hb).2 (by simpa [pack,mask,base,width,Nat.pow_succ,H] using hu)
    change i < 0
    apply Classical.byContradiction
    intro hn
    have hz' : H ≤ z := by dsimp [z]; omega
    have one : z/H=1 := Nat.div_eq_of_lt_le (k := 1) (by simpa using hz') (by simpa [Nat.mul_comm] using hz)
    have bit := congrArg (fun x : Nat => x.testBit m) zero
    simp only [H,Nat.testBit_and,Nat.testBit_two_pow,decide_true,
      Bool.and_true,Nat.zero_testBit] at bit
    rw [Nat.testBit_eq_decide_div_mod_eq] at bit
    change decide (z/H%2=1)=false at bit
    simp [one] at bit
  | @three n a b c ia ib ic =>
    have ⟨ha,ua⟩ := bias a fits.1
    have ⟨hb,ub⟩ := bias b fits.2.1
    have ⟨hc,_⟩ := bias c fits.2.2
    let B := base m n
    let k := mask m n
    let z (x : Grid n) := (pack m x+(k:Int)).toNat
    have hz : (pack m (.three a b c)+(mask m (n+1):Int)).toNat = z a+B*(z b+B*z c) := by
      have j : pack m (.three a b c)+(mask m (n+1):Int) =
          pack m a+(k:Int)+(B:Int)*(pack m b+k+(B:Int)*(pack m c+k)) := by
        simp only [pack,mask_succ,Int.natCast_add,Int.natCast_mul,B,k]; grind
      rw [j,Int.toNat_add ha (Int.mul_nonneg (Int.natCast_nonneg _) (Int.add_nonneg hb
        (Int.mul_nonneg (Int.natCast_nonneg _) hc))),Int.toNat_mul (Int.natCast_nonneg _)
        (Int.add_nonneg hb (Int.mul_nonneg (Int.natCast_nonneg _) hc)),
        Int.toNat_add hb (Int.mul_nonneg (Int.natCast_nonneg _) hc),
        Int.toNat_mul (Int.natCast_nonneg _) hc]
      rfl
    rw [hz,mask_succ] at zero
    obtain ⟨za,tail⟩ := splitMask ((Int.toNat_lt ha).2 ua) (mask_lt m n) zero
    obtain ⟨zb,zc⟩ := splitMask ((Int.toNat_lt hb).2 ub) (mask_lt m n) tail
    exact ⟨ia fits.1 za,ib fits.2.1 zb,ic fits.2.2 zc⟩

private theorem ipol_add (f : Nat → Co) {n} (p q : Poly n) :
    ipol f (add p q)=ipol f p+ipol f q := by
  induction n with
  | zero => cases p; cases q; rfl
  | succ n ih =>
    cases p <;> cases q <;> simp only [add,ipol,ih]
    · rename_i i j; have := ih (.c i) (.c j); simp only [add] at this; grind
    all_goals grind

private theorem ipol_mul (f : Nat → Co) {n} (k : Int) (p : Poly n) :
    ipol f (mul k p)=k*ipol f p := by
  induction n with
  | zero => cases p; rfl
  | succ n ih =>
    cases p <;> simp only [mul,ipol,ih]
    · rename_i i; have := ih (.c i); simp only [mul] at this; grind
    · grind

private theorem pack_eq {n} (p : Poly n) (b : Nat → I) (m : Nat) :
    pack m (grid b p)=ipol (weights b m) p := by
  induction n with
  | zero => cases p; rfl
  | succ n ih =>
    cases p <;> simp only [grid,fix,pack,ih,ipol,ipol_add,ipol_mul]
    · rename_i i
      have cg (k : Int) := ipol_mul (weights b m) k (Poly.c (n := n) i)
      simp only [mul] at cg
      simp only [cg,weights,combine,Int.shiftLeft_eq,base,Int.natCast_pow]; grind
    · simp only [weights,combine,Int.shiftLeft_eq,base,Int.natCast_pow]; grind

private theorem gridSound {u : Nat → F} {B : Nat → I} (box : ∀ i, inside (B i) (u i))
    {n} (p : Poly n) (ok : (grid B p).All (· < 0)) : value u p < 0 := by
  induction n with
  | zero =>
    cases p with
    | c k =>
      have neg : k < 0 := ok
      have pos := OrderedRing.pos_intCast_of_pos (R := F) (-k) (by omega)
      rw [Ring.intCast_neg] at pos; change (Int.cast k:F) < 0; grind only
  | succ n ih =>
    obtain ⟨hl,hm,hh⟩ := ok
    have l := ih _ hl; have m := ih _ hm; have h := ih _ hh
    obtain ⟨den,lo,hi⟩ := box n
    have dp := OrderedRing.pos_natCast_of_pos (R := F) (B n).d den
    cases p with
    | c k =>
      simp only [fix,value,I.lo,coef,Ring.intCast_mul,Ring.intCast_natCast] at l
      apply Std.not_le.mp; intro bad
      change 0 ≤ (Int.cast k:F) at bad
      have := OrderedRing.mul_nonneg (Std.le_of_lt (OrderedRing.mul_pos dp dp)) bad
      grind only
    | x a b c =>
      simp only [fix,I.lo,I.mid,I.hi,coef,additive,scaled,Ring.intCast_add,
        Ring.intCast_mul,Ring.intCast_natCast] at l m h
      exact polarized dp lo hi (by grind only) (by grind only) (by grind only)

private def neg (B : Nat → I) {n : Nat} (p : Poly n) : Bool :=
  packedNegative B p ((amp B n*norm p).log2+1)

private theorem neg_sound {u : Nat → F} {B : Nat → I} (box : ∀ i, inside (B i) (u i))
    {n} (p : Poly n) (ok : neg B p=true) : value u p < 0 := by
  simp only [neg,packedNegative,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact gridSound box p (mask_sound _ (gridBound B p ok.1) (by rw [pack_eq]; exact ok.2))

inductive Proof where
  | stop (coeff : List Weight)
  | split (axis : Nat) (interval : I) (left right : Proof)

def verify {n} (ps : List (Poly n)) (B : Nat → I) : Proof → Bool
  | .stop w => neg B (combo ps w)
  | .split i a l r => decide (B i = a) &&
      (verify ps (put B i a.left) l && verify ps (put B i a.right) r)

private theorem children {a : I} {x : F} (h : inside a x) : inside a.left x ∨ inside a.right x := by
  obtain ⟨den,lo,hi⟩ := h
  have two : ((2:Nat):F)=2 := by rw [← Semiring.ofNat_eq_natCast]
  have sc : ((2*a.d:Nat):F)=2*(a.d:F) := by rw [Semiring.natCast_mul,two]
  simp only [inside,I.left,I.right,Ring.intCast_add,Ring.intCast_mul,sc]
  by_cases side : 2*x*(a.d:F) ≤ Int.cast a.l+Int.cast a.h
  · left; exact ⟨by omega,by grind only,by grind only⟩
  · right; exact ⟨by omega,by grind only,by grind only⟩

theorem sound {u : Nat → F} {n} {ps : List (Poly n)} (rows : ∀ p ∈ ps, 0 ≤ value u p)
    (B : Nat → I) (box : ∀ i, inside (B i) (u i)) (t : Proof) (h : verify ps B t=true) : False := by
  induction t generalizing B with
  | stop w => exact (Std.not_lt_of_ge (weighted rows w)) (neg_sound box _ h)
  | split i a l r il ir =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,hl,hr⟩ := h
    rcases children (box i) with left | right
    · apply il _ _ hl
      intro j; by_cases eqn : i=j
      · subst j; simpa [put] using left
      · simpa [put,eqn] using box j
    · apply ir _ _ hr
      intro j; by_cases eqn : i=j
      · subst j; simpa [put] using right
      · simpa [put,eqn] using box j

end Boxes

-- BEGIN INTEGER DATA
namespace Numeric
open SlotBounds.Check NonStrip.SlotField
attribute [local instance] Ring.intCast Semiring.natCast
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- third: 7 leaves, 13 nodes.
private def thirdB : Nat → I
  | 0 => ⟨36,55,1000⟩
  | 1 => ⟨3,25,150⟩
  | 2 => ⟨25,32,50⟩
  | 3 => ⟨35,278,500⟩
  | 4 => ⟨0,139,125⟩
  | _ => ⟨0,0,1⟩
private def thirdP : List (Poly 5) := [
  (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0)),
  (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-1)) (.c 0)),
  (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 1) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)),
  (.x (.x (.x (.x (.c (-1)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)),
  (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0) (.c 0))),
  (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 2)) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)),
  (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0))]
private def thirdT : Boxes.Proof :=
  (.split 1 ⟨3,25,150⟩ (.stop [(0,27),(4,22),(5,5),(6,1000),(7,107)])
    (.split 4 ⟨0,139,125⟩ (.split 4 ⟨0,139,250⟩ (.split 3 ⟨35,278,500⟩ (.split 4 ⟨0,139,500⟩ (.stop [(4,1)]) (.split 1 ⟨28,50,300⟩ (.stop [(4,5),(6,20),(7,4)]) (.stop [(3,1),(4,10),(7,5)])))
    (.stop [(4,11),(7,86),(8,100)])) (.stop [(4,2),(7,5)])) (.stop [(7,1)])))
set_option maxHeartbeats 1000000000 in
private theorem thirdChecked :
    Boxes.verify thirdP thirdB thirdT = true := by decide +kernel
theorem thirdEmpty (d s q X G : F)
    (b0 : 9/250 ≤ d ∧ d ≤ 11/200)
    (b1 : 1/50 ≤ s ∧ s ≤ 1/6)
    (b2 : 1/2 ≤ q ∧ q ≤ 16/25)
    (b3 : 7/100 ≤ X ∧ X ≤ 139/250)
    (b4 : 0 ≤ G ∧ G ≤ 139/125)
    (_h0 : 0 ≤ G*(1 - q) - 2*d)
    (_h1 : 0 ≤ -G + 2*X)
    (_h2 : 0 ≤ -X + d + 1/2)
    (_h3 : 0 ≤ X*(q - 3*s) - d)
    (_h4 : 0 ≤ X*(q - 3*s) - d - (-G + 2*X)*(q/2 - s*(X*(1 - q) - d + 3/2)))
    (_h5 : 0 ≤ -q*(-G*s - d + 1/2) + q - s*(3/2 - d) + 3*s - 1/2)
    (_h6 : 0 ≤ -3*X*s^2 + X*s*(1 - q) - d*s + (d + s*(G + X))*(-q*(-G*s - d + 1/2) + q - s*(3/2 - d) + 3*s - 1/2))
    (_h7 : 0 ≤ -G*s*(X - d + 3/2) - d*(X - d + 1/2) + s*(-X*(X - d + 1/2) + X + d + 1/2))
    (_h8 : 0 ≤ d + 3*s*(G - X))
    : False := by
  let u : Nat → F
    | 0 => d
    | 1 => s
    | 2 => q
    | 3 => X
    | 4 => G
    | _ => 0
  apply Boxes.sound (u := u) ?_ thirdB ?_ thirdT thirdChecked
  · intro p hp
    simp only [thirdP,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
  · intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (i)))))
    all_goals simp only [thirdB,inside,u] <;> grind only


-- noncut1: 74 leaves, 147 nodes.
private def noncut1B : Nat → I
  | 0 => ⟨3600,4731,100000⟩
  | 1 => ⟨3,25,150⟩
  | 2 => ⟨1,2,2⟩
  | 3 => ⟨1,200,50⟩
  | 4 => ⟨0,1,1⟩
  | _ => ⟨0,0,1⟩
private def noncut1P : List (Poly 5) := [
  (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.x (.c 1) (.c (-1)) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c (-1)) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.x (.c 3) (.c 6) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 10) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 0) (.c 12) (.c 0)) (.c 0) (.c 0)) (.c 0))) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-1)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 2) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-10)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-12)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 24) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 12) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-24)) (.c 0)) (.c 0) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c (-10)) (.c 0)) (.c 0)) (.x (.c 1) (.x (.c 1) (.c 10) (.c 0)) (.c 0)) (.c (-1))) (.x (.x (.x (.c 0) (.c 10) (.c 0)) (.x (.c (-9)) (.c (-30)) (.c 0)) (.c 0)) (.x (.x (.c 5) (.c (-20)) (.c 0)) (.x (.c 3) (.c 30) (.c 0)) (.c 0)) (.x (.x (.c (-5)) (.c 10) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.c 30) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-60)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 30) (.c 0)) (.c 0) (.c 0)))) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))]
private def noncut1T : Boxes.Proof :=
  (.split 3 ⟨1,200,50⟩ (.split 3 ⟨2,201,100⟩ (.split 3 ⟨4,203,200⟩ (.split 3 ⟨8,207,400⟩ (.stop [(1,10),(3,2),(6,3)])
    (.split 1 ⟨3,25,150⟩ (.split 2 ⟨1,2,2⟩ (.split 1 ⟨6,28,300⟩ (.stop [(6,1)])
    (.split 2 ⟨2,3,4⟩ (.stop [(3,1)]) (.split 3 ⟨215,414,800⟩ (.split 1 ⟨34,56,600⟩ (.stop [(6,1)])
    (.split 2 ⟨5,6,8⟩ (.stop [(3,1),(6,1)]) (.split 4 ⟨0,1,1⟩ (.stop [(1,5),(3,1),(6,5),(7,2)]) (.stop [(6,1)])))) (.stop [(6,1)])))) (.stop [(1,20),(6,14),(7,1)])) (.split 2 ⟨1,2,2⟩ (.split 1 ⟨28,50,300⟩ (.split 3 ⟨215,414,800⟩ (.split 2 ⟨2,3,4⟩ (.stop [(2,5),(3,2),(6,2),(7,1)]) (.split 2 ⟨5,6,8⟩ (.split 1 ⟨56,78,600⟩ (.split 4 ⟨0,1,1⟩ (.split 4 ⟨0,1,2⟩ (.stop [(3,2),(6,1),(7,5)])
    (.split 3 ⟨430,629,1600⟩ (.stop [(1,20),(3,6),(6,6),(7,3)]) (.split 2 ⟨10,11,16⟩ (.stop [(3,1),(6,1)]) (.split 1 ⟨112,134,1200⟩ (.stop [(3,1),(6,1)])
    (.split 0 ⟨3600,4731,100000⟩ (.split 4 ⟨1,2,4⟩ (.stop [(3,2),(6,3),(7,5)]) (.stop [(1,1),(3,11),(6,17),(7,20)])) (.stop [(6,1)])))))) (.stop [(1,4),(3,1),(6,5)])) (.split 4 ⟨0,1,1⟩ (.split 2 ⟨10,11,16⟩ (.stop [(2,100),(3,49),(6,47),(7,41)])
    (.split 3 ⟨430,629,1600⟩ (.stop [(8,1)]) (.split 1 ⟨134,156,1200⟩ (.split 4 ⟨0,1,2⟩ (.stop [(7,1)])
    (.split 0 ⟨3600,4731,100000⟩ (.split 2 ⟨21,22,32⟩ (.stop [(3,498),(6,587),(7,1000)]) (.split 1 ⟨268,290,2400⟩ (.split 4 ⟨1,2,4⟩ (.stop [(3,2),(6,2),(7,5)]) (.split 0 ⟨7200,8331,200000⟩ (.split 3 ⟨1059,1258,3200⟩ (.stop [(1,2),(3,8),(6,13),(7,20)])
    (.stop [(3,7),(6,14),(7,20)])) (.stop [(1,1),(3,1),(6,4),(7,5)])))
    (.stop [(3,1),(6,2),(7,5)]))) (.stop [(2,1),(3,1),(6,4),(7,5),(8,1)]))) (.stop [(2,1),(7,1)])))) (.stop [(1,6),(3,8),(6,20),(7,16),(8,1)])))
    (.split 1 ⟨56,78,600⟩ (.split 4 ⟨0,1,1⟩ (.split 3 ⟨430,629,1600⟩ (.stop [(1,20),(3,4),(6,5),(7,3)])
    (.split 4 ⟨0,1,2⟩ (.stop [(3,1),(6,1),(7,5)]) (.split 2 ⟨11,12,16⟩ (.split 1 ⟨112,134,1200⟩ (.stop [(1,15),(3,6),(6,20),(7,13)])
    (.split 0 ⟨3600,4731,100000⟩ (.split 3 ⟨1059,1258,3200⟩ (.split 1 ⟨246,268,2400⟩ (.split 4 ⟨1,2,4⟩ (.stop [(1,9),(3,7),(6,17),(7,20)]) (.stop [(1,4),(3,1),(6,5)]))
    (.split 2 ⟨22,23,32⟩ (.split 4 ⟨1,2,4⟩ (.stop [(1,1),(3,6),(6,10),(7,20)]) (.stop [(1,4),(3,4),(6,9),(7,10)])) (.stop [(1,1),(6,1),(7,1)]))) (.split 4 ⟨1,2,4⟩ (.stop [(3,1),(6,4),(7,5)])
    (.stop [(6,5),(7,4)]))) (.stop [(6,1)]))) (.stop [(1,5),(6,4),(7,2)])))) (.stop [(1,1),(6,1)])) (.split 4 ⟨0,1,1⟩ (.split 4 ⟨0,1,2⟩ (.stop [(7,1)])
    (.split 3 ⟨430,629,1600⟩ (.stop [(1,1)]) (.stop [(1,27),(3,14),(6,57),(7,100)]))) (.stop [(1,5),(6,5),(7,1)]))))) (.split 2 ⟨2,3,4⟩ (.split 4 ⟨0,1,1⟩ (.stop [(3,4),(6,4),(7,5)])
    (.stop [(2,1),(6,1)])) (.split 1 ⟨56,78,600⟩ (.split 4 ⟨0,1,1⟩ (.split 4 ⟨0,1,2⟩ (.stop [(3,1),(6,2),(7,5)]) (.stop [(3,1),(6,5),(7,4)])) (.stop [(6,1)]))
    (.split 4 ⟨0,1,1⟩ (.split 2 ⟨5,6,8⟩ (.split 4 ⟨0,1,2⟩ (.stop [(3,1),(6,1),(7,5)])
    (.split 1 ⟨134,156,1200⟩ (.split 0 ⟨3600,4731,100000⟩ (.split 2 ⟨10,11,16⟩ (.stop [(3,6),(6,9),(7,10)])
    (.split 3 ⟨629,828,1600⟩ (.split 4 ⟨1,2,4⟩ (.stop [(3,1),(6,3),(7,5)]) (.stop [(3,1),(6,5),(7,5)])) (.stop [(6,1)]))) (.stop [(6,1)])) (.stop [(2,5),(3,3),(6,15),(7,20)]))) (.stop [(6,2),(7,5)])) (.stop [(2,2),(6,5),(7,2)])))))
    (.split 2 ⟨2,3,4⟩ (.stop [(2,1)]) (.stop [(2,4),(6,2),(7,5)]))) (.stop [(1,20),(6,9),(7,4)])))) (.split 1 ⟨3,25,150⟩ (.stop [(6,1)])
    (.split 2 ⟨1,2,2⟩ (.split 3 ⟨207,406,400⟩ (.split 1 ⟨28,50,300⟩ (.split 4 ⟨0,1,1⟩ (.stop [(3,95),(6,1000),(7,634)]) (.stop [(6,1)]))
    (.split 2 ⟨2,3,4⟩ (.stop [(2,20),(6,13),(7,8)]) (.split 1 ⟨78,100,600⟩ (.stop [(2,3),(6,5),(7,5)]) (.stop [(7,1)])))) (.stop [(2,1),(6,5),(7,1)])) (.stop [(1,2),(6,4),(7,5)])))) (.stop [(6,1)]))
    (.stop [(6,1)]))
set_option maxHeartbeats 1000000000 in
private theorem noncut1Checked :
    Boxes.verify noncut1P noncut1B noncut1T = true := by decide +kernel
theorem noncut1Empty (d s q X P : F)
    (b0 : 9/250 ≤ d ∧ d ≤ 4731/100000)
    (b1 : 1/50 ≤ s ∧ s ≤ 1/6)
    (b2 : 1/2 ≤ q ∧ q ≤ 1)
    (b3 : 1/50 ≤ X ∧ X ≤ 4)
    (b4 : 0 ≤ P ∧ P ≤ 1)
    (_h0 : 0 ≤ -d*(2*X + 1) + s*(3/2 - d))
    (_h1 : 0 ≤ X*(1 - q) - s)
    (_h2 : 0 ≤ X*q - s*(3*X + 1))
    (_h3 : 0 ≤ -(1 - q)*(2*X + 1) + (3*X + 1)*(-q*(-2*X*d - d + 1/2) - s*(3/2 - d) + 2*s + 1/2))
    (_h4 : 0 ≤ 2*d*(X - s))
    (_h5 : 0 ≤ -2*d*(X - s) + s)
    (_h6 : 0 ≤ -P*(-2*d*(X - s) + s) - 6*d*(X - s) - 2*d*(2*X + 1) + 2*s*(3/2 - d) - s)
    (_h7 : 0 ≤ P*(1 - q)*(2*X*q - 2*s*(3*X + 1) + (3*X + 1)*(10*d*(X*(1 - q) - s) + q - 3*s)) - (3*X + 1)*(4*q - 2)*(P*s + 2*d*(X - s)))
    (_h8 : 0 ≤ X*(1 - 3*s) - 2*s)
    : False := by
  let u : Nat → F
    | 0 => d
    | 1 => s
    | 2 => q
    | 3 => X
    | 4 => P
    | _ => 0
  apply Boxes.sound (u := u) ?_ noncut1B ?_ noncut1T noncut1Checked
  · intro p hp
    simp only [noncut1P,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
  · intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (i)))))
    all_goals simp only [noncut1B,inside,u] <;> grind only


-- noncut2: 49 leaves, 97 nodes.
private def noncut2B : Nat → I
  | 0 => ⟨3600,4731,100000⟩
  | 1 => ⟨3,25,150⟩
  | 2 => ⟨1,2,2⟩
  | 3 => ⟨1,200,50⟩
  | 4 => ⟨0,1,1⟩
  | _ => ⟨0,0,1⟩
private def noncut2P : List (Poly 5) := [
  (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.x (.c 1) (.c (-1)) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c (-1)) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.x (.c 3) (.c 6) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 10) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.c 0) (.x (.x (.c 0) (.c 12) (.c 0)) (.c 0) (.c 0)) (.c 0))) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-1)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.x (.c 1) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 2) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-10)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 8) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-12)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c (-8)) (.c 0)) (.x (.c 0) (.c 24) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 12) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-24)) (.c 0)) (.c 0) (.c 0)) (.c 0))) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-5)) (.c (-10)) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 4) (.c 0)) (.x (.c 3) (.c 10) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c (-15)) (.c (-30)) (.c 0)) (.c 0)) (.x (.x (.c 7) (.c 4) (.c 0)) (.x (.c 9) (.c 30) (.c 0)) (.c 0)) (.x (.x (.c (-7)) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.c 0) (.c 12) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-24)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 12) (.c 0)) (.c 0) (.c 0)))) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0))]
private def noncut2T : Boxes.Proof :=
  (.split 3 ⟨1,200,50⟩ (.split 3 ⟨2,201,100⟩ (.split 3 ⟨4,203,200⟩ (.split 3 ⟨8,207,400⟩ (.stop [(1,10),(3,2),(6,3)])
    (.split 1 ⟨3,25,150⟩ (.split 2 ⟨1,2,2⟩ (.split 1 ⟨6,28,300⟩ (.stop [(6,1)])
    (.split 2 ⟨2,3,4⟩ (.stop [(3,1)]) (.split 3 ⟨215,414,800⟩ (.split 1 ⟨34,56,600⟩ (.stop [(6,1)])
    (.split 4 ⟨0,1,1⟩ (.stop [(1,20),(3,6),(6,19),(7,7)]) (.stop [(6,1)]))) (.stop [(6,1)])))) (.stop [(1,100),(6,68),(7,3)])) (.split 2 ⟨1,2,2⟩ (.split 1 ⟨28,50,300⟩ (.split 3 ⟨215,414,800⟩ (.split 2 ⟨2,3,4⟩ (.stop [(2,5),(3,2),(6,2),(7,1)]) (.split 2 ⟨5,6,8⟩ (.split 1 ⟨56,78,600⟩ (.split 4 ⟨0,1,1⟩ (.split 3 ⟨430,629,1600⟩ (.stop [(1,20),(3,5),(6,5),(7,3)])
    (.split 4 ⟨0,1,2⟩ (.stop [(3,2),(6,2),(7,5)]) (.stop [(3,13),(6,18),(7,20)]))) (.stop [(1,4),(3,1),(6,5)])) (.split 1 ⟨134,156,1200⟩ (.split 3 ⟨430,629,1600⟩ (.stop [(8,1)])
    (.split 4 ⟨0,1,1⟩ (.stop [(3,6),(6,5),(7,20)]) (.stop [(3,2),(6,4),(7,5)]))) (.stop [(7,1)])))
    (.split 1 ⟨56,78,600⟩ (.split 4 ⟨0,1,1⟩ (.split 3 ⟨430,629,1600⟩ (.stop [(1,20),(3,4),(6,5),(7,3)])
    (.split 4 ⟨0,1,2⟩ (.stop [(3,1),(6,1),(7,5)]) (.split 1 ⟨112,134,1200⟩ (.stop [(1,14),(3,5),(6,20),(7,11)]) (.split 0 ⟨3600,4731,100000⟩ (.split 2 ⟨11,12,16⟩ (.split 4 ⟨1,2,4⟩ (.stop [(1,2),(3,5),(6,13),(7,20)]) (.stop [(1,2),(3,1),(6,5),(7,4)])) (.stop [(1,1),(6,1),(7,1)]))
    (.stop [(6,1)]))))) (.stop [(1,1),(6,1)])) (.split 4 ⟨0,1,1⟩ (.stop [(7,1)]) (.stop [(1,5),(6,5),(7,1)]))))) (.split 2 ⟨2,3,4⟩ (.split 1 ⟨56,78,600⟩ (.stop [(3,1),(6,1)])
    (.stop [(2,20),(3,5),(6,17),(7,9)])) (.split 1 ⟨56,78,600⟩ (.split 4 ⟨0,1,1⟩ (.split 4 ⟨0,1,2⟩ (.stop [(3,1),(6,3),(7,5)]) (.stop [(3,2),(6,20),(7,13)])) (.stop [(6,1)]))
    (.split 4 ⟨0,1,1⟩ (.split 2 ⟨5,6,8⟩ (.split 4 ⟨0,1,2⟩ (.stop [(3,1),(6,1),(7,5)])
    (.stop [(3,1),(6,4),(7,5)])) (.stop [(6,2),(7,5)])) (.stop [(6,5),(7,3)])))))
    (.stop [(2,4),(6,2),(7,5)])) (.stop [(1,20),(6,9),(7,3)])))) (.split 1 ⟨3,25,150⟩ (.stop [(6,1)])
    (.split 2 ⟨1,2,2⟩ (.split 3 ⟨207,406,400⟩ (.split 1 ⟨28,50,300⟩ (.split 4 ⟨0,1,1⟩ (.stop [(3,97),(6,1000),(7,642)]) (.stop [(6,1)]))
    (.split 2 ⟨2,3,4⟩ (.stop [(2,1),(6,1),(7,1)]) (.stop [(2,2),(6,3),(7,5)]))) (.stop [(2,1),(6,5),(7,1)])) (.split 2 ⟨3,4,4⟩ (.split 1 ⟨28,50,300⟩ (.stop [(6,1),(7,1)])
    (.stop [(7,1)])) (.stop [(7,1)]))))) (.stop [(6,1)]))
    (.stop [(6,1)]))
set_option maxHeartbeats 1000000000 in
private theorem noncut2Checked :
    Boxes.verify noncut2P noncut2B noncut2T = true := by decide +kernel
theorem noncut2Empty (d s q X P : F)
    (b0 : 9/250 ≤ d ∧ d ≤ 4731/100000)
    (b1 : 1/50 ≤ s ∧ s ≤ 1/6)
    (b2 : 1/2 ≤ q ∧ q ≤ 1)
    (b3 : 1/50 ≤ X ∧ X ≤ 4)
    (b4 : 0 ≤ P ∧ P ≤ 1)
    (_h0 : 0 ≤ -d*(2*X + 1) + s*(3/2 - d))
    (_h1 : 0 ≤ X*(1 - q) - s)
    (_h2 : 0 ≤ X*q - s*(3*X + 1))
    (_h3 : 0 ≤ -(1 - q)*(2*X + 1) + (3*X + 1)*(-q*(-2*X*d - d + 1/2) - s*(3/2 - d) + 2*s + 1/2))
    (_h4 : 0 ≤ 2*d*(X - s))
    (_h5 : 0 ≤ -2*d*(X - s) + s)
    (_h6 : 0 ≤ -P*(-2*d*(X - s) + s) - 6*d*(X - s) - 2*d*(2*X + 1) + 2*s*(3/2 - d) - s)
    (_h7 : 0 ≤ P*(1 - q)*(4*X*q - 2*d*(1 - q)*(3*X + 1)^2 - 4*s*(3*X + 1) + (3*X + 1)*(10*d*(X*(1 - q) - s) + q - 3*s)) - (3*X + 1)*(4*q - 2)*(P*s + 2*d*(X - s)))
    (_h8 : 0 ≤ X*(1 - 3*s) - 2*s)
    : False := by
  let u : Nat → F
    | 0 => d
    | 1 => s
    | 2 => q
    | 3 => X
    | 4 => P
    | _ => 0
  apply Boxes.sound (u := u) ?_ noncut2B ?_ noncut2T noncut2Checked
  · intro p hp
    simp only [noncut2P,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
  · intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (i)))))
    all_goals simp only [noncut2B,inside,u] <;> grind only


-- lowerlo: 94 leaves, 187 nodes.
private def lowerloB : Nat → I
  | 0 => ⟨44,55,1000⟩
  | 1 => ⟨9,50,300⟩
  | 2 => ⟨50,93,100⟩
  | 3 => ⟨14,111,200⟩
  | 4 => ⟨72,555,500⟩
  | 5 => ⟨11,125,125⟩
  | 6 => ⟨1,2,2⟩
  | _ => ⟨0,0,1⟩
private def lowerloP : List (Poly 7) := [
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 2) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-1)) (.c 0)) (.c 1) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 1) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 1) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.c 1) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 1) (.x (.c 9) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c (-2)) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 2) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)),
  (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)),
  (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))]
private def lowerloT : Boxes.Proof :=
  (.split 4 ⟨72,555,500⟩ (.split 4 ⟨144,627,1000⟩ (.split 1 ⟨9,50,300⟩ (.split 4 ⟨288,771,2000⟩ (.split 5 ⟨11,125,125⟩ (.split 3 ⟨14,111,200⟩ (.stop [(0,2),(7,2),(11,4),(16,5)]) (.split 2 ⟨50,93,100⟩ (.split 1 ⟨18,59,600⟩ (.stop [(0,4),(10,2),(13,5),(15,1),(16,1)]) (.split 2 ⟨100,143,200⟩ (.stop [(3,1),(7,31),(10,100),(11,9),(13,59),(15,6)]) (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 4 ⟨576,1059,4000⟩ (.stop [(0,1)]) (.split 5 ⟨22,136,250⟩ (.stop [(0,11),(11,50),(13,18),(15,8)]) (.stop [(0,1),(11,5),(13,1),(15,1)]))))))
    (.stop [(0,1)]))) (.split 1 ⟨18,59,600⟩ (.stop [(0,17),(3,1),(10,4),(12,12),(15,20),(16,14)]) (.split 4 ⟨576,1059,4000⟩ (.stop [(0,10),(10,3)])
    (.split 2 ⟨50,93,100⟩ (.stop [(0,100),(3,3),(10,56),(13,58),(15,34),(16,31)]) (.stop [(0,1)])))))
    (.split 5 ⟨11,125,125⟩ (.split 3 ⟨14,111,200⟩ (.stop [(16,1)]) (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.stop [(13,20),(15,17),(16,7)]))) (.stop [(3,1),(13,20),(15,12),(16,11)]))) (.split 4 ⟨288,771,2000⟩ (.split 3 ⟨14,111,200⟩ (.stop [(0,1),(7,1),(16,1)]) (.split 2 ⟨50,93,100⟩ (.split 5 ⟨11,125,125⟩ (.split 4 ⟨576,1059,4000⟩ (.stop [(0,88),(3,2),(7,100),(10,12),(13,3),(15,19)]) (.split 6 ⟨1,2,2⟩ (.stop [(3,1)]) (.split 2 ⟨100,143,200⟩ (.split 3 ⟨125,222,400⟩ (.split 1 ⟨59,100,600⟩ (.split 5 ⟨22,136,250⟩ (.stop [(7,29),(11,100),(13,24),(15,12)])
    (.stop [(7,2),(11,5),(13,1),(15,1)])) (.stop [(7,1)])) (.split 5 ⟨22,136,250⟩ (.split 1 ⟨59,100,600⟩ (.stop [(7,10),(11,6),(13,9),(15,9)])
    (.stop [(7,5),(13,1),(15,3)])) (.stop [(7,2),(15,5)])))
    (.split 5 ⟨22,136,250⟩ (.split 1 ⟨59,100,600⟩ (.split 5 ⟨44,158,500⟩ (.split 4 ⟨1635,2118,8000⟩ (.stop [(0,12),(7,11),(11,11),(13,20),(15,8)]) (.stop [(0,6),(7,7),(13,20),(15,6)]))
    (.split 4 ⟨1635,2118,8000⟩ (.split 3 ⟨125,222,400⟩ (.stop [(0,485),(7,413),(11,1000),(13,356),(15,215)]) (.stop [(0,14),(7,16),(11,9),(13,20),(15,17)])) (.split 3 ⟨125,222,400⟩ (.split 6 ⟨3,4,4⟩ (.stop [(0,2),(7,2),(13,1),(15,5),(16,2)])
    (.split 1 ⟨118,159,1200⟩ (.split 0 ⟨44,55,1000⟩ (.split 2 ⟨243,286,400⟩ (.split 4 ⟨3753,4236,16000⟩ (.split 3 ⟨250,347,800⟩ (.stop [(0,2),(7,3),(16,5)]) (.split 5 ⟨202,316,1000⟩ (.stop [(0,7),(7,9),(13,20),(15,6)])
    (.split 0 ⟨88,99,2000⟩ (.split 1 ⟨236,277,2400⟩ (.stop [(0,9),(7,10),(11,3),(13,20),(15,8)]) (.stop [(0,48),(7,57),(13,100),(15,40)])) (.stop [(0,2),(7,3),(13,5),(15,2)])))) (.split 3 ⟨250,347,800⟩ (.stop [(16,1)]) (.stop [(0,36),(7,43),(13,100),(15,39),(16,2)])))
    (.stop [(0,5),(13,4),(15,2),(16,1)])) (.stop [(0,2),(7,3),(13,5),(15,2)])) (.split 0 ⟨44,55,1000⟩ (.split 2 ⟨243,286,400⟩ (.split 4 ⟨3753,4236,16000⟩ (.stop [(0,15),(7,20),(13,20),(15,9)]) (.stop [(0,5007),(7,6656),(13,10000),(15,4483),(16,737)]))
    (.stop [(0,91),(7,47),(13,100),(15,41),(16,9)])) (.stop [(0,1),(7,1),(13,1)])))) (.stop [(0,47),(7,58),(13,100),(15,71)])))) (.split 3 ⟨125,222,400⟩ (.stop [(0,4),(7,5),(13,2),(15,2)])
    (.stop [(0,15),(7,20),(13,18),(15,17)]))) (.split 3 ⟨125,222,400⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨1635,2118,8000⟩ (.stop [(0,3),(7,2),(11,5),(15,2)]) (.split 0 ⟨44,55,1000⟩ (.split 1 ⟨118,159,1200⟩ (.split 5 ⟨158,272,500⟩ (.split 6 ⟨3,4,4⟩ (.stop [(0,2),(7,2),(15,5),(16,1)]) (.split 2 ⟨243,286,400⟩ (.split 4 ⟨3753,4236,16000⟩ (.split 3 ⟨250,347,800⟩ (.stop [(0,2),(7,3),(16,5)]) (.stop [(0,11),(7,13),(13,20),(15,11),(16,1)])) (.stop [(0,47),(7,63),(13,100),(15,56),(16,12)]))
    (.stop [(0,5),(13,4),(15,2),(16,1)]))) (.stop [(0,2),(7,2),(15,5),(16,1)]))
    (.split 6 ⟨3,4,4⟩ (.stop [(0,2),(7,2),(15,5),(16,1)]) (.split 5 ⟨158,272,500⟩ (.split 2 ⟨243,286,400⟩ (.stop [(0,571),(7,828),(13,1000),(15,613),(16,98)])
    (.stop [(0,20),(7,10),(13,17),(15,11),(16,3)])) (.stop [(0,2),(7,3),(15,5),(16,1)])))) (.stop [(0,1),(7,1),(13,1),(15,1)])))
    (.stop [(0,4),(7,5),(13,1),(15,2)])) (.stop [(0,1),(7,2),(15,5)]))))))
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)]) (.split 4 ⟨576,1059,4000⟩ (.stop [(0,52),(3,2),(7,100),(13,1),(15,26)]) (.split 6 ⟨3,4,4⟩ (.split 3 ⟨125,222,400⟩ (.stop [(0,88),(3,2),(7,100),(13,23),(15,90)]) (.stop [(3,1)]))
    (.stop [(0,1),(7,3),(13,1),(15,5)]))))) (.stop [(0,1)])))
    (.split 3 ⟨14,111,200⟩ (.stop [(16,1)]) (.split 5 ⟨11,125,125⟩ (.split 2 ⟨50,93,100⟩ (.split 6 ⟨1,2,2⟩ (.stop [(3,1)]) (.split 5 ⟨22,136,250⟩ (.split 4 ⟨1059,1542,4000⟩ (.split 5 ⟨44,158,500⟩ (.stop [(0,2),(7,2),(13,10),(15,3)]) (.split 3 ⟨125,222,400⟩ (.split 1 ⟨59,100,600⟩ (.split 2 ⟨100,143,200⟩ (.stop [(7,3),(13,5),(15,3),(16,1)]) (.split 4 ⟨2118,2601,8000⟩ (.split 6 ⟨3,4,4⟩ (.stop [(13,3),(15,5),(16,2)])
    (.stop [(0,3),(7,4),(13,10),(15,4),(16,1)])) (.stop [(13,5),(15,3),(16,1)])))
    (.stop [(0,14),(7,19),(13,20),(15,14),(16,4)])) (.stop [(0,1),(7,2),(13,5),(15,4)])))
    (.stop [(13,1)])) (.split 4 ⟨1059,1542,4000⟩ (.split 3 ⟨125,222,400⟩ (.split 1 ⟨59,100,600⟩ (.split 2 ⟨100,143,200⟩ (.stop [(7,1),(13,1),(15,1)])
    (.split 4 ⟨2118,2601,8000⟩ (.split 5 ⟨158,272,500⟩ (.stop [(0,53),(7,71),(13,86),(15,100),(16,33)]) (.stop [(15,1)])) (.stop [(13,1),(15,1)]))) (.stop [(0,73),(7,100),(13,69),(15,99),(16,28)])) (.stop [(15,1)]))
    (.stop [(13,1),(15,1)]))))
    (.split 5 ⟨22,136,250⟩ (.stop [(0,98),(3,3),(8,9),(13,100),(16,12)]) (.split 2 ⟨143,186,200⟩ (.split 4 ⟨1059,1542,4000⟩ (.split 6 ⟨1,2,2⟩ (.stop [(3,1)]) (.stop [(0,20),(8,1),(13,8),(15,8),(16,1)]))
    (.stop [(3,1),(8,1),(13,20),(15,1),(16,4)])) (.stop [(0,1)])))) (.split 5 ⟨136,250,250⟩ (.split 2 ⟨50,93,100⟩ (.split 6 ⟨1,2,2⟩ (.stop [(3,1)]) (.stop [(0,12),(3,2),(7,30),(13,1),(15,100)])) (.stop [(0,100),(3,3),(8,13),(13,76),(15,16),(16,12)]))
    (.stop [(12,1)])))))) (.stop [(3,76),(4,27),(13,327),(15,597),(16,1000)]))
    (.stop [(16,1)]))
set_option maxHeartbeats 1000000000 in
private theorem lowerloChecked :
    Boxes.verify lowerloP lowerloB lowerloT = true := by decide +kernel
theorem lowerloEmpty (d s q X G P U : F)
    (b0 : 11/250 ≤ d ∧ d ≤ 11/200)
    (b1 : 3/100 ≤ s ∧ s ≤ 1/6)
    (b2 : 1/2 ≤ q ∧ q ≤ 93/100)
    (b3 : 7/100 ≤ X ∧ X ≤ 111/200)
    (b4 : 18/125 ≤ G ∧ G ≤ 111/100)
    (b5 : 11/125 ≤ P ∧ P ≤ 1)
    (b6 : 1/2 ≤ U ∧ U ≤ 1)
    (_h0 : 0 ≤ G*(1 - q) - 2*d)
    (_h1 : 0 ≤ -G + 2*X)
    (_h2 : 0 ≤ -X + d + 1/2)
    (_h3 : 0 ≤ U - X + d - 1/2)
    (_h4 : 0 ≤ -G + P + 2*d)
    (_h5 : 0 ≤ -P + U)
    (_h6 : 0 ≤ X*(q - 3*s) - d)
    (_h7 : 0 ≤ X*(q - 3*s) - d - (-G + 2*X)*(q/2 - s*(X*(1 - q) - d + 3/2)))
    (_h8 : 0 ≤ -q*(-G*s - d + 1/2) - s*(3/2 - d) + 1/2)
    (_h9 : 0 ≤ -q*(-q*(-G*s - d + 1/2) - s*(3/2 - d) + 1/2) + (1 - q)*(q - 3*s))
    (_h10 : 0 ≤ -P*s*(2*q - 1) + q*(-q*(-G*s - d + 1/2) + q - s*(3/2 - d) + 3*s - 1/2))
    (_h11 : 0 ≤ s*(3*G*s + 2*d) - (1 - q)*(G*s + d) + (d + s*(G + X))*(-q*(-G*s - d + 1/2) - s*(3/2 - d) + 1/2))
    (_h12 : 0 ≤ -G*s - P*s - d + s*(3/2 - d) - s*(G - 2*d))
    (_h13 : 0 ≤ P*(-G*s - P*s - d + s*(3/2 - d)) - U*s*(G - 2*d))
    (_h14 : 0 ≤ P*(-G*s - P*s - d + s*(3/2 - d) - s*(G - 2*d)) - s*(G - 2*d)*(-P + U))
    (_h15 : 0 ≤ P*(-G*s - P*s - d + s*(3/2 - d) - s*(G - 2*d)) - s*(-P + U)*(P - U + X - d + 1/2))
    (_h16 : 0 ≤ -d + 3*s*(-G + X))
    : False := by
  let u : Nat → F
    | 0 => d
    | 1 => s
    | 2 => q
    | 3 => X
    | 4 => G
    | 5 => P
    | 6 => U
    | _ => 0
  apply Boxes.sound (u := u) ?_ lowerloB ?_ lowerloT lowerloChecked
  · intro p hp
    simp only [lowerloP,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
  · intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | (i)))))))
    all_goals simp only [lowerloB,inside,u] <;> grind only


-- lowerhi: 425 leaves, 849 nodes.
private def lowerhiB : Nat → I
  | 0 => ⟨44,55,1000⟩
  | 1 => ⟨9,50,300⟩
  | 2 => ⟨50,93,100⟩
  | 3 => ⟨14,111,200⟩
  | 4 => ⟨72,555,500⟩
  | 5 => ⟨11,125,125⟩
  | 6 => ⟨1,2,2⟩
  | _ => ⟨0,0,1⟩
private def lowerhiP : List (Poly 7) := [
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 1) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 2) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c (-1)) (.c 0)) (.c 1) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 1) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 1) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 4) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0))) (.x (.x (.x (.c 0) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.c 1) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.c 1) (.x (.c (-3)) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.c 0) (.c (-6)) (.c 0)) (.x (.c 1) (.x (.c 9) (.c (-2)) (.c 0)) (.c 0)) (.x (.x (.c (-1)) (.c (-2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c (-2)) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.x (.x (.c 1) (.c 2) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 0) (.x (.c 0) (.c 2) (.c 0))) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.x (.c 0) (.c (-4)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-1)) (.c 0)) (.x (.c 0) (.c 1) (.c 2)) (.c 0)) (.x (.x (.c 0) (.c 1) (.c 2)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.c 0) (.c 1) (.x (.c (-3)) (.c 2) (.c 0))) (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-1)) (.x (.c 3) (.c 2) (.c 0))) (.x (.c 0) (.x (.c 1) (.c 4) (.c 0)) (.c 0)) (.c 0)) (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0)) (.x (.x (.c 0) (.x (.c 0) (.c 0) (.c 2)) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)),
  (.x (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.c 0) (.c 0)),
  (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.x (.c 3) (.c (-2)) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))) (.x (.x (.x (.x (.x (.c 0) (.x (.c 0) (.c 4) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0)),
  (.x (.x (.c 0) (.x (.x (.x (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 4) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.x (.c (-1)) (.c 2) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-2)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.x (.x (.x (.x (.c 0) (.c (-4)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.x (.x (.c 0) (.c 2) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))),
  (.x (.x (.x (.x (.x (.x (.x (.c 0) (.c 1) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.x (.x (.c 0) (.c (-3)) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.x (.x (.x (.c 0) (.c 3) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0)) (.c 0)) (.c 0) (.c 0)) (.c 0) (.c 0))]
private def lowerhiT : Boxes.Proof :=
  (.split 4 ⟨72,555,500⟩ (.split 4 ⟨144,627,1000⟩ (.split 1 ⟨9,50,300⟩ (.split 5 ⟨11,125,125⟩ (.split 4 ⟨288,771,2000⟩ (.split 2 ⟨50,93,100⟩ (.split 1 ⟨18,59,600⟩ (.stop [(0,3),(10,1),(13,5)])
    (.split 2 ⟨100,143,200⟩ (.stop [(0,1),(10,5),(11,3),(13,3)]) (.split 4 ⟨576,1059,4000⟩ (.stop [(0,1)]) (.split 5 ⟨22,136,250⟩ (.stop [(0,6),(11,20),(13,12),(16,1)])
    (.split 2 ⟨243,286,400⟩ (.stop [(0,15),(10,7),(11,2),(13,20)]) (.stop [(0,1),(13,1)])))))) (.stop [(0,1)])) (.split 5 ⟨22,136,250⟩ (.stop [(13,1)]) (.stop [(13,1)])))
    (.split 4 ⟨288,771,2000⟩ (.split 5 ⟨136,250,250⟩ (.split 4 ⟨576,1059,4000⟩ (.stop [(0,3),(11,10),(16,1)])
    (.split 2 ⟨50,93,100⟩ (.stop [(0,12),(10,5),(13,20)]) (.stop [(0,1)]))) (.stop [(0,10),(7,2),(11,20),(13,17),(16,2)])) (.stop [(13,1)]))) (.split 4 ⟨288,771,2000⟩ (.split 2 ⟨50,93,100⟩ (.split 3 ⟨14,111,200⟩ (.split 2 ⟨100,143,200⟩ (.stop [(7,1),(11,5)])
    (.split 4 ⟨576,1059,4000⟩ (.stop [(0,1)]) (.split 1 ⟨59,100,600⟩ (.split 2 ⟨243,286,400⟩ (.split 4 ⟨1635,2118,8000⟩ (.stop [(0,2),(7,1),(11,5)]) (.split 0 ⟨44,55,1000⟩ (.split 2 ⟨486,529,800⟩ (.stop [(7,1),(11,5)])
    (.split 1 ⟨118,159,1200⟩ (.split 3 ⟨28,125,400⟩ (.stop [(7,1),(11,5)]) (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,10),(7,9),(11,10),(13,20)]) (.stop [(0,5),(7,5),(11,4),(13,10)])))
    (.stop [(7,1),(13,1)]))) (.split 3 ⟨28,125,400⟩ (.stop [(7,1)]) (.split 1 ⟨277,318,2400⟩ (.split 0 ⟨88,99,2000⟩ (.split 3 ⟨153,250,800⟩ (.stop [(7,1)]) (.split 2 ⟨1015,1058,1600⟩ (.stop [(7,1)])
    (.split 1 ⟨554,595,4800⟩ (.split 0 ⟨176,187,4000⟩ (.split 3 ⟨403,500,1600⟩ (.stop [(7,1)])
    (.split 0 ⟨352,363,8000⟩ (.split 3 ⟨903,1000,3200⟩ (.stop [(7,1)]) (.split 0 ⟨704,715,16000⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(7,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(7,1),(13,1)])
    (.stop [(7,1),(13,1)]))) (.stop [(7,1),(13,1)]))
    (.stop [(7,1)]))) (.stop [(7,1)]))) (.stop [(7,1)])) (.stop [(7,1)])))) (.stop [(7,1)]))
    (.stop [(7,1)]))))) (.stop [(0,2),(7,1),(11,5)])))
    (.split 0 ⟨44,55,1000⟩ (.split 4 ⟨1635,2118,8000⟩ (.stop [(0,1)]) (.split 2 ⟨529,572,800⟩ (.split 0 ⟨88,99,2000⟩ (.split 2 ⟨1058,1101,1600⟩ (.split 0 ⟨176,187,4000⟩ (.split 0 ⟨352,363,8000⟩ (.split 0 ⟨704,715,16000⟩ (.split 1 ⟨118,159,1200⟩ (.split 1 ⟨236,277,2400⟩ (.split 1 ⟨472,513,4800⟩ (.split 3 ⟨28,125,400⟩ (.stop [(11,1)])
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))) (.split 3 ⟨28,125,400⟩ (.stop [(0,1),(11,5)])
    (.split 3 ⟨153,250,800⟩ (.split 3 ⟨306,403,1600⟩ (.split 3 ⟨612,709,3200⟩ (.stop [(0,2413),(11,10000)])
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(11,5),(13,2)]) (.stop [(0,5),(11,20),(13,7)])) (.stop [(13,1)]))) (.split 3 ⟨709,806,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(11,5),(13,2)]) (.stop [(0,5),(11,20),(13,7)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)])))) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))))))) (.split 1 ⟨513,554,4800⟩ (.split 3 ⟨28,125,400⟩ (.split 3 ⟨56,153,800⟩ (.stop [(0,1),(11,5)]) (.split 3 ⟨209,306,1600⟩ (.split 3 ⟨418,515,3200⟩ (.stop [(0,1),(11,4)])
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,3),(13,5)]) (.stop [(0,10),(7,9),(11,4),(13,20)])) (.stop [(0,1),(13,1)]))) (.split 3 ⟨515,612,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,3),(13,5)]) (.stop [(0,10),(7,9),(11,4),(13,20)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,3),(13,5)]) (.stop [(0,10),(7,9),(11,4),(13,20)])) (.stop [(0,1),(13,1)])))))
    (.split 3 ⟨153,250,800⟩ (.split 3 ⟨306,403,1600⟩ (.split 3 ⟨612,709,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,3),(13,5)]) (.stop [(0,10),(7,9),(11,4),(13,20)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,3),(7,2),(13,5)])) (.stop [(0,1),(13,1)]))) (.split 3 ⟨709,806,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,3),(7,2),(13,5)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,3),(7,2),(13,5)])) (.stop [(0,1),(13,1)])))) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,1),(13,1)])
    (.stop [(0,1),(13,1)]))) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,1),(13,1)])
    (.stop [(0,1),(13,1)]))) (.stop [(0,1),(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,1),(13,1)])
    (.stop [(0,1),(13,1)]))) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,1),(13,1)])
    (.stop [(0,1),(13,1)]))) (.stop [(0,1),(13,1)])))))) (.split 3 ⟨28,125,400⟩ (.split 3 ⟨56,153,800⟩ (.stop [(0,10),(1,4),(6,9),(11,20)]) (.split 3 ⟨209,306,1600⟩ (.split 3 ⟨418,515,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,1),(13,5)]) (.stop [(0,3),(7,2),(11,1),(13,5)])) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,1),(7,1),(13,2)])) (.stop [(0,1),(7,1),(13,1)]))) (.split 3 ⟨515,612,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,1),(7,1),(13,2)])) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,1),(7,1),(13,2)])) (.stop [(0,1),(7,1),(13,1)])))))
    (.split 3 ⟨153,250,800⟩ (.split 3 ⟨306,403,1600⟩ (.split 3 ⟨612,709,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,2),(7,3),(13,5)])) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,2),(7,3),(13,5)])) (.stop [(0,1),(7,1),(13,1)]))) (.split 3 ⟨709,806,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,1),(7,1),(13,2)])) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,1),(7,1),(13,2)])) (.stop [(0,1),(7,1),(13,1)])))) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,2),(7,2),(13,5)])
    (.stop [(0,2),(7,3),(13,5)]))) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,2),(7,2),(13,5)])
    (.stop [(0,2),(7,3),(13,5)]))) (.stop [(0,1),(7,1),(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,1),(13,1)])
    (.stop [(0,1),(13,1)]))) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,1),(13,1)])
    (.stop [(0,1),(13,1)]))) (.stop [(0,1),(13,1)]))))))))
    (.split 3 ⟨28,125,400⟩ (.stop [(7,1)]) (.split 1 ⟨277,318,2400⟩ (.split 3 ⟨153,250,800⟩ (.stop [(0,1),(7,1)])
    (.split 1 ⟨554,595,4800⟩ (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.stop [(0,1),(7,1)])
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.split 5 ⟨158,272,500⟩ (.stop [(7,1),(13,1)])
    (.stop [(0,1),(7,1),(13,1)]))) (.stop [(0,1),(7,1),(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,2),(7,3),(13,5)])
    (.stop [(0,2),(7,3),(13,5)]))) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(7,1),(13,1)]) (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.stop [(0,12),(7,13),(13,20),(15,6)]))) (.stop [(0,1),(7,1),(13,1)])))) (.stop [(0,1),(7,1)]))) (.stop [(7,1)])))) (.split 1 ⟨118,159,1200⟩ (.split 1 ⟨236,277,2400⟩ (.split 1 ⟨472,513,4800⟩ (.split 3 ⟨28,125,400⟩ (.stop [(11,1)])
    (.split 3 ⟨153,250,800⟩ (.stop [(0,1),(11,5)]) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(11,5),(13,2)]) (.stop [(0,1),(11,5),(13,2)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)])))))) (.split 3 ⟨28,125,400⟩ (.stop [(0,1),(11,5)])
    (.split 3 ⟨153,250,800⟩ (.split 3 ⟨306,403,1600⟩ (.split 3 ⟨612,709,3200⟩ (.stop [(0,1),(11,5)])
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(11,5),(13,2)]) (.stop [(0,1),(11,5),(13,2)])) (.stop [(13,1)]))) (.split 3 ⟨709,806,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,5),(11,20),(13,7)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)])))) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))))))) (.split 1 ⟨513,554,4800⟩ (.split 3 ⟨28,125,400⟩ (.split 3 ⟨56,153,800⟩ (.stop [(0,1),(11,5)]) (.split 3 ⟨209,306,1600⟩ (.stop [(0,2),(7,1),(11,5)]) (.split 3 ⟨515,612,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,3),(13,5)]) (.stop [(0,2),(7,2),(11,1),(13,5)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,3),(13,5)]) (.stop [(0,2),(7,2),(11,1),(13,5)])) (.stop [(0,1),(13,1)])))))
    (.split 3 ⟨153,250,800⟩ (.split 3 ⟨306,403,1600⟩ (.split 3 ⟨612,709,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,3),(13,5)]) (.stop [(0,2),(7,2),(11,1),(13,5)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))) (.split 3 ⟨709,806,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)])))) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)])))))) (.split 3 ⟨28,125,400⟩ (.stop [(0,1),(7,1)])
    (.split 3 ⟨153,250,800⟩ (.split 3 ⟨306,403,1600⟩ (.split 3 ⟨612,709,3200⟩ (.stop [(0,1),(7,1)])
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,2),(7,3),(13,5)])) (.stop [(0,1),(7,1),(13,1)]))) (.split 3 ⟨709,806,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,2),(7,3),(13,5)])) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,2),(7,3),(13,5)])) (.stop [(0,1),(7,1),(13,1)])))) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,2),(7,3),(13,5)])) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,3),(7,2),(13,5)])) (.stop [(0,1),(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,12),(7,9),(13,20)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,1),(13,1)])
    (.stop [(0,1),(13,1)]))) (.stop [(0,1),(13,1)]))))))))
    (.split 3 ⟨28,125,400⟩ (.stop [(7,1)]) (.split 1 ⟨277,318,2400⟩ (.split 3 ⟨153,250,800⟩ (.stop [(0,1),(7,1)])
    (.split 1 ⟨554,595,4800⟩ (.split 3 ⟨403,500,1600⟩ (.stop [(0,1),(7,1)]) (.split 3 ⟨903,1000,3200⟩ (.stop [(0,1),(7,1)])
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(7,1),(13,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,2),(7,3),(13,5)])
    (.stop [(0,2),(7,3),(13,5)]))) (.stop [(0,1),(7,1),(13,1)])))) (.stop [(7,1)]))) (.stop [(7,1)]))))) (.split 0 ⟨715,726,16000⟩ (.split 1 ⟨118,159,1200⟩ (.split 1 ⟨236,277,2400⟩ (.split 1 ⟨472,513,4800⟩ (.split 3 ⟨28,125,400⟩ (.stop [(11,1)])
    (.split 3 ⟨153,250,800⟩ (.stop [(0,1),(11,5)]) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.stop [(0,1),(11,5)])
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)])))))) (.split 3 ⟨28,125,400⟩ (.stop [(0,1),(11,5)])
    (.split 3 ⟨153,250,800⟩ (.split 3 ⟨306,403,1600⟩ (.stop [(0,1),(11,4)]) (.split 3 ⟨709,806,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)])))) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(13,1)]))))))) (.split 1 ⟨513,554,4800⟩ (.split 3 ⟨28,125,400⟩ (.stop [(0,2),(7,1),(11,5)])
    (.split 3 ⟨153,250,800⟩ (.split 3 ⟨306,403,1600⟩ (.split 3 ⟨612,709,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(11,3),(13,5)]) (.stop [(0,2),(7,2),(11,1),(13,5)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))) (.split 3 ⟨709,806,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)])))) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)])))))) (.split 3 ⟨28,125,400⟩ (.stop [(0,1),(7,1)])
    (.split 3 ⟨153,250,800⟩ (.stop [(0,1),(7,1)]) (.split 3 ⟨403,500,1600⟩ (.split 3 ⟨806,903,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,2),(7,3),(13,5)])) (.stop [(0,1),(7,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))) (.split 3 ⟨903,1000,3200⟩ (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)]) (.stop [(0,1),(13,1)])) (.stop [(0,1),(13,1)]))))))))
    (.stop [(0,1),(7,1)])) (.stop [(0,1)])))
    (.stop [(0,1)])) (.stop [(0,1)])) (.stop [(0,1)]))
    (.stop [(0,1)]))) (.stop [(0,1)]))) (.stop [(0,1),(7,1)])))) (.split 5 ⟨11,125,125⟩ (.split 4 ⟨576,1059,4000⟩ (.stop [(0,2),(7,1),(11,5),(16,1)]) (.split 5 ⟨22,136,250⟩ (.split 1 ⟨59,100,600⟩ (.split 2 ⟨100,143,200⟩ (.stop [(7,5),(11,20),(13,8),(16,3)]) (.split 5 ⟨44,158,500⟩ (.stop [(0,3),(7,3),(11,1),(13,10),(16,1)]) (.split 4 ⟨1635,2118,8000⟩ (.stop [(0,7),(7,3),(11,20),(16,2)])
    (.split 3 ⟨125,222,400⟩ (.split 1 ⟨118,159,1200⟩ (.split 0 ⟨44,55,1000⟩ (.split 2 ⟨243,286,400⟩ (.split 5 ⟨202,316,1000⟩ (.stop [(0,5),(7,6),(13,20),(16,2)]) (.split 1 ⟨236,277,2400⟩ (.split 2 ⟨486,529,800⟩ (.stop [(7,5),(11,20),(13,9),(16,2)]) (.stop [(0,8),(7,6),(11,9),(13,20),(16,2)]))
    (.stop [(0,32),(7,43),(13,100),(16,10)]))) (.stop [(0,1),(13,1)]))
    (.stop [(0,2),(7,2),(13,5)])) (.stop [(0,8),(7,9),(13,20),(16,2)])) (.stop [(13,1),(16,1)])))))
    (.stop [(0,2),(7,4),(13,5),(16,1)])) (.split 1 ⟨59,100,600⟩ (.split 3 ⟨125,222,400⟩ (.split 2 ⟨100,143,200⟩ (.stop [(7,6),(11,20),(13,6),(15,1),(16,2)]) (.split 4 ⟨1635,2118,8000⟩ (.stop [(0,7),(7,3),(11,20),(16,2)])
    (.split 0 ⟨44,55,1000⟩ (.split 1 ⟨118,159,1200⟩ (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 5 ⟨158,272,500⟩ (.split 2 ⟨243,286,400⟩ (.split 4 ⟨3753,4236,16000⟩ (.split 0 ⟨88,99,2000⟩ (.split 1 ⟨236,277,2400⟩ (.split 2 ⟨486,529,800⟩ (.stop [(7,35),(11,100),(13,43),(15,17),(16,6)])
    (.split 3 ⟨250,347,800⟩ (.stop [(0,5),(7,5),(11,2),(13,10),(15,3)]) (.stop [(0,9),(7,11),(11,2),(13,20),(15,7)]))) (.split 3 ⟨250,347,800⟩ (.stop [(0,5),(7,6),(13,10),(15,3)])
    (.stop [(0,10),(7,12),(13,20),(15,9)]))) (.stop [(0,1),(7,1),(13,1)]))
    (.split 1 ⟨236,277,2400⟩ (.stop [(13,1)]) (.split 0 ⟨88,99,2000⟩ (.split 3 ⟨250,347,800⟩ (.stop [(0,9),(7,11),(13,20),(15,5)])
    (.stop [(0,2),(7,3),(13,5),(15,2)])) (.stop [(0,2),(7,3),(13,5),(15,1)])))) (.stop [(0,1),(13,1)])) (.stop [(0,1),(7,2),(15,5)]))) (.split 6 ⟨1,2,2⟩ (.stop [(3,1)])
    (.split 2 ⟨243,286,400⟩ (.split 5 ⟨158,272,500⟩ (.stop [(0,50),(7,72),(13,100),(15,35)]) (.stop [(7,1),(15,1)])) (.split 4 ⟨3753,4236,16000⟩ (.stop [(0,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,12),(7,11),(13,20),(15,6)])
    (.stop [(0,2),(7,2),(15,5)])))))) (.stop [(0,1),(7,1),(13,1)])))) (.stop [(13,1),(16,1)]))
    (.stop [(0,53),(7,100),(16,22)]))))
    (.split 4 ⟨576,1059,4000⟩ (.stop [(0,2),(7,1),(11,5),(16,1)]) (.split 5 ⟨136,250,250⟩ (.split 1 ⟨59,100,600⟩ (.split 4 ⟨1635,2118,8000⟩ (.stop [(0,55),(7,62),(13,100),(16,27)]) (.split 2 ⟨100,143,200⟩ (.stop [(7,4),(13,5),(16,1)]) (.stop [(0,47),(7,51),(13,100),(16,17)])))
    (.stop [(0,53),(7,100),(13,89),(16,22)])) (.stop [(0,2),(7,3),(13,5),(16,1)]))))) (.stop [(0,1)]))
    (.split 5 ⟨11,125,125⟩ (.split 2 ⟨50,93,100⟩ (.split 5 ⟨22,136,250⟩ (.split 4 ⟨1059,1542,4000⟩ (.split 5 ⟨44,158,500⟩ (.stop [(13,1)]) (.split 3 ⟨14,111,200⟩ (.stop [(0,1),(7,1),(13,5)])
    (.stop [(0,2),(7,5),(13,20),(16,1)]))) (.stop [(13,1)]))
    (.split 4 ⟨1059,1542,4000⟩ (.split 3 ⟨14,111,200⟩ (.split 2 ⟨100,143,200⟩ (.stop [(7,2),(11,5),(13,2)])
    (.split 1 ⟨59,100,600⟩ (.split 4 ⟨2118,2601,8000⟩ (.split 0 ⟨44,55,1000⟩ (.split 1 ⟨118,159,1200⟩ (.stop [(13,1)]) (.split 2 ⟨243,286,400⟩ (.split 5 ⟨158,272,500⟩ (.stop [(7,2),(13,5)])
    (.stop [(7,2),(13,5)])) (.split 5 ⟨158,272,500⟩ (.stop [(0,2),(7,2),(13,5)])
    (.stop [(0,2),(7,2),(13,5)]))))
    (.stop [(0,2),(7,2),(13,5)])) (.stop [(13,1)])) (.stop [(0,6),(7,7),(13,10)]))) (.split 1 ⟨59,100,600⟩ (.split 4 ⟨2118,2601,8000⟩ (.split 3 ⟨125,222,400⟩ (.split 2 ⟨100,143,200⟩ (.stop [(3,1),(7,52),(13,100),(15,17),(16,3)])
    (.split 6 ⟨1,2,2⟩ (.stop [(3,1)]) (.split 5 ⟨158,272,500⟩ (.stop [(0,9),(7,10),(13,20),(14,3),(15,6)]) (.stop [(15,1)])))) (.stop [(13,1),(16,1)])) (.stop [(13,1)]))
    (.split 3 ⟨125,222,400⟩ (.split 2 ⟨100,143,200⟩ (.stop [(7,1)]) (.split 4 ⟨2118,2601,8000⟩ (.split 6 ⟨1,2,2⟩ (.stop [(3,1)]) (.stop [(0,3),(7,4),(13,5),(15,2)]))
    (.stop [(7,3),(8,1),(13,20),(15,1)]))) (.stop [(13,1),(16,1)])))) (.stop [(13,1)]))) (.split 5 ⟨22,136,250⟩ (.stop [(0,1),(13,1)])
    (.stop [(0,18),(8,3),(13,20)]))) (.split 5 ⟨136,250,250⟩ (.split 2 ⟨50,93,100⟩ (.split 4 ⟨1059,1542,4000⟩ (.split 3 ⟨14,111,200⟩ (.stop [(0,2),(7,2),(13,5)]) (.stop [(0,6),(7,9),(13,20),(16,3)])) (.stop [(13,1)]))
    (.stop [(0,1),(13,1)])) (.stop [(13,1)]))))) (.split 5 ⟨11,125,125⟩ (.stop [(13,1)]) (.stop [(13,1)])))
    (.stop [(13,1)]))
set_option maxHeartbeats 1000000000 in
private theorem lowerhiChecked :
    Boxes.verify lowerhiP lowerhiB lowerhiT = true := by decide +kernel
theorem lowerhiEmpty (d s q X G P U : F)
    (b0 : 11/250 ≤ d ∧ d ≤ 11/200)
    (b1 : 3/100 ≤ s ∧ s ≤ 1/6)
    (b2 : 1/2 ≤ q ∧ q ≤ 93/100)
    (b3 : 7/100 ≤ X ∧ X ≤ 111/200)
    (b4 : 18/125 ≤ G ∧ G ≤ 111/100)
    (b5 : 11/125 ≤ P ∧ P ≤ 1)
    (b6 : 1/2 ≤ U ∧ U ≤ 1)
    (_h0 : 0 ≤ G*(1 - q) - 2*d)
    (_h1 : 0 ≤ -G + 2*X)
    (_h2 : 0 ≤ -X + d + 1/2)
    (_h3 : 0 ≤ U - X + d - 1/2)
    (_h4 : 0 ≤ -G + P + 2*d)
    (_h5 : 0 ≤ -P + U)
    (_h6 : 0 ≤ X*(q - 3*s) - d)
    (_h7 : 0 ≤ X*(q - 3*s) - d - (-G + 2*X)*(q/2 - s*(X*(1 - q) - d + 3/2)))
    (_h8 : 0 ≤ -q*(-G*s - d + 1/2) - s*(3/2 - d) + 1/2)
    (_h9 : 0 ≤ -q*(-q*(-G*s - d + 1/2) - s*(3/2 - d) + 1/2) + (1 - q)*(q - 3*s))
    (_h10 : 0 ≤ -P*s*(2*q - 1) + q*(-q*(-G*s - d + 1/2) + q - s*(3/2 - d) + 3*s - 1/2))
    (_h11 : 0 ≤ s*(3*G*s + 2*d) - (1 - q)*(G*s + d) + (d + s*(G + X))*(-q*(-G*s - d + 1/2) - s*(3/2 - d) + 1/2))
    (_h12 : 0 ≤ -G*s - P*s - d + s*(3/2 - d) - s*(G - 2*d))
    (_h13 : 0 ≤ P*(-G*s - P*s - d + s*(3/2 - d)) - s*(G - 2*d))
    (_h14 : 0 ≤ P*(-G*s - P*s - d + s*(3/2 - d) - s*(G - 2*d)) - s*(G - 2*d)*(-P + U))
    (_h15 : 0 ≤ P*(-G*s - P*s - d + s*(3/2 - d) - s*(G - 2*d)) - s*(-P + U)*(P - U + X - d + 1/2))
    (_h16 : 0 ≤ d - 3*s*(-G + X))
    : False := by
  let u : Nat → F
    | 0 => d
    | 1 => s
    | 2 => q
    | 3 => X
    | 4 => G
    | 5 => P
    | 6 => U
    | _ => 0
  apply Boxes.sound (u := u) ?_ lowerhiB ?_ lowerhiT lowerhiChecked
  · intro p hp
    simp only [lowerhiP,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
    · dsimp only [u,value]; grind only
  · intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | (i)))))))
    all_goals simp only [lowerhiB,inside,u] <;> grind only


-- Tiny wings: 94 terminals on the whole closed ratio [0,.006].
open SlotBounds.Numeric in
private def wingPolys := wingsShortRows.map Row.polynomial
def tinyScoreCeiling : F := 3/2-37/1000
def tinyRoot : Nat → I
  | 0 => ⟨37,44,1000⟩
  | 1 => ⟨69,500,3000⟩
  | 2 => ⟨25,47,50⟩
  | 3 => ⟨15,272,500⟩
  | 4 => ⟨9,136,125⟩
  | 5 => ⟨7,100,100⟩
  | 6 => ⟨0,3,500⟩
  | _ => ⟨0,0,1⟩
private def tinyTree : Boxes.Proof :=
  (.split 4 ⟨9,136,125⟩ (.split 4 ⟨18,145,250⟩ (.split 1 ⟨69,500,3000⟩ (.split 4 ⟨36,163,500⟩ (.split 2 ⟨25,47,50⟩ (.stop [(10,1)]) (.stop [(0,1)]))
    (.split 5 ⟨7,100,100⟩ (.split 2 ⟨25,47,50⟩ (.stop [(3,2),(4,1),(10,100)]) (.split 2 ⟨72,94,100⟩ (.split 1 ⟨138,569,6000⟩ (.stop [(3,1),(10,5)]) (.split 4 ⟨199,326,1000⟩ (.stop [(0,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(3,1)])
    (.stop [(3,1)]))))
    (.stop [(0,1)]))) (.split 2 ⟨25,47,50⟩ (.stop [(4,1),(10,20)]) (.stop [(0,1),(3,1),(10,5)])))) (.split 4 ⟨36,163,500⟩ (.split 3 ⟨15,272,500⟩ (.stop [(0,2),(6,5)]) (.split 4 ⟨72,199,1000⟩ (.stop [(0,1)]) (.split 3 ⟨287,544,1000⟩ (.stop [(0,1),(6,2),(10,5)])
    (.split 2 ⟨25,47,50⟩ (.split 3 ⟨831,1088,2000⟩ (.stop [(0,1),(6,2),(10,20)]) (.split 1 ⟨569,1000,6000⟩ (.stop [(10,1)])
    (.stop [(2,5574),(3,8),(4,291),(6,58703),(10,1000000)]))) (.stop [(0,1)])))))
    (.split 5 ⟨7,100,100⟩ (.split 3 ⟨15,272,500⟩ (.split 5 ⟨14,107,200⟩ (.split 4 ⟨199,326,1000⟩ (.split 2 ⟨25,47,50⟩ (.stop [(0,136),(3,123),(6,161),(10,1000)]) (.stop [(0,1)])) (.stop [(0,2),(3,20),(6,5)]))
    (.split 1 ⟨569,1000,6000⟩ (.split 4 ⟨199,326,1000⟩ (.split 2 ⟨25,47,50⟩ (.stop [(0,115),(6,109),(10,1000)])
    (.stop [(0,1)])) (.split 2 ⟨25,47,50⟩ (.split 2 ⟨50,72,100⟩ (.stop [(10,1)]) (.split 1 ⟨1138,1569,12000⟩ (.split 2 ⟨122,144,200⟩ (.stop [(10,1)])
    (.split 4 ⟨525,652,2000⟩ (.split 1 ⟨2276,2707,24000⟩ (.stop [(10,1)]) (.split 0 ⟨37,44,1000⟩ (.split 2 ⟨266,288,400⟩ (.stop [(10,1)]) (.split 3 ⟨30,287,1000⟩ (.stop [(1,2),(3,102),(6,103),(10,1000)]) (.stop [(3,1),(6,1),(10,20)])))
    (.stop [(0,1),(3,2),(6,1),(10,5)]))) (.stop [(3,1)]))) (.stop [(3,205),(6,244),(10,1000)])))
    (.split 2 ⟨72,94,100⟩ (.split 4 ⟨525,652,2000⟩ (.split 1 ⟨1138,1569,12000⟩ (.split 2 ⟨144,166,200⟩ (.split 0 ⟨37,44,1000⟩ (.split 2 ⟨288,310,400⟩ (.split 1 ⟨2276,2707,24000⟩ (.stop [(0,1),(3,1),(10,5)]) (.split 5 ⟨121,214,400⟩ (.stop [(0,6),(3,10),(6,5),(10,20)]) (.stop [(0,6),(3,10),(6,5),(10,20)])))
    (.stop [(0,1),(3,1)])) (.stop [(0,1),(3,2),(6,1),(10,5)])) (.stop [(0,1)]))
    (.split 2 ⟨144,166,200⟩ (.split 0 ⟨37,44,1000⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 2 ⟨288,310,400⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,2),(3,3),(6,2),(10,5)]) (.stop [(0,2),(3,3),(6,2),(10,5)])) (.stop [(0,1),(3,1)]))
    (.stop [(0,2),(3,3),(6,5)])) (.stop [(6,1)])) (.stop [(0,1)]))) (.stop [(3,1)])) (.stop [(0,1)])))) (.stop [(0,1),(3,7),(6,20),(7,2)]))) (.split 2 ⟨25,47,50⟩ (.split 3 ⟨287,544,1000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(10,1)]) (.split 1 ⟨569,1000,6000⟩ (.split 4 ⟨199,326,1000⟩ (.stop [(0,6),(6,3),(10,100)]) (.split 5 ⟨14,107,200⟩ (.stop [(3,1)]) (.split 1 ⟨1138,1569,12000⟩ (.stop [(3,1),(10,20)])
    (.stop [(3,462),(4,262),(6,563),(10,5000)]))))
    (.stop [(6,1)]))) (.split 3 ⟨831,1088,2000⟩ (.split 2 ⟨50,72,100⟩ (.stop [(3,2),(4,3),(6,4),(10,100)])
    (.split 1 ⟨569,1000,6000⟩ (.split 4 ⟨199,326,1000⟩ (.split 2 ⟨122,144,200⟩ (.stop [(10,1)])
    (.split 4 ⟨398,525,2000⟩ (.stop [(10,1)]) (.split 5 ⟨14,107,200⟩ (.stop [(0,1),(3,1),(4,1),(6,1),(10,20)]) (.stop [(0,8),(3,6),(4,10),(6,7),(10,100)])))) (.split 5 ⟨14,107,200⟩ (.stop [(3,1)])
    (.stop [(3,5),(4,4),(6,2)]))) (.stop [(0,3),(3,4),(4,6),(6,20)]))) (.split 5 ⟨14,107,200⟩ (.split 4 ⟨199,326,1000⟩ (.split 1 ⟨569,1000,6000⟩ (.stop [(0,3),(3,10),(4,25),(6,10),(10,500)]) (.stop [(3,1),(4,3),(6,5)])) (.stop [(3,1),(4,1)]))
    (.stop [(0,1),(4,6),(6,2),(10,20)]))))
    (.split 2 ⟨72,94,100⟩ (.split 1 ⟨569,1000,6000⟩ (.split 4 ⟨199,326,1000⟩ (.stop [(0,1)])
    (.split 5 ⟨14,107,200⟩ (.stop [(3,1)]) (.split 4 ⟨525,652,2000⟩ (.split 3 ⟨287,544,1000⟩ (.split 1 ⟨1138,1569,12000⟩ (.split 2 ⟨144,166,200⟩ (.split 2 ⟨288,310,400⟩ (.split 0 ⟨37,44,1000⟩ (.split 5 ⟨121,214,400⟩ (.stop [(0,1),(3,1),(10,5)]) (.stop [(0,1),(3,1),(10,5)])) (.stop [(0,3),(3,4),(4,1),(6,2),(10,20)]))
    (.stop [(0,1),(3,1)])) (.stop [(0,1)])) (.split 2 ⟨144,166,200⟩ (.split 0 ⟨37,44,1000⟩ (.split 5 ⟨121,214,400⟩ (.split 1 ⟨2707,3138,24000⟩ (.split 2 ⟨288,310,400⟩ (.split 0 ⟨74,81,2000⟩ (.split 3 ⟨574,831,2000⟩ (.stop [(0,14),(3,23),(4,3),(6,14),(10,100)]) (.stop [(0,7),(3,10),(4,4),(6,7),(10,50)])) (.stop [(0,3),(3,5),(4,1),(6,3),(10,20)]))
    (.stop [(0,1),(3,1)])) (.stop [(0,2),(3,3),(4,2),(6,5)])) (.stop [(0,4),(3,5),(4,2),(6,4),(10,20)]))
    (.stop [(0,1),(3,1),(6,1),(10,5)])) (.stop [(0,1)])))
    (.stop [(0,1),(3,5),(4,4),(6,2)])) (.stop [(3,1)])))) (.split 1 ⟨1569,2000,12000⟩ (.split 5 ⟨14,107,200⟩ (.stop [(0,5),(3,4),(4,2),(6,4)]) (.stop [(0,2),(3,3),(4,9),(6,20),(7,2)]))
    (.stop [(7,1)]))) (.stop [(0,1)])))) (.split 3 ⟨15,272,500⟩ (.split 5 ⟨107,200,200⟩ (.split 1 ⟨569,1000,6000⟩ (.split 4 ⟨199,326,1000⟩ (.split 2 ⟨25,47,50⟩ (.stop [(0,3),(3,4),(6,4),(10,20)])
    (.stop [(0,1)])) (.stop [(0,4),(3,20),(6,9)])) (.stop [(0,1),(3,6),(6,20),(7,2)]))
    (.stop [(0,1),(4,5),(6,4)])) (.stop [(0,3),(4,20),(6,13),(7,1)]))))) (.split 5 ⟨7,100,100⟩ (.stop [(3,1)]) (.stop [(3,1)])))
    (.stop [(3,1)]))
set_option maxHeartbeats 1000000000 in
private theorem tinyChecked :
    Boxes.verify wingPolys tinyRoot tinyTree = true := by decide +kernel
open SlotBounds.Numeric in
theorem tinyWingCover {u : Nat → F}
    (box : ∀ i, inside (tinyRoot i) (u i))
    (rows : ∀ r ∈ wingsShortRows, 0 ≤ value u r.polynomial) : False := by
  apply Boxes.sound (u := u) (ps := wingPolys) ?_ tinyRoot box tinyTree tinyChecked
  intro p hp; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp; exact rows r hr

end Numeric
-- END INTEGER DATA





open Leaf4RawBills

private theorem cancelPos {s a b : F} (hs : 0 < s) (h : s*a ≤ s*b) : a ≤ b := by
  apply Std.not_lt.mp; intro opp
  exact (Std.not_lt_of_ge h) (OrderedRing.mul_lt_mul_of_pos_left opp hs)

private theorem unscale {s a : F} (hs : 0 < s) (h : 0 ≤ s*a) : 0 ≤ a :=
  cancelPos hs (by grind only)

private theorem scaledDiv (a : F) {s : F} (sp : 0 < s) : s*(a/s)=a := by
  have := Field.div_mul_cancel (x := a) (by grind only : s≠0); grind only

/-- Missed-corner account before division by the window mass. `B=m-c`,
`e=γ-2ds`, `z=c+2s-D`, and `R` is the limiting unpaid top incidence. -/
def MissedCorner (s e B z b R : F) : Prop :=
  e ≤ b ∧ b+e ≤ B ∧ 0 ≤ R ∧ R ≤ b ∧
    (R ≤ b-e → (b-R)*(s-z+R-b) ≤ b*(B-e-b)) ∧
    (b-e < R → e*(s-z+R) ≤ b*(B-e-b)+(R-b+e)*(b-e))

private theorem scaledCorner {s l C z j r : F} (sp : 0 < s)
    (corner : MissedCorner s (s*l) (s*C+s*l) (s*z) (s*(l+j)) (s*r)) :
    LowerCutoff263.Charge l C z := by
  obtain ⟨eb,cap,rn,rb,low,hi⟩ := corner
  have sq := OrderedRing.mul_pos sp sp
  refine ⟨j,r,unscale sp (by grind only),unscale sp rn,cancelPos sp rb,cancelPos sp (by grind only),?_⟩
  by_cases side : r ≤ j
  · have h := OrderedRing.mul_le_mul_of_nonneg_left side (Std.le_of_lt sp)
    have := low (by grind only)
    exact .inl ⟨side,cancelPos sq (by grind only)⟩
  · have op := Std.not_le.mp side
    have h := OrderedRing.mul_lt_mul_of_pos_left op sp
    have := hi (by grind only)
    exact .inr ⟨op,cancelPos sq (by grind only)⟩

theorem chargeFromCorner {s e B z b R : F} (sp : 0 < s) (corner : MissedCorner s e B z b R) :
    LowerCutoff263.Charge (e/s) ((B-e)/s) (z/s) := by
  have a := scaledDiv e sp; have c := scaledDiv (B-e) sp; have zz := scaledDiv z sp
  have j := scaledDiv (b-e) sp; have r := scaledDiv R sp
  apply scaledCorner (s := s) (j := (b-e)/s) (r := R/s) sp
  rw [show s*((B-e)/s)+s*(e/s)=B by grind only,show s*(e/s+(b-e)/s)=b by grind only,a,zz,r]
  exact corner

/-- Physical preselection bills: the price overlap, bottom charge, degree cap,
and top moment use the original price. No selected profile is assumed. -/
def PreselectionBills (x : Profile F) : Prop :=
  let d := 3/2-x.β
  let γ := x.D+x.t-1
  let e := γ-2*d*x.s
  let q := x.star.q
  0 < x.s ∧ 3*x.s < 1/2 ∧ 1/2 ≤ q ∧ 0 ≤ γ ∧ 2*d*x.s ≤ (1-q)*γ ∧
    (∃ b R, MissedCorner x.s e (x.m-x.c) (x.c+2*x.s-x.D) b R) ∧
    x.D ≤ x.c+2*x.s ∧ x.t ≤ x.D ∧
    0 ≤ (x.D-1/2)*(q-3*x.s)-d*x.s-(x.D-x.t)*(x.c-(1-q)*x.D)

theorem lowerMomentFromBills {x : Profile F} (bills : PreselectionBills x) : LowerMoment x := by
  let d := 3/2-x.β
  let γ := x.D+x.t-1
  let e := γ-2*d*x.s
  let l := e/x.s
  let C := (x.m-x.c-e)/x.s
  let z := (x.c+2*x.s-x.D)/x.s
  obtain ⟨sp,cap,half,gn,over,⟨b,R,corner⟩,degree,order,top⟩ := bills
  have charge := chargeFromCorner sp corner
  have eb := corner.1; have bot := corner.2.1
  have el : x.s*l=e := scaledDiv _ sp
  have cc : x.s*C=x.m-x.c-e := scaledDiv _ sp
  have zz : x.s*z=x.c+2*x.s-x.D := scaledDiv _ sp
  have cut := OrderedRing.mul_le_mul_of_nonneg_right
    (show 1-x.star.q ≤ 1/2 by grind only) gn
  have γeq : γ=(l+2*d)*x.s := by dsimp [e] at el; grind only
  have sc := LowerCutoff263.scaleRelation (u := d) (C := C) γeq (by
    dsimp [e,γ,d,Profile.c,Profile.t] at cc ⊢; grind only)
  refine ⟨sp,cap,?_,l,C,z,1-x.star.q,sc,?_,?_,?_,?_,charge,?_⟩
  · dsimp [Profile.c,Profile.t] at bot over gn cut eb ⊢; grind only
  · apply cancelPos sp; dsimp [e,γ,d] at el ⊢; grind only
  · apply unscale sp; grind only
  · apply unscale sp; dsimp [LowerCutoff263.g,e,γ,d,Profile.c] at el zz ⊢; grind only
  · apply cancelPos sp; rw [show x.s*((1-x.star.q)*(l+2*d))=(1-x.star.q)*γ by
      rw [γeq]; grind only]; exact (by dsimp [d,γ]; grind only)
  · have tx : x.s*LowerCutoff263.tau d z=x.D-1/2 := by
      dsimp [LowerCutoff263.tau,d,Profile.c] at zz ⊢; grind only
    unfold LowerCutoff263.rawMoment; rw [tx,show x.s*(l+2*d)=γ by grind only]
    dsimp [d,γ,Profile.c] at top ⊢; grind only

/-- Endpoint windows give average spokes and two separate nonnegative
reserves. The floor is derived by adding the two original price moments. -/
def SpokePayments (x : Profile F) : Prop :=
  let d := 3/2-x.β
  let v := x.D-1/2
  let A := 2*v-2*d*x.s
  let α := x.D-x.c-x.s
  let M := x.m-x.c
  d*x.s ≤ (1-x.star.q)*v ∧ (d+3*v)*x.s ≤ x.star.q*v ∧
    ∃ b ψ e z : F, 0 ≤ b ∧ 0 ≤ ψ ∧ ψ ≤ 1 ∧ 0 ≤ e ∧ A ≤ b*ψ ∧
      α-e ≤ b*z ∧ b+b*ψ ≤ M ∧ b+b*ψ+ψ*(e-b*ψ+A) ≤ M ∧
      b+b*ψ+z*e ≤ M ∧ (2*b+e)*z ≤ M

theorem endpointBillsFromSpokes {x : Profile F} (bills : SpokePayments x) : EndpointBills x := by
  obtain ⟨k,v,b,ψ,e,z,bn,_,pu,en,ae,f,base,active,one,two⟩ := bills
  have up := OrderedRing.mul_le_mul_of_nonneg_left pu bn
  have pay := OrderedRing.mul_le_mul_of_nonneg_left active bn
  have pay1 := OrderedRing.mul_le_mul_of_nonneg_left one bn
  have pay2 := OrderedRing.mul_le_mul_of_nonneg_left two bn
  have et := OrderedRing.mul_le_mul_of_nonneg_right f en
  have both := OrderedRing.mul_le_mul_of_nonneg_left f (show 0 ≤ 2*b+e by grind only)
  exact ⟨by grind only,b,b*ψ,e,ae,by grind only,en,base,by grind only,by grind only,by grind only⟩

/-- Division-free anchor purchases. `π` is the covered paid mass and `λ`
its deficit mass; the two alternatives are the endpoints of the CDF chord. -/
def AnchorPayments (x : Profile F) : Prop :=
  let d := 3/2-x.β
  let r := (x.D-1/2)/d
  let s := x.s
  let q := x.star.q
  let A := 1-q
  let T := 2*q-1
  let den := 1+3*r
  let ae := 2*d*(r-s)
  let B := x.m-x.c
  let K := 2*d*(A*r-s)
  let v := q*r-s*den
  1/2 ≤ q ∧ q ≤ 1 ∧ s ≤ A*r ∧ 0 ≤ v ∧
    A*(den-r) ≤ (x.c-q*x.m+2*s)*den ∧ 0 ≤ ae ∧ ae ≤ s ∧
    ∃ ψ π lm : F, 0 ≤ ψ ∧ ψ ≤ 1 ∧ ψ*(s-ae) ≤ 2*B-s-3*ae ∧
      s*ψ+ae ≤ ψ*π ∧ T*π ≤ A*lm ∧
      (2*lm*den ≤ (q-3*s+5*K)*den+2*v ∨
       2*lm*den ≤ (q-3*s+5*K)*den+2*(2*v-A*d*den^2))

private theorem transferCDF {s ψ ae T π A lm den c : F} (tp : 0 ≤ T) (ap : 0 ≤ A)
    (np : 0 ≤ den) (pp : 0 ≤ ψ) (pa : s*ψ+ae ≤ ψ*π) (wa : T*π ≤ A*lm)
    (cdf : 2*lm*den ≤ c) : 2*T*(s*ψ+ae)*den ≤ A*ψ*c := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left pa
    (show 0 ≤ 2*T*den by have := OrderedRing.mul_nonneg tp np; grind only)
  have b := OrderedRing.mul_le_mul_of_nonneg_left wa
    (show 0 ≤ 2*ψ*den by have := OrderedRing.mul_nonneg pp np; grind only)
  have h := OrderedRing.mul_le_mul_of_nonneg_left cdf (OrderedRing.mul_nonneg ap pp)
  grind only

theorem noCutFromPayments {x : Profile F} (sel : Selected x) (ep : Endpoint x)
    (band : Closed (145269/100000) x.β (1464/1000))
    (pay : AnchorPayments x) : False := by
  let d := 3/2-x.β
  let r := (x.D-1/2)/d
  let q := x.star.q
  let s := x.s
  obtain ⟨half,one,k,v,ch,az,au,ψ,π,lm,pp,pu,bill,pa,wa,cdf⟩ := pay
  have db : 9/250 ≤ d ∧ d ≤ 4731/100000 := by obtain ⟨a,b⟩ := band; dsimp [d]; grind only
  have xr : x.D-1/2=d*r := (scaledDiv _ (by grind only : 0 < d)).symm
  have size := sel.priceMass
  have sp : 0 < s := by dsimp [s]; grind only
  have ap : 0 ≤ 1-q := by dsimp [q]; grind only
  have rn : 0 ≤ r := by
    apply Std.not_lt.mp; intro neg
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos ap (Std.le_of_lt neg)
    change s ≤ (1-q)*r at k; grind only
  have qpos : 0 ≤ q := by dsimp [q]; grind only
  have dr := OrderedRing.mul_le_mul_of_nonneg_right db.1 rn
  have qr := OrderedRing.mul_nonneg qpos rn
  have ds' := OrderedRing.mul_le_mul_of_nonneg_right db.1 (Std.le_of_lt sp)
  have ep' := ep.2
  have m : x.m=1/2-d-2*d*r := by dsimp [Profile.t] at ep'; dsimp [d] at xr ⊢; grind only
  have c : x.c=1/2-(3/2-d)*s := by dsimp [Profile.c,d,s]; grind only
  have min := sel.minRow
  have sb : 1/50 ≤ s ∧ s ≤ 1/6 := by dsimp [s,d] at *; grind only
  have rb : 1/50 ≤ r ∧ r ≤ 4 := by
    change s ≤ (1-q)*r at k
    rw [m,c] at min; grind only
  have tb : 0 ≤ 2*q-1 := by dsimp [q]; grind only
  have den : 0 ≤ 1+3*r := by grind only
  change s*ψ+2*d*(r-s) ≤ ψ*π at pa
  change (2*q-1)*π ≤ (1-q)*lm at wa
  rw [m,c] at ch bill min
  rcases cdf with left | right
  · have h := transferCDF tb ap den pp pa wa left
    apply Numeric.noncut1Empty d s q r ψ db sb ⟨half,one⟩ rb ⟨pp,pu⟩
    all_goals dsimp [q,r,s,d] at *; grind only
  · have h := transferCDF tb ap den pp pa wa right
    apply Numeric.noncut2Empty d s q r ψ db sb ⟨half,one⟩ rb ⟨pp,pu⟩
    all_goals dsimp [q,r,s,d] at *; grind only

/-- The strict high-middle bottom bill uses `b=u+r` on Leaf 3. -/
def HighThirdBills (x : Profile F) : Prop :=
  let p := MarkedToLP.state x
  let b := x.u+x.r
  let E := 3*p.s-p.A+p.Γ
  (∀ i, SlotField.inside (SlotBounds.Numeric.leafThreeBox i) (SlotField.coord x i)) ∧
    2*p.d*p.s ≤ p.A*p.g ∧ p.α ≤ b ∧ 0 ≤ p.V₀ ∧ 0 ≤ p.V ∧ 0 ≤ E ∧
    (3*p.x+p.d)*p.s ≤ p.A*p.x+p.M*E ∧
    (p.e+b-p.α)*p.w ≤ b*(p.m-p.c-p.e-b)

theorem cheapHighThird {x : Profile F} (sel : Selected x) (leaf : Leaf3 x)
    (high : x.β/3 < x.t) (cheap : x.star.q ≤ 16/25) (pay : HighThirdBills x) : False := by
  let d := 3/2-x.β
  let X := (x.D-1/2)/x.s
  let G := (x.D+x.t-1)/x.s
  obtain ⟨root,K,alpha,V₀,V,E,weighted,spoke⟩ := pay
  have sz := sel.priceMass
  have sp : 0 < x.s := by grind only
  have xeq : x.s*X=x.D-1/2 := scaledDiv _ sp
  have geq : x.s*G=x.D+x.t-1 := scaledDiv _ sp
  have ⟨_,_,_,wn,mass⟩ := sel.masses leaf.1
  have zero := leaf.2
  obtain ⟨mt,tD⟩ := leaf.1
  let p := MarkedToLP.state x
  have mx : p.m < p.D := by dsimp [p,MarkedToLP.state,State.D,State.m,Profile.t] at mt tD ⊢; grind only
  have pay' := OrderedRing.mul_le_mul_of_nonneg_right alpha (Std.le_of_lt (show 0 < p.D-p.m by grind only))
  have rs := root 1; have rd := root 0; have rq := root 2; have rx := root 3; have rg := root 4
  dsimp [SlotBounds.Numeric.leafThreeBox,SlotField.coord,SlotField.inside] at rs rd rq rx rg
  have coords : p=⟨d,x.s,x.star.q,x.s*G,x.s*X,x.u,x.w⟩ := by
    rw [geq,xeq]; rfl
  change p.α*(p.D-p.m) ≤ (x.u+x.r)*(p.D-p.m) at pay'
  change (p.e+(x.u+x.r)-p.α)*p.w ≤ (x.u+x.r)*(p.m-p.c-p.e-(x.u+x.r)) at spoke
  have normW : x.w=x.s-(x.u+x.r) := by grind only
  have gbound := tD
  have horder : 0 ≤ d+3*x.s*(G-X) := by dsimp [d,Profile.t] at high geq ⊢; grind only
  have gx : G ≤ 2*X := cancelPos sp (by grind only)
  rw [coords] at pay' spoke
  dsimp only [p] at coords
  rw [coords] at K alpha V₀ V E weighted
  dsimp only [State.A,State.α,State.V₀,State.V,State.N,State.Z,State.k,State.D,
    State.t,State.Γ,State.c,State.β,State.M,State.m,State.e] at K alpha V₀ V E weighted spoke pay'
  rw [normW] at spoke
  apply Numeric.thirdEmpty d x.s x.star.q X G (by dsimp [d]; grind only) (by grind only)
    (by grind only) (by dsimp [X]; grind only) (by dsimp [G]; grind only)
  all_goals first | grind only | (apply unscale sp; grind only)

/-- In physical units. All these bills follow from 3132's integrals without
a top-score assumption; in particular `charged` changes at *strict* high. -/
structure BandBills (p : State F) : Prop where
  interior : p.Interior
  overlap : 2*p.d*p.s ≤ p.A*p.g
  bottom : p.e ≤ p.b
  top : p.α ≤ p.a
  wing : 0 ≤ p.Q
  V₀ : 0 ≤ p.V₀
  V : 0 ≤ p.V
  cheap : 0 ≤ p.Γ
  chord : p.q*p.Γ ≤ p.A*(p.q-3*p.s)
  excess : p.T*p.b ≤ p.q*(3*p.s-p.A+p.Γ)
  moment : 0 ≤ p.M*p.Γ-p.A*(1/2-p.m)+p.s*(p.β-3*p.m)
  reserve : 0 ≤ p.m-p.c-p.b-p.e
  occupied : p.e*(if MarkedToLP.high p then p.s else p.a) ≤ p.b*(p.m-p.c-p.b)
  wingOverlap : p.Q*p.e ≤ p.b*(p.m-p.c-p.b-p.e)
  wingTop : p.Q*(p.α-p.Q) ≤ p.b*(p.m-p.c-p.b-p.e)

section Marks
open MarkedToLP
variable {x : Profile F} {I : Type} {h : Typical x} {J : Typical x → Prop}
  {posμ : PositiveMean x} {marks : I → Mark (Typical x)} {ν : TestIntegral I F}
  {n φ pq pn paid ah aj : F}
local notation "S" => state x
local notation "O" => observed x h J
local notation "μ" => starTests x posμ
local notation "W" => kernel x
local notation "L" => bottom x

theorem bandBillsFromMarks (g : GraphonTests S O marks μ ν n φ pq pn paid)
    (marg : PaidMarginal O marks μ ν)
    (unit : ∀ i j : Typical x, 0 ≤ W i j ∧ W i j ≤ 1)
    (rows : ∀ i : Typical x, (μ).has (W i) (x.degree i.val))
    (roles : bottomRoles marks L) (sat : ∀ i, L i=true → (O).price i=(S).q)
    (near : ApproachingProbes S O marks μ ν W L ah aj)
    (int : Measured μ (fun i => (O).price i*onBottom L (fun _ => 1) i)) : BandBills S := by
  have bm := bottomPaidFromMarks (p := S) marg L roles g.mixed int
  obtain ⟨ht,j,u,v,pr,n',φ',pq',pn',tests,_,_,dj,_,_,_,_,pj,keep,full,off,_⟩ := near 1 (by grind only)
  have jr := rows j; change (μ).has (W j) ((O).deg j) at jr; rw [dj] at jr
  have kp := occupiedPayments (p := S) tests.one tests.price keep full (fun i _ => tests.vertex.price i)
    tests.top tests.paidTop (W j) jr pj L (fun i _ => sat i) bm off (fun i _ => ⟨(unit ht i).2,(unit j i).2⟩)
  obtain ⟨uv,ol,top,fl⟩ := spokeLimitRows g marg W L (fun i hi => ((roles i).2.2).2 hi) bm near
  obtain ⟨res,oc,wo,wt⟩ := spokeConsequences g uv ol top fl
  obtain ⟨_,_,V,V₀⟩ := densityRows g
  obtain ⟨gamma,ch,mo⟩ := gammaRows g
  have qp := g.vertex.interior.signs.2.1
  have pr3 := Field.div_mul_cancel (x := 3*(S).s) (by grind only : (S).q ≠ 0)
  have pb := Field.div_mul_cancel (x := (S).b) (by grind only : (S).q ≠ 0)
  have ch' := OrderedRing.mul_le_mul_of_nonneg_right ch (Std.le_of_lt qp)
  have ex := excessRow g
  have ex' := OrderedRing.mul_nonneg (Std.le_of_lt qp) ex
  have c1 := congrArg ((S).A * ·) pr3
  have c2 := congrArg ((S).T * ·) pb
  exact ⟨g.vertex.interior,kp.1,kp.2,topCount g marg,(wingRows g).1,V₀,V,gamma,
    by grind only,by dsimp [State.E] at ex'; grind only,mo,res,oc,wo,wt⟩

end Marks

private def normalized (d s q X G P U : F) : State F := ⟨d,s,q,s*G,s*X,s*P,s*(1-U)⟩

set_option maxHeartbeats 1500000 in
private theorem lowNormalized {d s q X G P U : F} (db : 11/250 ≤ d ∧ d ≤ 11/200)
    (sp : 0 < s) (cap : s ≤ 1/6) (wn : 0 ≤ s*(1-U))
    (minRow : (normalized d s q X G P U).c ≤ (normalized d s q X G P U).m)
    (bills : BandBills (normalized d s q X G P U)) : False := by
  obtain ⟨ir,K,eb,al,wing,V₀,V,cheap,chord,excess,moment,res,oc,wo,wt⟩ := bills
  let p := normalized d s q X G P U
  obtain ⟨half,one,_,tD⟩ := ir
  change 1/2 ≤ q at half; change q < 1 at one
  change p.e*(if MarkedToLP.high p then p.s else p.a) ≤ p.b*(p.m-p.c-p.b) at oc
  dsimp only [normalized,State.A,State.e,State.α,State.β,State.a,State.Q,State.V,
    State.V₀,State.N,State.Z,State.k,State.D,State.t,State.T,State.Γ,State.c,State.m,
    State.M] at minRow tD K eb al wing V₀ V cheap chord excess moment res wo wt
  have a : 0 ≤ 1-q := by grind only
  have ag : 2*d ≤ (1-q)*G := cancelPos sp (by grind only)
  have gn : 0 ≤ G := by
    apply Std.not_lt.mp; intro neg
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos a (Std.le_of_lt neg); grind only
  have gl := OrderedRing.mul_le_mul_of_nonneg_right (show 1-q ≤ 1/2 by grind only) gn
  have gx : G ≤ 2*X := cancelPos sp (by grind only)
  have yu : X+1/2-d ≤ U := cancelPos sp (by grind only)
  have u1 : U ≤ 1 := cancelPos sp (by grind only)
  have pu : P ≤ U := cancelPos sp (by grind only)
  have ep : G-2*d ≤ P := cancelPos sp (by grind only)
  have gcap : G ≤ 111/100 := by grind only
  have qcap := OrderedRing.mul_le_mul_of_nonneg_left gcap a
  have sg := OrderedRing.mul_nonneg (Std.le_of_lt sp) gn
  have sd := OrderedRing.mul_le_mul_of_nonneg_right db.1 (Std.le_of_lt sp)
  have boxS : 3/100 ≤ s ∧ s ≤ 1/6 := by grind only
  have boxQ : 1/2 ≤ q ∧ q ≤ 93/100 := by grind only
  have boxX : 7/100 ≤ X ∧ X ≤ 111/200 := by grind only
  have boxG : 18/125 ≤ G ∧ G ≤ 111/100 := by grind only
  have boxP : 11/125 ≤ P ∧ P ≤ 1 := by grind only
  have boxU : 1/2 ≤ U ∧ U ≤ 1 := by grind only
  by_cases high : p.β < 3*p.t
  · have hh : MarkedToLP.high p=true := by simp [MarkedToLP.high,high]
    rw [hh] at oc
    dsimp only [p,normalized,State.β,State.t,State.e,State.m,State.c] at high oc
    apply Numeric.lowerhiEmpty d s q X G P U db boxS boxQ boxX boxG boxP boxU
    all_goals first | grind only | (apply unscale sp; grind only)
  · have hh : MarkedToLP.high p=false := by simp [MarkedToLP.high,high]
    rw [hh] at oc
    dsimp only [p,normalized,State.β,State.t,State.e,State.m,State.c,State.a] at high oc
    apply Numeric.lowerloEmpty d s q X G P U db boxS boxQ boxX boxG boxP boxU
    all_goals first | grind only | (apply unscale sp; grind only)

/-- Every closed low-band point is excluded, in either middle ordering,
from genuine 3132 bills. No restriction on the neither mass is imposed. -/
theorem lowFromBandBills {x : Profile F} (sel : Selected x) (leaf : Leaf4 x)
    (band : Closed (263/182) x.β (182/125)) (bills : BandBills (MarkedToLP.state x)) : False := by
  let p := MarkedToLP.state x
  let X := p.x/p.s
  let G := p.g/p.s
  let P := p.b/p.s
  let U := (p.s-p.w)/p.s
  have sp : 0 < p.s := leaf.size.1
  have X' : p.s*X=p.x := scaledDiv _ sp
  have G' : p.s*G=p.g := scaledDiv _ sp
  have P' : p.s*P=p.b := scaledDiv _ sp
  have U' : p.s*U=p.s-p.w := scaledDiv _ sp
  have eqn : normalized p.d p.s p.q X G P U=p := by
    unfold normalized; rw [X',G',P',show p.s*(1-U)=p.w by grind only]
  obtain ⟨_,_,_,m,c,_,_⟩ := MarkedToLP.selectedCoordinates sel leaf
  have min : p.c ≤ p.m := by rw [m,c]; exact sel.minRow
  have wn : 0 ≤ p.w := leaf.neither.1
  exact lowNormalized (d := p.d) (q := p.q) (X := X) (G := G) (P := P) (U := U)
    (by obtain ⟨bl,bh⟩ := band; dsimp [p,MarkedToLP.state]; grind only)
    sp leaf.size.2 (by grind only) (by rw [eqn]; exact min) (by rw [eqn]; exact bills)

open MarkedToLP in
/-- The candidate, ordinary kernel, original vertex price, and three-slot law
are shared. Only native analytic tests used by the low-band check are needed. -/
def LowMarked (x : Profile F) : Prop :=
  ∃ (I : Type) (ν : TestIntegral I F) (h : Typical x) (J : Typical x → Prop)
    (posμ : PositiveMean x) (marks : I → Mark (Typical x)) (n φ pq pn paid ah aj : F),
    let p := state x
    let o := observed x h J
    let μ := starTests x posμ
    let W := kernel x
    let L := bottom x
    GraphonTests p o marks μ ν n φ pq pn paid ∧ PaidMarginal o marks μ ν ∧
      (∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) ∧ (∀ i, μ.has (W i) (x.degree i.val)) ∧
      bottomRoles marks L ∧ (∀ i, L i=true → o.price i=p.q) ∧
      ApproachingProbes p o marks μ ν W L ah aj ∧
      Measured μ (fun i => o.price i*onBottom L (fun _ => 1) i)

theorem lowFromMarks {x : Profile F} (sel : Selected x) (leaf : Leaf4 x)
    (band : Closed (263/182) x.β (182/125)) (source : LowMarked x) : False := by
  obtain ⟨I,ν,h,J,posμ,marks,n,φ,pq,pn,paid,ah,aj,g,margin,unit,rows,roles,sat,near,int⟩ := source
  exact lowFromBandBills sel leaf band (bandBillsFromMarks g margin unit rows roles sat near int)

/-- The four extra 2998 paired-wing bills in physical units. In the last
row the common spread upper bound has already replaced the actual spread. -/
def WingPayments (p : State F) : Prop :=
  let spread := p.a*(p.s-p.α+p.w)-p.b*p.F
  p.b*(p.F-2*p.w) ≤ p.a*(p.a-p.α) ∧ 0 ≤ spread ∧
    p.T*p.a*(p.F-(p.s-p.α+p.w)) ≤ p.V ∧
    0 ≤ 2*p.A*p.V-2*p.T*p.F*p.Q+p.F*(p.q*(3*p.s-p.A+p.Γ)-p.T*p.b)+p.T*spread

open MarkedToLP in
/-- Three of the four additional wing rows come from the same 3132
product law. The bottom-base bill is the one extra scalar input here. -/
theorem wingsFromProducts {X I : Type} {p : State F} {o : Observables X F} {mark : I → Mark X}
    {μ : TestIntegral X F} {ν : TestIntegral I F} {n φ pq pn paid : F}
    (g : GraphonTests p o mark μ ν n φ pq pn paid) (pairs : PairPrices o mark)
    (mix : ∀ i, (mark i).kind=.mixed → o.deg (mark i).j=p.t)
    (W : X → X → F) (unit : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) (products : ProductTests p o mark ν W)
    (base : p.b*(p.F-2*p.w) ≤ p.a*(p.a-p.α)) : WingPayments p := by
  have spread := spreadFromProducts g mix W unit products
  have nn := (wingRows g).2.1
  have sc := OrderedRing.mul_le_mul_of_nonneg_left spread g.vertex.interior.signs.2.2.1
  have v := wingDeficitRow g (fun i _ => (pairs i).2.2)
  have last := (wingExcessRows g pairs).1
  have eqn := Field.div_mul_cancel (x := p.b) (by have := g.vertex.interior.signs.2.1; grind only : p.q≠0)
  have cancel := congrArg (fun z => p.F*p.T*z) eqn
  refine ⟨base,by grind only,?_,?_⟩
  · dsimp [State.Q,State.a] at v sc ⊢; grind only
  · dsimp [State.E] at last; grind only

open SlotBounds.Check SlotBounds.Numeric SlotField in
set_option maxHeartbeats 1500000 in
private theorem tinyNormalized {d s q X G P W : F} (db : 37/1000 ≤ d ∧ d ≤ 44/1000)
    (sp : 23/1000 < s) (cap : s ≤ 1/6) (ratio : 0 ≤ W ∧ W ≤ 3/500)
    (bills : BandBills (normalized d s q X G P (1-W)))
    (wings : WingPayments (normalized d s q X G P (1-W))) : False := by
  let p := normalized d s q X G P (1-W)
  have pos : 0 < s := by grind only
  obtain ⟨ir,K,eb,al,wing,V₀,V,cheap,chord,excess,moment,res,oc,wo,wt⟩ := bills
  obtain ⟨base,spread,vpair,pair⟩ := wings
  obtain ⟨half,one,_,tD⟩ := ir
  change 1/2 ≤ q at half; change q < 1 at one
  change p.e*(if MarkedToLP.high p then p.s else p.a) ≤ p.b*(p.m-p.c-p.b) at oc
  dsimp only [normalized,State.A,State.e,State.α,State.β,State.a,State.Q,State.V,
    State.V₀,State.N,State.Z,State.k,State.D,State.t,State.T,State.Γ,State.c,State.m,
    State.F,State.M] at K eb al wing tD cheap chord moment base spread vpair pair
  have a : 0 ≤ 1-q := by grind only
  have ag : 2*d ≤ (1-q)*G := cancelPos pos (by grind only)
  have gn : 0 ≤ G := by apply Std.not_lt.mp; intro neg
                        have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos a (Std.le_of_lt neg); grind only
  have gl := OrderedRing.mul_le_mul_of_nonneg_right (show 1-q ≤ 1/2 by grind only) gn
  have gx : G ≤ 2*X := cancelPos pos (by grind only)
  have yu : X+1/2-d ≤ 1-W := cancelPos pos (by grind only)
  have pu : P ≤ 1-W := cancelPos pos (by grind only)
  have ep : G-2*d ≤ P := cancelPos pos (by grind only)
  have qcap := OrderedRing.mul_le_mul_of_nonneg_left (show G ≤ 136/125 by grind only) a
  have quad : p.e*p.a ≤ p.b*(p.m-p.c-p.b) := by
    by_cases h : MarkedToLP.high p=true
    · rw [h] at oc; simp only [ite_true] at oc
      have en : 0 ≤ p.e := by dsimp [p,normalized,State.e]; have := OrderedRing.mul_nonneg
                                (Std.le_of_lt pos) (show 0 ≤ G-2*d by grind only); grind only
      have ws := OrderedRing.mul_nonneg (Std.le_of_lt pos) ratio.1
      have := OrderedRing.mul_le_mul_of_nonneg_left (show p.a ≤ p.s by dsimp [p,normalized,State.a]; grind only) en
      grind only
    · simp [h] at oc; exact oc
  dsimp only [p,normalized,State.e,State.a,State.m,State.c,State.β] at quad
  let u : Nat → F
    | 0 => d | 1 => s | 2 => q | 3 => X | 4 => G | 5 => P | 6 => W | _ => 0
  apply Numeric.tinyWingCover (u := u) ?_ ?_
  · intro i
    rcases i with _ | (_ | (_ | (_ | (_ | (_ | (_ | i))))))
    all_goals simp only [Numeric.tinyRoot,inside,u] <;> grind only
  · intro r hr
    simp only [wingsShortRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only [u,Row.polynomial,value]
    all_goals first | grind only | (apply unscale pos; grind only)

/-- Full `.006s` window, including zero and equality, up to 1.463 for
arbitrary ordered fields. The crossed root and masses are all derived. -/
theorem tinyFromBills {x : Profile F} (leaf : Leaf4 x)
    (score : Closed (182/125) x.β Numeric.tinyScoreCeiling) (small : x.w ≤ (6/1000)*x.s)
    (bills : BandBills (MarkedToLP.state x)) (wings : WingPayments (MarkedToLP.state x)) : False := by
  let p := MarkedToLP.state x
  let X := p.x/p.s
  let G := p.g/p.s
  let P := p.b/p.s
  let W := p.w/p.s
  have sp : 0 < p.s := leaf.size.1
  have X' : p.s*X=p.x := scaledDiv _ sp
  have G' : p.s*G=p.g := scaledDiv _ sp
  have P' : p.s*P=p.b := scaledDiv _ sp
  have W' : p.s*W=p.w := scaledDiv _ sp
  have eqn : normalized p.d p.s p.q X G P (1-W)=p := by
    unfold normalized; rw [X',G',P',show p.s*(1-(1-W))=p.w by grind only]
  have wn : 0 ≤ p.w := leaf.neither.1
  change p.w ≤ (6/1000)*p.s at small
  have box : 0 ≤ W ∧ W ≤ 3/500 := ⟨unscale sp (by grind only),cancelPos sp (by grind only)⟩
  exact tinyNormalized (d := p.d) (s := p.s) (q := p.q) (X := X) (G := G) (P := P) (W := W)
    (by obtain ⟨lo,hi⟩ := score; dsimp [p,MarkedToLP.state,Numeric.tinyScoreCeiling] at hi ⊢; grind only)
    leaf.floor leaf.size.2 box (by rw [eqn]; exact bills) (by rw [eqn]; exact wings)

/-- In both exceptional one-shore cases an opposite intermediate lies below
the midpoint; contact gives either the full cross-row or the excess-row floor. -/
def OneShoreExit (x : Profile F) (q : F) : Prop :=
  let g := 2*(x.D-1/2)
  let f := x.D-x.m
  0 ≤ g ∧ g < f/2 ∧ ∃ z, z ≤ (x.m+x.D)/2 ∧
    (x.D-g ≤ z ∨ 0 < q ∧ q ≤ 1 ∧ q*(x.D-z) ≤ (2*q-1)*g)

theorem noOneShore {x : Profile F} {q : F} (bill : OneShoreExit x q) : False := by
  obtain ⟨gn,gf,z,mid,h | ⟨qp,qu,row⟩⟩ := bill
  · grind only
  · have u := OrderedRing.mul_le_mul_of_nonneg_right (show 2*q-1 ≤ q by grind only) gn
    have v := OrderedRing.mul_lt_mul_of_pos_left (show 2*(x.D-1/2) < x.D-z by grind only) qp
    grind only

/-- Both independently measured shore costs draw from one deficit moment.
`B` and `J` are the two elimination numerators; every bound here is closed. -/
def TwoShoreBudget (u A F₀ σ ZU ZV M B J : F) : Prop :=
  0 < u ∧ 0 ≤ F₀ ∧ 0 ≤ σ ∧ B ≤ u*ZU ∧ J ≤ u*(A*F₀-ZV) ∧
    ∃ cU cV : F, cU+cV ≤ M ∧ (σ*(ZU+A*(F₀-2*σ)) ≤ cU ∨ F₀*ZU/2 ≤ cU) ∧
      0 ≤ cV ∧ F₀*(A*F₀-ZV)/2 ≤ cV

open Classical in
noncomputable def TwoShoreSeparation (u A F₀ σ M B J : F) : Prop :=
  let posJ := if 0 ≤ J then J else 0
  M*u < σ*(B+A*(F₀-2*σ)*u)+F₀*posJ/2 ∧ M*u < F₀*B/2+F₀*posJ/2

theorem noTwoShore {u A F₀ σ ZU ZV M B J : F} (bill : TwoShoreBudget u A F₀ σ ZU ZV M B J)
    (gap : TwoShoreSeparation u A F₀ σ M B J) : False := by
  classical
  obtain ⟨up,fn,sn,b,j,cU,cV,sum,cost,cv,v⟩ := bill
  have un := Std.le_of_lt up
  have tot := OrderedRing.mul_le_mul_of_nonneg_left sum un
  have vv := OrderedRing.mul_le_mul_of_nonneg_left v un
  have jj := OrderedRing.mul_le_mul_of_nonneg_left j fn
  have zz := OrderedRing.mul_nonneg un cv
  have vl : F₀*(if 0 ≤ J then J else 0)/2 ≤ u*cV := by split <;> grind only
  obtain ⟨a,b'⟩ := gap
  rcases cost with left | right
  · have := OrderedRing.mul_le_mul_of_nonneg_left left un
    have := OrderedRing.mul_le_mul_of_nonneg_left b sn
    grind only
  · have := OrderedRing.mul_le_mul_of_nonneg_left right un
    have := OrderedRing.mul_le_mul_of_nonneg_left b fn
    grind only

/-- The two-nonzero-contact numerical test still has to produce `gap`
for these *same* shore parameters; the 2970 tree is not imported. -/
def ShoreExit (x : Profile F) (A ℓ : F) : Prop :=
  OneShoreExit x (1-A) ∨ ∃ ZU ZV : F,
    let q := 1-A
    let σ := (x.c-q*x.m)/q
    let v := x.D-1/2
    let f := x.D-x.m
    let g := 2*v
    let u := ℓ-g
    let M := q*v-f*x.s
    let B := v*(q-3*x.s)-A*f*ℓ-g*(ZU+ZV)
    let J := v*(q-3*x.s)-A*f*g-ℓ*(ZU+ZV)
    TwoShoreBudget u A f σ ZU ZV M B J ∧ TwoShoreSeparation u A f σ M B J

theorem noShoreExit {x : Profile F} {A ℓ : F} (exit : ShoreExit x A ℓ) : False := by
  rcases exit with one | ⟨_,_,bill,gap⟩
  · exact noOneShore one
  · exact noTwoShore bill gap

private theorem squareNN (x : F) : 0 ≤ x*x := by
  rcases Std.le_total (a := 0) (b := x) with h | h
  · exact OrderedRing.mul_nonneg h h
  · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos h h

/-- The nonpositive-bridge A.2 exit. `a` is apex mass, `D'` its mean
degree, `k` the internal degree `kₐ vₐ`. No division by the neither mass. -/
def DegenerateVirtual (x : Profile F) : Prop :=
  ∃ a D' k : F, 0 < D' ∧ D' ≤ x.D ∧ a < x.t ∧ x.t ≤ D' ∧ a ≤ 1-D' ∧
    1 ≤ 4*a*D'+2*D'*k ∧ (k=0 ∨ a+k=(x.m+x.t)/2)

theorem noDegenerateVirtual {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (exit : DegenerateVirtual x) : False := by
  obtain ⟨a,D',k,dp,dm,small,top,ind,edges,z | pos⟩ := exit
  · rw [z] at edges
    by_cases half : D' ≤ 1/2
    · have h := OrderedRing.mul_lt_mul_of_pos_right (show a < 1/2 by grind only) dp
      grind only
    · have h := OrderedRing.mul_le_mul_of_nonneg_right ind (Std.le_of_lt dp)
      have sq := OrderedRing.mul_pos (show 0 < 2*D'-1 by grind only) (show 0 < 2*D'-1 by grind only)
      grind only
  · have hi := ctx.masterHi
    have score : D'+x.m+x.t ≤ 183/125 := by unfold Profile.t; grind only
    have bar := OrderedRing.mul_le_mul_of_nonneg_left score (Std.le_of_lt dp)
    have upper := OrderedRing.mul_le_mul_of_nonneg_right ind (Std.le_of_lt dp)
    have eqn := congrArg (D' * ·) pos
    have sq := squareNN (750*D'-433)
    grind only

/-- The positive-bridge comparison pays the *mean* on an actual measurable
apex. The upper bound for that mean is deduced from positive integration. -/
def MeasuredApex (x : Profile F) (y₀ : F) : Prop :=
  MarkedToLP.PositiveMean x ∧ ∃ H : x.star.V → Bool, x.measurableCut H ∧
    let ind := fun i => if H i then (1:F) else 0
    let deg := fun i => if H i then x.degree i else 0
    x.star.μ.integrable ind ∧ x.star.μ.integrable deg ∧
      (∀ i, x.star.μ.typical i → H i=true → x.degree i ≤ x.D) ∧
      0 < x.star.μ.val ind ∧ y₀*x.star.μ.val ind ≤ x.star.μ.val deg+(x.t+x.m)*x.star.μ.val ind

theorem apexFromMeasured {x : Profile F} {y₀ : F} (witness : MeasuredApex x y₀) :
    ApexComparison x y₀ := by
  obtain ⟨positive,H,meas,ii,id,cap,mpos,comp⟩ := witness
  let ind := fun i => if H i then (1:F) else 0
  let deg := fun i => if H i then x.degree i else 0
  obtain ⟨iD,vD⟩ := x.star.μ.affine (h := fun i => x.D*ind i) x.D 0 0 ii ii
    (fun _ _ => by grind only)
  have ub := positive deg _ id iD (fun i hi => by
    cases e : H i <;> simp only [deg,ind,e,Bool.false_eq_true,ite_false,ite_true]
    · grind only
    · have := cap i hi e; grind only)
  exact ⟨H,meas,mpos,by dsimp only [deg,ind] at ub vD; grind only,comp⟩

def TinyExit (x : Profile F) (y₀ : F) : Prop := DegenerateVirtual x ∨ MeasuredApex x y₀

theorem noTinyExit {x : Profile F} {y₀ : F} (ctx : MasterContext x y₀)
    (exit : TinyExit x y₀) : False := by
  rcases exit with deg | measured
  · exact noDegenerateVirtual ctx deg
  · exact refuteApexComparison ctx (apexFromMeasured measured)

/-- On the surviving high-price branch the affordable double miss is strictly
smaller than the top-anchor mass floor. These are inequalities in physical
units; they do not assert independence from bare master data. -/
def SharedAnchorRange (x : Profile F) : Prop :=
  let p := MarkedToLP.state x
  p.g ≤ (111/200)*p.s ∧ 2*(p.A*p.g-2*p.d*p.s) < (32/125)*p.s ∧
    (19/50)*p.A*p.s < p.T*p.α

private theorem anchorNarrowNumbers {d s q X G Y : F} (db : 9/250 ≤ d ∧ d ≤ 11/200)
    (sp : 0 < s) (qp : 16/25 ≤ q ∧ q ≤ 87/100) (gn : 0 ≤ G)
    (gx : G ≤ 2*X) (ag : 2*d ≤ (1-q)*G) (y : Y=X+1/2-d) (yu : Y ≤ 1)
    (j : 0 ≤ s*(Y+2*d-Y*X)-Y*d-s*(1+Y)*G) :
    G ≤ 111/200 ∧ 2*((1-q)*G-2*d) < 32/125 ∧ (19/50)*(1-q) < (2*q-1)*Y := by
  have aq := OrderedRing.mul_le_mul_of_nonneg_right (show 1-q ≤ 1/2 by grind only) gn
  have yn : 1/2 < Y := by grind only
  have yx := OrderedRing.mul_nonneg (show 0 ≤ Y by grind only) (show 0 ≤ X by grind only)
  have yd := OrderedRing.mul_nonneg (show 0 ≤ Y by grind only) (show 0 ≤ d by grind only)
  have sy := OrderedRing.mul_nonneg (Std.le_of_lt sp) yx
  have gy : (1+Y)*G ≤ Y+2*d := cancelPos sp (by grind only)
  have g : G ≤ 111/200 := by
    apply Std.not_lt.mp; intro opp
    have := OrderedRing.mul_lt_mul_of_pos_left opp (show 0 < 1+Y by grind only); grind only
  have cut := OrderedRing.mul_le_mul_of_nonneg_left g (show 0 ≤ 1-q by grind only)
  have han := OrderedRing.mul_lt_mul_of_pos_left yn (show 0 < 2*q-1 by grind only)
  exact ⟨g,by grind only,by grind only⟩

theorem highPriceAnchorRange {x : Profile F} (sel : Selected x) (leaf : Leaf3 x)
    (price : 16/25 ≤ x.star.q) (pay : HighThirdBills x) : SharedAnchorRange x := by
  let d := 3/2-x.β
  let s := x.s
  let X := (x.D-1/2)/s
  let G := (x.D+x.t-1)/s
  let p := MarkedToLP.state x
  have sz := sel.priceMass
  have sp : 0 < s := by dsimp [s]; grind only
  have xeq : s*X=x.D-1/2 := scaledDiv _ sp
  have geq : s*G=x.D+x.t-1 := scaledDiv _ sp
  obtain ⟨root,K,al,_,_,_,_,spoke⟩ := pay
  obtain ⟨_,_,_,wn,mass⟩ := sel.masses leaf.1
  obtain ⟨mt,tD⟩ := leaf.1
  have zero := leaf.2
  have coords : p=⟨d,s,x.star.q,s*G,s*X,x.u,x.w⟩ := by rw [geq,xeq]; rfl
  have mx : p.m < p.D := by dsimp [p,MarkedToLP.state,State.D,State.m,Profile.t] at mt tD ⊢; grind only
  have spare := OrderedRing.mul_le_mul_of_nonneg_right al (Std.le_of_lt (show 0 < p.D-p.m by grind only))
  change p.α*(p.D-p.m) ≤ (x.u+x.r)*(p.D-p.m) at spare
  rw [coords] at spare
  dsimp only [p] at coords
  rw [coords] at K al spoke
  dsimp only [State.A,State.α,State.D,State.m,State.c,State.β,State.e] at K al spoke spare
  rw [show x.w=s-(x.u+x.r) by dsimp [s]; grind only] at spoke
  have rd := root 0; have rq := root 2; have rg := root 4
  dsimp [SlotBounds.Numeric.leafThreeBox,SlotField.coord,SlotField.inside] at rd rq rg
  have h := anchorNarrowNumbers (d := d) (s := s) (q := x.star.q) (X := X) (G := G)
    (Y := X+1/2-d) (by dsimp [d]; grind only) sp (by grind only) (by dsimp [G,s]; grind only)
    (cancelPos sp (by grind only)) (cancelPos sp (by grind only)) rfl
    (cancelPos sp (by dsimp [s] at al ⊢; grind only)) (unscale sp (by grind only))
  obtain ⟨g,m,a⟩ := h
  have g' := OrderedRing.mul_le_mul_of_nonneg_left g (Std.le_of_lt sp)
  have m' := OrderedRing.mul_lt_mul_of_pos_left m sp
  have a' := OrderedRing.mul_lt_mul_of_pos_left a sp
  unfold SharedAnchorRange; rw [coords]
  dsimp only [State.A,State.T,State.α,State.D,State.c,State.β]; grind only

/-- Producers not supplied by `Profile` or `Selected`. No `Refutations`
record is assumed. The only direct branch refuter outside the main strip
and high-price wing remainder is the separate 3006 middle-score cover. -/
structure Sources (x : Profile F) (y₀ : F) : Prop where
  pre : x.β ≤ 263/182 → PreselectionBills x
  old : MasterContext x y₀ → Endpoint x → x.β ≤ 145269/100000 → SpokePayments x
  freshShore : MasterContext x y₀ → Endpoint x → 145269/100000 < x.β →
    ∀ k : x.Cut, x.globalCut k → Saturated x k →
      ∃ A ℓ h, FreshCutBills x A ℓ h ∧ (0 < x.c-(1-A)*x.m → ShoreExit x A ℓ)
  anchors : MasterContext x y₀ → NoCutEndpoint x →
    Closed (145269/100000) x.β (1464/1000) → AnchorPayments x
  early : MasterContext x y₀ → Leaf3 x → (0 < x.r ∨ x.t ≤ x.β/3) → SlotField.EarlyRows x
  third : MasterContext x y₀ → Leaf3 x → x.r=0 → x.β/3 < x.t → HighThirdBills x
  wingRemainder : MasterContext x y₀ → Leaf3 x → x.r=0 → x.β/3 < x.t →
    16/25 < x.star.q → SharedAnchorRange x → False
  marked : MasterContext x y₀ → Leaf4 x → Closed (263/182) x.β (182/125) → LowMarked x
  middle : Refute4 x y₀ (Closed (182/125) x.β (14606/10000))
  tinyRows : MasterContext x y₀ → Leaf4 x → TopScore x.β → x.β ≤ Numeric.tinyScoreCeiling →
    Closed 0 x.w ((6/1000)*x.s) → BandBills (MarkedToLP.state x) ∧ WingPayments (MarkedToLP.state x)
  tiny : MasterContext x y₀ → Leaf4 x → TopScore x.β → Numeric.tinyScoreCeiling < x.β →
    Closed 0 x.w ((6/1000)*x.s) → TinyExit x y₀
  upper : MasterContext x y₀ → Leaf4 x → TopScore x.β → 495/10000 ≤ x.w → UpperBills x
  cap : MasterContext x y₀ → Leaf4 x → PriceCeiling x
  half : MasterContext x y₀ → Leaf4 x → x.star.q=1/2 → HalfBills x
  central : MainStrip x y₀ → False

/-- Constructor for the *imported* thirteen-slot API; in particular `lower`
is not allowed to use active selection. Equality at .006 is covered twice. -/
theorem assemble {x : Profile F} {y₀ : F} (enclosure : y₀ < 1463878/1000000)
    (select : Active x y₀ → Selected x) (src : Sources x y₀) : MasterGlue.Refutations x y₀ := by
  have tiny (ctx : MasterContext x y₀) (leaf : Leaf4 x) (score : TopScore x.β)
      (window : Closed 0 x.w ((6/1000)*x.s)) : False := by
    by_cases lo : x.β ≤ Numeric.tinyScoreCeiling
    · obtain ⟨b,w⟩ := src.tinyRows ctx leaf score lo window
      exact tinyFromBills leaf ⟨by have := score.1; grind only,lo⟩ window.2 b w
    · exact noTinyExit ctx (src.tiny ctx leaf score (Std.not_le.mp lo) window)
  have strip (ctx : MasterContext x y₀) (leaf : Leaf4 x) (score : TopScore x.β)
      (window : Closed ((6/1000)*x.s) x.w (495/10000)) : False := by
    have sel := select ctx.toActive
    have ceiling := src.cap ctx leaf
    have qlo := priceFloor ctx sel leaf ceiling
    have nothalf : x.star.q ≠ 1/2 := fun eqn => refuteLeaf4Half ctx sel leaf eqn ceiling (src.half ctx leaf eqn)
    exact src.central ⟨ctx,leaf,⟨score.1,Std.le_of_lt ctx.below⟩,window,Std.lt_of_le_of_ne qlo (Ne.symm nothalf)⟩
  constructor
  · intro band; exact refuteLower (lowerMomentFromBills (src.pre band)) band
  · intro ctx leaf
    obtain ⟨ep,k,cut,sat⟩ := leaf
    have sel := select ctx.toActive
    by_cases low : x.β ≤ 145269/100000
    · exact (Std.not_lt_of_ge low) (endpointScore sel ep (endpointBillsFromSpokes (src.old ctx ep low)))
    · obtain ⟨A,ℓ,h,bills,shore⟩ := src.freshShore ctx ep (Std.not_le.mp low) k cut sat
      exact noShoreExit (shore (freshCutPositive ctx sel ep bills))
  · intro ctx ep band
    exact refuteLeaf2Low (select ctx.toActive) ep (endpointBillsFromSpokes (src.old ctx ep.1 band)) band
  · intro ctx ep band; exact noCutFromPayments (select ctx.toActive) ep.1 band (src.anchors ctx ep band)
  · intro ctx leaf
    have sel := select ctx.toActive
    apply refuteLeaf3 sel leaf (src.early ctx leaf)
    intro zero high
    have bills := src.third ctx leaf zero high
    by_cases q : x.star.q ≤ 16/25
    · exact cheapHighThird sel leaf high q bills
    · have expensive := Std.not_le.mp q
      exact src.wingRemainder ctx leaf zero high expensive (highPriceAnchorRange sel leaf (Std.le_of_lt expensive) bills)
  · intro ctx leaf band; exact lowFromMarks (select ctx.toActive) leaf band (src.marked ctx leaf band)
  · exact src.middle
  · intro ctx leaf score zero
    exact tiny ctx leaf score ⟨leaf.neither.1,by have := leaf.size.1; grind only⟩
  · intro ctx leaf score small
    exact tiny ctx leaf score ⟨Std.le_of_lt small.1,small.2.1⟩
  · intro ctx leaf score wide
    exact strip ctx leaf score ⟨wide.1.1,by have := wide.2.2.2; grind only⟩
  · intro ctx leaf score bridge
    exact strip ctx leaf score ⟨by have := bridge.1; have := leaf.size.1; grind only,by have := bridge.2.2; grind only⟩
  · intro ctx leaf score ext
    exact strip ctx leaf score ⟨by have := ext.1; have := leaf.size.2; grind only,ext.2⟩
  · intro ctx leaf score large
    exact refuteLeaf4Large ctx (select ctx.toActive) leaf enclosure (by have := score.1; grind only) large
      (src.upper ctx leaf score large)

/-- A real low-score master model has no corresponding 3132 marked law.
This tests the analytical assumptions, not an artificial empty profile. -/
theorem lowControl {y₀ : F} (sub : 29/20 < y₀) :
    ∃ x : Profile F, Selected x ∧ MasterContext x y₀ ∧ Leaf4 x ∧
      Closed (263/182) x.β (182/125) ∧ ¬ LowMarked x := by
  obtain ⟨x,sel,ctx,leaf,_,β,_,_,_⟩ := bareLeaf4Family true (w := (0:F))
    (by grind only) (by grind only) sub (by grind only) (by grind only)
  have band : Closed (263/182) x.β (182/125) := by unfold Closed; rw [β]; grind only
  exact ⟨x,sel,ctx,leaf,band,fun law => lowFromMarks sel leaf band law⟩

/-- Genuine master profiles occur at zero and throughout the closed tiny
interval, including the upper seam. They coexist with the strict price
ceiling and the actual butterfly enclosure; thus no unconditional assembly. -/
theorem tinyControls {y₀ w : F} (sub : 731/500 < y₀) (wl : 0 ≤ w) (wh : w ≤ 3/4000) :
    ∃ x : Profile F, Selected x ∧ MasterContext x y₀ ∧ Leaf4 x ∧ TopScore x.β ∧
      x.s=1/8 ∧ x.w=w ∧ 1/2 < x.star.q ∧ PriceCeiling x ∧
      (w=0 ∨ SmallMass x.s x.w) ∧ ¬ TinyExit x y₀ ∧ ¬ MasterGlue.Refutations x y₀ := by
  obtain ⟨x,sel,ctx,leaf,cap,β,s,m,q⟩ := bareLeaf4Family true (w := w)
    (by grind only) (by grind only) sub wl (by grind only)
  have score : TopScore x.β := by unfold TopScore; rw [β]; grind only
  have piece : w=0 ∨ SmallMass x.s x.w := by
    by_cases z : w=0
    · exact .inl z
    · right; unfold SmallMass Closed; rw [m,s]; grind only
  refine ⟨x,sel,ctx,leaf,score,s,m,by rw [q]; dsimp; grind only,cap,piece,noTinyExit ctx,?_⟩
  intro ref
  rcases piece with z | small
  · exact ref.zero ctx leaf score (m.trans z)
  · exact ref.small ctx leaf score small

/-- At the sharp cutoff `lower` has no selected/active input. An arbitrary
profile can have that score; its required physical corner bills do not follow. -/
theorem preselectionControl (x : Profile F) :
    ∃ z : Profile F, z.β=263/182 ∧ ¬ PreselectionBills z := by
  let z := {x with β := 263/182}
  exact ⟨z,rfl,fun bills => refuteLower (lowerMomentFromBills bills) (Std.le_refl _)⟩

set_option maxRecDepth 8192 in
/-- At an exterior score the 2986 scalar system really is feasible. This
is a rational endpoint payment control, not a graphon construction. -/
theorem outsideAnchorControl (template : Profile Rat) :
    ∃ x : Profile Rat, x.β=47/32 ∧ Endpoint x ∧ AnchorPayments x := by
  let x : Profile Rat := {template with
    β := 47/32
    m := 57/128
    D := 131/256
    s := 1/9
    star := {template.star with q := 7/10}}
  refine ⟨x,rfl,?_,?_⟩
  · change (57/128:Rat) < 47/32-57/128-131/256 ∧
      47/32-57/128-131/256=(131/256:Rat)
    decide +kernel
  · dsimp only [AnchorPayments,x,Profile.c]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,1/2,83/576,83/432,?_,?_,?_,?_,?_,.inl ?_⟩ <;> decide +kernel

/-- Published rational scalar state p3011 satisfies all fifteen band
bills outside the low interval. No actual marked law is claimed. -/
theorem outsideBandControl :
    ∃ p : State Rat, p.β=146387/100000 ∧ 0 < p.w ∧ BandBills p := by
  let p : State Rat := ⟨3613/100000,11281/100000,34383/50000,2677/100000,
    16447/500000,33659/1000000,12943/1000000⟩
  refine ⟨p,by decide +kernel,by decide +kernel,?_⟩
  have hh : MarkedToLP.high p=true := by
    simp only [MarkedToLP.high,decide_eq_true_eq]; decide +kernel
  constructor
  · constructor <;> decide +kernel
  all_goals first | decide +kernel | (rw [hh]; decide +kernel)

end Erdos1033.NonStripPart2
