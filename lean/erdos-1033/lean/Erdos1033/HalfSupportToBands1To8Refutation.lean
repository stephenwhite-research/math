import Erdos1033.HalfDensityMaximizerBridge
import Erdos1033.ExtremalPriceCeilingAndBottomLaws
import Erdos1033.StepKKTToMasterSelectedBridge
import Leaf4Bands1To8AgreementClosure

/-! Physical finite-support inputs to the upper bands. The exported results are
partial: no assumption that the emitted rows hold is used. -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace Erdos1033.HalfSupportToBands1To8
open Lean.Grind Classical FiniteGraphToStarLaws ExtremalKKT
open UnconditionalAdmissibleKKT StepGraphonMaximizationToKKT SimplexMassMaximizerRowCost
open StepKKTToMasterSelectedBridge
open ExtremalPriceCeilingAndBottomLaws (EqualRowCostFaceKKT)
open SupportIndexedMarkLawsAndMoments (PosSupp posSuppIntegral posSuppMoment posSuppIntegral_lift)
local notation "R" => Real1033
variable {n : Nat}

/-- The paid table is on the restriction of the original maximizer, not a
second profile with matching scalar coordinates. -/
theorem halfSupport_table {β B : R} {Y : Step n} (s : HalfDensityMaximizerBridge.HalfSupport β B Y) :
    ∃ (k : Nat) (e : Fin k → Fin n), (∀ a b, e a = e b → a = b) ∧
      (∀ i, 0 < Y.1 i ↔ ∃ a, e a = i) ∧
      let μ := fun a => Y.1 (e a)
      let W := fun a b => Y.2 (e a) (e b)
      ∃ (best : JointMax β (μ,W)) (w : List (R × Triple k)),
        density μ W = 1/2 ∧ (∃ i, degree μ W i ≤ β/3) ∧
        EqualRowCostFaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w
          (1/2-β*totalMarkedMass w) ∧
        0 < (1/2-B/3)/B ∧ (1/2-B/3)/B ≤ totalMarkedMass w ∧ totalMarkedMass w ≤ 1/6 := by
  obtain ⟨k,e,inj,covers,best,w,pos,half,low,face,rows,lp,ls,su⟩ := s
  obtain ⟨i,hi⟩ := low
  exact ⟨k,e,inj,covers,best,w,half,⟨i,hi⟩,
    ⟨Nat.zero_lt_of_lt i.isLt,pos,best.1.2.1,best.1.2.2.1,best.1.2.2.2,
      Std.le_of_eq half.symm,admissible_compatible ..,face,Std.lt_of_lt_of_le lp ls,rows⟩,
    lp,ls,su⟩

variable {μ : Fin n → R} {one : fsum μ = 1} {W : Kernel n R} {β c : R}
variable {A : Mask n} {w : List (R × Triple n)}

theorem paidRow (T : EqualRowCostFaceKKT μ one W β A w c) (i : Fin n) :
    mean μ (fun j => price μ w j * W i j) = degree μ W i - c :=
  (KKTToSection.paidRow_eq_deg_sub_rowCost ..).trans (by rw [T.equal_row_cost i])

private theorem zero_each {f : Fin n → R} (hp : ∀ i, 0 < μ i) (nn : ∀ i, 0 ≤ f i)
    (z : mean μ f = 0) : ∀ i, f i = 0 := by
  have zero := (fsum_eq_zero_iff fun i => OrderedRing.mul_nonneg (Std.le_of_lt (hp i)) (nn i)).mp z
  intro i
  have hn := nn i
  apply Std.le_antisymm _ hn
  apply Std.not_lt.mp; intro h
  exact (Std.ne_of_lt (OrderedRing.mul_pos (hp i) h)) (zero i).symm

private theorem mean_sub (μ f g : Fin n → R) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  unfold mean; rw [← fsum_sub]; exact fsum_congr fun _ => by grind only

private theorem mean_scale (μ : Fin n → R) (a : R) (f : Fin n → R) :
    mean μ (fun i => a*f i) = a*mean μ f := by
  unfold mean; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

private theorem one_mean (one : fsum μ = 1) : mean μ (fun _ => (1:R)) = 1 := by
  simpa only [mean,Semiring.mul_one] using one

/-- A price above that of a filling minimum-degree anchor is possible only
on an exact twin of the anchor. No equal-bottom-price hypothesis is used. -/
theorem higherPriceTwin (T : EqualRowCostFaceKKT μ one W β A w c) {l i : Fin n}
    (minimizes : ∀ j, degree μ W l ≤ degree μ W j)
    (fill : ∀ j, price μ w j < 1-price μ w l → W l j = 1)
    (hi : price μ w l < price μ w i) : W i = W l := by
  have le (j) : W i j ≤ W l j := by
    by_cases hj : 0 < W i j
    · have h := T.face.signs.occupied i j hj
      rw [fill j (by grind only)]; exact (T.box i j).2
    · exact Std.le_trans (Std.not_lt.mp hj) (T.box l j).1
  have nonneg (j) : 0 ≤ W l j-W i j := by have := le j; grind only
  have z : mean μ (fun j => W l j-W i j) = 0 := by
    rw [mean_sub]
    have a : mean μ (W i) ≤ mean μ (W l) :=
      fsum_mono fun j => OrderedRing.mul_le_mul_of_nonneg_left (le j) (Std.le_of_lt (T.pos j))
    have b : mean μ (W l) ≤ mean μ (W i) := minimizes i
    grind only
  exact funext fun j => by have := zero_each T.pos nonneg z j; grind only

theorem bottom_half (T : EqualRowCostFaceKKT μ one W β A w c) {l : Fin n}
    (minimizes : ∀ j, degree μ W l ≤ degree μ W j) (small : degree μ W l < 1)
    (fill : ∀ j, price μ w j < 1-price μ w l → W l j = 1) : 1/2 ≤ price μ w l := by
  apply Std.not_lt.mp; intro low
  have loop := fill l (by grind only)
  have full (j) : W l j = 1 := by
    by_cases cheap : price μ w j < 1-price μ w l
    · exact fill j cheap
    · have twin := higherPriceTwin T minimizes fill (i := j) (by grind only)
      exact (T.symm l j).trans ((congrFun twin l).trans loop)
  have d : degree μ W l = 1 := by unfold degree; rw [funext full,one_mean one]
  exact (Std.ne_of_lt small d).elim

theorem ceiling_iff_on_bottom (T : EqualRowCostFaceKKT μ one W β A w c) {l : Fin n}
    (minimizes : ∀ j, degree μ W l ≤ degree μ W j)
    (fill : ∀ j, price μ w j < 1-price μ w l → W l j = 1) :
    (∀ i, price μ w i ≤ price μ w l) ↔
      ∀ i, degree μ W i = degree μ W l → price μ w i ≤ price μ w l := by
  refine ⟨fun h i _ => h i,fun h i => ?_⟩
  apply Std.not_lt.mp; intro hi
  have twin := higherPriceTwin T minimizes fill hi
  have d : degree μ W i = degree μ W l := congrArg (mean μ) twin
  exact Std.not_lt_of_ge (h i d) hi

/-- Every minimum-degree cell fills exactly the same strict price classes;
the values on the tied price class need not coincide. -/
theorem bottomClass_filling (T : EqualRowCostFaceKKT μ one W β A w c) {l i : Fin n}
    (fill : ∀ j, (price μ w j < 1-price μ w l → W l j = 1) ∧
      (1-price μ w l < price μ w j → W l j = 0))
    (same : degree μ W i = degree μ W l) :
    ∀ j, (price μ w j < 1-price μ w l → W i j = 1) ∧
      (1-price μ w l < price μ w j → W i j = 0) := by
  let a := 1-price μ w l
  let g := fun j => (price μ w j-a)*(W i j-W l j)
  have nn (j) : 0 ≤ g j := by
    rcases Std.lt_trichotomy (price μ w j) a with lo | eq | hi
    · have h := (fill j).1 lo
      have h' := OrderedRing.mul_nonneg (show 0 ≤ a-price μ w j by grind only)
        (show 0 ≤ W l j-W i j by have := (T.box i j).2; grind only)
      dsimp [g]; grind only
    · dsimp [g]; rw [eq]; grind only
    · rw [show g j = (price μ w j-a)*(W i j-W l j) from rfl, (fill j).2 hi]
      exact OrderedRing.mul_nonneg (by grind only) (by have := (T.box i j).1; grind only)
  have form : g = fun j =>
      (price μ w j*W i j - price μ w j*W l j) - a*(W i j-W l j) :=
    funext fun _ => by dsimp [g]; grind only
  have z : mean μ g = 0 := by
    rw [form,mean_sub,mean_sub,mean_scale,mean_sub,paidRow T,paidRow T]
    change degree μ W i-c-(degree μ W l-c)-a*(degree μ W i-degree μ W l) = 0
    rw [same]; grind only
  intro j
  have ez := zero_each T.pos nn z j
  change (price μ w j-a)*(W i j-W l j) = 0 at ez
  have eq (h : price μ w j ≠ a) : W i j = W l j := by
    have nz : price μ w j-a ≠ 0 := fun e => h (by grind only)
    have inv := Field.inv_mul_cancel nz
    have e := congrArg (fun v : R => (price μ w j-a)⁻¹*v) ez
    grind only
  exact ⟨fun h => (eq (Std.ne_of_lt h)).trans ((fill j).1 h),
    fun h => (eq (Ne.symm (Std.ne_of_lt h))).trans ((fill j).2 h)⟩

/-- Leaf 4 already supplies strict interiority and zero bottom-only mass.
The filling star in `Leaf4Top` supplies the bottom half-price law even when
the chosen anchor was not assumed to be a maximum-price cell. -/
theorem selected (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
    (leaf : EndToEndBridgeV2.Leaf4Top (faceBotProfile T.nonempty μ one W β w)
      ExtremalPriceCeilingAndBottomLaws.realY0) :
    MasterGlue.Selected (faceBotProfile T.nonempty μ one W β w) := by
  let k := T.nonempty
  let l := botAnchor k μ W
  have fill (j : Fin n) : (price μ w j < 1-price μ w l → W l j = 1) ∧
      (1-price μ w l < price μ w j → W l j = 0) := leaf.1.star.filling j trivial
  have hβ : β < 3/2 := Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves
  have feas : FeasibleStep n μ β W := ⟨T.symm,T.box,T.cap⟩
  have ml := (faceKKT_minDeg_lt_half_lt_maxDeg k T.pos one T.box T.face T.mass_pos T.density_ge hβ).1
  have q := bottom_half T (l := l) (argMin_le k (degree μ W))
    (by change minDeg k μ W < 1; grind only) (fun j => (fill j).1)
  have mt := leaf.2.1.interior.1
  have td := leaf.2.1.interior.2
  change minDeg k μ W < β-minDeg k μ W-maxDeg k μ W at mt
  change β-minDeg k μ W-maxDeg k μ W < maxDeg k μ W at td
  have two : 2*minDeg k μ W+maxDeg k μ W < β := by grind only
  have zero : massR k μ W w = 0 := leaf.2.1.bottomOnly
  have parts := faceKKT_mass_partition k T.face
  have star := (faceKKT_starInputs_of_blockedCheap T.face l (fun j blocked => by
    apply Std.not_lt.mp; intro h
    have hfull := (fill j).1 (by grind only)
    exact blocked (Or.inl (by rw [hfull]; grind only)))).1
  rw [T.equal_row_cost l] at star
  exact {
    starInputs := star
    twoBottom := two
    bottomRoot := by change β ≤ minDeg k μ W+2*maxDeg k μ W; grind only
    priceMass := faceKKT_priceMass_unconditional T.pos one T.face T.mass_pos T.density_ge hβ
    minRow := by change 1/2-β*totalMarkedMass w ≤ degree μ W l
                 exact (ExtremalPriceCeilingAndBottomLaws.rowCost_bounds T).2.2.1 l
    saturation := fun eq => (Std.ne_of_lt td eq).elim
    masses := fun _ => ⟨faceKKT_massU_pos_of_noBotOnly k T.pos T.face two zero
      (by change 0 < price μ w l; grind only),parts.2⟩
    noBottomOnly := fun _ _ h => by change 0 < massR k μ W w at h; rw [zero] at h; grind only
    opposite := fun _ _ _ => faceKKT_opposite_unconditional k T.pos one feas T.face T.mass_pos T.density_ge hβ }

def paidTest (μ : Fin n → R) (w : List (R × Triple n)) (f : Fin n → R) : R :=
 mean (fun i => μ i*price μ w i) f

private theorem paid_eq (f : Fin n → R) :
   paidTest μ w f = mean μ (fun i => price μ w i*f i) :=
 fsum_congr fun _ => by grind only

private theorem paid_slots (T : EqualRowCostFaceKKT μ one W β A w c) (f : Fin n → R) :
   (posSuppMoment w).val (fun u => slots u.1 f) = paidTest μ w f := by
 rw [paid_eq,marginal_test μ T.pos]
 exact (posSuppIntegral_lift (fun t => (T.face.table t).1) (fun u => slots u f)).2

private theorem paid_one (T : EqualRowCostFaceKKT μ one W β A w c) :
   paidTest μ w (fun _ => 1) = 3*totalMarkedMass w := by
 rw [paid_eq]; simpa only [Semiring.mul_one] using mean_price μ T.pos w

private theorem paid_row (T : EqualRowCostFaceKKT μ one W β A w c) (i : Fin n) :
   paidTest μ w (W i) = degree μ W i-c := (paid_eq _).trans (paidRow T i)

def onBottom (d : Fin n → R) (m : R) (f : Fin n → R) (i : Fin n) : R :=
 if d i = m then f i else 0

def bottomMass (μ : Fin n → R) (W : Kernel n R) (w : List (R × Triple n)) (m : R) : R :=
 paidTest μ w (onBottom (degree μ W) m (fun _ => 1))

/-- Average over the whole paid bottom level, not a single chosen bottom row. -/
def spoke (μ : Fin n → R) (W : Kernel n R) (w : List (R × Triple n)) (m : R) (i : Fin n) : R :=
 (bottomMass μ W w m)⁻¹ * paidTest μ w (onBottom (degree μ W) m (W i))

theorem bottomMass_leaf (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
   (leaf : EndToEndBridgeV2.Leaf4Top (faceBotProfile T.nonempty μ one W β w)
     ExtremalPriceCeilingAndBottomLaws.realY0) :
   bottomMass μ W w (minDeg T.nonempty μ W) = massU T.nonempty μ W w ∧
     0 < massU T.nonempty μ W w := by
 have sel := selected T leaf
 have eq := faceKKT_bottomPaid_eq_massU_add_massR T.nonempty T.pos T.face sel.twoBottom
 have zero : massR T.nonempty μ W w = 0 := leaf.2.1.bottomOnly
 rw [zero,Semiring.add_zero] at eq
 refine ⟨?_,(sel.masses leaf.2.1.interior).1⟩
 unfold bottomMass; rw [paid_eq,← eq]
 exact congrArg (mean μ) (funext fun i => by unfold onBottom; split <;> grind only)

private theorem numerator {m : R} (bp : 0 < bottomMass μ W w m) (i : Fin n) :
   paidTest μ w (onBottom (degree μ W) m (W i)) =
     bottomMass μ W w m * spoke μ W w m i := by
 unfold spoke; rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Ne.symm (Std.ne_of_lt bp)),Semiring.one_mul]

private theorem mean_swap (v : Fin n → R) (f : Fin n → Fin n → R) :
   mean v (fun i => mean v (f i)) = mean v (fun j => mean v (fun i => f i j)) := by
 unfold mean
 rw [fsum_congr (fun i => (fsum_scale (v i) (fun j => v j * f i j)).symm),fsum_swap]
 apply fsum_congr; intro j; rw [← fsum_scale]; exact fsum_congr fun _ => by grind only

theorem spoke_paid (T : EqualRowCostFaceKKT μ one W β A w c) {m : R}
   (bp : 0 < bottomMass μ W w m) : paidTest μ w (spoke μ W w m) = m-c := by
 let d := degree μ W
 let b := bottomMass μ W w m
 have sw : paidTest μ w (fun i => paidTest μ w (onBottom d m (W i))) =
     paidTest μ w (fun j => paidTest μ w (fun i => onBottom d m (W i) j)) := mean_swap _ _
 have inn (j) : paidTest μ w (fun i => onBottom d m (W i) j) =
     (m-c)*onBottom d m (fun _ => 1) j := by
   by_cases hj : d j = m
   · have eq : (fun i => onBottom d m (W i) j) = W j :=
       funext fun i => by simp only [onBottom,hj,ite_true]; exact T.symm i j
     rw [eq,paid_row T]; simp only [onBottom,hj,ite_true,Semiring.mul_one]
     change d j-c=m-c; rw [hj]
   · simp only [onBottom,hj,ite_false,Semiring.mul_zero]
     unfold paidTest mean; simp only [Semiring.mul_zero,fsum_const]
 rw [funext inn] at sw
 change _ = mean _ (fun j => (m-c)*onBottom d m (fun _ => 1) j) at sw
 rw [mean_scale] at sw
 change _ = (m-c)*b at sw
 change mean _ (fun i => b⁻¹*paidTest μ w (onBottom d m (W i))) = _
 rw [mean_scale]
 change b⁻¹*paidTest μ w (fun i => paidTest μ w (onBottom d m (W i))) = _
 rw [sw]
 have can := Field.inv_mul_cancel (a := b) (Ne.symm (Std.ne_of_lt bp))
 grind only

private theorem paid_nonneg (T : EqualRowCostFaceKKT μ one W β A w c) {f : Fin n → R}
   (nf : ∀ i, 0 ≤ f i) : 0 ≤ paidTest μ w f :=
 fsum_nonneg fun i => OrderedRing.mul_nonneg
   (OrderedRing.mul_nonneg (Std.le_of_lt (T.pos i)) (T.face.prices i).1) (nf i)

theorem spoke_nonneg (T : EqualRowCostFaceKKT μ one W β A w c) {m : R}
   (bp : 0 < bottomMass μ W w m) (i : Fin n) : 0 ≤ spoke μ W w m i := by
 apply OrderedRing.mul_nonneg (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr bp))
 exact paid_nonneg T fun j => by unfold onBottom; split <;> first | exact (T.box i j).1 | exact Std.le_refl _

theorem spoke_le_one (T : EqualRowCostFaceKKT μ one W β A w c) {m : R}
    (bp : 0 < bottomMass μ W w m) (i : Fin n) : spoke μ W w m i ≤ 1 := by
  have lo : paidTest μ w (onBottom (degree μ W) m (W i)) ≤ bottomMass μ W w m := by
    refine fsum_mono fun j => OrderedRing.mul_le_mul_of_nonneg_left ?_
      (OrderedRing.mul_nonneg (Std.le_of_lt (T.pos j)) (T.face.prices j).1)
    by_cases h : degree μ W j=m
    · simpa only [onBottom,h,ite_true] using (T.box i j).2
    · simp only [onBottom,h,ite_false]; exact Std.le_refl _
  rw [numerator bp] at lo
  apply Std.not_lt.mp; intro bad
  have h := OrderedRing.mul_lt_mul_of_pos_left bad bp; grind only

def AnySlot (τ : Triple n) (P : Fin n → Prop) : Prop := P τ.1 ∨ P τ.2.1 ∨ P τ.2.2
def AllSlots (τ : Triple n) (P : Fin n → Prop) : Prop := P τ.1 ∧ P τ.2.1 ∧ P τ.2.2
def Bridge (d : Fin n → R) (W : Kernel n R) (D t : R) (i : Fin n) : Prop :=
 d i = t ∧ ∃ h, d h = D ∧ 0 < W h i
def Neither (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (τ : Triple n) : Prop :=
 ¬ hasTop k μ W τ ∧ ¬ hasBot k μ W τ
def Center (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R) (τ : Triple n) : Prop :=
 Neither k μ W τ ∧ AnySlot τ (Bridge (degree μ W) W (maxDeg k μ W) t)
def Flat (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R) (τ : Triple n) : Prop :=
 Neither k μ W τ ∧ ¬ AnySlot τ (Bridge (degree μ W) W (maxDeg k μ W) t) ∧
   AllSlots τ (fun i => t ≤ degree μ W i)
def Missed (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (t : R) (once : Bool) (τ : Triple n) : Prop :=
 Neither k μ W τ ∧ ¬ AnySlot τ (Bridge (degree μ W) W (maxDeg k μ W) t) ∧
   (once = true ∨ ¬ AllSlots τ (fun i => t ≤ degree μ W i))
def flag (P : Prop) : R := if P then 1 else 0
def roleMass (w : List (R × Triple n)) (P : Triple n → Prop) : R :=
 (posSuppMoment w).val fun u => flag (P u.1)

private theorem flagMass (T : EqualRowCostFaceKKT μ one W β A w c) (P : Triple n → Prop) :
   roleMass w P = tripleIntegral (weightAt w) (fun u => flag (P u)) :=
 (posSuppIntegral_lift (fun u => (T.face.table u).1) (fun u => flag (P u))).1

private theorem mixedMass (T : EqualRowCostFaceKKT μ one W β A w c) (k : 0 < n) :
    roleMass w (fun u => hasTop k μ W u ∧ hasBot k μ W u) = massU k μ W w := by
  refine (flagMass T (fun u => hasTop k μ W u ∧ hasBot k μ W u)).trans ?_
  unfold massU
  apply congrArg (tripleIntegral (weightAt w)); funext u
  by_cases a : hasTop k μ W u ∧ hasBot k μ W u <;> simp only [flag,a,ite_false]

private theorem wingMass (T : EqualRowCostFaceKKT μ one W β A w c) (k : 0 < n) :
    roleMass w (fun u => hasTop k μ W u ∧ ¬ hasBot k μ W u) = massQ k μ W w := by
  refine (flagMass T (fun u => hasTop k μ W u ∧ ¬ hasBot k μ W u)).trans ?_
  unfold massQ
  apply congrArg (tripleIntegral (weightAt w)); funext u
  by_cases a : hasTop k μ W u ∧ ¬ hasBot k μ W u <;> simp only [flag,a,ite_false]

theorem missed_mass (T : EqualRowCostFaceKKT μ one W β A w c) (t : R) (once : Bool) :
   roleMass w (Missed T.nonempty μ W t once) =
     massW T.nonempty μ W w - roleMass w (Center T.nonempty μ W t) -
       (if once then 0 else roleMass w (Flat T.nonempty μ W t)) := by
 let k := T.nonempty
 let ν := posSuppMoment w
 have mass : roleMass w (Neither k μ W) = massW k μ W w := by
   refine (flagMass T (Neither k μ W)).trans ?_
   unfold massW
   apply congrArg (tripleIntegral (weightAt w)); funext u
   by_cases a : ¬ hasTop k μ W u ∧ ¬ hasBot k μ W u <;> simp only [flag,Neither,a,ite_false]
 rw [← mass]
 have subzero (v : R) : v-0=v := by grind only
 cases once <;> simp only [Bool.false_eq_true,ite_true,ite_false,subzero]
 all_goals
   unfold roleMass
   simp only [← Leaf4RawBills.Moment.sub]
   apply congrArg ν.val; funext u
   dsimp only [Missed,Center,Flat]
   by_cases hn : Neither k μ W u.1 <;>
     by_cases hj : AnySlot u.1 (Bridge (degree μ W) W (maxDeg k μ W) t) <;>
     by_cases ht : AllSlots u.1 (fun i => t ≤ degree μ W i) <;>
     simp [flag,hn,hj,ht] <;> grind only

private theorem oppositeDegree (T : EqualRowCostFaceKKT μ one W β A w c)
   {a b d z : Fin n} (ab : 0 < W a b)
   (tight : degree μ W a + degree μ W b + degree μ W d = β)
   (za : 0 < W z a) (zb : 0 < W z b) : degree μ W z ≤ degree μ W d := by
 have bound := T.cap (z,a,b) ⟨za,ab,by rw [T.symm b z]; exact zb⟩
 unfold slots at bound; grind only

/-- An exterior tight triangle with no top loses at least two of its three
slots at any top probe. The argument counts slots, including repetitions. -/
private theorem noTop_pairs (T : EqualRowCostFaceKKT μ one W β A w c) {h : Fin n}
   (hd : degree μ W h = maxDeg T.nonempty μ W) (u : PosSupp w)
   (nt : ¬ hasTop T.nonempty μ W u.1) :
   (0 < W h u.1.1 → ¬ 0 < W h u.1.2.1) ∧
   (0 < W h u.1.2.1 → ¬ 0 < W h u.1.2.2) ∧
   (0 < W h u.1.2.2 → ¬ 0 < W h u.1.1) := by
 obtain ⟨occ,e⟩ := SupportIndexedMarkLawsAndMoments.posSupp_tight T.face u
 unfold slots at e
 have z (i) : degree μ W i ≤ maxDeg T.nonempty μ W := le_argMax T.nonempty (degree μ W) i
 have one' := oppositeDegree T (z := h) occ.1 e
 have two := oppositeDegree T (z := h) (d := u.1.1) occ.2.1 (by grind only)
 have three := oppositeDegree T (z := h) (d := u.1.2.1) occ.2.2 (by grind only)
 have x := z u.1.1; have y := z u.1.2.1; have l := z u.1.2.2
 unfold hasTop at nt; grind only

private theorem topMiss (T : EqualRowCostFaceKKT μ one W β A w c) {D t : R} {h : Fin n}
   (hd : degree μ W h = D) (high : ∀ i, t < degree μ W i → W h i = 0)
   {i : Fin n} (notJ : ¬ Bridge (degree μ W) W D t i)
   (di : t ≤ degree μ W i) : W h i = 0 := by
 by_cases eq : degree μ W i = t
 · apply Std.le_antisymm _ (T.box h i).1
   exact Std.not_lt.mp (fun hp => notJ ⟨eq,h,hd,hp⟩)
 · exact high i (by grind only)

def exteriorGap (μ : Fin n → R) (W : Kernel n R) (m : R) (h j i : Fin n) : R :=
 if degree μ W i = m then 0 else 1-W h i-W j i

theorem gap_paid (T : EqualRowCostFaceKKT μ one W β A w c) {m : R}
   (bp : 0 < bottomMass μ W w m) (h j : Fin n) :
   paidTest μ w (exteriorGap μ W m h j) =
     bottomMass μ W w m * (spoke μ W w m h+spoke μ W w m j-1) -
       (degree μ W h+degree μ W j-2*c-3*totalMarkedMass w) := by
 let d := degree μ W
 have form : exteriorGap μ W m h j = fun i =>
     (1-W h i-W j i) - (onBottom d m (fun _ => 1) i - onBottom d m (W h) i - onBottom d m (W j) i) :=
   funext fun i => by dsimp [exteriorGap,onBottom,d]; split <;> grind only
 have sub (f g : Fin n → R) : paidTest μ w (fun i => f i-g i) = paidTest μ w f - paidTest μ w g :=
   mean_sub _ _ _
 rw [form,sub,sub,sub,sub,sub,paid_one T,paid_row T,paid_row T,numerator bp h,numerator bp j]
 change _ - (bottomMass μ W w m - _ - _) = _; grind only

private theorem gap_nn (T : EqualRowCostFaceKKT μ one W β A w c) {t : R} {h j : Fin n}
   (hd : degree μ W h = maxDeg T.nonempty μ W) (jd : degree μ W j = t)
   (score : maxDeg T.nonempty μ W+t+minDeg T.nonempty μ W = β) (hj : 0 < W h j)
   (i : Fin n) : 0 ≤ exteriorGap μ W (minDeg T.nonempty μ W) h j i := by
 unfold exteriorGap; split
 · exact Std.le_refl _
 · rename_i ne
   have mi := argMin_le T.nonempty (degree μ W) i
   change minDeg T.nonempty μ W ≤ degree μ W i at mi
   have d := (SupportIndexedMarkLawsAndMoments.unconditional_off_bottom_disjoint
     T.symm T.box T.cap score hd jd (i := i) (by grind only) hj).2
   grind only

/-- In the once branch only, a flat uncentered triangle must not be hit in
all three slots by the chosen bridge. The nonflat and top cases below are
proved from triangle replacement, not assumed as a coverage inequality. -/
def OnceFlat (k : 0 < n) (μ : Fin n → R) (W : Kernel n R) (w : List (R × Triple n))
   (t : R) (j : Fin n) (once : Bool) : Prop :=
 once = true → ∀ u : PosSupp w, Flat k μ W t u.1 → ¬ AllSlots u.1 (fun i => 0 < W j i)

theorem no_flat_high (T : EqualRowCostFaceKKT μ one W β A w c) {t : R} (hi : β < 3*t)
   (u : PosSupp w) : ¬ Flat T.nonempty μ W t u.1 := by
 intro flat
 obtain ⟨x,y,z⟩ := flat.2.2
 have eq := (SupportIndexedMarkLawsAndMoments.posSupp_tight T.face u).2
 unfold slots at eq; grind only

theorem flat_mass_high (T : EqualRowCostFaceKKT μ one W β A w c) {t : R} (hi : β < 3*t) :
   roleMass w (Flat T.nonempty μ W t) = 0 := by
 let ν := posSuppMoment w
 have zero : (fun u : PosSupp w => flag (Flat T.nonempty μ W t u.1)) = fun _ => 0 :=
   funext fun u => by simp only [flag,no_flat_high T hi u,ite_false]
 change ν.val _=0; rw [zero,ν.constVal,Semiring.zero_mul]

/-- On the strict `once` side the classical pointwise floor at the chosen
bridge suffices. No product, missed-mass inequality, or LP row is an input. -/
theorem onceFlat_of_neighbor_floor (T : EqualRowCostFaceKKT μ one W β A w c) {t a floor : R}
   {j : Fin n} (jd : degree μ W j=t) (score : maxDeg T.nonempty μ W+t+minDeg T.nonempty μ W=β)
   (nn : 0 ≤ a) (strict : a*(maxDeg T.nonempty μ W+minDeg T.nonempty μ W) < 2*floor)
   (lower : ∀ i, minDeg T.nonempty μ W < degree μ W i → 0<W j i → floor ≤ a*degree μ W i) :
   OnceFlat T.nonempty μ W w t j true := by
 intro _ u flat hits
 have nb := flat.1.2
 have min (i) (ne : degree μ W i ≠ minDeg T.nonempty μ W) : minDeg T.nonempty μ W < degree μ W i := by
   have cmp : minDeg T.nonempty μ W ≤ degree μ W i := argMin_le T.nonempty (degree μ W) i
   grind only
 have x := lower _ (min _ (fun eq => nb (Or.inl eq))) hits.1
 have y := lower _ (min _ (fun eq => nb (Or.inr (Or.inl eq)))) hits.2.1
 have occ := (SupportIndexedMarkLawsAndMoments.posSupp_tight T.face u).1.1
 have cap := T.cap (j,u.1.1,u.1.2.1) ⟨hits.1,occ,by rw [T.symm]; exact hits.2.1⟩
 unfold slots at cap; rw [jd] at cap
 have bound : degree μ W u.1.1+degree μ W u.1.2.1 ≤ maxDeg T.nonempty μ W+minDeg T.nonempty μ W := by grind only
 have scaled := OrderedRing.mul_le_mul_of_nonneg_left bound nn; grind only

private theorem uncovered (T : EqualRowCostFaceKKT μ one W β A w c) {t : R} {h j : Fin n}
   (hd : degree μ W h = maxDeg T.nonempty μ W) (jd : degree μ W j = t)
   (high : ∀ i, t < degree μ W i → W h i = 0) {once : Bool}
   (exc : OnceFlat T.nonempty μ W w t j once) (u : PosSupp w)
   (miss : Missed T.nonempty μ W t once u.1) :
   AnySlot u.1 (fun i => ¬ 0 < W h i ∧ ¬ 0 < W j i) := by
 obtain ⟨occ,e⟩ := SupportIndexedMarkLawsAndMoments.posSupp_tight T.face u
 obtain ⟨ex,nJ,rule⟩ := miss
 obtain ⟨h12,h23,h31⟩ := noTop_pairs T hd u ex.1
 unfold slots at e
 have j12 := oppositeDegree T (z := j) occ.1 e
 have j23 := oppositeDegree T (z := j) (d := u.1.1) occ.2.1 (by grind only)
 have j31 := oppositeDegree T (z := j) (d := u.1.2.1) occ.2.2 (by grind only)
 rw [jd] at j12 j23 j31
 have noThree : ¬ AllSlots u.1 (fun i => 0 < W j i) := by
   intro all
   have ge : AllSlots u.1 (fun i => t ≤ degree μ W i) :=
     ⟨j23 all.2.1 all.2.2,j31 all.2.2 all.1,j12 all.1 all.2.1⟩
   rcases rule with yes | no
   · exact exc yes u ⟨ex,nJ,ge⟩ all
   · exact no ge
 have z1 := topMiss T hd high (i := u.1.1) (fun b => nJ (Or.inl b))
 have z2 := topMiss T hd high (i := u.1.2.1) (fun b => nJ (Or.inr (Or.inl b)))
 have z3 := topMiss T hd high (i := u.1.2.2) (fun b => nJ (Or.inr (Or.inr b)))
 have f1 (x : 0 < W j u.1.2.1) (y : 0 < W j u.1.2.2) : ¬ 0 < W h u.1.1 := by
   rw [z1 (j23 x y)]; exact Std.lt_irrefl
 have f2 (x : 0 < W j u.1.2.2) (y : 0 < W j u.1.1) : ¬ 0 < W h u.1.2.1 := by
   rw [z2 (j31 x y)]; exact Std.lt_irrefl
 have f3 (x : 0 < W j u.1.1) (y : 0 < W j u.1.2.1) : ¬ 0 < W h u.1.2.2 := by
   rw [z3 (j12 x y)]; exact Std.lt_irrefl
 unfold AnySlot; unfold AllSlots at noThree
 by_cases a : 0 < W h u.1.1 <;> by_cases b : 0 < W h u.1.2.1 <;>
   by_cases d : 0 < W h u.1.2.2 <;> grind only

theorem row101 (T : EqualRowCostFaceKKT μ one W β A w c) {t : R} {h j : Fin n}
   (hd : degree μ W h = maxDeg T.nonempty μ W) (jd : degree μ W j = t)
   (score : maxDeg T.nonempty μ W+t+minDeg T.nonempty μ W = β) (hj : 0 < W h j)
   (high : ∀ i, t < degree μ W i → W h i = 0)
   (bp : 0 < bottomMass μ W w (minDeg T.nonempty μ W)) {once : Bool}
   (exc : OnceFlat T.nonempty μ W w t j once) :
   let m := minDeg T.nonempty μ W
   0 ≤ MarkedBranch.Formula.r101 (bottomMass μ W w m) (spoke μ W w m h+spoke μ W w m j-1)
     (maxDeg T.nonempty μ W+t-2*c-3*totalMarkedMass w) (roleMass w (Missed T.nonempty μ W t once)) := by
 let k := T.nonempty
 let m := minDeg k μ W
 let g := exteriorGap μ W m h j
 have nn (i) : 0 ≤ g i := gap_nn T hd jd score hj i
 have pay (u : PosSupp w) : flag (Missed k μ W t once u.1) ≤ slots u.1 g := by
   have a := nn u.1.1; have b := nn u.1.2.1; have d := nn u.1.2.2
   by_cases yes : Missed k μ W t once u.1
   · simp only [flag,yes,ite_true,slots]
     have nb := yes.1.2
     have unit (i) (ne : degree μ W i ≠ m) (pair : ¬ 0 < W h i ∧ ¬ 0 < W j i) :
         g i = 1 := by
       have x := Std.le_antisymm (Std.not_lt.mp pair.1) (T.box h i).1
       have y := Std.le_antisymm (Std.not_lt.mp pair.2) (T.box j i).1
       simp only [g,exteriorGap,ne,ite_false,x,y]; grind only
     rcases uncovered T hd jd high exc u yes with z | z | z
     · have := unit _ (fun eq => nb (Or.inl eq)) z; grind only
     · have := unit _ (fun eq => nb (Or.inr (Or.inl eq))) z; grind only
     · have := unit _ (fun eq => nb (Or.inr (Or.inr eq))) z; grind only
   · simp only [flag,yes,ite_false,slots]; grind only
 have bound := (posSuppMoment w).mono pay
 change roleMass w (Missed k μ W t once) ≤ (posSuppMoment w).val (fun u => slots u.1 g) at bound
 rw [paid_slots T,gap_paid T bp h j,hd,jd] at bound
 dsimp only [MarkedBranch.Formula.r101]; grind only

private theorem slot_floor {P : Fin n → Prop} {f : Fin n → R} {a : R} {τ : Triple n}
   (nn : ∀ i, 0 ≤ f i) (lo : ∀ i, P i → a ≤ f i) (atLeast : AnySlot τ P) : a ≤ slots τ f := by
 have n1 := nn τ.1; have n2 := nn τ.2.1; have n3 := nn τ.2.2
 unfold slots
 rcases atLeast with x | x | x <;> have := lo _ x <;> grind only

private theorem top_slot_cap (T : EqualRowCostFaceKKT μ one W β A w c) {h : Fin n} {t : R}
   (hd : degree μ W h = maxDeg T.nonempty μ W) (td : t < maxDeg T.nonempty μ W)
   (mt : minDeg T.nonempty μ W < t) (high : ∀ i, t < degree μ W i → W h i = 0)
   (u : PosSupp w) :
   slots u.1 (W h) ≤
     1 + flag (hasTop T.nonempty μ W u.1 ∧ ¬ hasBot T.nonempty μ W u.1) +
     slots u.1 (onBottom (degree μ W) (minDeg T.nonempty μ W) (W h)) -
     flag (Flat T.nonempty μ W t u.1) := by
 let k := T.nonempty
 let d := degree μ W; let D := maxDeg k μ W; let m := minDeg k μ W
 let a := u.1.1; let b := u.1.2.1; let e := u.1.2.2
 let cost := onBottom d m (W h)
 have ca (i) : 0 ≤ cost i := by dsimp [cost,onBottom]; split <;> first | exact (T.box h i).1 | exact Std.le_refl _
 have c1 := ca a; have c2 := ca b; have c3 := ca e
 have b1 := T.box h a; have b2 := T.box h b; have b3 := T.box h e
 change W h a+W h b+W h e ≤ 1+flag (_ ∧ ¬ _)+(cost a+cost b+cost e)-flag _
 by_cases top : hasTop k μ W u.1
 · have noflat : ¬ Flat k μ W t u.1 := fun f => f.1.1 top
   have z (i) (eq : d i=D) : W h i=0 := high i (by change t < d i; rw [eq]; exact td)
   have za := z a; have zb := z b; have ze := z e
   have hz : d a=D ∨ d b=D ∨ d e=D := top
   by_cases bot : hasBot k μ W u.1
   · have hbot : d a=m ∨ d b=m ∨ d e=m := bot
     have on (i) (eq : d i=m) : cost i = W h i := by simp only [cost,onBottom,eq,ite_true]
     have ba := on a; have bb := on b; have be := on e
     have dm : m < D := Std.lt_trans mt td
     simp only [flag,noflat,top,bot,not_true_eq_false,and_false,ite_false]
     rcases hz with qa | qb | qe <;> rcases hbot with qa' | qb' | qe' <;> grind only
   · simp only [flag,noflat,top,bot,not_false_eq_true,and_self,ite_true,ite_false]
     rcases hz with qa | qb | qe <;> grind only
 · have wh := noTop_pairs T hd u top
   by_cases fl : Flat k μ W t u.1
   · have f1 := topMiss T hd high (i := a) (fun j => fl.2.1 (Or.inl j)) fl.2.2.1
     have f2 := topMiss T hd high (i := b) (fun j => fl.2.1 (Or.inr (Or.inl j))) fl.2.2.2.1
     have f3 := topMiss T hd high (i := e) (fun j => fl.2.1 (Or.inr (Or.inr j))) fl.2.2.2.2
     simp only [flag,top,fl,false_and,ite_false,ite_true]; grind only
   · have hit : (0 < W h a → ¬ 0 < W h b) ∧ (0 < W h b → ¬ 0 < W h e) ∧
         (0 < W h e → ¬ 0 < W h a) := wh
     simp only [flag,top,fl,false_and,ite_false]
     by_cases qa : 0 < W h a <;> by_cases qb : 0 < W h b <;> by_cases qe : 0 < W h e <;> grind only

/-- Row 106 holds at *every* top (in particular at a minimizer of the
averaged bottom spoke over the tops). `Flat` excludes actual bridge sites. -/
theorem row106 (T : EqualRowCostFaceKKT μ one W β A w c) {h : Fin n} {t : R}
   (hd : degree μ W h = maxDeg T.nonempty μ W) (td : t < maxDeg T.nonempty μ W)
   (mt : minDeg T.nonempty μ W < t) (high : ∀ i, t < degree μ W i → W h i = 0)
   (bp : 0 < bottomMass μ W w (minDeg T.nonempty μ W)) :
   let m := minDeg T.nonempty μ W
   0 ≤ MarkedBranch.Formula.r106 (bottomMass μ W w m) (spoke μ W w m h)
     (maxDeg T.nonempty μ W-c-totalMarkedMass w) (massQ T.nonempty μ W w)
     (roleMass w (Flat T.nonempty μ W t)) := by
 let k := T.nonempty; let m := minDeg k μ W
 let ν := posSuppMoment w
 let wing := fun u : PosSupp w => flag (hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1)
 let fl := fun u : PosSupp w => flag (Flat k μ W t u.1)
 let bot := fun u : PosSupp w => slots u.1 (onBottom (degree μ W) m (W h))
 have bound := ν.mono (top_slot_cap T hd td mt high)
 change ν.val (fun u => slots u.1 (W h)) ≤ ν.val (fun u => 1+wing u+bot u-fl u) at bound
 rw [ν.sub,ν.add,ν.add] at bound
 have total : ν.val (fun _ => 1) = totalMarkedMass w := SupportIndexedMarkLawsAndMoments.posSuppIntegral_one T.face
 have Q : ν.val wing = massQ k μ W w := wingMass T k
 have pay : ν.val bot = bottomMass μ W w m*spoke μ W w m h := (paid_slots T _).trans (numerator bp h)
 have top := (paid_slots T (W h)).trans (paid_row T h)
 rw [top,hd,total,Q,pay] at bound
 change _ ≤ _ - roleMass w (Flat k μ W t) at bound
 dsimp only [MarkedBranch.Formula.r106]; grind only

private theorem mixed_slots (T : EqualRowCostFaceKKT μ one W β A w c) {t : R}
   (score : maxDeg T.nonempty μ W+t+minDeg T.nonempty μ W = β)
   (md : minDeg T.nonempty μ W < maxDeg T.nonempty μ W) (u : PosSupp w)
   (top : hasTop T.nonempty μ W u.1) (bot : hasBot T.nonempty μ W u.1) :
   ∃ h j l, degree μ W h=maxDeg T.nonempty μ W ∧ degree μ W j=t ∧
     degree μ W l=minDeg T.nonempty μ W ∧ 0 < W h j ∧
     ∀ f : Fin n → R, slots u.1 f = f h+f j+f l := by
 let a := u.1.1; let b := u.1.2.1; let e := u.1.2.2
 let d := degree μ W; let m := minDeg T.nonempty μ W; let D := maxDeg T.nonempty μ W
 obtain ⟨occ,eq⟩ := SupportIndexedMarkLawsAndMoments.posSupp_tight T.face u
 change d a+d b+d e=β at eq
 have orig (f : Fin n → R) : slots u.1 f = f a+f b+f e := rfl
 have ab : 0 < W a b := occ.1; have be : 0 < W b e := occ.2.1; have ea : 0 < W e a := occ.2.2
 have ba : 0 < W b a := T.symm b a ▸ ab
 have eb : 0 < W e b := T.symm e b ▸ be
 have ae : 0 < W a e := T.symm a e ▸ ea
 change D+t+m=β at score; change m<D at md
 change d a=D ∨ d b=D ∨ d e=D at top
 change d a=m ∨ d b=m ∨ d e=m at bot
 rcases top with atp | btp | etp <;> rcases bot with abl | bbl | ebl
 · exfalso; grind only
 · exact ⟨a,e,b,atp,by change d e=t; grind only,bbl,ae,fun f => by rw [orig]; grind only⟩
 · exact ⟨a,b,e,atp,by change d b=t; grind only,ebl,ab,orig⟩
 · exact ⟨b,e,a,btp,by change d e=t; grind only,abl,be,fun f => by rw [orig]; grind only⟩
 · exfalso; grind only
 · exact ⟨b,a,e,btp,by change d a=t; grind only,ebl,ba,fun f => by rw [orig]; grind only⟩
 · exact ⟨e,b,a,etp,by change d b=t; grind only,abl,eb,fun f => by rw [orig]; grind only⟩
 · exact ⟨e,a,b,etp,by change d a=t; grind only,bbl,ea,fun f => by rw [orig]; grind only⟩
 · exfalso; grind only

private theorem booking (T : EqualRowCostFaceKKT μ one W β A w c) {t : R}
   (score : maxDeg T.nonempty μ W+t+minDeg T.nonempty μ W = β)
   (md : minDeg T.nonempty μ W < maxDeg T.nonempty μ W)
   (bp : 0 < bottomMass μ W w (minDeg T.nonempty μ W)) {sum lh lj : R}
   (pairs : ∀ h j, degree μ W h=maxDeg T.nonempty μ W → degree μ W j=t → 0<W h j →
     sum ≤ spoke μ W w (minDeg T.nonempty μ W) h+spoke μ W w (minDeg T.nonempty μ W) j)
   (tops : ∀ i, degree μ W i=maxDeg T.nonempty μ W → lh ≤ spoke μ W w (minDeg T.nonempty μ W) i)
   (bridges : ∀ i, Bridge (degree μ W) W (maxDeg T.nonempty μ W) t i →
     lj ≤ spoke μ W w (minDeg T.nonempty μ W) i) :
   sum*massU T.nonempty μ W w + lh*massQ T.nonempty μ W w +
     lj*roleMass w (Center T.nonempty μ W t) ≤ minDeg T.nonempty μ W-c := by
 let k := T.nonempty; let m := minDeg k μ W; let D := maxDeg k μ W
 let f := spoke μ W w m; let ν := posSuppMoment w
 let mix := fun u : PosSupp w => flag (hasTop k μ W u.1 ∧ hasBot k μ W u.1)
 let wing := fun u : PosSupp w => flag (hasTop k μ W u.1 ∧ ¬ hasBot k μ W u.1)
 let cen := fun u : PosSupp w => flag (Center k μ W t u.1)
 have nn (i) : 0 ≤ f i := spoke_nonneg T bp i
 have point (u : PosSupp w) : sum*mix u+lh*wing u+lj*cen u ≤ slots u.1 f := by
   by_cases top : hasTop k μ W u.1
   · have nc : ¬ Center k μ W t u.1 := fun v => v.1.1 top
     by_cases bot : hasBot k μ W u.1
     · obtain ⟨h,j,l,hd,jd,_,hj,perm⟩ := mixed_slots T score md u top bot
       have a := pairs h j hd jd hj; change sum ≤ f h+f j at a
       have z := nn l
       simp only [mix,wing,cen,flag,top,bot,nc,and_self,not_true_eq_false,and_false,ite_false,ite_true]
       rw [perm]; grind only
     · have lo : lh ≤ slots u.1 f := slot_floor nn tops top
       simp [mix,wing,cen,flag,top,bot,nc]; grind only
   · by_cases yes : Center k μ W t u.1
     · have lo : lj ≤ slots u.1 f := slot_floor nn bridges yes.2
       simp [mix,wing,cen,flag,top,yes]; grind only
     · have a := nn u.1.1; have b := nn u.1.2.1; have e := nn u.1.2.2
       simp [mix,wing,cen,flag,top,yes,slots]; grind only
 have h := ν.mono point
 rw [ν.add,ν.add,ν.scale,ν.scale,ν.scale] at h
 have a : ν.val mix = massU k μ W w := mixedMass T k
 have b : ν.val wing = massQ k μ W w := wingMass T k
 have paid : ν.val (fun u => slots u.1 f) = m-c := (paid_slots T _).trans (spoke_paid T bp)
 rw [a,b,paid] at h; exact h

private theorem finiteMin (k : 0 < n) (P : Fin n → Prop) (f : Fin n → R) {a : Fin n} (pa : P a) :
   ∃ i, P i ∧ ∀ j, P j → f i ≤ f j := by
 let v := fun j => if P j then f j else f a+1
 let i := argMinAux n k v
 have cmp (j) : v i ≤ v j := argMin_le k v j
 have pi : P i := by
   apply byContradiction; intro ni
   have x := cmp a; simp only [v,ni,pa,ite_true,ite_false] at x; grind only
 exact ⟨i,pi,fun j pj => by simpa only [v,pi,pj,ite_true] using cmp j⟩

private theorem pairMin (k : 0 < n) (P : Fin n → Fin n → Prop) (f : Fin n → R)
   {a b : Fin n} (ab : P a b) :
   ∃ i j, P i j ∧ ∀ x y, P x y → f i+f j ≤ f x+f y := by
 let v := fun x y => if P x y then f x+f y else f a+f b+1
 let j := fun x => argMinAux n k (v x)
 let i := argMinAux n k (fun x => v x (j x))
 have cmp (x y) : v i (j i) ≤ v x y :=
   Std.le_trans (argMin_le k (fun u => v u (j u)) x) (argMin_le k (v x) y)
 have yes : P i (j i) := by
   apply byContradiction; intro no
   have z := cmp a b; simp only [v,no,ab,ite_true,ite_false] at z; grind only
 exact ⟨i,j i,yes,fun x y p => by simpa only [v,yes,p,ite_true] using cmp x y⟩

private theorem addBookedGap {C b h j e missed Q lh N lj : R}
    (book : (h+j)*b+lh*Q+lj*N ≤ C) (gap : 0 ≤ b*(h+j-1)-e-missed) :
    0 ≤ C-b-e-missed-Q*lh-N*lj :=
  calc
    0 = 0+0 := by grind only
    _ ≤ (C-((h+j)*b+lh*Q+lj*N))+(b*(h+j-1)-e-missed) :=
      OrderedAdd.add_le_add (by grind only) gap
    _ = _ := by grind only

def PriorityRows (k : 0 < n) (μ : Fin n → R) (one : fsum μ=1)
    (W : Kernel n R) (β : R) (w : List (R × Triple n)) : Prop :=
   let p := faceState k μ one W β w
   let f := spoke μ W w p.m
   ∃ h j h₀ j₀, degree μ W h=p.D ∧ degree μ W j=p.t ∧ 0<W h j ∧
     degree μ W h₀=p.D ∧ Bridge (degree μ W) W p.D p.t j₀ ∧
     (∀ h' j', degree μ W h'=p.D → degree μ W j'=p.t → 0<W h' j' → f h+f j≤f h'+f j') ∧
     (∀ h', degree μ W h'=p.D → f h₀≤f h') ∧
     (∀ j', Bridge (degree μ W) W p.D p.t j' → f j₀≤f j') ∧
     0 ≤ MarkedBranch.Formula.r106 p.b (f h₀) p.α p.Q (roleMass w (Flat k μ W p.t)) ∧
     ∀ once, OnceFlat k μ W w p.t j once →
       (0 ≤ MarkedBranch.Formula.r101 p.b (f h+f j-1) p.e (roleMass w (Missed k μ W p.t once))) ∧
       0 ≤ MarkedBranch.Formula.r121 (p.m-p.c) p.b p.e (roleMass w (Missed k μ W p.t once))
         p.Q (f h₀) (roleMass w (Center k μ W p.t)) (f j₀)

/-- Every chosen minimizing probe and both separate floor witnesses belong
to the *same* finite support. Only the low-once flat incidence remains as
a possible extra geometric input for this group of rows. -/
theorem leaf_rows101_106_121 (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
    (leaf : EndToEndBridgeV2.Leaf4Top (faceBotProfile T.nonempty μ one W β w)
      ExtremalPriceCeilingAndBottomLaws.realY0) : PriorityRows T.nonempty μ one W β w := by
 unfold PriorityRows
 let k := T.nonempty; let m := minDeg k μ W; let D := maxDeg k μ W
 let t := β-m-D; let f := spoke μ W w m; let c := 1/2-β*totalMarkedMass w
 let p := faceState k μ one W β w
 have coord := faceState_coords k μ one W β w
 obtain ⟨_,pd,pt,pm,ps,pc,_,pb,_⟩ := coord
 have sel := selected T leaf
 have pQ : p.Q = massQ k μ W w := (MarkedToLP.selectedCoordinates sel leaf.2.1).2.2.2.2.2.1
 have E : p.e = D+t-2*c-3*totalMarkedMass w := by
   dsimp [p,faceState,MarkedToLP.state,Leaf4RawBills.State.e,faceBotProfile,MasterGlue.Profile.t,
     c,D,t,m]; grind only
 have alpha : p.α = D-c-totalMarkedMass w := by
   change p.D-p.c-p.s=_; rw [pd,pc,ps]
 obtain ⟨mb,ub⟩ := bottomMass_leaf T leaf
 have bp : 0 < bottomMass μ W w m := mb ▸ ub
 have mt : m<t := leaf.2.1.interior.1
 have td : t<D := leaf.2.1.interior.2
 have score : D+t+m=β := by dsimp [t]; grind only
 have existsMix : ∃ u : PosSupp w, hasTop k μ W u.1 ∧ hasBot k μ W u.1 := by
   apply byContradiction; intro no
   have z : (fun u : PosSupp w => flag (hasTop k μ W u.1 ∧ hasBot k μ W u.1)) = fun _ => 0 :=
     funext fun u => by simp only [flag,show ¬ (hasTop k μ W u.1 ∧ hasBot k μ W u.1) from fun e => no ⟨u,e⟩,ite_false]
   have mix : roleMass w (fun u => hasTop k μ W u ∧ hasBot k μ W u) = massU k μ W w :=
     mixedMass T k
   unfold roleMass at mix; rw [z,(posSuppMoment w).constVal,Semiring.zero_mul] at mix
   grind only
 obtain ⟨u,ht,hb⟩ := existsMix
 obtain ⟨a,b,_,ad,bd,_,ab,_⟩ := mixed_slots T score (Std.lt_trans mt td) u ht hb
 let pair := fun h j => degree μ W h=D ∧ degree μ W j=t ∧ 0<W h j
 obtain ⟨h,j,hpair,pairs⟩ := pairMin k pair f (a := a) (b := b) ⟨ad,bd,ab⟩
 obtain ⟨h₀,h₀d,tops⟩ := finiteMin k (fun i => degree μ W i=D) f ad
 obtain ⟨j₀,j₀b,bridges⟩ := finiteMin k (Bridge (degree μ W) W D t) f (a := b) ⟨bd,a,ad,ab⟩
 have feas : FeasibleStep n μ β W := ⟨T.symm,T.box,T.cap⟩
 have opp := faceKKT_opposite_unconditional k T.pos one feas T.face T.mass_pos T.density_ge
   (Std.lt_trans leaf.1.below ExtremalPriceCeilingAndBottomLaws.realY0_lt_three_halves)
 have high {x} (xd : degree μ W x=D) (i) (di : t<degree μ W i) : W x i=0 :=
   highMiss_at_any_maxDeg k T.pos one feas xd (by grind only) i di
 have book := booking T score (Std.lt_trans mt td) bp
   (sum := f h+f j) (lh := f h₀) (lj := f j₀)
   (fun x y xd yd e => pairs x y ⟨xd,yd,e⟩) tops bridges
 change ∃ h j h₀ j₀, _
 rw [show (faceState k μ one W β w).D=D from pd,show p.t=t from pt,show p.m=m from pm]
 refine ⟨h,j,h₀,j₀,hpair.1,hpair.2.1,hpair.2.2,h₀d,j₀b,
   fun x y xd yd e => pairs x y ⟨xd,yd,e⟩,tops,bridges,?_,?_⟩
 · rw [show p.b=massU k μ W w from pb,← mb,alpha,pQ]
   exact row106 T h₀d td mt (high h₀d) bp
 · intro once exc
   have gap := row101 T hpair.1 hpair.2.1 score hpair.2.2 (high hpair.1) bp exc
   change 0 ≤ MarkedBranch.Formula.r101 (bottomMass μ W w m) (f h+f j-1)
     (D+t-2*c-3*totalMarkedMass w) (roleMass w (Missed k μ W t once)) at gap
   rw [mb] at gap
   rw [pb,pQ,pc,E]
   refine ⟨gap,?_⟩
   dsimp only [MarkedBranch.Formula.r101] at gap
   dsimp only [MarkedBranch.Formula.r121]
   change (f h+f j)*massU k μ W w+f h₀*massQ k μ W w+
     f j₀*roleMass w (Center k μ W t) ≤ m-c at book
   change 0 ≤ m-c-massU k μ W w-(D+t-2*c-3*totalMarkedMass w)-roleMass w (Missed k μ W t once)
     -massQ k μ W w*f h₀-roleMass w (Center k μ W t)*f j₀
   exact addBookedGap book gap

theorem of_halfSupport {β B : R} {Y : Step n} (half : HalfDensityMaximizerBridge.HalfSupport β B Y) :
    ∃ (k : Nat) (e : Fin k → Fin n), (∀ a b, e a=e b → a=b) ∧ (∀ i, 0<Y.1 i ↔ ∃ a, e a=i) ∧
      let μ := fun a => Y.1 (e a)
      let W := fun a b => Y.2 (e a) (e b)
      ∃ (best : JointMax β (μ,W)) (w : List (R × Triple k))
        (T : EqualRowCostFaceKKT μ best.1.1.2 W β (AdmissibleZero μ W β) w (1/2-β*totalMarkedMass w)),
        density μ W=1/2 ∧
        (EndToEndBridgeV2.Leaf4Top (faceBotProfile T.nonempty μ best.1.1.2 W β w)
          ExtremalPriceCeilingAndBottomLaws.realY0 →
          MasterGlue.Selected (faceBotProfile T.nonempty μ best.1.1.2 W β w) ∧
            PriorityRows T.nonempty μ best.1.1.2 W β w) := by
  obtain ⟨k,e,inj,sur,best,w,den,_,T,_⟩ := halfSupport_table half
  exact ⟨k,e,inj,sur,best,w,T,den,fun leaf => ⟨selected T leaf,leaf_rows101_106_121 T leaf⟩⟩

open MainStripBandAssembler Leaf4RawBills MarkedBranch

private def activeN (p : State R) (v : Inputs R) (r : MainRole) : R :=
  if r=.center then v.n else 0*p.w
private def activeFlat (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) : R :=
  if fork r && !o.toBool then v.phi else 0*p.w
private def activeMiss (p : State R) (v : Inputs R) (o : MiddleOrder) (r : MainRole) : R :=
  if r == .once then p.w-activeN p v r else p.w-activeN p v r-activeFlat p v o r
def offset101 (r : MainRole) := if r=.center then 88 else 85

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem occurrenceLookup (p : State R) (v : Inputs R) (b : Fin 8) (o : MiddleOrder)
    (r : MainRole) (fr : fork r=true) :
    let rows := emitted p (Leaf4Bands1To8.physicalBand b) o r v
    let i := offset101 r
    rows[i]? = some (101,Formula.r101 p.b (v.ah+v.aj-1) p.e (activeMiss p v o r)) ∧
      rows[i+5]? = some (106,Formula.r106 p.b v.lh p.α p.Q (activeFlat p v o r)) ∧
      rows[i+20]? = some (121,Formula.r121 (p.m-p.c) p.b p.e (activeMiss p v o r)
        p.Q v.lh (activeN p v r) v.lj) := by
  dsimp only
  rw [Leaf4Bands1To8.sameEmitted]
  cases r <;> cases o <;> first | exact ⟨rfl,rfl,rfl⟩ | contradiction

/-- In every fork shape of every upper band, these are positive-or-zero
*entries of the actual emitter list*, not just three matching row labels.
Column values outside these entries may be chosen arbitrarily. -/
theorem emitted_priority (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
    (leaf : EndToEndBridgeV2.Leaf4Top (faceBotProfile T.nonempty μ one W β w)
      ExtremalPriceCeilingAndBottomLaws.realY0) :
    let k := T.nonempty
    let p := faceState k μ one W β w
    let f := spoke μ W w p.m
    let N := roleMass w (Center k μ W p.t)
    let Φ := roleMass w (Flat k μ W p.t)
    ∃ h j h₀ j₀ : Fin n, ∀ (b : Fin 8) (o : MiddleOrder) (r : MainRole) (rest : Inputs R),
      fork r=true → (r≠.center → N=0) → (o=.high → β<3*p.t) → OnceFlat k μ W w p.t j (r==.once) →
      let v := {rest with ah := f h, aj := f j, lh := f h₀, lj := f j₀, n := N, phi := Φ}
      let rows := emitted p (Leaf4Bands1To8.physicalBand b) o r v
      let i := offset101 r
      ∃ x y z : R, rows[i]?=some (101,x) ∧ rows[i+5]?=some (106,y) ∧ rows[i+20]?=some (121,z) ∧
        0≤x ∧ 0≤y ∧ 0≤z := by
  let k := T.nonempty; let p := faceState k μ one W β w; let f := spoke μ W w p.m
  let N := roleMass w (Center k μ W p.t); let Φ := roleMass w (Flat k μ W p.t)
  obtain ⟨h,j,h₀,j₀,_,_,_,_,_,_,_,_,r106,rpair⟩ := leaf_rows101_106_121 T leaf
  refine ⟨h,j,h₀,j₀,?_⟩
  intro b o r rest fr nz high exc
  let v : Inputs R := {rest with ah := f h, aj := f j, lh := f h₀, lj := f j₀, n := N, phi := Φ}
  have nEq : activeN p v r = N := by
    by_cases c : r=.center
    · simp only [activeN,c,ite_true]; rfl
    · simp only [activeN,c,ite_false,Semiring.zero_mul]; exact (nz c).symm
  have fEq : activeFlat p v o r = Φ := by
    cases o with
    | low => simp only [activeFlat,fr,MiddleOrder.toBool]; rfl
    | high =>
      have zero : Φ=0 := flat_mass_high T (high rfl)
      simp only [activeFlat,fr,MiddleOrder.toBool,zero]; exact Semiring.zero_mul _
  have mEq : activeMiss p v o r = roleMass w (Missed k μ W p.t (r==.once)) := by
    rw [missed_mass T]
    unfold activeMiss; rw [nEq,fEq]
    change (if r==.once then p.w-N else p.w-N-Φ) = p.w-N-(if r==.once then 0 else Φ)
    split <;> grind only
  obtain ⟨left,middle,right⟩ := occurrenceLookup p v b o r fr
  obtain ⟨r101,r121⟩ := rpair (r==.once) exc
  refine ⟨_,_,_,left,middle,right,?_,?_,?_⟩
  · rw [mEq]; exact r101
  · rw [fEq]; exact r106
  · rw [mEq,nEq]; exact r121

/-- The native `s,w` intervals and the signed upper-band slope use the same
physical coordinates as the probe calculations. -/
theorem score_mass_band (T : EqualRowCostFaceKKT μ one W β A w (1/2-β*totalMarkedMass w))
   (leaf : EndToEndBridgeV2.Leaf4Top (faceBotProfile T.nonempty μ one W β w)
     ExtremalPriceCeilingAndBottomLaws.realY0) (b : Fin 8)
   (band : AllNineBandsUnifiedStripRefutation.InBand b.succ (totalMarkedMass w)
     (massW T.nonempty μ W w)) :
   let p := faceState T.nonempty μ one W β w
   (361227/10000000 ≤ p.d ∧ p.d ≤ 394/10000) ∧
     (23/1000 ≤ p.s ∧ p.s ≤ 1666667/10000000) ∧
     AllNineBandsUnifiedStripRefutation.InMassWindow b.succ p.w ∧ 0 ≤ p.w-(1/100)*p.s := by
 have box := MarkedToLP.selectedScoreMassBox leaf.1 leaf.2.1 leaf.2.2
   (Std.le_of_lt Real1033.decimal_enclosure.2)
 have slope := band.2
 simp only [Fin.succ_ne_zero,ite_false] at slope
 exact ⟨box.1,box.2,band.1,by change 0 ≤ massW T.nonempty μ W w-(1/100)*totalMarkedMass w; grind only⟩

end Erdos1033.HalfSupportToBands1To8
